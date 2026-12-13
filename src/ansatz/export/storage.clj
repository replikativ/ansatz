;; PSS-backed persistent store for Ansatz kernel.
(ns ansatz.export.storage
  "Durable persistence for Ansatz kernel state using PSS + konserve.
   Four PSS indices store names, levels, expressions, and environment
   declarations. Branching (forking) copies only root addresses — O(1)
   with full structural sharing.

   Storage stack: PSS → CachedStorage (IStorage) → konserve filestore at `<store>/blobs`.

   STORE FORMATS 1 AND 2 (see ansatz.store/readable-formats): every PSS node is one CBOR blob
   (ansatz.export.codec) written as BINARY under a CONTENT ADDRESS — the SHA-256 of its
   bytes as a UUID — so an identical node has one address everywhere: two imports of the
   same library produce the same roots, an unchanged subtree costs nothing across library
   versions, and a store can be mirrored or served remotely by address. Non-node values
   (branch metadata, decl-order chunks, derived state) go through konserve's boring
   serializer over the same tag registry. There is no Fressian and no legacy reader: a
   store of another format is refused at open, and the answer is to re-import
   (ansatz.import), not to migrate."
  (:require [konserve.core :as k]
            [konserve.impl.defaults :as defaults]
            [ansatz.export.codec :as codec]
            [ansatz.store :as store]
            [boring.core :as boring]
            [konserve.filestore :as fs]
            [konserve.serializers :as ser]
            [clojure.java.io :as io]
            [clojure.edn :as edn]
            [org.replikativ.persistent-sorted-set :as pss]
            [ansatz.kernel.name :as ansatz-name]
            [ansatz.kernel.hints :as hints]
            [ansatz.export.evidence :as evidence]
            [ansatz.export.parser :as parser]
            [ansatz.export.types])
  (:import [ansatz.kernel Name Level Expr ConstantInfo ConstantInfo$RecursorRule Env ExprStore Reducer TypeChecker InductiveBundle]
           [ansatz.export.types CIShell]
           [org.replikativ.persistent_sorted_set PersistentSortedSet IStorage Leaf Branch Settings RefType]
           [java.security MessageDigest]
           [java.util UUID List ArrayList]))

;; ============================================================
;; Comparators for PSS indices
;; ============================================================

(def id-cmp
  "Comparator for [int-id, value] entries — compare by first element."
  (fn [a b]
    (compare (long (nth a 0)) (long (nth b 0)))))

(def legacy-name-cmp
  "Formats 1 and 2: env entries ordered by the RENDERED name. Lossy — `«a.b»` and `a.b`, or a
   string component \"42\" and the number 42, render alike and collide — so it is kept only to
   read stores written with it."
  (fn [a b]
    (compare (.toString ^Name (nth a 0))
             (.toString ^Name (nth b 0)))))

(def structural-name-cmp
  "Format 3: env entries ordered by Name components (Name/storeCompare); no two names collide."
  (fn [a b]
    (Name/storeCompare ^Name (nth a 0) ^Name (nth b 0))))

(def name-cmp
  "The comparator new env trees are written with (format 3)."
  structural-name-cmp)

(defn branch-name-cmp
  "The comparator a branch's env tree was written with: its metadata records :name-order
   :structural from format 3 on; a branch without it is a format 1/2 branch."
  [branch-meta]
  (if (= :structural (:name-order branch-meta)) structural-name-cmp legacy-name-cmp))

(defn ->name
  "A declaration name from a persisted decl-order entry: a Name (format 3) or the rendered
   string of formats 1/2 (parsed as before, which is lossy for names containing dots or digits)."
  ^Name [x]
  (if (instance? Name x) x (ansatz-name/from-string x)))

(defn- long-prop
  [prop-name default]
  (try
    (let [v (Long/parseLong (System/getProperty prop-name (str default)))]
      (if (pos? v) v default))
    (catch Throwable _
      default)))

;; ============================================================
;; CachedStorage (IStorage implementation)
;; ============================================================

(defn content-address
  "The address of a node blob: its SHA-256, folded to a UUID. Deterministic in the bytes, so
   identical nodes coincide and a store's roots are a function of its content."
  ^UUID [^bytes bs]
  (let [d (.digest (MessageDigest/getInstance "SHA-256") bs)
        bb (java.nio.ByteBuffer/wrap d)]
    (UUID. (.getLong bb) (.getLong bb))))

(defn- read-store-blob
  "Decode an existing filestore blob through a read-only channel. Read failures propagate."
  [store store-key operation & [locked-cb]]
  ;; Lean/Environment.lean readModuleData (library/module.cpp
  ;; lean_read_module_data_parts) opens existing module data with O_RDONLY. Our
  ;; konserve 0.9.398 backend instead opens even reads with WRITE/CREATE. Bypass
  ;; that opener (and its exclusive write lock), not the header/codec validation.
  ;; Store writes use atomic replacement; an open channel retains its inode.
  (let [path (.toPath (io/file (:base (:backing store)) store-key))]
    (with-open [blob (java.nio.channels.FileChannel/open
                      path (into-array java.nio.file.OpenOption [java.nio.file.StandardOpenOption/READ]))]
      (defaults/read-blob*
       blob (:read-handlers store) (:serializers store)
       (merge (select-keys store [:config :version :buffer-size :compressor :encryptor])
              {:sync? true :operation operation :store-key store-key
               :locked-cb locked-cb :msg {:store-key store-key :type :read-error}})))))

(defn- read-store-value
  [store key operation & [locked-cb]]
  (try
    (read-store-blob store (defaults/key->store-key key) operation locked-cb)
    (catch java.nio.file.NoSuchFileException _ nil)))

(defn- read-blob ^bytes [store address]
  (read-store-value store address :read-binary
                    (fn [{:keys [input-stream]}]
                      (.readAllBytes ^java.io.InputStream input-stream))))

;; PSS calls `store` bottom-up — a Branch stores its dirty children first, then itself — so a
;; node's child addresses are settled when it is encoded here, and its own address can be its
;; content hash. Nodes are ENCODED ONCE: the bytes are hashed for the address and kept as the
;; pending write (flush-writes! puts them as binary blobs, bypassing konserve's serializer).
;; No address reuse and no freelist: with content addresses an address is owned by its
;; bytes, never by a tree, so a node "freed" by one tree may still be another's.
(deftype CachedStorage [store registry pending-writes settings-atom]
  IStorage
  (store [_ node]
    (let [^bytes bs (boring/encode node {:registry registry})
          address (content-address bs)]
      (swap! pending-writes conj [address bs])
      address))

  (restore [_ address]
    (let [bs (read-blob store address)]
      (when (nil? bs)
        (throw (ex-info "Node not found in storage" {:address address})))
      (boring/decode bs {:registry registry})))

  (accessed [_ _address] nil)
  (markFreed [_ _address] nil)
  (isFreed [_ _address] false))

(defn flush-writes!
  "Write every pending node blob to konserve (binary, already encoded), in parallel batches."
  [storage]
  (let [^CachedStorage cs storage
        writes @(.pending-writes cs)
        kstore (.store cs)]
    (reset! (.pending-writes cs) [])
    (when (seq writes)
      (doseq [batch (partition-all 64 writes)]
        (let [futures (mapv (fn [[addr ^bytes bs]]
                              (future (k/bassoc kstore addr bs {:sync? true})))
                            batch)]
          (doseq [f futures] @f))))))

;; ============================================================
;; Store lifecycle
;; ============================================================

(defn blobs-dir
  "The konserve directory of the store at `store-path`: `<store>/blobs`. Nothing but blobs
   lives there — konserve treats every file in its directory as a blob (its `keys` and GC
   walk them), so the manifest, catalogue and inputs are siblings, never children."
  ^java.io.File [store-path] (io/file store-path "blobs"))

(defn open-store
  "Open the store rooted at `store-path` (creating `<store>/blobs` if absent). Returns
   {:store konserve, :storage CachedStorage, :settings-atom, :path}.

   Existing manifests must be readable and determine the writer's compatibility.
   Unmanifested stores default to the current writer (the importer creates these).
   :write-format explicitly selects an unmanifested store's writer; it cannot
   override an existing manifest. No manifest migration or relabeling occurs.

   `:sync-blob?` (default true) fsyncs each blob write. An import turns it off: a crashed
   import is simply re-run, and the manifest is written last."
  ([store-path] (open-store store-path {}))
  ([store-path {:keys [sync-blob? write-format] :or {sync-blob? true} :as options}]
   (let [manifest (when (.exists (store/manifest-file store-path)) (store/check-format! store-path))
         selected-format (if (contains? options :write-format) write-format
                             (or (:store/format manifest) store/write-format))
         _ (when (and manifest (not= selected-format (:store/format manifest)))
             (throw (ex-info "Store writer format cannot override an existing manifest"
                             {:store store-path :store/format (:store/format manifest)
                              :requested-format selected-format})))
         dir (blobs-dir store-path)
         _ (when-not (.isDirectory dir) (.mkdirs dir))
         settings-atom (atom (Settings. 64 RefType/WEAK))
         storage-atom (atom nil)
         ;; the PSS root handler resolves its storage through a write-once cell, as the
         ;; storage does not exist until the store is open
         registry (codec/registry (fn [_] @storage-atom) {:write-format selected-format})
         kstore (fs/connect-fs-store
                 (.getPath dir)
                 :opts {:sync? true}
                 :config {:sync-blob? sync-blob?
                          :encoding {:serializer :BoringSerializer
                                     :serializers {:BoringSerializer (ser/boring-serializer registry)}}})
         cached (->CachedStorage kstore registry (atom []) settings-atom)]
     (reset! storage-atom cached)
     {:store kstore
      :storage cached
      :settings-atom settings-atom
      :write-format selected-format
      :path store-path})))

(defn close-store
  "Close the store, flushing pending writes."
  [store-map]
  (flush-writes! (:storage store-map)))

;; ============================================================
;; Persist — build PSS indices from parsed data
;; ============================================================

(defn- build-pss-from-entries
  "Build a PSS from a sorted vector of entries using the given comparator and storage."
  [entries cmp ^CachedStorage storage & {:keys [branching-factor] :or {branching-factor 64}}]
  (let [arr (object-array entries)]
    (pss/from-sorted-array cmp arr (alength arr)
                           {:storage storage
                            :branching-factor branching-factor
                            :ref-type :weak})))

(defn- persist-pss!
  "Build a PSS from entries, store it, flush writes, return [root count]."
  [entries cmp ^CachedStorage storage label & {:keys [branching-factor] :or {branching-factor 64}}]
  (let [t0 (System/currentTimeMillis)
        pss (build-pss-from-entries entries cmp storage :branching-factor branching-factor)
        root (pss/store pss)
        pending (count @(.pending-writes storage))]
    (println "  PSS built:" (- (System/currentTimeMillis) t0) "ms," pending "pending writes")
    (flush-writes! storage)
    (println " " label "done:" (- (System/currentTimeMillis) t0) "ms, root:" root)
    [root (count entries)]))

(defn- log!
  "Append a log line to the given log file and also println."
  [^java.io.Writer log-writer & args]
  (let [msg (apply str (interpose " " args))]
    (println msg)
    (.write log-writer msg)
    (.write log-writer "\n")
    (.flush log-writer)))

(defn- persist-pss-streaming!
  "Build PSS incrementally by conjing entries from a sequential source.
   Avoids materializing all entries in memory — only the current rightmost path
   and pending writes are kept. Periodically calls pss/store + flush to allow
   weak refs to release stored nodes.

   reader-fn: (fn [i] entry-or-nil) for i in [0, max-id)
   Returns [root count]."
  [max-id reader-fn cmp ^CachedStorage storage label log-writer
   & {:keys [branching-factor flush-interval]
      :or {branching-factor 512 flush-interval 100000}}]
  (let [t0 (System/currentTimeMillis)
        empty-pss (pss/sorted-set* {:cmp cmp
                                    :storage storage
                                    :branching-factor branching-factor
                                    :ref-type :weak})
        cnt (atom 0)]
    (loop [pss empty-pss
           i 0]
      (if (< i max-id)
        (let [entry (reader-fn i)
              pss' (if entry
                     (do (swap! cnt inc)
                         (clojure.core/conj pss entry))
                     pss)]
          (when (and (pos? i) (zero? (mod i flush-interval)))
            ;; Store all in-memory nodes so weak refs can release them
            (pss/store pss')
            (flush-writes! storage)
            (System/gc)
            (when log-writer
              (let [rt (Runtime/getRuntime)
                    used (quot (- (.totalMemory rt) (.freeMemory rt)) 1048576)]
                (log! log-writer (str "    " label " " i "/" max-id
                                      " entries=" @cnt " mem=" used "MB"
                                      " " (- (System/currentTimeMillis) t0) "ms")))))
          (recur pss' (inc i)))
        (let [root (pss/store pss)]
          (flush-writes! storage)
          (log! log-writer (str "  " label " done: " @cnt " entries in "
                                (- (System/currentTimeMillis) t0) "ms, root: " root))
          [root @cnt])))))

(defn- require-format-3!
  "Format 3 records (names by components, complete expressions) go only into a format 3 store:
   a format 1/2 reader would misread them. An older store is re-imported, not extended."
  [store-map]
  (when (< (long (:write-format store-map 3)) 3)
    (throw (ex-info (str "Store " (:path store-map) " is format " (:write-format store-map)
                         "; importing writes format 3 — import into a new store")
                    {:store (:path store-map) :store/format (:write-format store-map)}))))

(declare publish-decl-order!)

(defn persist-all!
  "Persist parsed state to the store.

   parser-state: result of parser/parse-ndjson-file (with :names, :levels, :exprs, :decls, :meta)
   env: an Env built from the declarations
   branch-name: string name for this branch (e.g. \"main\")"
  [store-map parser-state env branch-name]
  (require-format-3! store-map)
  ;; a name is declared once (Lean's check_name), checked as the streaming importer does —
  ;; before anything is published, not when verification builds its rank map
  (let [seen (java.util.HashSet.)]
    (doseq [^ConstantInfo ci (:decls parser-state)]
      (when-not (.add seen (.name ci))
        (throw (ex-info (str "Declaration order repeats a name: " (.name ci))
                        {:name (str (.name ci))})))))
  (let [{:keys [storage]} store-map
        ^ArrayList names-al (:names parser-state)
        ^ArrayList levels-al (:levels parser-state)
        ^ExprStore expr-store (:exprs parser-state)
        decls (:decls parser-state)]

    ;; Each PSS is built in its own scope so entries can be GC'd
    ;; 1. Names PSS: [id, Name]
    (println "Building names PSS..." (.size names-al) "entries")
    (let [[names-root names-count]
          (persist-pss! (into []
                              (for [i (range (.size names-al))
                                    :let [n (.get names-al i)]
                                    :when (some? n)]
                                [(long i) n]))
                        id-cmp storage "names")

          ;; 2. Levels PSS: [id, Level]
          _ (println "Building levels PSS..." (.size levels-al) "entries")
          [levels-root levels-count]
          (persist-pss! (into []
                              (for [i (range (.size levels-al))
                                    :let [l (.get levels-al i)]
                                    :when (some? l)]
                                [(long i) l]))
                        id-cmp storage "levels")

          ;; 3. Exprs PSS: [id, byte[]] — built and persisted, then released
          _ (println "Building exprs PSS..." (.maxId expr-store) "entries")
          [exprs-root exprs-count]
          (let [t2 (System/currentTimeMillis)
                entries (into []
                              ;; an id the export never assigned has no record; a failure to
                              ;; read an assigned one is an error, never a silent omission
                              (for [i (range (.maxId expr-store))
                                    :when (.has expr-store (int i))]
                                [(long i) (.readRaw expr-store (int i))]))
                entries (filterv some? entries)]
            (println "  entries built:" (- (System/currentTimeMillis) t2) "ms")
            (persist-pss! entries id-cmp storage "exprs"))]

      ;; 4. Env PSS: [Name, ConstantInfo]
      ;; exprs-entries is now out of scope and eligible for GC
      (System/gc)
      (println "Building env PSS..." (count decls) "entries")
      (let [[env-root env-count]
            (persist-pss! (->> decls
                               (mapv (fn [^ConstantInfo ci] [(.name ci) ci]))
                               (sort structural-name-cmp)
                               vec)
                          structural-name-cmp storage "env")

            branch-meta (merge
                         ;; verification reads the admission order: publish it as an import does
                         (publish-decl-order! (:store store-map) (mapv #(.name ^ConstantInfo %) decls))
                         {:names-root names-root
                          :names-count names-count
                          :levels-root levels-root
                          :levels-count levels-count
                          :exprs-root exprs-root
                          :exprs-count exprs-count
                          :env-root env-root
                          :env-count env-count
                          :quot-enabled (.isQuotEnabled ^Env env)
                          :name-order :structural
                          :timestamp (System/currentTimeMillis)
                          :meta (:meta parser-state)})]

        (k/assoc (:store store-map)
                 [:branches branch-name]
                 branch-meta
                 {:sync? true})
        (println "Branch" (pr-str branch-name) "persisted.")
        branch-meta))))

;; ============================================================
;; Store backend abstraction (LMDB or filestore)
;; ============================================================

(defn store-put
  "Put a single key-value pair to the konserve filestore."
  [store k v]
  (k/assoc store k v {:sync? true}))

(defn store-get
  "Get a value from the konserve filestore without creating files or requiring write access."
  [store k]
  (read-store-value store k :read-edn))

(defn derived-key
  "konserve key of a piece of DERIVED state for a branch — attrs, instances, matchers, recall
   keys, simp keys, the simp trie: everything `init!` used to re-derive from sidecar files at
   every start, computed once by the importer."
  [branch-name k] [:derived branch-name k])

(defn write-derived! [store branch-name k v] (k/assoc store (derived-key branch-name k) v {:sync? true}))
(defn read-derived [store branch-name k] (store-get store (derived-key branch-name k)))

(defn store-multi-put
  "Batch put key-value pairs to the konserve filestore."
  [store entries]
  (let [batch-size 64]
    (doseq [batch (partition-all batch-size entries)]
      (let [futures (mapv (fn [[k v]]
                            (future (k/assoc store k v {:sync? true})))
                          batch)]
        (doseq [f futures] @f)))))

;; Forward declarations for resolvers (defined after load-env)
(declare create-expr-resolver create-name-resolver create-level-resolver resolve-ci-shell pss-lookup-raw)

;; ============================================================
;; Load — reconstruct Env from persisted PSS
;; ============================================================

(defn contains-name-checker
  "Cheap declaration-presence predicate for a persisted branch.

   Returns (fn [name-string] boolean) that answers via PSS membership ONLY
   (sorted-set tree-node reads) — WITHOUT resolving the ConstantInfo's
   expression DAG from the store. Use for bulk presence tests (e.g. the
   attrs import over ~100k Mathlib names), where going through `env/lookup`
   would hydrate every hit and turn store open into minutes of IO."
  [store-map branch-name]
  (let [{:keys [storage store]} store-map
        branch-meta (store-get store [:branches branch-name])]
    (when branch-meta
      (let [env-pss (pss/restore-by (branch-name-cmp branch-meta) (:env-root branch-meta) storage)]
        (fn [nm]
          (some? (pss/lookup env-pss [(->name nm) nil])))))))

(defn- branch-loader
  "Create shared lazy branch lookup state.

   The returned lookup function is intentionally unrestricted. Callers that
   need admission-order visibility must wrap it before installing it into Env.
   Keeping this state shared avoids duplicate expression/name/level resolver
   caches between staged verifier lookup and declaration fetch.

   :value-policy :full (default) | :defs-only, and :keep-value? (name → bool) —
   see resolve-ci-shell. Verification must use :full."
  [store-map branch-name & {:keys [value-policy keep-value? branch-meta] :or {value-policy :full}}]
  (let [{:keys [storage store]} store-map
        branch-meta (or branch-meta (store-get store [:branches branch-name]))]
    (when (nil? branch-meta)
      (throw (ex-info "Branch not found" {:branch branch-name})))
    (let [env-root (:env-root branch-meta)
          env-pss (pss/restore-by (branch-name-cmp branch-meta) env-root storage)
          dag? (:dag-storage? branch-meta)
          pss-dag? (and dag? (:exprs-root branch-meta))
          dag-sources
          (when pss-dag?
            (let [exprs (pss/restore-by id-cmp (:exprs-root branch-meta) storage)
                  names (pss/restore-by id-cmp (:names-root branch-meta) storage)
                  levels (pss/restore-by id-cmp (:levels-root branch-meta) storage)]
              {:exprs exprs :names names :levels levels
               :expr #(pss-lookup-raw exprs %)
               :name #(pss-lookup-raw names %)
               :level #(pss-lookup-raw levels %)}))
          resolve-expr-fn
          (when dag?
            (if pss-dag?
              (create-expr-resolver (:exprs dag-sources)
                                    (create-name-resolver (:names dag-sources))
                                    (create-level-resolver (:levels dag-sources)))
              (let [resolve-name-fn (create-name-resolver store)
                    resolve-level-fn (create-level-resolver store)]
                (create-expr-resolver store resolve-name-fn resolve-level-fn))))
          lookup-ci (fn [^Name name]
                      (let [result (pss/lookup env-pss [name nil])]
                        (when result
                          (let [entry (nth result 1)
                                ^ConstantInfo ci (if dag?
                                                   (resolve-ci-shell entry resolve-expr-fn value-policy keep-value?)
                                                   entry)]
                            ;; a row is the declaration of its key, never an alias for another name
                            (when (and ci (not= name (.name ci)))
                              (throw (ex-info "Store row key differs from its declaration's name"
                                              {:key (str name) :name (str (.name ci))})))
                            ci))))]
      {:branch-meta branch-meta
       :lookup-ci lookup-ci
       ;; This full-evidence path shares immutable PSS roots, not the ordinary
       ;; value-policy caches. Flat/non-DAG legacy branches have no bounded raw
       ;; view and deliberately cannot silently fall back to full hydration.
       :evidence-sources (when dag-sources
                           (assoc (select-keys dag-sources [:expr :name :level])
                                  :shell (fn [name]
                                           (when-let [row (pss/lookup env-pss [name nil])]
                                             (nth row 1)))))})))

(def ^:private evidence-extension-key ::captured-full-evidence)

(defn- full-ci-evidence* [^Env current requested limits partition?]
  (let [entry (.getExtension current evidence-extension-key)
        ;; Env.sameExternalView compares actual external lookup/visibility
        ;; identities. An empty Env has both handlers null; local overlays do
        ;; not alter this relation. No arbitrary external resolver proves absence.
        in-memory? (and (nil? entry) partition? (.sameExternalView current (Env.)))]
    (when-not (or entry in-memory?)
      (throw (ex-info "Env has no captured bounded full-CI evidence source" {})))
    (when (and entry (not (.sameExternalView current ^Env (:view entry))))
      (throw (ex-info "Full evidence does not describe this external Env view" {})))
    (let [sources (or (:sources entry)
                      {:shell (constantly nil) :expr (constantly nil)
                       :name (constantly nil) :level (constantly nil)})
          sources (update sources :shell
                          (fn [read-shell]
                            (fn [name]
                              ;; materialize validates the entire requested Name
                              ;; vector before this first local/PSS name lookup.
                              (when (.lookupLocal current name)
                                (throw (ex-info "Full store evidence cannot replace a local declaration" {})))
                              (when (and (:visible? entry) (not ((:visible? entry) name)))
                                (throw (ex-info "Full evidence name is not visible in this Env" {})))
                              (read-shell name))))]
      ((if partition? evidence/materialize-partition evidence/materialize)
       requested sources limits resolve-ci-shell))))

(defn full-ci-evidence
  "Bounded full bodies for exactly requested Names from captured PSS-DAG roots.
   Every name must exist. Never follows a changed branch head, replaces a local
   shadow, or borrows a different external/visibility view. Requires explicit
   evidence limits; borrowed store handles are never opened/closed here."
  [current requested limits]
  (full-ci-evidence* current requested limits false))

(defn full-ci-evidence-partition
  "Read one bounded captured-root batch, returning {:constants :absent :usage}.
   Validates every requested Name before shell/PSS lookup or Expr construction.
   Explicit absence never hydrates ordinary Env entries. Local shadows, hidden
   names and unsupported external views are refusals, not absence. A genuinely
   in-memory Env can establish absence via its null external-handler identity.
   Limits include absent requests; one invocation cache/budget covers the batch.
   Borrowed store lifetime must cover the call. Never admits/installs a CI."
  [current requested limits]
  (full-ci-evidence* current requested limits true))

(defn branch-resolver
  "An UNRESTRICTED `(fn [name-str] ConstantInfo|nil)` over a branch, with its own resolver
   caches — one per thread when resolving in parallel (the name/level caches are not
   thread-safe). Options as branch-loader: :value-policy :full|:defs-only, :keep-value?."
  [store-map branch-name & {:keys [value-policy keep-value?] :or {value-policy :full}}]
  (let [{:keys [lookup-ci]} (branch-loader store-map branch-name
                                           :value-policy value-policy :keep-value? keep-value?)]
    (fn [nm] (lookup-ci (->name nm)))))

(defn- write-name-bytes!
  "A lossless serialization of `n` (components with their kinds), for digests."
  [^java.io.DataOutputStream out ^Name n]
  (when (and n (not= Name/ANONYMOUS (.tag n)))
    (write-name-bytes! out (.prefix n))
    (if (= Name/STR (.tag n))
      (let [bs (.getBytes ^String (.str n) java.nio.charset.StandardCharsets/UTF_8)]
        (.writeByte out 1) (.writeInt out (alength bs)) (.write out bs))
      (do (.writeByte out 2) (.writeLong out (.num n)))))
  (.writeByte out 0))

(defn order-digest
  "SHA-256 (hex) of a declaration order: names serialized losslessly, in order. Two orders
   have the same digest only if they list the same names in the same order."
  ^String [names]
  (let [md (MessageDigest/getInstance "SHA-256")
        out (java.io.DataOutputStream. (java.security.DigestOutputStream. (java.io.OutputStream/nullOutputStream) md))]
    (doseq [nm names] (write-name-bytes! out (->name nm)))
    (.flush out)
    (apply str (map #(format "%02x" %) (.digest md)))))

(def ^:private decl-order-chunk-size 10000)

(defn- publish-decl-order!
  "Persist a declaration order (Names) as content-addressed chunks [:decl-order-chunk <digest>]
   — immutable, shared by forks — and return the branch metadata that names them."
  [store names]
  (let [chunks (mapv vec (partition-all decl-order-chunk-size names))
        digests (mapv order-digest chunks)]
    (doseq [[h c] (map vector digests chunks)]
      (store-put store [:decl-order-chunk h] c))
    {:decl-order-digests digests
     :decl-order-total (count names)}))

(defn- load-decl-order-raw
  "The persisted decl-order entries — Names (format 3) or rendered strings (formats 1/2) —
   with every advertised chunk present: a missing or altered chunk, or a count that differs
   from the branch's declaration count, is an error, never a shorter order."
  [store branch-name branch-meta]
  (let [fail (fn [msg data] (throw (ex-info msg (assoc data :branch branch-name))))
        order-branch (or (:decl-order-branch branch-meta) branch-name)
        order (cond
                (:decl-order-digests branch-meta)
                (into [] (mapcat (fn [h]
                                   (let [c (store-get store [:decl-order-chunk h])]
                                     (when (nil? c) (fail "Declaration order chunk missing" {:chunk h}))
                                     (when (not= h (order-digest c))
                                       (fail "Declaration order chunk does not match its digest" {:chunk h}))
                                     c)))
                      (:decl-order-digests branch-meta))
                (:decl-order-chunks branch-meta)
                (into [] (mapcat (fn [i]
                                   (or (store-get store [:decl-order order-branch i])
                                       (fail "Declaration order chunk missing" {:chunk i}))))
                      (range (:decl-order-chunks branch-meta)))
                :else (store-get store [:decl-order order-branch]))]
    (when (nil? order) (fail "Declaration order not found" {}))
    (doseq [[k expected] [[:decl-order-total (:decl-order-total branch-meta)]
                          [:env-count (:env-count branch-meta)]]]
      (when (and expected (not= (long expected) (count order)))
        (fail "Declaration order length differs from the branch's declaration count"
              {:order (count order) k expected})))
    order))

(defn load-decl-order-names
  "The branch's declarations in export (admission) order, as Names."
  [store-map branch-name]
  (let [{:keys [store]} store-map
        branch-meta (store-get store [:branches branch-name])]
    (when branch-meta
      (mapv ->name (load-decl-order-raw store branch-name branch-meta)))))

(defn load-decl-order
  "The branch's declarations in export (admission) order, as rendered name strings — for the
   string-keyed derived indexes (recall, simp, facts). Verification uses the Names
   (load-decl-order-names); two distinct names may render alike."
  [store-map branch-name]
  (let [{:keys [store]} store-map
        branch-meta (store-get store [:branches branch-name])]
    (when branch-meta
      (mapv str (load-decl-order-raw store branch-name branch-meta)))))

(defn rendering-index
  "The string-keyed view of a declaration order: {:by-rendering {rendered-string Name}
   :ambiguous #{rendered-string}}. A rendering shared by two declarations (`«a.b»` and `a.b`)
   cannot identify either, so string-keyed derived indexes (recall, simp, facts, catalogue)
   leave such renderings out — they are listed in :ambiguous — and look every other declaration
   up by its Name, never by reparsing the string (which loses dotted components)."
  [names]
  (let [groups (group-by str names)
        ambiguous (into #{} (keep (fn [[r ns]] (when (> (count (distinct ns)) 1) r))) groups)]
    {:by-rendering (into {} (keep (fn [[r ns]] (when-not (ambiguous r) [r (first ns)]))) groups)
     :ambiguous ambiguous}))

(defn load-env
  "Load an Env from a persisted branch.
   Returns a lazy PSS-backed Env that loads declarations on demand.
   Only the PSS tree nodes needed for lookup are deserialized.
   For DAG-based storage, expressions are resolved from the store on demand.
   Supports two formats:
   - Full PSS (non-DAG): env-PSS holds ConstantInfo with full Expr objects
   - PSS DAG: dag-storage? + exprs-root → expr/name/level PSS trees

   Optional :visible? predicate restricts external lookup. Verification uses
   this to model Lean admission order: a declaration can only see admitted
   earlier declarations."
  [store-map branch-name & {:keys [visible? loader value-policy keep-value?]
                            :or {value-policy :full}}]
  (let [{:keys [branch-meta lookup-ci evidence-sources]} (or loader (branch-loader store-map branch-name
                                                                                   :value-policy value-policy
                                                                                   :keep-value? keep-value?))]
    (let [^Env env (Env.)]
      (let [env (if (:quot-enabled branch-meta) (.enableQuot env) env)
            env (if visible?
                  (.withExternalLookupFiltered env lookup-ci (int (:env-count branch-meta 0)) visible?)
                  (.withExternalLookup env lookup-ci (int (:env-count branch-meta 0))))]
        (if evidence-sources
          (.withExtension env evidence-extension-key
                          {:view env :sources evidence-sources :visible? visible?})
          env)))))

(defn resolve-expr
  "Look up a single expression by ID from the exprs PSS.
   Returns the raw byte[] (ExprStore binary format)."
  [store-map branch-name expr-id]
  (let [{:keys [storage store]} store-map
        branch-meta (store-get store [:branches branch-name])]
    (when (nil? branch-meta)
      (throw (ex-info "Branch not found" {:branch branch-name})))
    (let [exprs-root (:exprs-root branch-meta)
          exprs-pss (pss/restore-by id-cmp exprs-root storage)
          result (pss/lookup exprs-pss [(long expr-id) nil])]
      (when result
        (nth result 1)))))

(defn load-names
  "Load all [id, Name] entries from the names PSS."
  [store-map branch-name]
  (let [{:keys [storage store]} store-map
        branch-meta (store-get store [:branches branch-name])]
    (when (nil? branch-meta)
      (throw (ex-info "Branch not found" {:branch branch-name})))
    (let [names-root (:names-root branch-meta)
          names-pss (pss/restore-by id-cmp names-root storage)]
      (seq names-pss))))

;; ============================================================
;; Expression resolver — reconstruct Expr from DAG entries
;; ============================================================

(def ^:private binder-info-lut
  {0 (clojure.lang.Keyword/intern nil "default")
   1 (clojure.lang.Keyword/intern nil "implicit")
   2 (clojure.lang.Keyword/intern nil "strict-implicit")
   3 (clojure.lang.Keyword/intern nil "inst-implicit")})

(defn- pss-lookup-raw
  "Look up a value in a PSS by integer ID. Returns the value (second element) or nil."
  [pss id]
  (when-let [result (pss/lookup pss [(long id) nil])]
    (nth result 1)))

(defn create-expr-resolver
  "Create a function (resolve-expr id) → Expr that reads expression DAG entries
   and iteratively resolves sub-expression IDs.
   Uses an explicit work stack to avoid StackOverflowError on deep trees.
   source: either a PSS (for PSS DAG format) or a store (for flat DAG format).
   names-fn: int→Name, levels-fn: int→Level."
  [source names-fn levels-fn]
  (let [pss? (instance? PersistentSortedSet source)
        lookup-raw (if pss?
                     (fn [id] (pss-lookup-raw source id))
                     (fn [id] (store-get source [:expr id])))
        expr-cache-size (long-prop "ansatz.storage.expr-cache-size" 16384)
        ;; synchronized: env lookups run on several threads (e.g. instance annotation), and an
        ;; access-ordered LinkedHashMap restructures itself even on get
        ^java.util.Map cache (java.util.Collections/synchronizedMap
                              (proxy [java.util.LinkedHashMap] [(int expr-cache-size) (float 0.75) true]
                                (removeEldestEntry [_entry]
                                  (> (.size ^java.util.Map this) expr-cache-size))))]
    (letfn [(decode-leaf [^bytes raw]
              (let [bb (java.nio.ByteBuffer/wrap raw)
                    tag (int (.get bb))
                    result
                    (case tag
                      0 [(Expr/bvar (.getLong bb)) nil]
                      1 (let [level-id (.getInt bb)
                              level (levels-fn level-id)]
                          [(Expr/sort level (Level/hasParam level)) nil])
                      (2 12) (let [name-id (.getInt bb)
                          ;; 12: format 3's 32-bit count (2: format 1/2's 16-bit one)
                                   num-levels (ExprStore/checkedCount (if (= tag 2) (bit-and (.getShort bb) 0xFFFF) (.getInt bb)) bb 4)
                                   n (names-fn name-id)]
                               (if (zero? num-levels)
                                 [(Expr/mkConst n java.util.Collections/EMPTY_LIST false) nil]
                                 (let [lvls (object-array num-levels)
                                       hp (loop [i 0 has-param false]
                                            (if (< i num-levels)
                                              (let [l (levels-fn (.getInt bb))]
                                                (aset lvls i l)
                                                (recur (inc i) (or has-param (Level/hasParam l))))
                                              has-param))]
                                   [(Expr/mkConst n (java.util.Arrays/asList lvls) (boolean hp)) nil])))
                      3 (let [fn-id (long (.getInt bb))
                              arg-id (long (.getInt bb))]
                          [nil [:app fn-id arg-id]])
                      4 (let [bi (int (.get bb))
                              name-id (.getInt bb)
                              type-id (long (.getInt bb))
                              body-id (long (.getInt bb))]
                          [nil [:lam (names-fn name-id) (binder-info-lut bi) type-id body-id]])
                      5 (let [bi (int (.get bb))
                              name-id (.getInt bb)
                              type-id (long (.getInt bb))
                              body-id (long (.getInt bb))]
                          [nil [:forall (names-fn name-id) (binder-info-lut bi) type-id body-id]])
                      (6 14) (let [name-id (.getInt bb)
                                   type-id (long (.getInt bb))
                                   value-id (long (.getInt bb))
                                   body-id (long (.getInt bb))
                                   nondep (and (= tag 14) (ExprStore/nondepFlag (.get bb)))]
                               [nil [:let (names-fn name-id) type-id value-id body-id nondep]])
                      (7 13) (let [len (ExprStore/checkedCount (if (= tag 7) (bit-and (.getShort bb) 0xFFFF) (.getInt bb)) bb 1)
                                   bytes (byte-array len)]
                               (.get bb bytes)
                               [(Expr/litNat (java.math.BigInteger. bytes)) nil])
                      8 [(Expr/litStr (ExprStore/readUtf8 bb)) nil]
                      9 (let [inner-id (long (.getInt bb))]
                          [nil [:mdata inner-id nil]])
                      15 (let [inner-id (long (.getInt bb))]
                           [nil [:mdata inner-id (ExprStore/readMdataPayload bb)]])
                      10 (let [name-id (.getInt bb)
                               proj-idx (long (.getInt bb))
                               struct-id (long (.getInt bb))]
                           [nil [:proj (names-fn name-id) proj-idx struct-id]])
                      11 [(Expr/fvar (.getLong bb)) nil])]
                ;; a record is exactly its fields
                (when (.hasRemaining bb)
                  (throw (ex-info "Trailing bytes in a stored expression record" {:tag tag})))
                result))

            (assemble [op children]
              (case (first op)
                :app (Expr/app (nth children 0) (nth children 1))
                :lam (Expr/lam (nth op 1) (nth children 0) (nth children 1) (nth op 2))
                :forall (Expr/forall (nth op 1) (nth children 0) (nth children 1) (nth op 2))
                :let (Expr/mkLet (nth op 1) (nth children 0) (nth children 1) (nth children 2) (boolean (nth op 5)))
                :mdata (Expr/mdata (nth op 2) (nth children 0))
                :proj (Expr/proj (nth op 1) (long (nth op 2)) (nth children 0))))

            (child-ids [op]
              (case (first op)
                :app [(nth op 1) (nth op 2)]
                :lam [(nth op 3) (nth op 4)]
                :forall [(nth op 3) (nth op 4)]
                :let [(nth op 2) (nth op 3) (nth op 4)]
                :mdata [(nth op 1)]
                :proj [(nth op 3)]))]

      (fn resolve-expr [id]
        (let [id (long id)]
          (or (.get cache (Long/valueOf id))
              (let [stack (java.util.ArrayDeque.)
                    result-stack (java.util.ArrayDeque.)]
                (.push stack [:resolve id])
                (while (not (.isEmpty stack))
                  (let [frame (.pop stack)
                        action (nth frame 0)]
                    (case action
                      :resolve
                      (let [rid (long (nth frame 1))
                            cached (.get cache (Long/valueOf rid))]
                        (if cached
                          (.push result-stack cached)
                          (let [^bytes raw (lookup-raw rid)]
                            (when (nil? raw)
                              (throw (ex-info "Expression not found in store" {:expr-id rid})))
                            (let [[leaf-result op] (decode-leaf raw)]
                              (if leaf-result
                                (do (set! (.-storeId ^Expr leaf-result) (int rid))
                                    (.put cache (Long/valueOf rid) leaf-result)
                                    (.push result-stack leaf-result))
                                (let [cids (child-ids op)]
                                  (.push stack [:assemble rid op (count cids)])
                                  (doseq [cid (reverse cids)]
                                    (.push stack [:resolve (long cid)]))))))))

                      :assemble
                      (let [rid (long (nth frame 1))
                            op (nth frame 2)
                            n-children (int (nth frame 3))
                            children (let [arr (object-array n-children)]
                                       (loop [i (dec n-children)]
                                         (when (>= i 0)
                                           (aset arr i (.pop result-stack))
                                           (recur (dec i))))
                                       (vec arr))
                            expr (assemble op children)]
                        (set! (.-storeId ^Expr expr) (int rid))
                        (.put cache (Long/valueOf rid) expr)
                        (.push result-stack expr)))))
                (.pop result-stack))))))))

(defn create-name-resolver
  "Create a function (resolve-name id) → Name.
   source: either a PSS (for PSS DAG format) or a store (for flat DAG format)."
  [source]
  (let [pss? (instance? PersistentSortedSet source)
        lookup-fn (if pss?
                    (fn [id] (pss-lookup-raw source id))
                    (fn [id] (store-get source [:name id])))
        ;; synchronized: see create-expr-resolver
        ^java.util.Map cache (java.util.Collections/synchronizedMap
                              (proxy [java.util.LinkedHashMap] [16384 (float 0.75) true]
                                (removeEldestEntry [_entry]
                                  (> (.size ^java.util.Map this) 131072))))]
    (fn [id]
      (let [id (long id)]
        (or (.get cache (Long/valueOf id))
            (let [n (lookup-fn id)]
              (when (nil? n)
                (throw (ex-info "Name not found in store" {:name-id id})))
              (.put cache (Long/valueOf id) n)
              n))))))

(defn create-level-resolver
  "Create a function (resolve-level id) → Level.
   source: either a PSS (for PSS DAG format) or a store (for flat DAG format)."
  [source]
  (let [pss? (instance? PersistentSortedSet source)
        lookup-fn (if pss?
                    (fn [id] (pss-lookup-raw source id))
                    (fn [id] (store-get source [:level id])))
        ;; synchronized: see create-expr-resolver
        ^java.util.Map cache (java.util.Collections/synchronizedMap (java.util.HashMap. 8192))]
    (fn [id]
      (let [id (long id)]
        (or (.get cache (Long/valueOf id))
            (let [l (lookup-fn id)]
              (when (nil? l)
                (throw (ex-info "Level not found in store" {:level-id id})))
              (.put cache (Long/valueOf id) l)
              l))))))

(defn resolve-ci-shell
  "Resolve a CI-shell map to a full ConstantInfo by resolving expression IDs.

   `value-policy` (default :full): :defs-only skips the VALUE of theorems and opaques
   (tags 2/3). After admission the kernel never reads a theorem body — lean4#12973 made
   theorems opaque to delta and `ConstantInfo.getValue` is DEF-only — so a proving session
   skips the largest thing in the store (median proof 3,790 chars vs 709 for the statement,
   67 ms vs ~4 ms per cold lookup). `keep-value?` (name → bool) overrides :defs-only for
   individual names; verification and `prepare-verify` use :full."
  ([ci-shell resolve-expr-fn] (resolve-ci-shell ci-shell resolve-expr-fn :full nil))
  ([ci-shell resolve-expr-fn value-policy keep-value?]
   (let [m (if (instance? CIShell ci-shell) (.data ^CIShell ci-shell) ci-shell)
         tag (int (:tag m))
         type-expr (resolve-expr-fn (:type-id m))
         lps (into-array Object (:lps m))
        ;; THM (2) / OPAQUE (3) bodies are skipped under :defs-only unless kept by name
         skip-value? (and (= value-policy :defs-only)
                          (or (= tag 2) (= tag 3))
                          (not (and keep-value? (keep-value? (:name m)))))
         resolve-value (fn [id] (when-not skip-value? (resolve-expr-fn id)))]
     (case tag
      ;; AXIOM
       0 (ConstantInfo/mkAxiom (:name m) lps type-expr
                               (boolean (:unsafe? m)))
      ;; DEF
       1 (let [h (hints/code (:hints m))
               s (case (:safety m)
                   :safe (byte 0) :unsafe (byte 1) :partial (byte 2)
                   (throw (ex-info "unknown definition safety" {:name (:name m) :safety (:safety m)})))]
           (ConstantInfo/mkDefWithHints (:name m) lps type-expr
                                        (resolve-expr-fn (:value-id m))
                                        (long h) s
                                        (into-array Object (:all m))))
      ;; THM
       2 (ConstantInfo/mkThm (:name m) lps type-expr
                             (resolve-value (:value-id m))
                             (into-array Object (:all m)))
      ;; OPAQUE
       3 (ConstantInfo/mkOpaque (:name m) lps type-expr
                                (resolve-value (:value-id m))
                                (into-array Object (:all m))
                                (boolean (:unsafe? m)))
      ;; QUOT
       4 (ConstantInfo/mkQuot (:name m) lps type-expr (:quot-kind m))
      ;; INDUCT
       5 (ConstantInfo/mkInduct (:name m) lps type-expr
                                (int (:num-params m)) (int (:num-indices m))
                                (into-array Object (:all m))
                                (into-array Name (:ctors m))
                                (int (:num-nested m))
                                (boolean (:is-rec m))
                                (boolean (:is-reflexive m))
                                (boolean (:is-unsafe m)))
      ;; CTOR
       6 (ConstantInfo/mkCtor (:name m) lps type-expr
                              (:induct-name m)
                              (int (:cidx m))
                              (int (:num-params m))
                              (int (:num-fields m))
                              (boolean (:is-unsafe m)))
      ;; RECURSOR
       7 (let [rules (mapv (fn [r]
                             (ConstantInfo$RecursorRule.
                              (:ctor r) (int (:nfields r))
                              (resolve-expr-fn (:rhs-id r))))
                           (:rules m))]
           (ConstantInfo/mkRecursor (:name m) lps type-expr
                                    (into-array Object (:all m))
                                    (int (:num-params m))
                                    (int (:num-indices m))
                                    (int (:num-motives m))
                                    (int (:num-minors m))
                                    (into-array ConstantInfo$RecursorRule rules)
                                    (boolean (:is-k m))
                                    (boolean (:is-unsafe m))))))))

;; ============================================================
;; Branching
;; ============================================================

(defn fork-branch
  "Fork a branch — copies root addresses only (O(1), no data copied)."
  [store-map source-branch new-branch]
  (let [{:keys [store]} store-map
        branch-meta (store-get store [:branches source-branch])]
    (when (nil? branch-meta)
      (throw (ex-info "Source branch not found" {:branch source-branch})))
    (let [forked (cond-> (assoc branch-meta
                                :timestamp (System/currentTimeMillis)
                                :forked-from source-branch)
                   ;; a legacy order is stored under its branch's name: the fork reads the
                   ;; source's (content-addressed chunks are shared as they are)
                   (and (not (:decl-order-digests branch-meta)) (not (:decl-order-branch branch-meta)))
                   (assoc :decl-order-branch source-branch))]
      (k/assoc store [:branches new-branch] forked {:sync? true})
      forked)))

(defn list-branches
  "List all branches with their metadata. Directory and blob read failures throw."
  [store-map]
  (let [{:keys [store]} store-map
        ;; Konserve's list-keys opens blobs writable and silently skips failures.
        ;; Ignore its staging/backup/lock artifacts; decode each committed blob's
        ;; metadata through the same read-only opener as ordinary store reads.
        key-metas (with-open [files (java.nio.file.Files/newDirectoryStream
                                     (.toPath (io/file (:base (:backing store)))) "*.ksv")]
                    (mapv (fn [^java.nio.file.Path file]
                            (let [meta (read-store-blob store (str (.getFileName file)) :read-meta)]
                              (when-not (and (map? meta) (contains? meta :key))
                                (throw (ex-info "Invalid blob metadata during branch enumeration"
                                                {:file (str file)})))
                              meta))
                          files))]
    (->> key-metas
         (map :key)
         (filter #(and (vector? %) (= :branches (first %))))
         (mapv (fn [k]
                 (let [meta (store-get store k)]
                   (when-not (map? meta)
                     (throw (ex-info "Branch metadata missing during enumeration" {:key k})))
                   {:name (second k)
                    :timestamp (:timestamp meta)
                    :counts {:names (:names-count meta)
                             :levels (:levels-count meta)
                             :exprs (:exprs-count meta)
                             :env (:env-count meta)}}))))))

;; ============================================================
;; Streaming import — parse + persist in one pass
;; ============================================================

(defn import-ndjson-streaming!
  "Parse an ndjson file and persist CI-shells + expression DAG to LMDB.
   CI-shells (with expr IDs, not Expr objects) are stored in an env-PSS.
   Expressions, names, and levels are stored in PSS trees (bf=512).
   Memory-friendly: expressions stay in the file-backed ExprStore during parsing.
   Returns branch metadata.
   Progress is logged to :log-file (default /tmp/ansatz-import.log)."
  [store-map path branch-name & {:keys [verbose? max-count log-file]
                                 :or {verbose? false
                                      log-file (str (System/getProperty "java.io.tmpdir") "/ansatz-import.log")}}]
  (require-format-3! store-map)
  (let [{:keys [storage store settings-atom]} store-map
        start-time (System/currentTimeMillis)
        decl-order (atom (transient []))
        env-entries (atom (transient []))
        count-atom (atom 0)
        quot-enabled? (atom false)
        seen (java.util.HashSet.)
        lw (java.io.FileWriter. (str log-file) false)]
    (try
      (log! lw "Streaming import of" path "into branch" (pr-str branch-name) "...")
    ;; Phase 1: Parse NDJSON, collect CI-shells
      (let [result (parser/parse-ndjson-file-streaming-raw
                    path
                    nil
                    (fn [_state ci-shell]
                      (let [n (swap! count-atom inc)]
                        (if (and max-count (> n max-count))
                          (reduced nil)
                          (let [ci-name (:name ci-shell)
                                name-str (.toString ^Name ci-name)]
                            ;; Names compare by components: two names that render alike are
                            ;; still distinct declarations, and a repeated name is refused
                            (when-not (.add seen ci-name)
                              (throw (ex-info (str "Declaration order repeats a name: " name-str)
                                              {:name name-str})))
                            (swap! env-entries conj! [ci-name (CIShell. ci-shell)])
                            (swap! decl-order conj! ci-name)
                            (when (= 4 (:tag ci-shell))
                              (reset! quot-enabled? true))
                            (when (and verbose? (zero? (mod n 10000)))
                              (let [rt (Runtime/getRuntime)
                                    used (quot (- (.totalMemory rt) (.freeMemory rt)) 1048576)]
                                (log! lw (str "  [" n "] " name-str " mem=" used "MB"))))
                            nil)))))
            parser-st (:parser-state result)
            ^ExprStore expr-store (:exprs parser-st)
            ^ArrayList names-al (:names parser-st)
            ^ArrayList levels-al (:levels parser-st)
            decl-count @count-atom
            order-vec (persistent! @decl-order)
            t1 (System/currentTimeMillis)]
        (log! lw "  Parsing done:" decl-count "declarations in" (- t1 start-time) "ms")

      ;; Phase 2: Build env-PSS from CI-shell entries
        (log! lw "  Building env-PSS...")
        (let [entries (persistent! @env-entries)
              sorted-entries (vec (sort structural-name-cmp entries))
              _ (log! lw "  " (count sorted-entries) "sorted entries")
              [env-root env-count] (persist-pss! sorted-entries structural-name-cmp storage "env")
              t2 (System/currentTimeMillis)]
          (log! lw "  env-PSS built:" (- t2 t1) "ms")

        ;; Phase 3: Build exprs-PSS incrementally (streaming, bf=512)
          (let [max-id (.maxId expr-store)]
            (log! lw "  Building exprs-PSS..." max-id "expressions (streaming, bf=512)")
            (let [[exprs-root exprs-count]
                  (persist-pss-streaming!
                   max-id
                   ;; an unassigned id has no record; reading an assigned one must succeed
                   (fn [i] (when (.has expr-store (int i))
                             [(long i) (.readRaw expr-store (int i))]))
                   id-cmp storage "exprs" lw
                   :branching-factor 512 :flush-interval 100000)
                  t3 (System/currentTimeMillis)]
              (.close expr-store)
              (log! lw "  exprs-PSS built:" (- t3 t2) "ms")

            ;; Phase 4: Build names-PSS (in-memory, small enough)
              (log! lw "  Building names-PSS..." (.size names-al) "names")
              (let [name-entries (into []
                                       (for [i (range (.size names-al))
                                             :let [n (.get names-al i)]
                                             :when (some? n)]
                                         [(long i) n]))
                    [names-root names-count] (persist-pss! name-entries id-cmp storage "names"
                                                           :branching-factor 512)
                    t4 (System/currentTimeMillis)]
                (log! lw "  names-PSS built:" (- t4 t3) "ms")

              ;; Phase 5: Build levels-PSS (in-memory, small enough)
                (log! lw "  Building levels-PSS..." (.size levels-al) "levels")
                (let [level-entries (into []
                                          (for [i (range (.size levels-al))
                                                :let [l (.get levels-al i)]
                                                :when (some? l)]
                                            [(long i) l]))
                      [levels-root levels-count] (persist-pss! level-entries id-cmp storage "levels"
                                                               :branching-factor 512)
                      t5 (System/currentTimeMillis)]
                  (log! lw "  levels-PSS built:" (- t5 t4) "ms")

                ;; Phase 6: Save metadata — chunk decl-order for large imports
                  (let [order-meta (publish-decl-order! store order-vec)]
                    (log! lw "  Saving decl-order:" (count order-vec) "entries in"
                          (count (:decl-order-digests order-meta)) "chunks")
                    (let [branch-meta {:env-root env-root
                                       :env-count env-count
                                       :exprs-root exprs-root
                                       :exprs-count exprs-count
                                       :names-root names-root
                                       :names-count names-count
                                       :levels-root levels-root
                                       :levels-count levels-count
                                       :quot-enabled @quot-enabled?
                                       :name-order :structural
                                       :timestamp (System/currentTimeMillis)
                                       :dag-storage? true
                                       :decl-order-digests (:decl-order-digests order-meta)
                                       :decl-order-total (:decl-order-total order-meta)}]
                      (store-put store [:branches branch-name] branch-meta)
                      (let [elapsed (- (System/currentTimeMillis) start-time)]
                        (log! lw "Import done:" decl-count "declarations,"
                              max-id "expressions in" elapsed "ms")
                        branch-meta)))))))))
      (finally (.close lw)))))

;; ============================================================
;; Large-stack thread helper
;; ============================================================

(def ^:private default-stack-size
  "64MB stack for deep type-checker recursion on large proofs."
  (* 64 1024 1024))

(defn- run-with-large-stack
  "Run f on a thread with a large stack (default 64MB).
   Blocks until completion. Re-throws any exception from f.
   The worker thread is a daemon and is interrupted if the calling thread is interrupted.
   Optional timeout-ms: if > 0, interrupts the thread once it has used that much CPU time
   plus collector time (wall-clock only where thread CPU time is unsupported) and throws
   TimeoutException."
  ([f] (run-with-large-stack f default-stack-size 0))
  ([f stack-size] (run-with-large-stack f stack-size 0))
  ([f stack-size timeout-ms]
   (let [result (promise)
         error (promise)
         caller (Thread/currentThread)
         t (Thread. nil
                    (fn []
                      (try
                        (deliver result (f))
                        (catch Throwable e
                          (deliver error e))))
                    "ansatz-large-stack"
                    (long stack-size))]
     (.setDaemon t true)
     (.start t)
     (try
       (if (and timeout-ms (pos? timeout-ms))
         ;; The budget is the worker's CPU time, not wall-clock time: a verification run
         ;; that is SIGSTOPped while the machine is busy (or simply descheduled next to
         ;; other work) must not report the declaration in flight as timed out on resume.
         ;; Falls back to wall-clock only where the JVM cannot measure thread CPU time.
         ;; Collector time is charged too: a check whose live set fills the heap spends its
         ;; time in full collections that thread CPU time never sees (one such declaration
         ;; ran 5.5 h of GC against a 10 min budget), and like CPU time it stops accruing
         ;; while the process is stopped.
         (let [mx (java.lang.management.ManagementFactory/getThreadMXBean)
               tid (.getId t)
               budget-ns (* 1000000 (long timeout-ms))
               gc-ms (fn [] (reduce + 0 (map #(max 0 (.getCollectionTime ^java.lang.management.GarbageCollectorMXBean %))
                                             (java.lang.management.ManagementFactory/getGarbageCollectorMXBeans))))
               gc0 (gc-ms)]
           (if (.isThreadCpuTimeSupported mx)
             (loop []
               (.join t 250)
               (when (.isAlive t)
                 (let [cpu (.getThreadCpuTime mx tid)
                       charged (+ (max 0 cpu) (* 1000000 (- (gc-ms) gc0)))]
                   (when (or (neg? cpu) (< charged budget-ns))
                     (recur)))))
             (.join t (long timeout-ms))))
         (.join t))
       (catch InterruptedException _
         (.interrupt t)
         (.join t 5000)
         (throw (InterruptedException. "Interrupted while waiting for large-stack thread"))))
     (when (.isAlive t)
       (.interrupt t)
       (.join t 5000)
       (throw (java.util.concurrent.TimeoutException.
               (str "Declaration timed out after " timeout-ms "ms"))))
     (when (realized? error)
       (throw @error))
     @result)))

;; ============================================================
;; Verify from store — load + type-check in declaration order
;; ============================================================

(defn branch-snapshot
  "One consistent view of a branch for a whole verification run: its metadata (the
   content-addressed roots) and its admission order, read once. Every worker, every epoch and
   the checkpoint identity use the same snapshot, so a branch head moving mid-run cannot mix
   two inputs."
  [store-map branch-name]
  (let [{:keys [store]} store-map
        meta (store-get store [:branches branch-name])]
    (when (nil? meta) (throw (ex-info "Branch not found" {:branch branch-name})))
    (let [order (mapv ->name (load-decl-order-raw store branch-name meta))]
      {:branch branch-name :branch-meta meta :decl-order order :order-digest (order-digest order)})))

(defn prepare-verify
  "Set up verification context for a branch. Returns a context map that can be
   passed to verify-batch! for incremental verification.
   Context: {:env Env, :decl-order [Name …], :resolve-fn (Name|name-str → CI),
             :log-writer Writer, :ok atom, :errors atom, :error-names atom, :idx atom}"
  [store-map branch-name & {:keys [log-file append? snapshot]
                            :or {log-file (str (System/getProperty "java.io.tmpdir") "/ansatz-verify.log")}}]
  (let [snapshot (or snapshot (branch-snapshot store-map branch-name))
        loader (branch-loader store-map branch-name :branch-meta (:branch-meta snapshot))
        {:keys [branch-meta lookup-ci]} loader]
    (let [;; Names (format 3 stores them; a format 1/2 rendered string is parsed as before)
          decl-order (:decl-order snapshot)
          idx (atom 0)
          admitted-ranks (java.util.BitSet. (count decl-order))
          decl-ranks (java.util.HashMap. (* 2 (count decl-order)))
          _ (doseq [[i nm] (map-indexed vector decl-order)]
              ;; a name is declared once (Lean's check_name); a repeated row would be checked
              ;; twice against an environment that never shows it
              (when (.put decl-ranks nm (long i))
                (throw (ex-info "Declaration order repeats a name" {:name (str nm) :rank i}))))
          lw (java.io.FileWriter. (str log-file) (boolean append?))
          visible? (fn [^Name name]
                     (when-let [rank (.get decl-ranks name)]
                       (let [rank (long rank)]
                         (and (< rank @idx)
                              (.get admitted-ranks (int rank))))))
          ;; Admitted inductive rows are served as stored. That is sound because a block is admitted
          ;; only if every row equals the record add_inductive generates under Lean's structural
          ;; equality, so a row differs from it at most in binder names and binder infos, and no
          ;; kernel judgment (inference, defeq, whnf, iota/K/structure eta, projections) reads
          ;; either. The invariant holds for every worker, epoch and resumed run alike.
          env (load-env store-map branch-name :visible? visible? :loader loader)
          ;; Verification type-checks against the staged env above, but fetching
          ;; the declaration being checked must be unrestricted. Both paths share
          ;; the branch loader so expression/name/level materialization caches
          ;; are not duplicated.
          resolve-fn (fn [nm] (lookup-ci (->name nm)))]
      (log! lw "Prepared verification for branch" (pr-str branch-name)
            ":" (count decl-order) "declarations")
      {:env env
       :decl-order decl-order
       :resolve-fn resolve-fn
       :log-writer lw
       :ok (atom 0)
       :errors (atom 0)
       :error-names (atom [])
       :idx idx
       :admitted-ranks admitted-ranks
       :decl-ranks decl-ranks
       :snapshot snapshot
       :start-time (System/currentTimeMillis)})))

(defn- mark-admitted-range!
  [ctx start-idx end-idx]
  (when-let [^java.util.BitSet admitted (:admitted-ranks ctx)]
    (when (< start-idx end-idx)
      (.set admitted (int start-idx) (int end-idx)))))

(def ^:private default-fuel
  "Default fuel per declaration for imported-store verification.
   Full Mathlib verification has legitimate declarations above 20M reduction
   steps (for example Polynomial.taylorLinearEquiv_symm used ~25.4M), so the
   store verifier defaults to 100M. Lower this explicitly for quick smoke runs.
   Set to 0 for unlimited (not recommended — tight loops become unkillable)."
  100000000)

(def ^:private verify-stack-size
  "256MB stack for deep isDefEq recursion on large Mathlib proofs.
   Lean's C++ has smaller stack frames so doesn't need this."
  (* 256 1024 1024))

(defn- same-name-array?
  [^objects xs ^objects ys]
  (and xs ys
       (= (alength xs) (alength ys))
       (loop [i 0]
         (cond
           (= i (alength xs)) true
           (= (aget xs i) (aget ys i)) (recur (inc i))
           :else false))))

(defn- bundle-all-names
  ^objects [^ConstantInfo ci]
  (or (.all ci) (into-array Object [(.name ci)])))

(defn- inductive-bundle-member?
  [^objects all-names ^ConstantInfo ci]
  (case (int (.tag ci))
    5 (boolean (some #(= ^Object % (.name ci)) all-names))
    6 (boolean (some #(= ^Object % (.inductName ci)) all-names))
    7 (same-name-array? all-names (.all ci))
    false))

(defn- build-inductive-bundle
  ^InductiveBundle [members]
  (let [inductives (filterv #(.isInduct ^ConstantInfo %) members)
        ctors (filterv #(.isCtor ^ConstantInfo %) members)
        recursors (filterv #(.isRecursor ^ConstantInfo %) members)
        ^ConstantInfo first-ind (first inductives)]
    (when-not first-ind
      (throw (ex-info "Inductive bundle has no inductive declarations"
                      {:members (mapv #(str (.name ^ConstantInfo %)) members)})))
    (InductiveBundle.
     (.levelParams first-ind)
     (.numParams first-ind)
     (.isUnsafe first-ind)
     (into-array ConstantInfo inductives)
     (into-array ConstantInfo ctors)
     (into-array ConstantInfo recursors))))

(defn- collect-inductive-bundle
  [decl-order resolve-fn start-idx ^ConstantInfo head-ci]
  (let [all-names (bundle-all-names head-ci)
        total (count decl-order)]
    (loop [j start-idx
           members []]
      (if (< j total)
        (let [nm (nth decl-order j)
              ^ConstantInfo ci (resolve-fn nm)]
          (when-not ci
            (throw (ex-info "Missing declaration while collecting inductive bundle"
                            {:idx j :name (str nm)})))
          (if (inductive-bundle-member? all-names ci)
            (recur (inc j) (conj members ci))
            {:members members :next-idx j}))
        {:members members :next-idx j}))))

(defn verify-one!
  "Verify the next declaration from ctx. Type checking runs on a large-stack
   thread (256MB) to handle deep isDefEq recursion.
   Returns result map with :status, :name, :fuel-used, :elapsed-ms. Non-inductive
   constants report measured fuel; inductive bundles currently report 0.
   Inductive declarations are verified as a contiguous Lean-style bundle.
   Failed declarations are not marked admitted unless `:admit-failures?` (the corpus run's
   choice, so a failure does not cascade into its dependents); non-stop mode is diagnostic."
  [ctx & {:keys [fuel timeout-ms admit-failures?] :or {fuel default-fuel timeout-ms 120000}}]
  (let [{:keys [env decl-order resolve-fn ok errors error-names idx]} ctx
        i @idx
        total (count decl-order)]
    (when (>= i total)
      (throw (ex-info "All declarations verified" {:idx i :total total})))
    (let [decl (nth decl-order i)
          name-str (str decl)
          t0 (System/nanoTime)
          resolved (try (resolve-fn decl) (catch Throwable t t))
          ;; the row checked under a rank must be the declaration of that name (component-wise)
          bad-row (cond (instance? Throwable resolved) (str (.getClass ^Throwable resolved) ": " (.getMessage ^Throwable resolved))
                        (and resolved (not= (->name decl) (.name ^ConstantInfo resolved)))
                        (str "Store row " name-str " holds the declaration " (.name ^ConstantInfo resolved)))
          ^ConstantInfo ci (when-not bad-row resolved)]
      (cond
        ;; a recorded verdict is identified by its admission rank; :name is for display only
        ;; (two declarations can render alike)
        bad-row
        (do (swap! errors inc)
            (swap! error-names conj {:name name-str :rank i :error bad-row})
            (swap! idx inc)
            {:status :error :name name-str :idx i :error bad-row})

        (nil? ci)
        (do (swap! errors inc)
            (swap! error-names conj {:name name-str :rank i :error "MISSING"})
            (swap! idx inc)
            {:status :missing :name name-str :idx i})

        :else
        (let [bundle? (.isInduct ci)
              ;; collected OUTSIDE the try: a failed bundle head must still advance past its
              ;; members, or each constructor/recursor is then met alone and reported too
              {:keys [members next-idx]}
              (when bundle?
                (try (collect-inductive-bundle decl-order resolve-fn i ci)
                     (catch Throwable _ nil)))]
          (try
            (let [fuel-used
                  (run-with-large-stack
                   (fn []
                     (cond
                       bundle?
                       (do (TypeChecker/checkInductiveBundle env (build-inductive-bundle members) (long fuel))
                           0)

                       (or (.isCtor ci) (.isRecursor ci))
                       (throw (ex-info "Inductive bundle member encountered outside bundle head"
                                       {:idx i :name name-str}))

                       :else
                       (TypeChecker/checkConstantFuel env ci (long fuel))))
                   verify-stack-size
                   timeout-ms)
                  elapsed-ms (/ (- (System/nanoTime) t0) 1e6)
                  checked-names (if bundle? (mapv #(str (.name ^ConstantInfo %)) members) [name-str])
                  checked-ranks (if bundle?
                                  (mapv #(long (.get ^java.util.Map (:decl-ranks ctx) (.name ^ConstantInfo %))) members)
                                  [i])]
              (if bundle?
                ;; admit exactly the checked names (the rows are served as stored: see prepare-verify)
                (doseq [^ConstantInfo m members]
                  (let [rank (long (.get ^java.util.Map (:decl-ranks ctx) (.name m)))]
                    (mark-admitted-range! ctx rank (inc rank))))
                (mark-admitted-range! ctx i (inc i)))
              (swap! ok + (count checked-names))
              (if bundle?
                (reset! idx next-idx)
                (swap! idx inc))
              (cond-> {:status :ok :name name-str :idx i :checked-names checked-names
                       :checked-ranks checked-ranks
                       :fuel-used (long fuel-used) :elapsed-ms elapsed-ms}
                bundle? (assoc :bundle-size (count members)
                               :next-idx next-idx)))
            (catch Throwable ex
              (let [msg (str (.getClass ex) ": " (.getMessage ex))
                    elapsed-ms (/ (- (System/nanoTime) t0) 1e6)
                    fuel-exceeded? (or (instance? OutOfMemoryError ex)
                                       (.contains ^String msg "fuel exhausted"))]
                (when (instance? OutOfMemoryError ex)
                  (System/gc))
                (swap! errors inc)
                (swap! error-names conj {:name name-str :rank i :error msg
                                         :fuel-exceeded? fuel-exceeded?})
              ;; A corpus run records the failure and ADMITS the declaration anyway: otherwise
              ;; the staged env hides it and every dependent fails as "Unknown constant" — one
              ;; timeout became 345 shadow failures. Dependents then get a real check modulo
              ;; the one recorded root, which `reverify-errors!` retries.
                (let [after (if (and bundle? next-idx) (max next-idx (inc i)) (inc i))]   ; a failed head consumes its own rank
                  (when admit-failures?
                    (mark-admitted-range! ctx i after))
                  (reset! idx after))
                {:status (if fuel-exceeded? :fuel-exceeded :error)
                 :name name-str :idx i
                 :error msg :elapsed-ms elapsed-ms}))))))))

(defn skip!
  "Advance idx by `n` without verifying. For resuming past known-good ranges.
   With PSS-backed external lookup, declarations are loaded on demand so we
   just advance the index. Quotient reduction follows Env.isQuotEnabled: on once the four
   canonical primitives are visible."
  [ctx n]
  (let [{:keys [idx decl-order]} ctx
        start-idx @idx
        end-idx (min (+ start-idx (long n)) (count decl-order))]
    (mark-admitted-range! ctx start-idx end-idx)
    (reset! idx end-idx)
    end-idx))

(defn find-decl
  "Find declaration indices matching a name substring (case-sensitive).
   Returns a vector of [index name-str] pairs."
  [ctx pattern]
  (let [{:keys [decl-order]} ctx]
    (into []
          (comp (map-indexed (fn [i n] [i (str n)]))
                (filter (fn [[_ n]] (.contains ^String n ^String pattern))))
          decl-order)))

(defn skip-to!
  "Jump directly to index n. Alias for (reset! (:idx ctx) n)."
  [ctx n]
  (let [{:keys [idx decl-order]} ctx
        start-idx @idx
        n (min (long n) (count decl-order))]
    (mark-admitted-range! ctx start-idx n)
    (reset! idx n)
    n))

(defn verify-rank!
  "Verify the declaration at admission rank `rank` (after skipping to it); see verify-one!."
  [ctx rank & opts]
  (when-not (< -1 (long rank) (count (:decl-order ctx)))
    (throw (ex-info "No declaration at that rank" {:rank rank})))
  (skip-to! ctx rank)
  (apply verify-one! ctx opts))

(defn verify-by-name!
  "Find a declaration by exact name and verify it.
   Jumps to its index, verifies one, then returns the result.
   Options are passed through to verify-one! (e.g. :fuel)."
  [ctx name-str & opts]
  ;; a Name, or its rendering (the first declaration that renders so)
  (let [i (first (keep-indexed (fn [i n] (when (if (instance? Name name-str) (= n name-str) (= (str n) name-str)) i))
                               (:decl-order ctx)))]
    (when-not i
      (throw (ex-info "Declaration not found" {:name name-str})))
    (skip-to! ctx i)
    (apply verify-one! ctx opts)))

(defn verify-batch!
  "Verify the next `n` declarations. Stops on first error by default.
   Returns summary map. The :last-result key holds the final verify-one! result
   (useful for inspecting errors).
   Options:
     :stop-on-error?  stop on first error (default true)
     :verbose?        log progress every 1000 decls (default false)
     :fuel            fuel limit (default 100M; 0 = unlimited)
     :timeout-ms      per-declaration wall-clock timeout
                      (default 120000, 0 disables)"
  [ctx n & {:keys [verbose? fuel timeout-ms stop-on-error? admit-failures?]
            :or {verbose? false fuel default-fuel timeout-ms 120000 stop-on-error? true}}]
  (let [{:keys [^java.io.Writer log-writer ok errors error-names idx decl-order]} ctx
        start-idx @idx
        end-idx (min (+ start-idx n) (count decl-order))
        batch-start (System/currentTimeMillis)
        max-fuel-used (atom 0)
        last-result (atom nil)]
    (loop []
      (when (< @idx end-idx)
        (let [result (verify-one! ctx :fuel fuel :timeout-ms timeout-ms :admit-failures? admit-failures?)]
          (reset! last-result result)
          (when (:fuel-used result)
            (swap! max-fuel-used max (:fuel-used result)))
          (when verbose?
            (case (:status result)
              (:ok) (when (zero? (mod (+ @ok @errors) 1000))
                      (let [rt (Runtime/getRuntime)
                            used (quot (- (.totalMemory rt) (.freeMemory rt)) 1048576)]
                        (log! log-writer (str "  [" (+ @ok @errors) "] ok=" @ok
                                              " err=" @errors " mem=" used "MB"))))
              (:error :fuel-exceeded :missing)
              (log! log-writer (str "ERROR [" (:idx result) "] " (:name result)
                                    " - " (:error result)))))
          (when-not (and stop-on-error?
                         (#{:error :fuel-exceeded :missing} (:status result)))
            (recur)))))
    (let [elapsed (- (System/currentTimeMillis) batch-start)
          done? (>= @idx (count decl-order))]
      (log! log-writer (str "Batch [" start-idx ".." @idx "] done in " elapsed "ms"
                            " ok=" @ok " errors=" @errors
                            " maxFuel=" @max-fuel-used
                            (when done? " COMPLETE")))
      {:ok @ok :errors @errors :idx @idx
       :total (count decl-order) :done? done?
       :error-names @error-names
       :max-fuel-used @max-fuel-used
       :batch-elapsed-ms elapsed
       :last-result @last-result})))

(defn- checkpoint-file
  (^java.io.File [store-map branch] (checkpoint-file store-map branch nil))
  (^java.io.File [store-map branch slice]
   (io/file (:path store-map) (str "verify-" branch (when slice (str "-s" slice)) ".edn"))))

(defn- slice-files
  "The per-slice checkpoint files a process-per-worker run writes (`verify-<branch>-s<i>.edn`),
   in slice order."
  [store-map branch]
  (->> (.listFiles (io/file (:path store-map)))
       (filter #(re-matches (re-pattern (str "verify-" branch "-s\\d+\\.edn")) (.getName ^java.io.File %)))
       (sort-by #(parse-long (re-find #"\d+(?=\.edn$)" (.getName ^java.io.File %))))))

(def ^:private identity-keys
  "What a checkpoint's verdicts are about; any difference refuses a resume."
  [:admission-rules :primitive-reference :nat-max-bytes :store-roots :order-digest :settings])

(defn- checkpoint-identity
  "What a checkpoint's verdicts are about: the kernel's admission rules, the branch's
   content-addressed roots, the digest of the admission order actually verified, and the
   verdict-affecting branch settings — all from ONE snapshot — besides the slicing."
  [snapshot workers total]
  (let [meta (:branch-meta snapshot)]
    {:branch (:branch snapshot) :workers workers :total total
     :admission-rules TypeChecker/ADMISSION_RULES
     :primitive-reference ((requiring-resolve 'ansatz.kernel.primitives/reference-digest))
     :nat-max-bytes Reducer/NAT_MAX_BYTES
     :store-roots (mapv #(some-> (get meta %) str) [:env-root :exprs-root :names-root :levels-root])
     :order-digest (:order-digest snapshot)
     :settings (select-keys meta [:quot-enabled :name-order :dag-storage?])}))

(defn- check-resumable!
  "A saved checkpoint may be resumed only for the same input (roots and order), settings and
   admission rules; anything else is refused, not silently restarted or merged."
  [saved identity]
  (when saved
    (when (not= (select-keys saved identity-keys) (select-keys identity identity-keys))
      (throw (ex-info (str "The verification checkpoint was written for "
                           (pr-str (select-keys saved identity-keys)) " and cannot be resumed under "
                           (pr-str (select-keys identity identity-keys))
                           "; start a fresh run (:resume? false) or remove the checkpoint")
                      {:saved (select-keys saved identity-keys) :current (select-keys identity identity-keys)})))))

(defn- summarize-checkpoint
  "The checkpoint's totals and completion, derived from its slices on every write (a saved
   :done? is never trusted)."
  [cp]
  (let [ss (:slices cp)]
    (assoc cp :ok (reduce + (map #(:ok % 0) ss)) :errors (reduce + (map #(:errors % 0) ss))
           :error-names (into [] (mapcat :error-names) ss)
           :done? (boolean (and (seq ss) (every? #(>= (:idx %) (:end %)) ss))))))

(defn- mutable-records?
  "A legacy flat-DAG branch (dag-storage without an :exprs-root) resolves its expressions from
   live, overwritable [:expr id] keys: its verdicts cannot be bound to an immutable input."
  [branch-meta]
  (boolean (and (:dag-storage? branch-meta) (nil? (:exprs-root branch-meta)))))

(defn- validate-checkpoint!
  "The one check every reuse of a checkpoint passes — direct resume, seeding a slice from the
   combined file, and retry: the identity of `identity` (rules, roots, order digest, settings),
   its worker count and the snapshot's actual total, exactly the `expected` slice bounds (all
   slices, or the one a process-per-worker run owns), and every cursor within its slice.
   Returns the checkpoint with totals and completion derived from the validated cursors.
   A branch whose records are mutable (mutable-records?) refuses every reuse."
  [cp identity expected snapshot]
  (when (mutable-records? (:branch-meta snapshot))
    (throw (ex-info (str "This branch stores expressions under mutable keys (legacy flat DAG, no "
                         ":exprs-root); its verification checkpoints cannot be reused — run "
                         "with :resume? false, or re-import the store")
                    {:branch (:branch snapshot)})))
  (check-resumable! cp identity)
  (when (not= (select-keys cp [:workers :total]) (select-keys identity [:workers :total]))
    (throw (ex-info (str "The verification checkpoint was written for " (:workers cp) " workers over "
                         (:total cp) " declarations, not " (:workers identity) " over " (:total identity)
                         "; resume with the same worker count, or start a fresh run (:resume? false)")
                    {:saved (select-keys cp [:workers :total]) :current (select-keys identity [:workers :total])})))
  (let [ss (vec (sort-by :start (:slices cp)))
        bounds #(mapv (fn [sl] (select-keys sl [:start :end])) %)]
    (when (not= (bounds expected) (bounds ss))
      (throw (ex-info "The saved checkpoint's slices differ from this run's slicing"
                      {:saved (bounds ss) :expected (bounds expected)})))
    (when-not (every? #(and (integer? (:idx %)) (<= (:start %) (:idx %) (:end %))) ss)
      (throw (ex-info "A slice cursor of the verification checkpoint lies outside its slice"
                      {:slices (mapv #(select-keys % [:start :end :idx]) ss)})))
    (summarize-checkpoint (assoc cp :slices ss))))

(defn- check-slices!
  "The slices of a checkpoint cover the corpus exactly: `workers` contiguous slices from 0 to
   `total`, in order."
  [slices workers total]
  (let [ss (sort-by :start slices)]
    (when-not (and (= (count ss) workers)
                   (= 0 (:start (first ss)))
                   (= total (:end (last ss)))
                   (every? (fn [[a b]] (= (:end a) (:start b))) (partition 2 1 ss))
                   (every? #(<= (:start %) (:idx %) (:end %)) ss))
      (throw (ex-info "The verification checkpoint does not cover the corpus with its slices"
                      {:workers workers :total total :slices (mapv #(select-keys % [:start :end :idx]) ss)})))
    (vec ss)))

(defn- read-checkpoint
  "The checkpoint of `branch`: the union of the per-slice files when a process-per-worker run
   wrote any — they are that run's state and supersede a combined file an earlier in-process run
   left behind — else the combined file. The `:files` of a merged checkpoint are its sources.
   Every slice file must carry the same identity and worker count, and together they must cover
   the corpus; completion is derived from that coverage."
  [store-map branch]
  (let [f (checkpoint-file store-map branch)
        parts (slice-files store-map branch)]
    (cond
      (seq parts)
      (let [cps (mapv #(edn/read-string (slurp %)) parts)
            id (select-keys (first cps) (conj identity-keys :workers :total))]
        (doseq [[cp file] (map vector cps parts)]
          (when (not= id (select-keys cp (conj identity-keys :workers :total)))
            (throw (ex-info "Slice checkpoints were written for different inputs, rules or slicings"
                            {:file (str file) :expected id
                             :found (select-keys cp (conj identity-keys :workers :total))})))
          (when-not (= 1 (count (:slices cp)))
            (throw (ex-info "A slice checkpoint holds exactly one slice" {:file (str file)}))))
        (let [by-start (sort-by (comp :start first :slices first) (map vector cps parts))
              slices (check-slices! (mapv (comp first :slices first) by-start) (:workers id) (:total id))]
          (-> (first cps)
              (assoc :slices slices
                     :error-names (into [] (mapcat :error-names) slices)
                     :errors (reduce + (map :errors slices))
                     :ok (reduce + (map :ok slices))
                     :done? (every? #(>= (:idx %) (:end %)) slices)
                     :files (mapv second by-start)))))
      (.exists f) (let [cp (edn/read-string (slurp f))]
                    (check-slices! (:slices cp) (:workers cp) (:total cp))
                    cp))))

(defn- save-checkpoint!
  "Write the checkpoint atomically (tmp + rename) — the file is the run's only durable state."
  [^java.io.File f cp]
  (let [tmp (io/file (str (.getPath f) ".tmp"))]
    (spit tmp (pr-str (assoc cp :updated (java.util.Date.))))
    (java.nio.file.Files/move (.toPath tmp) (.toPath f)
                              (into-array java.nio.file.CopyOption
                                          [java.nio.file.StandardCopyOption/REPLACE_EXISTING
                                           java.nio.file.StandardCopyOption/ATOMIC_MOVE]))))

(defn- slice-starts
  "Contiguous slice boundaries over `total` declarations, each start moved FORWARD off every
   non-head member of an inductive bundle — its constructors and recursors, and the second,
   third … types of a mutual block: a bundle is checked as one unit by the worker that owns its
   head (see collect-inductive-bundle), so a slice may begin only where a bundle could."
  [decl-order resolve-fn workers]
  (let [total (count decl-order)
        size (quot total workers)
        ci-at (fn [j] (resolve-fn (nth decl-order j)))
        head? (fn [j]
                (let [^ConstantInfo ci (ci-at j)]
                  (cond
                    (nil? ci) true
                    (or (.isCtor ci) (.isRecursor ci)) false
                    ;; a type continuing the block of the declaration before it
                    (and (.isInduct ci) (pos? j))
                    (let [^ConstantInfo prev (ci-at (dec j))]
                      (not (and prev (inductive-bundle-member? (bundle-all-names ci) prev))))
                    :else true)))
        align (fn [j] (loop [j j] (if (and (< j total) (not (head? j))) (recur (inc j)) j)))]
    (mapv (fn [i] (if (zero? i) 0 (align (* i size)))) (range workers))))

(defn verify-corpus!
  "Verify every declaration of `branch` — the authoritative full-corpus check — with `workers`
   contiguous slices in parallel, each CHECKPOINTED to <store>/verify-<branch>.edn every
   `checkpoint-every` declarations, so an interrupted run resumes (`:resume? true`, the default)
   where each slice stopped instead of starting over, and with failures RECORDED rather than
   fatal — a run over 700k declarations must not halt at the first one that needs more fuel
   (see `reverify-errors!`). A failed declaration is admitted for what follows, so the
   failure is counted once instead of cascading into every dependent as an unknown constant. A slice admits the declarations before it the way `skip-to!`
   does, so every declaration is still checked by exactly one worker against declarations that
   are themselves checked: completing all slices gives the sequential run's guarantee.
   Returns the checkpoint: {:total :ok :errors :error-names :done? :slices …}."
  [store-map branch & {:keys [workers resume? fuel timeout-ms checkpoint-every epoch-batches slice]
                       :or {workers 4 resume? true fuel default-fuel timeout-ms 120000
                            checkpoint-every 500 epoch-batches 20}}]
  ;; `:slice i` runs ONE of the `workers` slices in this process, checkpointed to its own file
  ;; (`verify-<branch>-s<i>.edn`): a worker per JVM, so a declaration whose check exhausts the
  ;; heap costs only its own worker (recorded as a failure) instead of dragging every other
  ;; worker into the same collector. A combined checkpoint from an earlier in-process run seeds
  ;; the slice when no per-slice file exists yet.
  (let [f (checkpoint-file store-map branch slice)
        saved (when resume?
                (cond (.exists f) (edn/read-string (slurp f))
                      slice (let [c (checkpoint-file store-map branch)]
                              (when (.exists c)
                                (with-meta (edn/read-string (slurp c)) {:seeded-from-combined true})))))
        worker-ids (if slice [slice] (range workers))
        worker-log (fn [i] (io/file (:path store-map) (str "verify-" branch "-w" i ".log")))
        ;; ONE snapshot of the branch for every worker, every epoch and the identity
        snapshot (branch-snapshot store-map branch)
        ctxs (mapv (fn [i] (prepare-verify store-map branch :log-file (worker-log i) :snapshot snapshot)) worker-ids)
        decl-order (:decl-order snapshot)
        total (count decl-order)
        starts (slice-starts decl-order (:resolve-fn (first ctxs)) workers)
        ends (conj (subvec starts 1) total)
        all-slices (mapv (fn [s e] {:start s :end e :idx s :ok 0 :errors 0 :error-names []}) starts ends)
        identity (checkpoint-identity snapshot workers total)
        own (if slice [(nth all-slices slice)] all-slices)
        ;; the combined file seeding a slice is validated whole, then narrowed to that slice
        saved (when saved
                (if (:seeded-from-combined (meta saved))
                  (let [all (validate-checkpoint! saved identity all-slices snapshot)]
                    (assoc all :slices [(nth (:slices all) slice)]))
                  (validate-checkpoint! saved identity own snapshot)))
        fresh (merge identity {:done? false :slice slice :slices own})
        cp (atom (if saved (assoc saved :slice slice) fresh))
        t0 (System/currentTimeMillis)
        summarize (fn [c] (assoc (summarize-checkpoint c) :elapsed-ms (- (System/currentTimeMillis) t0)))
        save! (fn [] (locking f (save-checkpoint! f (summarize @cp))))
        ;; A worker's context is rebuilt every `epoch-batches` batches: the store loader and the
        ;; env's shared reduction cache keep everything they ever resolved, and over a 700k-
        ;; declaration slice that grows into any heap and turns the run into garbage collection
        ;; (observed: 9 s batches became 600 s at the cap). prepare-verify is ~3 s.
        work (fn [i ctx0]
               (let [si (if slice 0 i)                      ; position of this worker's slice in cp
                     {:keys [end]} (nth (:slices @cp) si)]
                 (loop [ctx ctx0 batches 0]
                   (skip-to! ctx (:idx (nth (:slices @cp) si)))
                   (let [idx @(:idx ctx)]
                     (if (< idx end)
                       (let [o0 @(:ok ctx) e0 @(:errors ctx) n0 (count @(:error-names ctx))
                             r (verify-batch! ctx (min checkpoint-every (- end idx))
                                              :stop-on-error? false :admit-failures? true
                                              :fuel fuel :timeout-ms timeout-ms)]
                         (swap! cp update-in [:slices si]
                                (fn [sl] (-> sl
                                             (assoc :idx (:idx r))
                                             (update :ok + (- @(:ok ctx) o0))
                                             (update :errors + (- @(:errors ctx) e0))
                                             (update :error-names into (subvec (vec @(:error-names ctx)) n0)))))
                         (save!)
                         (if (< (inc batches) epoch-batches)
                           (recur ctx (inc batches))
                           (do (.close ^java.io.Writer (:log-writer ctx))
                               (recur (prepare-verify store-map branch :log-file (worker-log i) :append? true
                                                      :snapshot snapshot) 0))))
                       (.close ^java.io.Writer (:log-writer ctx)))))))]
    (save!)
    (try
      (run! deref (map (fn [i ctx] (future (work i ctx))) worker-ids ctxs))
      (finally
        (save!)))
    (summarize @cp)))

(defn reverify-errors!
  "Re-verify the declarations a `verify-corpus!` run recorded as failures — typically at a
   higher `:fuel` and longer `:timeout-ms` — one at a time, each against every earlier
   declaration admitted. Rewrites the checkpoint's error lists to what still fails. Returns
   {:fixed [names] :still-failing [{:name :error}]}.

   Only recorded failures are re-checked: after a kernel change, declarations the old kernel
   accepted are not, so certifying a store under a changed kernel takes a fresh run."
  [store-map branch & {:keys [fuel timeout-ms] :or {fuel (* 10 default-fuel) timeout-ms 600000}}]
  (let [f (checkpoint-file store-map branch)
        cp (read-checkpoint store-map branch)
        _ (when-not cp
            (throw (ex-info "No verification checkpoint to retry" {:branch branch})))
        snapshot (branch-snapshot store-map branch)
        ctx (prepare-verify store-map branch :snapshot snapshot
                            :log-file (io/file (:path store-map) (str "verify-" branch "-retry.log")))
        ;; the same validation as a resume, against this snapshot's order and slicing
        cp (try
             (let [total (count (:decl-order snapshot))
                   workers (:workers cp)
                   _ (when-not (and (integer? workers) (pos? workers))
                       (throw (ex-info "The verification checkpoint names no worker count" {:workers workers})))
                   starts (slice-starts (:decl-order snapshot) (:resolve-fn ctx) workers)
                   expected (mapv (fn [s e] {:start s :end e}) starts (conj (subvec starts 1) total))
                   cp' (assoc (validate-checkpoint! cp (checkpoint-identity snapshot workers total) expected snapshot)
                              :files (:files cp))]
               (when-let [bad (seq (remove #(integer? (:rank %)) (:error-names cp')))]
                 (throw (ex-info "Recorded failures without an admission rank cannot be retried"
                                 {:examples (vec (take 3 bad))})))
               cp')
             (catch Throwable t
               (.close ^java.io.Writer (:log-writer ctx))
               (throw t)))
        ^java.util.Map ranks (:decl-ranks ctx)
        ;; A constructor or recursor is only ever checked as part of its inductive's BUNDLE:
        ;; retry the bundle head, and let its verdict stand for every member recorded. Failures
        ;; are identified by admission rank, never by their rendering (two names can render
        ;; alike).
        head-of (fn [rank]
                  ;; a row that cannot be resolved (e.g. a malformed key) is retried on its own,
                  ;; where verify-one! records its error; it must not abort the other retries
                  (let [^ConstantInfo ci (try ((:resolve-fn ctx) (get (:decl-order ctx) rank))
                                              (catch Exception _ nil))
                        induct (cond
                                 (nil? ci) nil
                                 (.isCtor ci) (.inductName ci)
                                 ;; a recursor names no inductive directly; its first rule's
                                 ;; constructor does (an empty inductive has no rules — its
                                 ;; recursor keeps its own rank and is retried as recorded)
                                 (.isRecursor ci) (try (some-> (.rules ci) first .ctor
                                                               ((:resolve-fn ctx)) .inductName)
                                                       (catch Exception _ nil)))]
                    (if-let [r (when induct (.get ranks induct))] (long r) rank)))
        by-head (group-by (comp head-of :rank) (:error-names cp))
        lw ^java.io.Writer (:log-writer ctx)
        n (count by-head)
        done (atom 0)
        ;; Verdicts reach the checkpoint at most every 30 s and once at the end: writing it
        ;; costs ~1.5 s on Mathlib (tens of MB of EDN), far more than a typical check. A retry
        ;; killed mid-way (or one head that exhausts its budget) leaves the verdicts up to the
        ;; last save on disk, and the next retry sees only what is still recorded.
        apply-verdicts (fn [cp verdicts]
                         (let [verdict (into {} (map (fn [[rank _ st err]] [rank [st err]])) verdicts)
                               rewrite (fn [entries]
                                         (into [] (keep (fn [{:keys [rank] :as e}]
                                                          (if-let [[st err] (verdict rank)]
                                                            (when (not= st :ok) (assoc e :error err))
                                                            e)))
                                               entries))
                               cp' (update cp :slices (fn [ss] (mapv (fn [sl]
                                                                       (let [keep (rewrite (:error-names sl))
                                                                             fixed (- (count (:error-names sl)) (count keep))]
                                                                         (assoc sl :error-names keep :errors (count keep)
                                                                                :ok (+ (:ok sl 0) fixed))))
                                                                     ss)))]
                           (summarize-checkpoint cp')))
        save! (fn [cp']
                ;; write back to what was read: each per-slice file keeps its own slice, and
                ;; the combined file the merged view
                (doseq [[^java.io.File sf sl] (map vector (:files cp') (:slices cp'))]
                  (save-checkpoint! sf (summarize-checkpoint (assoc (dissoc cp' :files) :slices [sl]))))
                (locking f (save-checkpoint! f (summarize-checkpoint (dissoc cp' :files)))))
        state (atom cp)
        save-interval-ns (* 30 1000000000)
        last-save (atom (System/nanoTime))
        results (try
                  (log! lw (str "Retrying " (count (:error-names cp)) " recorded entries via " n " heads"))
                  (into [] (mapcat (fn [[head entries]]
                                     (let [r (try (verify-rank! ctx head :fuel fuel :timeout-ms timeout-ms)
                                                  (catch Exception e
                                                    {:status :error :error (str (.getClass e) ": " (ex-message e))}))
                                           checked (set (:checked-ranks r))
                                           ;; a head's success clears only the ranks its check covered: a
                                           ;; constructor or recursor row detached from its block stays failed
                                           verdicts (mapv (fn [{:keys [name rank]}]
                                                            (if (or (not= :ok (:status r)) (contains? checked rank))
                                                              [rank name (:status r) (:error r)]
                                                              [rank name :error (str "not part of the block checked at its head "
                                                                                     (get (:decl-order ctx) head))]))
                                                          entries)
                                           cp' (swap! state apply-verdicts verdicts)]
                                       (log! lw (str "  [" (swap! done inc) "/" n "] " (name (:status r)) " "
                                                     (get (:decl-order ctx) head)
                                                     " (" (count entries) " recorded, "
                                                     (long (or (:elapsed-ms r) 0)) " ms)"
                                                     (when (not= :ok (:status r)) (str " — " (:error r)))))
                                       (when (>= (- (System/nanoTime) @last-save) save-interval-ns)
                                         (save! cp')
                                         (reset! last-save (System/nanoTime)))
                                       verdicts)))
                        by-head)
                  (catch Throwable t
                    ;; keep the verdicts so far; the loop's exception is the one reported
                    (try (save! @state) (catch Throwable s (.addSuppressed t s)))
                    (throw t))
                  (finally (.close lw)))
        _ (save! @state)
        still (into [] (keep (fn [[rank n st err]] (when (not= st :ok) {:name n :rank rank :error err}))) results)
        fixed (into [] (keep (fn [[_ n st _]] (when (= st :ok) n))) results)]
    {:fixed fixed :still-failing still}))

(defn verify-from-store!
  "Convenience: verify all declarations in one go.
   Uses verify-one!, which runs each declaration on a 256MB stack thread for
   deep kernel recursion.
   For interactive use, prefer prepare-verify + verify-one!/verify-batch!."
  [store-map branch-name & {:keys [verbose? log-file timeout-ms]
                            :or {verbose? false
                                 timeout-ms 120000
                                 log-file (str (System/getProperty "java.io.tmpdir") "/ansatz-verify.log")}}]
  (run-with-large-stack
   (fn []
     (let [ctx (prepare-verify store-map branch-name :log-file log-file)
           total (count (:decl-order ctx))
           result (verify-batch! ctx total :verbose? verbose? :timeout-ms timeout-ms)]
       (.close ^java.io.Writer (:log-writer ctx))
       result))))

