(ns ansatz.import
  "ONE importer: a Lean export in, a COMPLETE store out.

   A store is more than its blobs. Everything a session needs — the inherited attributes, the
   instance registry, the matcher corpus, the recall keys, the @[simp] LHS keys and the trie
   over them, the catalogue — used to be six scripts, three of them undocumented, run by hand
   after the setup script; a store missing any of them degraded silently (no simp keys: the
   inherited @[simp] set goes back to hydrating ~91k lemmas per call). `import!` produces all of
   it in one run and writes the manifest LAST, so a store is complete exactly when the manifest
   exists, and `init!` refuses one without it.

   INPUTS (from a Lean toolchain — CI is the natural place; see scripts/setup-mathlib.sh):
     :ndjson      the lean4export NDJSON of the library
     :attrs       scripts/dump_attrs.lean output (.ndjson or .ndjson.gz)         — optional
     :instances   scripts/dump_instances.lean TSV                                  — optional
     :modules     scripts/dump_modules.lean output: module + docstring per name    — optional
     :provenance  {:lean/toolchain :library/rev :lean4export/rev ...} recorded in the manifest

   LAYOUT written:
     <store>/manifest.edn     format, provenance, artifact inventory  (last)
     <store>/blobs/           konserve: PSS nodes (content-addressed CBOR), branch metadata,
                              decl-order chunks, and the derived state under [:derived <branch> k]
     <store>/catalogue/       datahike, when ansatz.catalogue (the :datahike alias) is loadable
     <store>/inputs/          the small inputs as received, for regeneration without Lean

   The keying passes resolve every declaration's type out of the store (hours for Mathlib
   serially); they run on `:parallelism` workers, each with its OWN resolver (the resolver caches
   are synchronized; separate resolvers avoid contention)."
  (:require [ansatz.export.storage :as storage]
            [ansatz.kernel.name :as name]
            [ansatz.store :as store]
            [ansatz.bundle :as bundle]
            [ansatz.attrs :as attrs]
            [ansatz.matchers :as matchers]
            [ansatz.recall :as recall]
            [ansatz.discr-key-encoding :as ke]
            [ansatz.simp-index :as si]
            [ansatz.export.facts :as facts]
            [ansatz.tactic.instance :as instance]
            [ansatz.tactic.instance-index :as instance-index]
            [ansatz.kernel.env :as env]
            [clojure.java.io :as io]
            [clojure.string :as str])
  (:import [java.util.concurrent Executors ExecutorService Future]))

(defn- log! [lw & args]
  (let [msg (apply str (interpose " " args))]
    (println msg)
    (when lw (.write ^java.io.Writer lw (str msg "\n")) (.flush ^java.io.Writer lw))))

(defn- elapsed-s [t0] (quot (- (System/nanoTime) t0) 1000000000))

(defn- parallel-keying
  "Split `names` into `parallelism` chunks; each worker keys its chunk with its own resolver
   (`make-resolver` → resolve-fn) through `key-fn : (resolve-fn names) → entries`. Results in
   input order."
  [names parallelism make-resolver key-fn]
  (let [n (max 1 (long parallelism))
        chunks (partition-all (max 1 (quot (+ (count names) (dec n)) n)) names)
        ^ExecutorService pool (Executors/newFixedThreadPool n)]
    (try
      (let [futures (mapv (fn [chunk] (.submit pool ^Callable (fn [] (key-fn (make-resolver) (vec chunk))))) chunks)]
        (into [] (mapcat (fn [^Future f] (.get f))) futures))
      (finally (.shutdown pool)))))

(defn- facts-pass!
  "Compute and PERSIST the facts of `decl-order` in chunks of 50k — each chunk keyed in parallel,
   written as `[:derived branch [:facts i]]` before the next begins — so memory holds one chunk,
   not the library (648k fact maps with their mention/dependency lists is what an 8 GB heap
   could not hold). Returns {:chunks n :facts n :mentions n :depends-on n}."
  [sm kstore branch decl-order parallelism log]
  (let [name-cache (java.util.concurrent.ConcurrentHashMap.)
        chunks (partition-all 50000 decl-order)
        totals (atom {:chunks 0 :facts 0 :mentions 0 :depends-on 0})]
    (doseq [[i chunk] (map-indexed vector chunks)]
      (let [fs (parallel-keying (vec chunk) parallelism (constantly nil)
                                (fn [_ names] (facts/facts-for sm branch name-cache names)))]
        (storage/write-derived! kstore branch [:facts i] fs)
        (swap! totals (fn [t] (-> t (update :chunks inc) (update :facts + (count fs))
                                  (update :mentions + (reduce + (map (comp count :mentions) fs)))
                                  (update :depends-on + (reduce + (map (comp count :depends-on) fs))))))
        (log "    facts chunk" i (count fs) "declarations")))
    (storage/write-derived! kstore branch :facts-chunks (:chunks @totals))
    @totals))

(defn- copy-input! [src dst-dir]
  (when src
    (let [f (io/file src)
          dst (io/file dst-dir (.getName f))]
      (when (.exists f)
        (.mkdirs (io/file dst-dir))
        ;; copying a file onto itself would truncate it (the store's own inputs/ copy)
        (when-not (= (.getCanonicalPath f) (.getCanonicalPath dst))
          (io/copy f dst))
        (.getName f)))))

(defn- keying-env
  "The store's environment as a session sees it when it queries a persisted key: the derived
   `:attrs` tuples installed (reducibility statuses decide what a discrimination tree unfolds —
   a reducible projection function such as `Subtype.val` is keyed as a projection), or marked
   `:reducibility-legacy` when the store has none (core/prepare-proof-session does the same).
   Keys computed in a bare env differ from the session's query keys and miss."
  [sm branch & load-opts]
  (let [env (apply storage/load-env sm branch load-opts)
        tuples (storage/read-derived (:store sm) branch :attrs)]
    (if (seq tuples)
      (first (attrs/import-attr-tuples env tuples {:present? (constantly true)}))
      (env/with-extension env :reducibility-legacy true))))

(defn- annotated-instances
  "Lean's registry with each instance's discrimination-tree keys and synthesis order computed
   from the store's environment as a session sees it (keying-env;
   ansatz.tactic.instance-index/annotate-registry), so a session selects candidates without
   loading their declarations."
  [sm branch idx parallelism]
  (instance-index/annotate-registry (keying-env sm branch :value-policy :defs-only) idx
                                    :parallelism parallelism))

(defn- simp-index-pass!
  "Key every forward post @[simp] lemma of `simp-names` in the store's environment as a session
   sees it (keying-env) and persist `:simp-keys` and the trie over them. Returns the entries."
  [sm kstore branch by-rendering-resolver by-rendering simp-names parallelism]
  ;; resolve-ci-shell asks keep-value? with the declaration's kernel Name, not a string:
  ;; with the string set no body was kept, so rfl lemmas lost their rfl flag
  (let [keep-simp-value? (into #{} (keep by-rendering) simp-names)
        simp-env (keying-env sm branch :value-policy :defs-only :keep-value? keep-simp-value?)
        simp-entries (parallel-keying (vec (sort simp-names)) parallelism
                                      #(by-rendering-resolver :value-policy :defs-only
                                                              :keep-value? keep-simp-value?)
                                      (fn [resolve-fn names] (si/lemma-keys names simp-env resolve-fn)))]
    (storage/write-derived! kstore branch :simp-keys (si/key-entries-artifact simp-entries))
    (storage/write-derived! kstore branch :simp-trie (si/build-simp-trie (si/key-entries-artifact simp-entries)))
    simp-entries))

(defn import!
  "Import the Lean export at `:ndjson` into the store at `store-path` (created; refuses a
   directory that already holds a manifest). Returns the manifest.

   Options: :branch (default \"main\"), :attrs, :instances, :provenance, :parallelism (default:
   available processors), :log-file, :verbose?, :max-count (import only the first N
   declarations — tests)."
  [store-path {:keys [ndjson attrs instances modules branch provenance parallelism log-file verbose? max-count]
               :or {branch "main" verbose? true
                    parallelism (.availableProcessors (Runtime/getRuntime))}}]
  (when (.exists (store/manifest-file store-path))
    (throw (ex-info "store already exists (has a manifest); delete it to re-import" {:store store-path})))
  (when-not (and ndjson (.exists (io/file ndjson)))
    (throw (ex-info "no such export" {:ndjson ndjson})))
  (.mkdirs (io/file store-path))
  (let [t0 (System/nanoTime)
        log-file (or log-file (str store-path "/import.log"))
        lw (java.io.FileWriter. ^String log-file false)
        sm (storage/open-store store-path {:sync-blob? false})
        kstore (:store sm)]
    (try
      (log! lw "import!" ndjson "->" store-path "branch" branch "parallelism" parallelism)
      ;; 1. the blobs: env/exprs/names/levels trees + branch metadata + decl-order
      (let [branch-meta (storage/import-ndjson-streaming! sm ndjson branch
                                                          :verbose? verbose? :max-count max-count
                                                          :log-file (str store-path "/import-blobs.log"))
            _ (log! lw "  blobs done:" (:env-count branch-meta) "declarations," (elapsed-s t0) "s")
            ;; string-keyed derived indexes: every declaration is looked up by its Name (a
            ;; rendering that does not reparse — `Std.term_<...<_` — must not vanish), and a
            ;; rendering two declarations share is left out (see storage/rendering-index)
            decl-names (storage/load-decl-order-names sm branch)
            {:keys [by-rendering ambiguous]} (storage/rendering-index decl-names)
            _ (when (seq ambiguous)
                (log! lw "  names: " (count ambiguous) "renderings shared by several declarations"
                      "left out of the string-keyed indexes:" (pr-str (take 20 (sort ambiguous)))))
            present? (fn [s] (contains? by-rendering s))
            decl-order (filterv by-rendering (map str decl-names))
            by-rendering-resolver (fn [& opts]
                                    (let [r (apply storage/branch-resolver sm branch opts)]
                                      (fn [s] (some-> (get by-rendering s) r))))
            ;; 2. attrs: filter the corpus to this store's names once, persist the tuples
            all-attr-tuples (when attrs (attrs/read-attr-file attrs))
            attr-tuples (when attrs
                          (let [kept (filterv (fn [[_ n _ _]] (present? n)) all-attr-tuples)]
                            (log! lw "  attrs:" (count kept) "of" (count all-attr-tuples) "kept")
                            kept))
            ;; Lean SimpTheorem.post/Origin.decl … inv: only the replayed forward post @[simp]
            ;; rules are keyed into :simp-keys/:simp-trie (format and :key-encoding unchanged).
            ;; Pre-phase and inverse origins — and forward rules a later `←` erased — stay in
            ;; the :attrs tuples and are served eagerly (ansatz.simp-index/eager-origins).
            simp-origin-tuples (filterv #(= 5 (count %)) attr-tuples)
            ;; A csimp row names the REPLACED function (scripts/dump_attrs.lean emits
            ;; `fromDeclName`), not a theorem, and on its own registers no simp rule (Lean's simp
            ;; reads its own extension; CSimpAttr is the compiler's). So it is not keyed: a fresh
            ;; import drops the key a proof-valued source used to get.
            simp-names (attrs/forward-simp-names attr-tuples)
            _ (when attr-tuples (storage/write-derived! kstore branch :attrs attr-tuples))
            ;; 3. instances: Lean's TSV registry, else the bundled Init registry
            inst-index (annotated-instances sm branch
                                            (if (and instances (.exists (io/file instances)))
                                              ;; names resolve through the same unambiguous
                                              ;; rendering map as every other derived index
                                              (instance/load-instance-tsv instances {:name-of by-rendering})
                                              (instance/load-bundled-instances {:present? present?
                                                                                :name-of by-rendering}))
                                            (min 4 parallelism))
            _ (storage/write-derived! kstore branch :instances inst-index)
            _ (log! lw "  instances:" (count inst-index) "classes")
            ;; 4. matchers: the bundled Init corpus, intersected
            matcher-source (bundle/with-verified
                             (fn [manifest]
                               {:rows (into {} (filter (fn [[n _]] (present? n))) (matchers/bundled-matchers))
                                :provenance {:source :bundled-by-name :cohort (:artifact/cohort manifest)
                                             :resource "ansatz/init-matchers.ndjson.gz"
                                             :provenance/status :legacy-inventory
                                             :producer-status :unrecorded}}))
            matcher-map (:rows matcher-source)
            _ (storage/write-derived! kstore branch :matchers matcher-map)
            _ (log! lw "  matchers:" (count matcher-map))
            ;; 5. recall keys: every useful declaration's conclusion, in parallel
            t-recall (System/nanoTime)
            recall-entries (parallel-keying decl-order parallelism
                                            #(by-rendering-resolver :value-policy :defs-only)
                                            (fn [resolve-fn names] (recall/decl-keys names resolve-fn)))
            _ (storage/write-derived! kstore branch :recall-keys (ke/entries-artifact recall-entries))
            _ (log! lw "  recall keys:" (count recall-entries) "in" (elapsed-s t-recall) "s")
            ;; 6. simp keys + the trie over them (lemma rfl-flags read the PROOF: keep values)
            t-simp (System/nanoTime)
            simp-entries (simp-index-pass! sm kstore branch by-rendering-resolver by-rendering simp-names parallelism)
            _ (log! lw "  simp keys:" (count simp-entries) "for" (count simp-names) "lemmas in" (elapsed-s t-simp) "s")
            ;; 7. facts: kind/universes/binders/head + MENTIONS (statement) + DEPENDS-ON (value),
            ;;    by a raw walk of the expression records — no Expr objects (ansatz.export.facts);
            ;;    streamed to the store chunk by chunk
            t-facts (System/nanoTime)
            facts-stats (facts-pass! sm kstore branch (mapv by-rendering decl-order) parallelism (fn [& a] (apply log! lw a)))
            _ (log! lw "  facts:" (:facts facts-stats) "declarations," (:mentions facts-stats) "mentions,"
                    (:depends-on facts-stats) "dependencies in" (elapsed-s t-facts) "s")
            ;; the module/doc dump (scripts/dump_modules.lean), when given
            module-facts (when modules (facts/read-modules-file modules))
            _ (when modules (log! lw "  modules:" (count module-facts) "declarations with module/doc"))
            ;; 8. the catalogue, when datahike is on the classpath
            catalogue (try (let [build! (requiring-resolve 'ansatz.catalogue/build!)]
                             (storage/flush-writes! (:storage sm))
                             (let [r (build! store-path {:branch branch
                                                         :recall-keys (ke/entries-artifact recall-entries)
                                                         :simp-keys (si/key-entries-artifact simp-entries)
                                                         :store-map sm            ; facts read lazily from its chunks
                                                         :modules module-facts
                                                         :attrs attr-tuples
                                                         :instances inst-index
                                                         :log (fn [& args] (apply log! lw args))})]
                               (log! lw "  catalogue:" (pr-str r))
                               r))
                           (catch java.io.FileNotFoundException _
                             (log! lw "  catalogue: skipped (ansatz.catalogue not on the classpath)")
                             nil))
            ;; 9. inputs kept alongside, then the manifest LAST
            inputs (vec (keep #(copy-input! % (io/file store-path "inputs")) [attrs instances modules]))
            manifest {:store/format store/write-format
                      :ansatz/version (or (System/getProperty "ansatz.version") "dev")
                      :branch branch
                      :created (java.util.Date.)
                      :provenance provenance
                      ;; Record this legacy fallback instead of implying it was
                      ;; dumped from the library/toolchain CI producer above.
                      :derived-provenance {:matchers (:provenance matcher-source)}
                      :inputs inputs
                      :artifacts {:declarations (:env-count branch-meta)
                                  :expressions (:exprs-count branch-meta)
                                  :names (:names-count branch-meta)
                                  :levels (:levels-count branch-meta)
                                  :attrs (count attr-tuples)
                                  :instances (count inst-index)
                                  :matchers (count matcher-map)
                                  :recall-keys (count recall-entries)
                                  :simp-keys (count simp-entries)
                                  ;; Lean's post/inv fields: whether the dump carried them, and
                                  ;; how many pre-phase / inverse simp tuples were kept.
                                  :simp-origins {:source (if (:simp-origin-fields? (meta all-attr-tuples))
                                                           :dump-fields :absent)
                                                 :pre (count (filter #(false? (:post (nth % 4))) simp-origin-tuples))
                                                 :inv (count (filter #(true? (:inv (nth % 4))) simp-origin-tuples))}
                                  :facts (:facts facts-stats)
                                  :modules (count module-facts)
                                  :catalogue (boolean catalogue)}
                      :elapsed-s (elapsed-s t0)}]
        (storage/close-store sm)
        (store/write-manifest! store-path manifest)
        (log! lw "import! DONE in" (elapsed-s t0) "s")
        manifest)
      (finally (.close lw)))))

(defn rebuild-instances!
  "Replace an existing store's derived `:instances` blob from a
   scripts/dump_instances.lean TSV (module order, real priorities), with every instance's
   discrimination-tree keys and synthesis order computed from the store's environment. Leaves
   the blobs alone; keeps the TSV under <store>/inputs/ (passing that copy itself is fine).
   Returns the class count."
  [store-path tsv & {:keys [branch parallelism] :or {branch "main" parallelism 2}}]
  (store/check-format! store-path)
  (let [sm (storage/open-store store-path {:sync-blob? false})
        {:keys [by-rendering]} (storage/rendering-index (storage/load-decl-order-names sm branch))
        idx (annotated-instances sm branch (instance/load-instance-tsv tsv {:name-of by-rendering}) parallelism)]
    (storage/write-derived! (:store sm) branch :instances idx)
    (copy-input! tsv (io/file store-path "inputs"))
    (count idx)))

(defn rebuild-simp-index!
  "Recompute an existing store's derived `:simp-keys` and `:simp-trie` from its own `:attrs`
   tuples, keyed as a session queries them (keying-env). Leaves the blobs alone. Returns the
   entry count."
  [store-path & {:keys [branch parallelism] :or {branch "main" parallelism 2}}]
  (store/check-format! store-path)
  (let [sm (storage/open-store store-path {:sync-blob? false})
        {:keys [by-rendering]} (storage/rendering-index (storage/load-decl-order-names sm branch))
        resolver (fn [& opts]
                   (let [r (apply storage/branch-resolver sm branch opts)]
                     (fn [s] (some-> (get by-rendering s) r))))
        simp-names (attrs/forward-simp-names (storage/read-derived (:store sm) branch :attrs))]
    (count (simp-index-pass! sm (:store sm) branch resolver by-rendering simp-names parallelism))))

(defn rebuild-catalogue!
  "Recompute the FACTS (ansatz.export.facts) and the catalogue of an existing format-1 store,
   optionally with a module/doc dump — for a store imported before facts existed, or a new
   dump. Leaves the blobs alone. Returns the catalogue counts."
  [store-path {:keys [branch modules parallelism log-file refacts? reuse-dump?]
               :or {branch "main" parallelism (.availableProcessors (Runtime/getRuntime))}}]
  (store/check-format! store-path)
  (let [t0 (System/nanoTime)
        lw (java.io.FileWriter. ^String (or log-file (str store-path "/rebuild-catalogue.log")) false)
        sm (storage/open-store store-path {:sync-blob? false})
        kstore (:store sm)]
    (try
      (let [decl-order (storage/load-decl-order sm branch)
            ;; facts persisted by an earlier run are reused (`:refacts? true` recomputes)
            facts-stats (if (and (storage/read-derived kstore branch :facts-chunks) (not refacts?))
                          (let [n (reduce + (map #(count (storage/read-derived kstore branch [:facts %]))
                                                 (range (storage/read-derived kstore branch :facts-chunks))))]
                            (log! lw "  facts: reusing the store's" n)
                            {:facts n})
                          (facts-pass! sm kstore branch
                                       ;; unambiguous renderings only, as at import
                                       (let [{:keys [by-rendering]} (storage/rendering-index
                                                                     (storage/load-decl-order-names sm branch))]
                                         (filterv #(by-rendering (str %)) (storage/load-decl-order-names sm branch)))
                                       parallelism (fn [& a] (apply log! lw a))))
            _ (log! lw "  facts:" (pr-str facts-stats) "in" (elapsed-s t0) "s")
            module-facts (when modules (facts/read-modules-file modules))
            _ (copy-input! modules (io/file store-path "inputs"))
            build! (requiring-resolve 'ansatz.catalogue/build!)
            r (build! store-path {:branch branch
                                  :recall-keys (storage/read-derived kstore branch :recall-keys)
                                  :simp-keys (storage/read-derived kstore branch :simp-keys)
                                  :store-map sm
                                  :reuse-dump? reuse-dump?
                                  :modules module-facts
                                  :attrs (storage/read-derived kstore branch :attrs)
                                  :instances (storage/read-derived kstore branch :instances)
                                  :log (fn [& args] (apply log! lw args))})]
        (storage/close-store sm)
        (store/write-manifest! store-path
                               (-> (store/read-manifest store-path)
                                   (assoc-in [:artifacts :facts] (:facts facts-stats))
                                   (assoc-in [:artifacts :modules] (count module-facts))
                                   (assoc-in [:artifacts :catalogue] true)))
        (log! lw "rebuild-catalogue! DONE in" (elapsed-s t0) "s" (pr-str r))
        r)
      (finally (.close lw)))))

(defn -main
  "clj -M -m ansatz.import <store-path> <ndjson> [branch] [attrs] [instances] [modules] [k=v provenance...]
   (`-` for an absent optional file)"
  [& [store-path ndjson branch attrs instances modules & kvs]]
  (when-not (and store-path ndjson)
    (println "usage: ansatz.import <store-path> <ndjson> [branch] [attrs] [instances] [modules] [key=value ...]")
    (System/exit 2))
  (let [prov (into {} (map (fn [kv] (let [[k v] (str/split kv #"=" 2)] [(keyword k) v])) kvs))]
    (prn (import! store-path {:ndjson ndjson :branch (or branch "main")
                              :attrs (when (and attrs (not= attrs "-")) attrs)
                              :instances (when (and instances (not= instances "-")) instances)
                              :modules (when (and modules (not= modules "-")) modules)
                              :provenance prov}))
    (shutdown-agents)))
