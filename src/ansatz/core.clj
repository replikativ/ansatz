;; Verified Clojure programming via Ansatz.
;;
;; Write Clojure functions with Ansatz types. Prove properties. Run at native speed.
;;
;; (ansatz/init! "path/to/store" "branch")
;; (ansatz/defn ^Nat double [^Nat n] (+ n n))
;; (ansatz/theorem add-zero [n Nat] (= Nat (+ n 0) n) (simp Nat.add_zero))
;; (double 21)  ;; => 42, native speed

(ns ansatz.core
  "Verified Clojure — write proven programs using Ansatz types and tactics."
  (:refer-clojure :exclude [defn class])
  (:require [ansatz.bundle :as bundle]
            [ansatz.proof-cache :as proof-cache]
            [ansatz.artifact-profile :as artifact-profile]
            [ansatz.discr-key-encoding :as key-encoding]
            [clojure.java.io]
            [clojure.string]
            [clojure.walk :as walk]
            [ansatz.kernel.expr :as e]
            [ansatz.kernel.env :as env]
            [ansatz.meta.rec-ext :as rec-ext]
            [ansatz.meta.structure :as meta-structure]
            [ansatz.eqns :as eqns]
            [ansatz.kernel.name :as name]
            [ansatz.kernel.level :as lvl]
            [ansatz.kernel.tc :as tc]
            [ansatz.kernel.reduce :as red]
            [ansatz.meta :as meta]
            [ansatz.tactic.basic :as basic]
            [ansatz.tactic.proof :as proof]
            [ansatz.tactic.extract :as extract]
            [ansatz.tactic.simp :as simp]
            [ansatz.tactic.omega :as omega]
            [ansatz.tactic.ac :as ac]
            [ansatz.export.parser :as parser]
            [ansatz.export.replay :as replay]
            [ansatz.tactic.instance :as instance]
            [ansatz.inductive :as inductive]
            [ansatz.elab.structural :as structural]
            [ansatz.elab.structural-eqns :as structural-eqns]
            [ansatz.elab.eqns :as elab-eqns]
            [ansatz.elab.structural-smart-unfolding :as sunfold]
            [ansatz.surface.ingest :as ingest]
            [ansatz.meta.constructions.injective :as injective]
            [ansatz.surface.elaborate :as elab]
            [ansatz.surface.clj-obligations :as obligations]
            [ansatz.surface.diagnostics :as diagnostics]
            [ansatz.codegen :as codegen]
            [ansatz.codegen.decl :as decl]
            [ansatz.codegen.value :as value]
            [ansatz.surface.list-literal :as list-literal]
            [ansatz.wf :as wf]
            [ansatz.attrs :as attrs]
            [ansatz.matchers :as matchers]
            [ansatz.surface.match :as surface-match]
            [ansatz.state :as state]
            [ansatz.config :as config])
  (:import [ansatz.kernel ConstantInfo Env]))

;; ============================================================
;; State
;; ============================================================

;; The DSL/elaboration verbosity flag (a/*verbose*, bound by wandler/tests). Stays interned in core
;; so the qualified handle resolves; ansatz.wf reads it dynamically via requiring-resolve.
(def ^:dynamic *verbose* true)

;; ============================================================
;; ProofContext — persistent value for proof/elaboration state
;; ============================================================
;; Lean 4 uses mutable refs to persistent data structures with save/restore.
;; We use a Clojure record (persistent value) held in a global atom for
;; REPL convenience. Tests and programmatic use can create isolated contexts.

(defrecord ProofContext [env instance-index synth-cache])

(clojure.core/defn make-context
  "Create a fresh ProofContext from an env and instance index."
  [env instance-index]
  (->ProofContext env instance-index (atom {})))

(clojure.core/defn fork-context
  "Fork a ProofContext for isolation. Creates a new env copy (via Env.fork)
   and fresh synth-cache. Instance index is shared (read-only)."
  [^ProofContext ctx]
  (assoc ctx :env (env/fork (:env ctx)) :synth-cache (atom {})))

;; Global atoms — REPL convenience wrappers around ProofContext. The atoms live in the
;; dependency-free ansatz.state leaf (so extracted namespaces — codegen, wf — read/mutate the
;; live env without a core↔X cycle); re-exported here as the SAME atoms (a/ansatz-env is the
;; wandler-facing handle, swapped/reset by the runtime).
(def ansatz-env state/ansatz-env)
(def ansatz-instance-index state/ansatz-instance-index)
(def ansatz-discr-trie state/ansatz-discr-trie)

;; Extensible registries — declared early so the elaboration/codegen layers can reference them.
;; Lean 4 equivalents: @[tactic], @[simproc], elab_rules
(defonce ^{:doc "Open tactic registry. Maps symbol → (fn [ps args] → ps')."} tactic-registry (atom {}))
(defonce ^{:doc "Persistent simproc registry. Vector of (fn [st expr] → result|nil)."} simproc-registry (atom []))
;; Arity + codegen registries live in ansatz.surface.ingest (the shared leaf that breaks the
;; core↔codegen cycle); ansatz->clj (now in ansatz.codegen) reads them there. Re-exported here —
;; SAME atoms; a/arity-registry / a/codegen-registry keep resolving (wandler swaps a/codegen-registry).
(def arity-registry ingest/arity-registry)
;; Structure registry — maps type-name → {:fields [field-name ...], :ctor-sym symbol}
;; Used by ansatz->clj to compile constructors to defrecord and projections to keyword access.
;; Re-exported from ansatz.surface.ingest (the shared low-level ns that breaks the
;; core↔elaborate dependency cycle). Same atom — registration and projection agree.
(def structure-registry ingest/structure-registry)

;; ── Runtime seams (filled additively by wandler) ────────────────────────────────────────────────
;; ansatz.core is the DSL: it elaborates surface Clojure to kernel terms, kernel-checks them, and
;; codegens the base (Nat/Int/inductive/record) fragment. A runtime layer (wandler) plugs in a
;; certified OPTIMIZER and the COLLECTION/relational codegen through these seams — without ansatz
;; depending on it, and leaving ansatz-alone a/defn fully runnable.
;; SEAM — optimizer: nil, or (fn [env term] → term') where term' is kernel-EQUAL to term (the hook
;; certifies optimized ≡ original itself). define-verified runs it on the elaborated body just before
;; codegen; the ORIGINAL term stays in the env (the proven definition).
(defonce ^{:doc "Optimizer hook for the runtime. nil or (fn [env name term] → term')."} optimize-hook (atom nil))
;; SEAM — codegen: head-constant Name-string → (fn [env expr names] → clj-form). ansatz->clj consults
;; it for application heads it does not lower natively (e.g. List.map → wandler's amapl). Base kernel
;; codegen stays in ansatz; the runtime adds collection/relational lowering additively.
;; The atom lives in ansatz.surface.ingest (shared leaf); re-exported here as the named seam.
(def codegen-registry ingest/codegen-registry)

;; ── Incremental Clojure ingestion ───────────────────────────────────────────────────────────────
;; The elaborator macroexpand-1's ANY clojure.core (or user) macro on the way in — so all the
;; binding/threading/sugar reaches the kernel as core forms (let*/fn*/if/application) without a case
;; per macro — EXCEPT a small exclusion set: forms ansatz handles with a dedicated typed elaborator
;; that beats the macro's expansion. The set and the reason for each member are documented on
;; `ansatz.surface.ingest/no-expand-macros` (today `cond`, `and`, `or` and the nil-check binders
;; `if-some`, `when-some`, `if-let`, `when-let`). (`=>` is the type arrow;
;; `->` threads as in Clojure.)
;; Soundness does NOT depend on this set: the kernel type-checks every resulting term, so a macro
;; that expands to a non-CIC form simply fails to elaborate (an honest error) — it can never produce
;; an unsound definition. The set only keeps OUR handlers winning and errors clean.
;; Re-exported from ansatz.surface.ingest (shared, breaks the core↔elaborate cycle).
(def no-expand-macros ingest/no-expand-macros)
(def expand-macro? ingest/expand-macro?)

(declare init!* init!-bundled-medium!)

(clojure.core/defn init!
  "Load an Ansatz environment and build the instance index.

   0-arity `(init!)` — ZERO-SETUP: load the bundled MEDIUM Init tier (7,262 Lean 4.36.0
   `Init` declarations) straight from the jar, in TRUST mode. Enough for ordinary
   verified `defn`/`theorem` over Nat/List/Bool with no store to build. Also via
   the name \"medium\".

   1-arity `(init! \"init\"|\"mathlib\"|…)` — a store NAME resolved via ansatz.store:
   the durable data-root ($ANSATZ_STORE_DIR → $XDG_DATA_HOME/ansatz/stores →
   ~/.local/share/ansatz/stores) first, then the legacy /var/tmp/ansatz-<name>. This loads the
   prepared store without rechecking every declaration. An absent store is downloaded
   only when a compatible import is published in the index (ansatz.store.fetch; `ANSATZ_OFFLINE=1`
   refuses, and it never falls back to the bundled medium tier).

   2-arity `(init! store-path branch)` — load from an explicit store path."
  ([] (init!-bundled-medium!))
  ([store-name]
   (if (contains? #{"medium" "init-medium"} (name store-name))
     (init!-bundled-medium!)
     ;; A named store that is not here is FETCHED: the published import for the store format
     ;; this build reads (ansatz.store.fetch), so depending on ansatz is enough to use Mathlib.
     ;; Building it locally (./scripts/setup-<name>.sh) and ANSATZ_OFFLINE=1 both still work.
     (let [path (or ((requiring-resolve 'ansatz.store/resolve-existing) store-name)
                    ((requiring-resolve 'ansatz.store.fetch/fetch!) store-name))]
       (init! path (name store-name)))))
  ([store-path branch]
   (init!* store-path branch)))

(clojure.core/defn- prepare-proof-session
  "Prepare all derived Env state before changing any session globals."
  [base store attr-present? derived]
  (let [present? (or attr-present? (fn [n] (some? (env/lookup base (name/from-string n)))))
        tuples (if derived (:attrs derived) (attrs/bundled-attrs))
        [loaded _] (attrs/import-attr-tuples base tuples
                                             {:present? (if derived (constantly true) present?)})
        matcher-map (if derived (or (:matchers derived) {})
                        (into {} (filter (fn [[n _]] (present? n))) (matchers/bundled-matchers)))
        loaded (matchers/install loaded matcher-map)
        ;; an attribute corpus exported before reducibility statuses were (a store imported
        ;; before #408, an export loaded without its attributes): see meta/legacy-reducibility?
        loaded (cond-> loaded
                 (not-any? #(= "reducibility" (first %)) tuples)
                 (env/with-extension :reducibility-legacy true))
        ;; LEGACY: an attribute corpus exported before `unification-hint` rows (a store imported
        ;; before them) has none of Lean's unification hints; Init's is entered from code
        ;; (meta/with-legacy-init-hint). Otherwise the hints are the corpus's, as in Lean.
        loaded (cond-> loaded
                 (not-any? #(= "unification-hint" (first %)) tuples)
                 meta/with-legacy-init-hint)
        ;; LEGACY: a corpus without any `simp` row (an export loaded without its attributes) has
        ;; no default simp set; simp falls back to a hand-picked one, marked :simp-attrs-legacy
        ;; (ansatz.tactic.simp/default-core-lemmas). Otherwise the default set is the corpus's.
        loaded (cond-> loaded
                 (not-any? #(= "simp" (first %)) tuples)
                 (env/with-extension :simp-attrs-legacy true))
        ;; LEGACY: a corpus without `default-instance` rows (Lean defaultInstanceExtension; a
        ;; store imported before them) gets Lean 4.33.1 Init's table from code, marked
        ;; :default-instances-legacy. Otherwise the rows filled :default-instances, as in Lean.
        loaded (cond-> loaded
                 (not-any? #(= "default-instance" (first %)) tuples)
                 ((requiring-resolve 'ansatz.tactic.default-instance/with-legacy-table)))
        bundled (when-not derived
                  ((requiring-resolve 'ansatz.tactic.instance/load-bundled-instances) {:present? present?}))
        index (if derived
                (or (:instances derived)
                    (throw (ex-info
                            (str "Tactic error: no instance registry"
                                 (when store
                                   (str " for store " (pr-str (:store-path store))
                                        " (branch " (pr-str (:branch store)) "). Re-import the store"
                                        " or rebuild its registry with (ansatz.import/rebuild-instances! "
                                        (pr-str (:store-path store)) " \"instances.tsv\" :branch "
                                        (pr-str (:branch store)) ").")))
                            (merge {:kind :tactic-error}
                                   (select-keys store [:store-path :branch])))))
                bundled)
        loaded (env/with-extension loaded :instances index)
        ;; Lean Class.lean:classExtension. Exported @[class] rows include classes
        ;; without instances; instance-registry class keys also identify classes
        ;; in older companions. Both are metadata, independent of name spelling.
        loaded (env/with-extension loaded :classes
                 (into (env/get-extension loaded :classes #{})
                       (map name/->string) (keys index)))
        loaded (if (and store (:simp-trie derived))
                 ((requiring-resolve 'ansatz.simp-index/with-captured-index)
                  loaded (select-keys store [:store-path :branch]) (:simp-trie derived))
                 ((requiring-resolve 'ansatz.simp-index/with-index-source) loaded nil))]
    (map->ProofContext
     {:env loaded :instance-index index :store store :recall-store-path (:store-path store)
      :synth-cache (atom {}) :discr-trie nil :simp-trie nil
      :instance-caches {} :simp-index-caches nil :simp-caches {:env nil :entries {}}})))

(clojure.core/defn with-bundled-metadata
  "`base` (a replayed bundled Init tier, no store) with the Lean metadata a `load-init!` session
   installs (prepare-proof-session): the bundled attributes (simp, reducibility, classes, …), the
   matchers and the instance registry, each intersected with the declarations present. A Lean
   environment always carries the attributes of what it imports; an environment without them
   reads every definition as semireducible and no instance as instance-reducible."
  [base]
  (:env (prepare-proof-session base nil nil nil)))

(clojure.core/defn- setup-env!
  "Prepare Env extensions and indexes before serialized session activation.
   Store resources stay borrowed. This lock serializes session switching, not
   arbitrary concurrent definition macros or unlocked global readers."
  ([base] (setup-env! base nil nil nil))
  ([base store attr-present? derived]
   (let [install
         (fn []
           (locking state/session-lock
             (let [prepared (prepare-proof-session base store attr-present? derived)
                   activate! (requiring-resolve 'ansatz.session/activate!)]
               ;; Activation validates the complete session before mutation and
               ;; restores prior globals/caches if installation fails.
               (activate! prepared)
               (when *verbose*
                 (println "Ansatz:" (.size ^ansatz.kernel.Env (:env prepared)) "declarations loaded,"
                          (count (:instance-index prepared)) "classes indexed"
                          (when (:recall-keys derived) ", recall keys")
                          (when (:simp-trie derived) ", simp index"))))))]
     (if derived (install)
         (bundle/with-verified (fn [_] (bundle/assert-consumable!) (install)))))))

(clojure.core/defn- init!*
  [store-path branch]
  ;; The store layer (ansatz.export.storage -> konserve -> core.async) is resolved HERE, not
  ;; required by this namespace: loading it from source costs ~16 s, and the zero-config
  ;; path (`load-init!`, the bundled Init tier) never needs it. Only a store-backed `init!`
  ;; pays for it, once.
  (let [manifest ((requiring-resolve 'ansatz.store/check-compatible!) store-path {:branch branch})
        profile (artifact-profile/prepared-store manifest)
        open-store (requiring-resolve 'ansatz.export.storage/open-store)
        load-env (requiring-resolve 'ansatz.export.storage/load-env)
        read-derived (requiring-resolve 'ansatz.export.storage/read-derived)
        sm (open-store store-path)
        kstore (:store sm)
        derived (into {} (map (fn [k] [k (read-derived kstore branch k)]))
                      [:attrs :instances :matchers])
        ;; Retain the immutable simp trie already read here, rather than probing
        ;; it and later reading a potentially changed branch's derived index.
        derived (assoc derived
                       :recall-keys (some? (when-let [artifact (read-derived kstore branch :recall-keys)]
                                             (key-encoding/entries artifact)))
                       :simp-trie (read-derived kstore branch :simp-trie))
        ;; A proving session never reads a theorem's body (theorems are opaque to the
        ;; kernel, lean4#12973), so skip resolving them: :defs-only. Bodies of @[simp]
        ;; theorems are kept for simp's rfl-flag derivation.
        keep (into #{} (comp (filter (fn [[k _ _ _]] (contains? #{"simp" "csimp"} k)))
                             (map (fn [[_ n _ _]] (ansatz.kernel.name/from-string n))))
                   (:attrs derived))
        ^Env base (load-env sm branch :value-policy :defs-only :keep-value? keep)
        env (env/with-extension (.withTrustedPrimitiveBindings base) artifact-profile/extension-key profile)]
    (setup-env! env {:store-map sm :store-path store-path :branch branch} nil derived)))

(def ^:private bundled-medium-resource "ansatz/init-medium.ndjson.gz")

(clojure.core/defn- bundled-medium-env
  "Replay the captured bundled bytes with the requested kernel admission mode."
  [verify?]
  ;; Parse line by line from the decompressing stream: the export (~38 MB of NDJSON for Lean
  ;; v4.36.0) never exists as one String.
  (let [payload (bundle/verified-bytes bundled-medium-resource)]
    (parser/with-parser-state
      (with-open [in (java.util.zip.GZIPInputStream. (java.io.ByteArrayInputStream. payload))]
        (parser/parse-ndjson-file in))
      (fn [{:keys [decls]}]
        (case verify?
          true (:env (replay/replay decls :stop-on-error? true))
          :cached (:env (replay/replay decls :verify? false :stop-on-error? true))
          false (let [^Env loaded (:env (replay/replay-from-env (Env/trustedPrimitiveBootstrap) decls
                                                                :verify? false :stop-on-error? true))]
                  (.withTrustedPrimitiveBindings loaded)))))))

(clojure.core/defn- activate-bundled-medium! [verify? verification-cache]
  ;; Lean v4.33.1 Environment.lean importModulesCore deduplicates module identities;
  ;; importModules/finalizeImport build a fresh base. Retaining an already activated
  ;; base here is the interactive API adaptation, not additive module importing.
  (bundle/with-verified
    (fn [manifest]
      (bundle/assert-consumable!)
      (locking state/session-lock
        (let [active? (and @ansatz-env
                           (= manifest (env/get-extension @ansatz-env :bundled-artifacts)))
              fresh (cond
                      (and verify? verification-cache)
                      (let [sha256 (some #(when (= bundled-medium-resource (:resource %)) (:sha256 %))
                                         (:resources manifest))]
                        ((requiring-resolve 'ansatz.verification-cache/replay-bundle!)
                         verification-cache sha256 #(bundled-medium-env true)
                         #(when-not active? (bundled-medium-env :cached))))

                      verify? (bundled-medium-env true)
                      (not active?) (bundled-medium-env false))]
          ;; Verification of an active base is isolated from the interactive session.
          (when-not active?
            (setup-env! (-> fresh
                            (env/with-extension :bundled-artifacts manifest)
                            (env/with-extension artifact-profile/extension-key
                              (artifact-profile/bundled manifest verify?)))))
          @ansatz-env)))))

(clojure.core/defn- init!-bundled-medium! []
  (activate-bundled-medium! false nil)
  (println (str "Ansatz: loaded the bundled medium Init tier ("
                (.size ^ansatz.kernel.Env @ansatz-env) " declarations).\n"
                "  For the full Init or Mathlib, build a durable store and call "
                "(init! \"init\") / (init! \"mathlib\")."))
  :medium)

(clojure.core/defn load-init!
  "Activate bundled Init after integrity and consumer preflight. The same full
   manifest on the active immutable Env preserves that Env and the entire session.
   A different base replaces the session. TRUST replay is the default.
   `:verify? true` checks the bundle in isolation, stopping on error. Supply
   `:verification-cache` with a trusted local directory to reuse an earlier
   successful check of the same bytes and rules. An existing session retains
   its original admission profile."
  [& {:keys [verify? verification-cache] :or {verify? false}}]
  (let [loaded (activate-bundled-medium! verify? verification-cache)]
    (when *verbose* (println "Ansatz: Init loaded —" (.size ^ansatz.kernel.Env loaded) "declarations"))
    loaded))

(clojure.core/defn load-export!
  "Load a lean4export NDJSON file (one library's export, e.g. a dependency closure) as the
   session environment, without building a store. By default every declaration is re-checked
   by the kernel from an empty env (`:verify? false` admits them in TRUST mode instead) and an
   export that does not check throws. Optional companions from the same Lean environment:
   `:instances` — the scripts/dump_instances.lean TSV (else the bundled Init registry),
   `:attrs` — the scripts/dump_attrs.lean corpus (@[simp]/@[csimp]/@[extern]); both are
   restricted to the declarations the export contains. With verification enabled,
   `:verification-cache` can name a trusted local directory for successful checks
   of reopenable files. Returns {:declarations :elapsed-ms}."
  [ndjson & {:keys [instances attrs verify? verification-cache] :or {verify? true}}]
  (let [t0 (System/currentTimeMillis)
        {:keys [env stats error-names meta]}
        (cond
          (and verify? verification-cache)
          ((requiring-resolve 'ansatz.verification-cache/replay-export!) verification-cache ndjson)

          verify? (replay/replay-file-streaming ndjson)

          :else
          (parser/with-parser-state
            (parser/parse-ndjson-file ndjson)
            (fn [parsed] (replay/replay (:decls parsed) :verify? false))))]
    (when (pos? (:errors stats))
      (throw (ex-info (str "export does not check: " (:errors stats) " declarations failed")
                      {:ndjson ndjson :stats stats :failed (vec (take 50 error-names))})))
    (let [present? (fn [n] (some? (env/lookup env (name/from-string n))))
          derived {:attrs (when attrs
                            (filterv (fn [[_ n _ _]] (present? n)) (attrs/read-attr-file attrs)))
                   :instances (if instances
                                (instance/parse-instance-tsv
                                 (clojure.string/split-lines (slurp instances)) present?)
                                (instance/load-bundled-instances {:present? present?}))
                   :matchers (into {} (filter (fn [[n _]] (present? n))) (matchers/bundled-matchers))}]
      (setup-env! (env/with-extension env artifact-profile/extension-key
                    (artifact-profile/external-export meta verify?
                                                      {:attrs {:source (if attrs :explicit-input :absent) :provenance/status :unrecorded}
                                                       :instances {:source (if instances :explicit-input :bundled) :provenance/status :unrecorded}
                                                       :matchers {:source :bundled-by-name :resource "ansatz/init-matchers.ndjson.gz"
                                                                  :provenance/status :unrecorded}})) nil present? derived)
      {:declarations (.size ^ansatz.kernel.Env @ansatz-env)
       :elapsed-ms (- (System/currentTimeMillis) t0)})))

(clojure.core/defn env [] (or @ansatz-env (throw (ex-info "Call (ansatz/init!) or (ansatz/load-init!) first" {}))))

(clojure.core/defn realize-const!
  "The declaration named `n` (a Name, string or symbol) in the session env, realizing a reserved
   equation name first, as Lean resolves a name in a command (realizeGlobalConstNoOverload, e.g.
   `#check @f.eq_1`): `f.eq_<i>`, `f.eq_def`, `f.eq_unfold`, a matcher's `m.eq_<i>`. nil when
   there is no such declaration."
  [n]
  (let [s (str n)]
    (or (env/lookup (env) (name/from-string s))
        (do (swap! ansatz-env #(or (:env (elab-eqns/realize-reserved-name* % s)) %))
            (env/lookup (env) (name/from-string s))))))
(clojure.core/defn instance-index
  "The session's instance table: the registry ON the session env (Lean's instance table is
   part of the environment, and `deriving`/`add-instance` extend it there), else what
   `setup-env!` installed globally."
  []
  (or (some-> @ansatz-env (env/get-extension :instances nil))
      @ansatz-instance-index
      {}))

(declare synth-cache)

;; Dynamic vars for elaboration context threading
(def ^:dynamic *current-lctx* nil)

(clojure.core/defn context
  "Get the current global ProofContext (built from global atoms)."
  []
  (->ProofContext (env) (instance-index) (atom @@(resolve 'ansatz.core/synth-cache))))

;; ============================================================
;; Instance resolution (name-based, works with PSS env)
;; ============================================================

(clojure.core/defn resolve-basic-instance
  "Resolve a basic typeclass instance like Add/Mul/Sub/Div for a given type.
   Tries naming conventions: inst{Class}{Type}, {Type}.inst{Class}, etc.
   Returns the Ansatz term for the instance, or nil."
  [env class-str type-name-str type-expr]
  (let [candidates [(str "inst" class-str type-name-str)           ;; instAddNat
                    (str type-name-str ".inst" class-str)          ;; Real.instAdd
                    (str "inst" class-str type-name-str type-name-str) ;; instAddNatNat
                    (str type-name-str ".inst" class-str type-name-str)] ;; Nat.instDivNat
        found (some (fn [n]
                      (when-let [ci (env/lookup env (name/from-string n))]
                        (let [lps (vec (.levelParams ^ConstantInfo ci))]
                          (if (empty? lps)
                            (e/const' (name/from-string n) [])
                            (e/app (e/const' (name/from-string n) (mapv (fn [_] lvl/zero) lps))
                                   type-expr)))))
                    candidates)]
    (or found
        ;; General superclass coercion: try ALL "{Super}.to{Class}" patterns.
        ;; Covers the entire Mathlib hierarchy without manual chains.
        (let [;; Common superclasses (covers algebraic + order + normed hierarchies)
              common-supers
              ["Field" "DivisionRing" "Ring" "CommRing" "Semiring" "CommSemiring"
               "GroupWithZero" "MonoidWithZero"
               "AddCommMonoid" "AddCommGroup" "AddMonoid" "AddGroup" "AddZeroClass"
               "CommMonoid" "CommGroup" "Monoid" "Group" "MulOneClass"
               "MulZeroOneClass" "MulZeroClass"
               "NonUnitalNonAssocSemiring" "NonAssocSemiring"
               "SubtractionMonoid" "SubtractionCommMonoid"
               "NormedField" "NormedCommRing" "NormedRing" "NonUnitalNormedRing"
               "NormedAddCommGroup" "SeminormedAddCommGroup"
               "NormedSpace" "NormedAlgebra" "RCLike"
               "OrderedSemiring" "StrictOrderedSemiring" "IsOrderedRing"
               "LinearOrderedField" "LinearOrderedSemiring"
               "PartialOrder" "Preorder" "LinearOrder"
               "Mul" "Add" "Sub" "Div" "Neg" "SMul"
               "Semigroup" "AddSemigroup" "AddCommMagma" "CommMagma"]
              ;; H-class wrappers: inst{HClass} takes (type, base-inst)
              h-class? (#{"HAdd" "HMul" "HSub" "HDiv" "HSMul" "HPow"} class-str)
              chains (when-not h-class?
                       (keep (fn [super]
                               (let [coercion (str super ".to" class-str)]
                                 (when (env/lookup env (name/from-string coercion))
                                   [super coercion])))
                             common-supers))]
          (or
            ;; H-class wrappers: inst{HClass} type base-inst
           (when h-class?
             (let [inst-name (str "inst" class-str)]
               (when (env/lookup env (name/from-string inst-name))
                 (let [base-class (subs class-str 1)
                       base-inst (resolve-basic-instance env base-class type-name-str type-expr)]
                   (when base-inst
                     (let [lps (vec (.levelParams ^ConstantInfo (env/lookup env (name/from-string inst-name))))]
                       (e/app* (e/const' (name/from-string inst-name)
                                         (mapv (fn [_] lvl/zero) lps))
                               type-expr base-inst)))))))
            ;; Super.toClass coercions
            ;; Walk the coercion's forall telescope, filling each param:
            ;; - Type params → type-expr
            ;; - Inst-implicit → synthesize
            ;; - Explicit (the super-class instance) → super-inst
           (some (fn [[super-class coercion-fn]]
                   (when-let [super-inst (resolve-basic-instance env super-class type-name-str type-expr)]
                     (let [^ConstantInfo ci (env/lookup env (name/from-string coercion-fn))
                           lps (vec (.levelParams ci))
                           ctype (if (seq lps)
                                   (e/instantiate-level-params (.type ci)
                                                               (zipmap lps (repeat lvl/zero)))
                                   (.type ci))]
                        ;; Walk foralls and fill each param
                       (loop [ty ctype
                              term (e/const' (name/from-string coercion-fn)
                                             (mapv (fn [_] lvl/zero) lps))
                              super-used? false]
                         (if-not (e/forall? ty)
                           term  ;; done
                           (let [binfo (e/forall-info ty)
                                 btype (e/forall-type ty)
                                 btype-whnf (try (let [st (tc/mk-tc-state env)]
                                                   (#'tc/cached-whnf st btype))
                                                 (catch Exception _ btype))]
                             (cond
                                ;; Type implicit → use type-expr
                               (and (#{:implicit :strict-implicit} binfo)
                                    (e/sort? btype-whnf))
                               (recur (e/instantiate1 (e/forall-body ty) type-expr)
                                      (e/app term type-expr) super-used?)

                                ;; Inst-implicit OR implicit class instance → synthesize
                               (or (= binfo :inst-implicit)
                                    ;; Implicit that looks like a class (non-Sort type)
                                   (and (#{:implicit :strict-implicit} binfo)
                                        (not (e/sort? btype-whnf))
                                        (e/const? (e/get-app-fn btype))))
                               (if-let [inst (let [synth-fn (requiring-resolve 'ansatz.tactic.instance/synthesize*)]
                                               (try (synth-fn (tc/mk-tc-state env) env (instance-index) btype 0)
                                                    (catch Exception _ nil)))]
                                 (recur (e/instantiate1 (e/forall-body ty) inst)
                                        (e/app term inst) super-used?)
                                 nil)  ;; can't synthesize → fail this chain

                                ;; Explicit → use super-inst (first explicit only)
                               (and (= binfo :default) (not super-used?))
                               (recur (e/instantiate1 (e/forall-body ty) super-inst)
                                      (e/app term super-inst) true)

                                ;; Other → can't fill
                               :else nil)))))))
                 chains))))))

;; ============================================================
;; Auto-elaboration: fill implicit + instance-implicit args
;; ============================================================

(defonce ^:private synth-cache (atom {}))

(clojure.core/defn- try-synthesize-instance
  "Try to synthesize an instance for the given type.
   Cached per goal-type. Uses instance index + synthesis engine,
   falling back to name-based resolution with derivation chains.
   Optional cache-atom overrides the global synth-cache (for ProofContext isolation)."
  ([env goal-type] (try-synthesize-instance env goal-type nil nil))
  ([env goal-type instance-idx] (try-synthesize-instance env goal-type instance-idx nil))
  ([env goal-type instance-idx cache-atom]
   (let [registry (instance/index-for env)
         instance-idx (or instance-idx registry)
         cache (or cache-atom synth-cache)
         ;; ENV-AWARE key: the global synth-cache is `defonce` and survives manual `(reset! ansatz-env …)`
         ;; (only `init!` clears it). Keying by goal-type ALONE meant a `::miss` cached against a SMALLER
         ;; env (e.g. init-medium, which couldn't synthesize an instance) was wrongly reused by a LARGER
         ;; env (init-full, which can) — a deterministic cross-test/proof poison. Include the env identity
         ;; (Env has no value-equality, so identity-hash is its identity; an int, so we don't retain the
         ;; env → no leak). Within one env (one proof) the cache still memoizes.
         ckey [(System/identityHashCode env) goal-type]]
     (if-let [cached (find @cache ckey)]
       (let [v (val cached)] (when-not (= v ::miss) v))
       (let [result (or
      ;; Try full synthesis engine with cached index
                     (try
                       (let [synth-fn (requiring-resolve 'ansatz.tactic.instance/synthesize*)
                             st (tc/mk-tc-state env)]
                         (synth-fn st env (or instance-idx (instance-index)) goal-type 0))
                       (catch Exception _ nil))
      ;; Fallback: name-based resolution with derivation chains
                     (let [[head args] (e/get-app-fn-args goal-type)]
                       (when (and (e/const? head) (seq args))
                         (let [class-name (name/->string (e/const-name head))
                               type-arg (first args)
                               [th _] (when type-arg (e/get-app-fn-args type-arg))
                               type-name (when (e/const? th) (name/->string (e/const-name th)))]
                           (when type-name
                             (resolve-basic-instance env class-name type-name type-arg))))))]
         (swap! cache assoc ckey (or result ::miss))
         result)))))

(clojure.core/defn get-arg-type
  "Get the type of a user argument. Handles bvars (via bvar-types),
   fvars (via *current-lctx*), and general expressions (via TC)."
  [env bvar-types arg]
  (or (when (and bvar-types (e/bvar? arg))
        (get bvar-types (e/bvar-idx arg)))
      (when (and *current-lctx* (e/fvar? arg))
        (:type (get *current-lctx* (e/fvar-id arg))))
      (try (tc/infer-type (tc/mk-tc-state env) arg) (catch Exception _ nil))))

(clojure.core/defn- match-type-args
  "First-order pattern matching of expected type against actual type.
   Solves mvar placeholders by matching constructor heads and arguments.
   Returns a map of mvar-id → value, or nil if matching fails.

   Example: expected = (List (mvar 1)), actual = (List Nat)
            → {1 Nat}"
  [expected actual]
  (cond
    ;; Mvar: solved!
    (e/mvar? expected) {(e/mvar-id expected) actual}
    ;; Both are apps: match head and args
    (and (e/app? expected) (e/app? actual))
    (let [[eh ea] (e/get-app-fn-args expected)
          [ah aa] (e/get-app-fn-args actual)]
      (when (= (count ea) (count aa))
        (let [head-match (match-type-args eh ah)]
          (reduce (fn [acc [e a]]
                    (if acc
                      (let [sub (match-type-args e a)]
                        (when sub (merge acc sub)))
                      nil))
                  (or head-match {})
                  (map vector ea aa)))))
    ;; Both are consts: match if same name
    (and (e/const? expected) (e/const? actual)
         (= (name/->string (e/const-name expected))
            (name/->string (e/const-name actual))))
    {}
    ;; Identical leaves
    (and (e/lit-nat? expected) (e/lit-nat? actual)
         (= (e/lit-nat-val expected) (e/lit-nat-val actual)))
    {}
    ;; Mismatch
    :else nil))

(clojure.core/defn- auto-elaborate
  "Auto-elaborate a function application by inserting implicit and
   instance-implicit arguments. Following Lean 4's App.lean:
   - {implicit} → create mvar placeholder, solve by unifying with explicit arg types
   - [inst-implicit] → synthesize via TC resolution
   - (explicit) → consume next user argument, unify to solve pending mvars
   bvar-types: optional map of bvar-idx → type for inferring types of bound vars."
  [env head-fn fn-type user-args & {:keys [bvar-types] :or {bvar-types nil}}]
  (let [;; First instantiate level params with zero (default heuristic)
        ^ConstantInfo ci (env/lookup env (e/const-name head-fn))
        lparams (when ci (vec (.levelParams ci)))
        level-subst (when (seq lparams) (zipmap lparams (repeat lvl/zero)))
        fn-type (if level-subst
                  (e/instantiate-level-params fn-type level-subst)
                  fn-type)
        next-mvar (atom 0)]
    (loop [f head-fn
           ftype fn-type
           args user-args
           ;; Track unsolved implicit mvars: [{:mvar-id :mvar-expr}]
           pending-implicits []]
      (if (e/forall? ftype)
        (let [binfo (e/forall-info ftype)
              btype (e/forall-type ftype)
              body (e/forall-body ftype)]
          (case binfo
            ;; Explicit parameter: consume next user arg.
            ;; Try to solve pending implicit mvars by unifying expected domain with arg type.
            :default
            (if (seq args)
              (let [arg (first args)
                    ;; If there are pending implicits, try to solve them
                    ;; by matching the expected domain (btype, which contains mvars)
                    ;; against the actual arg type.
                    arg-ty (when (seq pending-implicits)
                             (get-arg-type env bvar-types arg))
                    solutions (when arg-ty
                                (match-type-args btype arg-ty))
                    ;; Apply solutions: substitute solved mvars in f and ftype
                    [f ftype] (if (seq solutions)
                                (reduce (fn [[f ft] [mid val]]
                                          [(extract/replace-mvar f mid val)
                                           (extract/replace-mvar ft mid val)])
                                        [f (e/forall' "_" btype body :default)]
                                        solutions)
                                [f (e/forall' "_" btype body :default)])
                    ;; After substitution, re-extract btype and body
                    btype' (if (e/forall? ftype) (e/forall-type ftype) btype)
                    body' (if (e/forall? ftype) (e/forall-body ftype) body)]
                (recur (e/app f arg)
                       (e/instantiate1 body' arg)
                       (vec (rest args))
                       ;; Clear solved implicits
                       (if (seq solutions)
                         (vec (remove #(contains? solutions (:mvar-id %)) pending-implicits))
                         pending-implicits)))
              ;; No more args — partial application
              f)

            ;; Implicit: create mvar placeholder (Lean 4 style).
            ;; Will be solved later when we see the explicit arg.
            ;; Special case: if the implicit expects a type (Sort u) and the first
            ;; user arg IS a type, use it directly (common pattern: List.nil Nat).
            (:implicit :strict-implicit)
            (let [st (tc/mk-tc-state env)
                  btype-whnf (try (#'tc/cached-whnf st btype) (catch Exception _ btype))
                  ;; Check if first user arg directly fills this implicit
                  direct-fill
                  (when (and (e/sort? btype-whnf) (seq args))
                    (let [arg (first args)
                          arg-ty (get-arg-type env bvar-types arg)]
                      (when (and arg-ty (e/sort? arg-ty))
                        ;; arg IS a type → use directly as the implicit value
                        arg)))]
              (if direct-fill
                ;; Direct fill: consume the user arg for this implicit
                (recur (e/app f direct-fill)
                       (e/instantiate1 body direct-fill)
                       (vec (rest args))
                       pending-implicits)
                ;; Defer: create mvar, solve later
                (let [mid (swap! next-mvar inc)
                      mvar-expr (e/mvar mid)]
                  (recur (e/app f mvar-expr)
                         (e/instantiate1 body mvar-expr)
                         args
                         (conj pending-implicits {:mvar-id mid :mvar-expr mvar-expr :type btype})))))

            ;; Instance-implicit: synthesize via TC.
            ;; If the type contains unsolved mvars, defer until they're solved.
            :inst-implicit
            (let [inst (try-synthesize-instance env btype)]
              (if inst
                (recur (e/app f inst)
                       (e/instantiate1 body inst)
                       args
                       pending-implicits)
                ;; Can't synthesize — leave as placeholder
                (recur (e/app f btype)
                       (e/instantiate1 body btype)
                       args
                       pending-implicits)))))
        ;; Not a forall — apply remaining user args directly
        (reduce e/app f args)))))

;; ============================================================
;; Runtime helpers (the legacy bvar compiler that lived here was retired in P5)
;; ============================================================

(declare parse-params build-telescope-fvar)

(clojure.core/defn rt-sizeof
  "Runtime sizeOf mirroring the kernel sizeOf_spec equations: a Nat is its own size;
   a (runtime, seq-encoded) list is 1 (nil) plus, per element, 1 + its size."
  [v]
  (cond
    (integer? v) v
    (or (nil? v) (sequential? v)) (reduce (fn [acc e] (+' acc 1 (rt-sizeof e))) 1 v)
    :else 1))

;; Type context for outer-scope variables — used by match handler to
;; register fvars in the tc's local context. Maps symbol → Expr (type).
;; *scope-types* and *current-lctx* are defined at the top of the file.

  ;; ── The bvar-scoped legacy elaborator (sexp->ansatz, build-telescope, compile-let*,
;; cond->if, scope-bvar-types, infer-value-type) was retired in P5 of the elaborator
;; unification: ansatz.surface.elaborate (fvar/metavar, lean4-shaped) is the single
;; elaborator for bodies, signatures, measures, theorem statements and tactic arguments.

;; Codegen (nary-op, tagged-inductive?, builtin-app/value, ansatz->clj) lives in ansatz.codegen.
;; Re-export so internal call sites + a/ansatz->clj (the wandler-facing codegen entry) keep resolving.
(def ansatz->clj codegen/ansatz->clj)

;; ============================================================
;; Tactic runner
;; ============================================================

(declare run-tactic)

;; ============================================================
;; Extensible registries (Lean 4's @[tactic], @[simproc], elab_rules)
;; ============================================================

(clojure.core/defn register-tactic!
  "Register a custom tactic. The function receives (ps args) and must return a new proof state.

   Example:
     (a/register-tactic! 'my-tac
       (fn [ps args]
         (let [goal (ansatz.tactic.proof/current-goal ps)
               st   (ansatz.kernel.tc/mk-tc-state (a/env))]
           ;; Full access to kernel: tc/infer-type, tc/cached-whnf, tc/is-def-eq
           ;; Full access to proof state: proof/current-goal, proof/assign-mvar
           ...)))

   Then use in proofs:
     (a/theorem foo [...] prop (my-tac arg1 arg2))"
  [name f]
  (swap! tactic-registry assoc name f))

(clojure.core/defn register-elaborator!
  "Register a custom surface form (lean4 macro_rules-shaped): f receives the argument FORMS
   and returns a replacement surface form, which the elaborator then elaborates — syntax →
   syntax, composing with every surface feature.

   Example:
     (a/register-elaborator! 'double (fn [args] (list '+ (first args) (first args))))
     (a/defn ^Nat f [^Nat x] (double x))"
  [name f]
  (swap! ingest/elaborator-registry assoc name f))

(clojure.core/defn register-term-elaborator!
  "Register a custom TERM elaborator (lean4's elab_rules): (fn [est args] -> kernel Expr),
   with elaborator access via ansatz.surface.api (elab / arg-type) -- for type-directed
   forms that the form->form register-elaborator! cannot express."
  [sym f]
  ((requiring-resolve 'ansatz.surface.api/register-term-elaborator!) sym f))

(clojure.core/defn register-simproc!
  "Register a persistent simplification procedure for simp.

   The function receives (st expr) where st is a tc-state and expr is the
   expression to simplify. Return {:expr simplified :proof eq-proof} or nil.

   Example:
     (a/register-simproc! 'my-domain/eval
       (fn [st expr]
         (when (my-domain-expr? expr)
           {:expr (evaluate expr) :proof (build-eq-proof expr)})))"
  [_name f]
  (swap! simproc-registry conj f))

(declare latest-local-id-by-name)

(clojure.core/defn- simp-term-arg
  "Lean Elab/Tactic/Simp.lean elabSimpTheorem: elaborate the term without an expected type,
   then abstract the metavariables that remain (`abstractMVars`), so `(Nat.add_zero _)` is the
   lemma `fun x => Nat.add_zero x` with one parameter."
  [ps lctx form]
  (let [{:keys [expr meta-mctx]}
        (elab/elaborate-in-context-collecting
         (:env ps) lctx form nil
         {:initial-meta-mctx (:meta-mctx ps)
          :next-id-start (max 1000000 (:next-id ps 1))})
        expr (meta/zonk-expr meta-mctx expr)]
    (if (empty? (meta/collect-expr-mvars expr))
      expr
      (let [st (assoc (tc/attach-lctx (tc/mk-tc-state (:env ps)) lctx)
                      ;; fresh ids for the binders abstractMVars introduces (abstracted away again)
                      :next-id (atom (+ 2000000000 (:next-id ps 1))))
            {:keys [param-names expr]} (meta/abstract-mvars meta-mctx st expr)]
        (when (seq param-names)
          (throw (ex-info "Elaboration error: simp argument leaves universe levels undetermined"
                          {:kind :elab-error :form form :levels param-names})))
        expr))))

(clojure.core/defn- simp-arg-units
  "Lean Init/Tactics.lean:694-705: `simpLemma := (simpPre <|> simpPost)? (\"← \" <|> \"<- \")? term`,
   `simpErase := \"-\" term:max`. Group a surface argument list into
   {:arg x :post bool :inv bool :modified? bool} / {:erase x} units: `↓`/`↑` then `←`/`<-`
   prefix the next argument; `- x` erases, and so does `-x` unless `literal?` says the symbol
   `-x` itself names something."
  [args literal?]
  (loop [args (seq args) post true inv false modified? false units []]
    (if-not args
      (do (when modified?
            (throw (ex-info "Elaboration error: simp: a `↓`, `↑` or `←` modifier needs an argument"
                            {:kind :elab-error})))
          units)
      (let [a (first args)]
        (cond
          (and (not modified?) (= '- a))
          (if-let [x (second args)]
            (recur (nnext args) true false false (conj units {:erase x}))
            (throw (ex-info "Elaboration error: simp: `-` needs a name" {:kind :elab-error})))
          (and (not modified?) (symbol? a) (nil? (namespace a))
               (> (count (name a)) 1) (clojure.string/starts-with? (name a) "-")
               (not (literal? a)))
          (recur (next args) true false false (conj units {:erase (symbol (subs (name a) 1))}))
          (and (#{'↓ '↑} a) (not modified?))
          (recur (next args) (= '↑ a) inv true units)
          (and (#{'← '<-} a) (not inv))
          (recur (next args) post true true units)
          :else
          (recur (next args) true false false
                 (conj units {:arg a :post post :inv inv :modified? modified?})))))))

(clojure.core/defn- simp-lemma-args
  "Resolve a surface `(simp …)` argument list into simp's lemma vector. A bare symbol stays a
   symbol (env name resolution / @[simp]-set merge). A COMPOUND form — `(WSemiring.mul_zero m)`,
   `(h x)` — is elaborated in the current goal's context into a proof TERM (an ansatz.kernel.Expr),
   which simp/simp accepts directly (it infers the term's type and extracts its rewrite rule). This
   is what lets a bundled typeclass axiom be applied to its instance and fed to simp thinly —
   `simp [(WSemiring.mul_add m) …]` — the way Lean's `simp [m.mul_add]` does.
   Modifiers follow Lean's simp argument syntax (simp-arg-units): `↓ x` (pre), `← x` (inverse),
   `-x` (erase); see ansatz.tactic.simp/elab-simp-args for the entry shapes produced."
  ([ps args] (simp-lemma-args ps args {}))
  ([ps args {:keys [erase-local?]}]
   (let [;; Accept both `(simp a b)` (flat) and `(simp [a b])` (a single vector) — the latter is the
        ;; common surface form; without flattening, the whole vector would be treated as one arg and
        ;; (mis)elaborated as a term, throwing (and under all_goals that throw is swallowed → the
        ;; tactic silently no-ops).
         args (if (and (= 1 (count args)) (vector? (first args))) (first args) args)
         g (proof/current-goal ps)
         lctx (:lctx g)
        ;; Lean's `simp [*]`: every Prop hypothesis of the goal is a rewrite rule
         prop-hyps (fn []
                     (let [st (tc/attach-lctx (tc/mk-tc-state (:env ps)) lctx)]
                       (keep (fn [[id d]]
                               (when (and (= :local (:tag d))
                                          (try (let [s (#'tc/cached-whnf st (tc/infer-type st (:type d)))]
                                                 (and (e/sort? s) (= lvl/zero (e/sort-level s))))
                                               (catch clojure.lang.ExceptionInfo _ false)))
                                 (e/fvar id)))
                             (sort-by key lctx))))
         known-name? (fn [a]
                       (or (env/lookup (:env ps) (name/from-string (str a)))
                           (simp/builtin-simproc? a)))
        ;; Elab/Tactic/Simp.lean:353-374: wrap a resolved entry with its phase and direction.
         with-origin (fn [x post inv]
                       (cond
                         (not (instance? ansatz.kernel.Expr x)) (simp/name-arg-entry (:env ps) x post inv)
                         (and post (not inv)) x
                         :else {:term x :post post :inv inv}))
        ;; Elab/Tactic/Simp.lean:284-299: a local argument must be a proposition (a let
        ;; declaration cannot be refolded by `←`).
         check-local! (fn [a fid inv]
                        (let [d (get lctx fid)
                              st (tc/attach-lctx (tc/mk-tc-state (:env ps)) lctx)
                              prop? (try (let [s (#'tc/cached-whnf st (tc/infer-type st (:type d)))]
                                           (and (e/sort? s) (= lvl/zero (e/sort-level s))))
                                         (catch clojure.lang.ExceptionInfo _ true))]
                          (when (and inv (not prop?))
                            (throw (ex-info (str "Elaboration error: simp: "
                                                 (if (:value d)
                                                   (str "Invalid `←` modifier: `" a "` is a let-declaration name to be unfolded")
                                                   (str "Invalid argument: Variable `" a "` is not a proposition or let-declaration")))
                                            {:kind :elab-error :name (str a)})))))
         literal? (fn [a] (or (latest-local-id-by-name lctx a) (known-name? a)
                              (attrs/simp-set (:env ps) a)))]
     (:out
      (reduce
       (fn [{:keys [star?] :as acc} {:keys [arg post inv erase modified?] :as unit}]
         (if (contains? unit :erase)
          ;; Elab/Tactic/Simp.lean:332-349 simpErase: a local only when locals may be erased —
          ;; `simp_all`, or once `*` added the hypotheses (:430 `eraseLocal || starArg`) —
          ;; otherwise a global declaration (or simproc).
           (let [a erase
                 fid (when (and (symbol? a) (or erase-local? star?)) (latest-local-id-by-name lctx a))]
             (update acc :out conj
                     (cond
                       fid {:erase-fvar fid}
                       (and (symbol? a) (known-name? a)) {:erase (str a)}
                       :else (throw (ex-info (str "Elaboration error: Unknown constant: " a)
                                             {:kind :elab-error :name (str a)})))))
           (let [a arg
                 out
                 (cond
                   (= '* a) (cond
                              modified?
                              (throw (ex-info "Elaboration error: simp: `*` takes no modifier"
                                              {:kind :elab-error}))
                                     ;; simp_all already uses every hypothesis (ignoreStarArg,
                                     ;; Elab/Tactic/Simp.lean:808)
                              erase-local? []
                                     ;; Lean adds the hypotheses with their `.fvar` origins
                              :else (mapv (fn [h] {:term h :post true :inv false :star true}) (prop-hyps)))
                          ;; Lean resolveSimpIdTheorem?: a name that is no local and no constant but
                          ;; a simp set (`register_simp_attr`, ansatz.attrs/simp-set) means its members.
                   (and (symbol? a) (not (latest-local-id-by-name lctx a))
                        (not (env/lookup (:env ps) (name/from-string (str a))))
                        (attrs/simp-set (:env ps) a))
                   (if inv
                            ;; Elab/Tactic/Simp.lean:368-370 (Lean 4.36)
                     (throw (ex-info "Elaboration error: simp: Invalid `←` modifier: Cannot be used on a simp extension"
                                     {:kind :elab-error :name (str a)}))
                            ;; Lean pushes the set's own SimpTheorems (Elab/Tactic/Simp.lean:462-466):
                            ;; its members keep their origins and their own erasures; a `↓` on the
                            ;; set itself is ignored (:367-371)
                     [{:simp-set (str a)}])
                          ;; A symbol naming a local hypothesis (newest wins, as Lean's name lookup) is that
                          ;; hypothesis — `simp [h]` rewrites with `h`. Otherwise it is a lemma/def NAME
                          ;; (resolved by simp). This is the ONE canonical way to name things in the tactic DSL.
                   (symbol? a) (if-let [fid (latest-local-id-by-name lctx a)]
                                 (do (check-local! a fid inv)
                                     [(with-origin (e/fvar fid) post inv)])
                                 (do
                                          ;; Lean Elab/Tactic/Simp.lean elabSimpArg resolves
                                          ;; identifiers before constructing the simp context.
                                          ;; Older Init exports derive these Lean declarations on demand.
                                   (when-not (known-name? a)
                                     (throw (ex-info (str "Elaboration error: Unknown constant: " a)
                                                     {:kind :elab-error :name (str a)})))
                                   [(with-origin a post inv)]))
                          ;; A string is NOT a name — the surface elaborator turns it into a `String` literal
                          ;; (a value), which is useless as a simp lemma and silently makes simp a no-op. This
                          ;; is a footgun (esp. for programmatically-built tactics that stringify const names):
                          ;; reject it loudly so the mistake fails fast. Write the name as a symbol.
                   (string? a)
                   (throw (ex-info (str "simp: lemma argument must be a name (symbol) or a proof term, "
                                        "got the string " (pr-str a) " — write it as a symbol, e.g. "
                                        "(simp [" a "]) not (simp [" (pr-str a) "]).")
                                   {:kind :tactic-error :arg a}))
                          ;; Anything else (a compound form) elaborates to a proof term in the goal context.
                   :else [(simp/term-arg-entry (:env ps) (simp-term-arg ps (:lctx g) a) post inv)])]
             (-> acc (update :out into out) (assoc :star? (or star? (= '* a)))))))
       {:out [] :star? false}
       (simp-arg-units args literal?))))))

(clojure.core/defn- simp-location
  ;; Lean Elab/Tactic/Simp.lean simpLocation/dsimpLocation resolve every name
  ;; before simpGoal/dsimpGoal processes hypotheses, followed by the target.
  [ps args locs opts]
  (let [g (or (proof/current-goal ps)
              (throw (ex-info "Tactic error: No goals" {:kind :tactic-error})))
        ;; Lean mkSimpContext elaborates arguments before simpLocation/dsimpLocation, once:
        ;; its erasure warnings are reported once for all locations.
        lemma-args (simp-lemma-args ps args)
        _ (simp/report-simp-arg-warnings! (:env ps) lemma-args opts)
        wildcard? (= ['*] (vec locs))
        target? (or (nil? locs) wildcard? (some #{'⊢} locs))
        ids (if wildcard?
              (simp/get-nondep-prop-hyps ps)
              (mapv (fn [loc]
                      (or (latest-local-id-by-name (:lctx g) loc)
                          (throw (ex-info (str "Tactic error: simp at: no hypothesis named " loc)
                                          {:kind :tactic-error :name loc}))))
                    (remove #{'⊢} locs)))]
    (if (:dsimp? opts)
      (simp/dsimp-goal ps ids target?)
      (simp/simp-goal ps lemma-args opts ids target?))))

(clojure.core/defn- unfold-location
  ;; Lean Elab/Tactic/Unfold.lean evalUnfold: each name in turn, at the location by
  ;; Elab/Tactic/Location.lean withLocation. Named hypotheses are resolved when reached
  ;; (an earlier unfold replaces them); `*` tries the target, then every hypothesis from the
  ;; newest, and fails only when nothing unfolded.
  [ps names locs]
  (when (empty? names)
    (throw (ex-info "Tactic error: unfold: expected at least one declaration" {:kind :tactic-error})))
  (let [attempt (fn [f ps] (try [(f ps) true] (catch clojure.lang.ExceptionInfo _ [ps false])))]
    (reduce
     (fn [ps nm]
       (let [nm (str nm)]
         (cond
           (nil? locs) (basic/unfold-in-goal ps nm)

           (= ['*] (vec locs))
           (let [[ps worked] (attempt #(basic/unfold-in-goal % nm) ps)]
             (if-let [g (proof/current-goal ps)]
               (let [ids (reverse (keep (fn [[id d]] (when (= :local (:tag d)) id)) (:lctx g)))
                     [ps worked]
                     (reduce (fn [[ps worked] id]
                               (if (contains? (:lctx (proof/current-goal ps)) id)
                                 (let [[ps ok] (attempt #(basic/unfold-local-decl % id nm) ps)]
                                   [ps (or worked ok)])
                                 [ps worked]))
                             [ps worked] ids)]
                 (when-not worked
                   (throw (ex-info (str "Tactic error: unfold: did not unfold '" nm "'")
                                   {:kind :tactic-error :declaration nm})))
                 ps)
               ps))

           :else
           (let [ps (reduce (fn [ps h]
                              (let [g (proof/current-goal ps)
                                    id (or (latest-local-id-by-name (:lctx g) h)
                                           (throw (ex-info (str "Tactic error: unfold at: no hypothesis named " h)
                                                           {:kind :tactic-error :name h})))]
                                (basic/unfold-local-decl ps id nm)))
                            ps (remove #{'⊢} locs))]
             (if (some #{'⊢} locs) (basic/unfold-in-goal ps nm) ps)))))
     ps names)))

(clojure.core/defn- elab-apply-arg
  "Lean Elab/Tactic/ElabTerm.lean elabTermForApply: suppress implicit insertion
   for identifiers; postpone term and universe holes until result-type matching.
   `postpone?` is Lean's `mayPostpone`: default instances wait until the caller has
   matched the term against the goal (`basic/synthesize-pending-instances`)."
  ([ps lctx arg] (elab-apply-arg ps lctx arg false))
  ([ps lctx arg postpone?]
   (let [hyp-fid (when (symbol? arg)
                   (latest-local-id-by-name lctx arg))]
     (if hyp-fid
       [ps (e/fvar hyp-fid)]
       (let [form (if (and (symbol? arg)
                           (not (clojure.string/starts-with? (str arg) "?"))
                           (not= '_ arg))
                    (symbol (str "@" arg)) arg)
             {:keys [expr meta-mctx]}
             (elab/elaborate-in-context-collecting
              (:env ps) lctx form nil
              {:initial-meta-mctx (:meta-mctx ps)
               :next-id-start (max 1000000 (:next-id ps 1))
               :postpone-defaults? postpone?})
             next-id (inc (reduce max (:next-id ps 1)
                                  (concat (keys (:decls meta-mctx))
                                          (keys (:level-depth meta-mctx)))))]
         [(assoc ps :meta-mctx meta-mctx :next-id next-id) expr])))))

(clojure.core/defn- elab-proof-arg
  "A proof term argument (`linarith [t]`): a hypothesis name, or a term elaborated in the
   goal's context with its implicit arguments inserted."
  [ps lctx arg]
  (let [hyp-fid (when (symbol? arg)
                  (latest-local-id-by-name lctx arg))]
    (if hyp-fid
      (e/fvar hyp-fid)
      (let [expr (elab/elaborate-in-context (:env ps) lctx arg)]
        (when (.hasMVar ^ansatz.kernel.Expr expr)
          (throw (ex-info (str "linarith: could not elaborate " (pr-str arg) " to a closed proof")
                          {:kind :tactic-error :arg arg})))
        expr))))

(clojure.core/defn- run-linarith-tactic
  [ps args nonlinear?]
  (let [[only? args] (if (= 'only (first args)) [true (rest args)] [false args])
        terms (if (and (= 1 (count args)) (vector? (first args))) (first args) args)
        g (proof/current-goal ps)
        extra (mapv #(elab-proof-arg ps (:lctx g) %) terms)
        f (requiring-resolve 'ansatz.tactic.linarith/linarith*)]
    (f ps :only? only? :extra extra :nonlinear? nonlinear?)))

(clojure.core/defn- do-rewrite-one
  "Lean Elab/Tactic/Rewrite.lean withRWRulesSeq: local identifiers take
   precedence; definition identifiers try their equation theorems in order."
  [ps reverse? spec hyp-id cfg]
  (let [g (proof/current-goal ps)
        hyp-fid (when (symbol? spec)
                  (latest-local-id-by-name (:lctx g) spec))
        equations (when (and (symbol? spec) (not hyp-fid))
                    (eqns/get-eqns-for? (:env ps) (name/from-string (str spec))))
        rewrite-one (fn [spec]
                      (let [fresh-start (:next-id ps)
                            [ps term] (if hyp-fid [ps (e/fvar hyp-fid)]
                                          (elab-apply-arg ps (:lctx g) spec))]
                        (basic/rewrite-lemma ps term reverse? hyp-id fresh-start cfg)))]
    (if-not (some? equations)
      (rewrite-one spec)
      (loop [remaining equations]
        (if-let [equation (first remaining)]
          (let [attempt (try {:state (binding [meta/*transparency* :reducible]
                                       (rewrite-one (symbol (name/->string equation))))}
                             (catch clojure.lang.ExceptionInfo ex
                               (if (= :tactic-error (:kind (ex-data ex)))
                                 {:error ex} (throw ex))))]
            (if-let [state (:state attempt)] state (recur (next remaining))))
          (throw (ex-info (str "Tactic error: failed to rewrite using equation theorems for " spec)
                          {:kind :tactic-error :definition spec})))))))

(declare latest-local-id-by-name)

(clojure.core/defn- do-rewrite
  "Lean Elab/Tactic/Rewrite.lean evalRewriteSeq and Location.lean withLocation:
   each rule runs at each selected local, then the target; wildcard skips mismatches."
  [ps args]
  (let [[cfg args] (if (map? (first args)) [(first args) (rest args)] [{} args])
        cfg (basic/check-rewrite-config cfg)
        [rules location] (split-with #(not= 'at %) args)
        locs (when (seq location) (vec (rest location)))
        _ (when (and location (seq location) (empty? locs))
            (throw (ex-info "Tactic error: rewrite: empty location" {:kind :tactic-error})))
        toks (if (vector? (first rules)) (seq (first rules)) (seq rules))
        at-rule
        (fn [ps reverse? spec]
          (let [at-local (fn [ps loc]
                           (let [fid (latest-local-id-by-name (:lctx (proof/current-goal ps)) loc)]
                             (when-not fid
                               (throw (ex-info (str "Tactic error: rewrite: unknown local " loc)
                                               {:kind :tactic-error})))
                             (do-rewrite-one ps reverse? spec fid cfg)))]
            (if (= ['*] locs)
              (let [attempt (fn [ps f]
                              (try [(f ps) true]
                                   (catch clojure.lang.ExceptionInfo ex
                                     (if (= :tactic-error (:kind (ex-data ex))) [ps false] (throw ex)))))
                    ids (mapv key (reverse (red/lctx-decls (:lctx (proof/current-goal ps)))))
                    [ps worked?] (attempt ps #(do-rewrite-one % reverse? spec nil cfg))
                    [ps worked?] (reduce (fn [[ps worked?] fid]
                                           (let [[ps ok?] (attempt ps #(do-rewrite-one % reverse? spec fid cfg))]
                                             [ps (or worked? ok?)]))
                                         [ps worked?] ids)]
                (when-not worked?
                  (throw (ex-info "Tactic error: rewrite: no matching occurrence" {:kind :tactic-error})))
                ps)
              (let [ps (reduce at-local ps (remove #{'⊢ '|-} locs))]
                (if (or (nil? locs) (some #{'⊢ '|-} locs))
                  (do-rewrite-one ps reverse? spec nil cfg) ps)))))]
    (loop [ps ps toks toks]
      (if-not (seq toks) ps
              (let [rev? (boolean (#{'<- '←} (first toks)))
                    spec (if rev? (second toks) (first toks))]
                (recur (at-rule ps rev? spec) (if rev? (drop 2 toks) (rest toks))))))))

(clojure.core/defn- latest-local-id-by-name
  [lctx local-name]
  (:id (red/find-from-user-name? lctx local-name)))

(clojure.core/defn- get-case-goal
  "Lean BuiltinTactic.lean getCaseGoals/findTag?: exact, suffix, then prefix."
  [ps tag]
  (let [gs (:goals ps)
        tagged (fn [id] (some-> (proof/mvar-user-name ps id) name/->string))
        tag (some-> tag str)
        gid (if tag
              (or (some #(when (= tag (tagged %)) %) gs)
                  (some #(when (some-> (tagged %) (clojure.string/ends-with? (str "." tag))) %) gs)
                  (some #(when (some-> (tagged %) (clojure.string/starts-with? (str tag "."))) %) gs))
              (first gs))]
    (or gid (throw (ex-info (str "Tactic error: case tag not found: " tag) {:kind :tactic-error})))))

(clojure.core/defn- rename-branch-locals
  "Lean RenameInaccessibles.lean renameInaccessibles (rename_i, case tag x…)."
  [ps gid fields names]
  (when (> (count names) (count fields))
    (throw (ex-info "Tactic error: too many variable names provided" {:kind :tactic-error})))
  (let [lctx (reduce (fn [ctx [fid nm]]
                       (if (or (nil? fid) (= '_ nm)) ctx
                           (-> ctx (assoc-in [fid :name] (name/binder nm))
                               (assoc-in [fid :inaccessible] false)
                               (update fid dissoc :user-name-scope))))
                     (proof/mvar-lctx ps gid) (map vector fields names))]
    (update ps :meta-mctx meta/set-expr-mvar-lctx gid lctx)))

(clojure.core/defn- eval-case
  "Lean BuiltinTactic.lean evalCase: select a tag, rename trailing inaccessibles,
   and close it. Local :inaccessible flags represent macro-scope differences."
  [ps tag names body]
  (let [gs (:goals ps)
        gid (get-case-goal ps tag)
        fields (mapv key (filter (comp :inaccessible val)
                                 (sort-by key (proof/mvar-lctx ps gid))))
        ps (-> (rename-branch-locals ps gid (take-last (count names) fields) names)
               (assoc :goals [gid])
               (proof/set-mvar-user-name gid (name/anonymous)))
        ps (reduce run-tactic ps body)]
    (when (seq (:goals ps))
      (throw (ex-info "Tactic error: case body did not close its goals" {:kind :tactic-error})))
    (assoc ps :goals (filterv #(and (not= gid %) (not (proof/mvar-assigned? ps %))) gs))))

(clojure.core/defn- eval-case'
  "Lean Elab/Tactic/BuiltinTactic.lean evalCase': keep residual goals, restoring
   the selected tag when exactly one remains (Lean v4.33.1)."
  [ps tag names body]
  (let [ps (proof/prune-solved-goals ps)
        gid (get-case-goal ps tag)
        tail (filterv #(not= gid %) (:goals ps))
        tag (proof/mvar-user-name ps gid)
        fields (mapv key (filter (comp :inaccessible val)
                                 (sort-by key (proof/mvar-lctx ps gid))))
        ps (-> (rename-branch-locals ps gid (take-last (count names) fields) names)
               (assoc :goals [gid]))
        ps (proof/prune-solved-goals (reduce run-tactic ps body))
        ps (if (= 1 (count (:goals ps)))
             (proof/set-mvar-user-name ps (first (:goals ps)) tag) ps)]
    (proof/prune-solved-goals (update ps :goals into tail))))

(clojure.core/defn- eval-trace-state
  "Lean Elab/Tactic/BuiltinTactic.lean evalTraceState (v4.33.1)."
  [ps]
  (println (proof/format-goals (proof/prune-solved-goals ps)))
  ps)

(clojure.core/defn- eval-alts
  "Lean Elab/Tactic/Induction.lean evalAlts.applyAltStx: cases names explicit
   fields in order; @ includes implicit fields. Induction retains its IH order."
  [ps alts tail original-fids]
  (let [ps (reduce (fn [ps alt]
                     (let [[pattern & body] alt
                           [tag & names] (if (sequential? pattern) pattern [pattern])
                           ;; Clojure reads @step as (clojure.core/deref step).
                           ;; This is Lean's alternative explicit modifier.
                           explicit? (and (sequential? tag) (= 2 (count tag))
                                          (contains? #{'clojure.core/deref 'deref} (first tag)))
                           tag (if explicit? (second tag) tag)
                           tag (if (nil? tag) "nil" tag)
                           gid (get-case-goal ps tag)
                           branch (some #(when (= gid (:goal-id %)) %)
                                        (::basic/case-branches (meta ps)))
                           fields (if branch
                                    ;; Lean evalAlts.applyAltStx names explicit fields
                                    ;; unless @ is supplied. Eliminated explicit fields
                                    ;; still consume a name, preserving older locals.
                                    (let [ctor (env/lookup! (:env ps) (:ctor-name branch))
                                          infos (loop [ty (.type ctor) i 0 out []]
                                                  (if (e/forall? ty)
                                                    (recur (e/forall-body ty) (inc i)
                                                           (if (>= i (.numParams ctor))
                                                             (conj out (e/forall-info ty)) out)) out))]
                                      (mapv (fn [[_ fid]]
                                              (when (and fid (not (contains? original-fids fid))
                                                         (get-in (proof/mvar-lctx ps gid) [fid :inaccessible])) fid))
                                            (filter (fn [[info _]] (or explicit? (= :default info)))
                                                    (map vector infos (:field-fvars branch)))))
                                    (mapv key (filter (fn [[fid d]]
                                                        (and (:inaccessible d)
                                                             (not (contains? original-fids fid))))
                                                      (sort-by (fn [[fid d]] [(boolean (:is-ih d)) fid])
                                                               (proof/mvar-lctx ps gid)))))
                           _ (when (> (count names) (count fields))
                               (throw (ex-info (str "Tactic error: Too many variable names provided at alternative `"
                                                    tag "`: " (count names) " provided, but "
                                                    (count fields) " expected")
                                               {:kind :tactic-error :alternative tag
                                                :provided (count names) :expected (count fields)})))
                           ps (rename-branch-locals ps gid (take (count names) fields) names)]
                       (eval-case ps tag [] body)))
                   ps alts)]
    (when (some #(not (contains? (set tail) %)) (:goals ps))
      (throw (ex-info "Tactic error: missing constructor alternatives" {:kind :tactic-error})))
    ps))

(clojure.core/defn- intro-inaccessible [ps]
  ;; Lean Meta/Tactic/Intro.lean intro1 (vs intro1P): hygienic local names.
  (let [nm (str "a✝" (:next-id ps))
        ps (basic/intro ps nm)
        g (proof/current-goal ps)
        fid (latest-local-id-by-name (:lctx g) nm)]
    (update ps :meta-mctx meta/set-expr-mvar-lctx (:id g)
            (assoc-in (:lctx g) [fid :inaccessible] true))))

(clojure.core/defn- intro-names [ps names]
  (reduce (fn [ps nm]
            (if (= '_ nm) (intro-inaccessible ps) (basic/intro ps (str nm))))
          ps names))

(clojure.core/defn- term-arg
  "The one term of `apply`/`exact`/`refine`: Lean parses `apply f a b` as `apply (f a b)`,
   so `(apply f a b)` is `(apply (f a b))` — not `f` with the rest ignored."
  [args]
  (if (next args) (apply list args) (first args)))

(def ^:private builtin-tactics
  {'rfl        (fn [ps _] (basic/rfl ps))
   'assumption (fn [ps _] (basic/assumption ps))
   'constructor (fn [ps _] (basic/constructor ps))
   'exfalso   (fn [ps _] (basic/exfalso ps))
   'contradiction (fn [ps _] (basic/contradiction ps))
   'left      (fn [ps _] (basic/left ps))
   'right     (fn [ps _] (basic/right ps))
   'exact?    (fn [ps _] (basic/exact? ps))
   'exact     (fn [ps args]
                (basic/exact-form ps (term-arg args)))
   ;; Init/Tactics.lean: macro "sorry" : tactic => `(tactic| exact sorry);
   ;; `admit` is a synonym for `sorry`.
   'sorry     (fn [ps _] (basic/exact-form ps 'sorry))
   'admit     (fn [ps _] (basic/exact-form ps 'sorry))
   'refine    (fn [ps args]
                (basic/refine ps (term-arg args)))
   'refine'   (fn [ps args]
                (basic/refine-prime ps (term-arg args)))
   'specialize (fn [ps args]
                 ;; Lean spelling `specialize h a b` and the applied form
                 ;; `specialize (h a b)` both mean: elaborate `(h a b)`.
                 (basic/specialize ps (if (next args)
                                        (apply list args)
                                        (first args))))
   'change    (fn [ps args]
                (let [new-type (first args)]
                  (if (= 'at (second args))
                    (let [locs (vec (drop 2 args))]
                      (when (empty? locs)
                        (throw (ex-info "change: expected at least one local name after `at`"
                                        {:kind :tactic-error :args args})))
                      (reduce (fn [ps loc]
                                (let [g (proof/current-goal ps)
                                      fid (latest-local-id-by-name (:lctx g) loc)]
                                  (when-not fid
                                    (throw (ex-info (str "change: unknown local '" loc "'")
                                                    {:kind :tactic-error :local loc})))
                                  (basic/change-local ps fid new-type)))
                              ps
                              locs))
                    (basic/change ps new-type))))
   'show      (fn [ps args]
                (basic/show ps (first args)))
   'omega     (fn [ps _] (omega/omega ps))
   'ac_rfl    (fn [ps _] (ac/ac-rfl ps))
   'trans     (fn [ps args]
                ;; (trans mid h1 h2) — transitivity: a ≤ mid, mid ≤ c → a ≤ c
                ;; Builds: @le_trans Real inst a mid c h1 h2
                (let [g (proof/current-goal ps)
                      lctx (:lctx g)
                      ;; Get α from goal: LE.le α inst a c
                      [_ goal-args] (e/get-app-fn-args (:type g))
                      alpha (first goal-args)
                      inst (second goal-args)
                      a-val (nth goal-args 2)
                      c-val (nth goal-args 3)
                      ;; Parse args
                      mid (elab/elaborate-in-context (:env ps) lctx (first args))
                      h1-term (elab/elaborate-in-context (:env ps) lctx (second args))
                      h2-term (elab/elaborate-in-context (:env ps) lctx (nth args 2))
                      ;; Build le_trans.{0} α inst a mid c h1 h2
                      ;; le_trans : {α} [Preorder α] {a b c : α} → a ≤ b → b ≤ c → a ≤ c
                      preorder-inst (try-synthesize-instance (:env ps)
                                                             (e/app (e/const' (name/from-string "Preorder") [lvl/zero]) alpha)
                                                             (:instance-index ps))
                      term (e/app* (e/const' (name/from-string "le_trans") [lvl/zero])
                                   alpha (or preorder-inst inst)
                                   a-val mid c-val h1-term h2-term)]
                  (basic/apply-tac ps term)))
   'have      (fn [ps args]
                ;; (have name type)             — introduce `name : type` as a proof subgoal.
                ;; (have name type proof)       — existing compact Ansatz spelling of Lean
                ;;                                `have name : type := proof`.
                ;; (have name type := proof)    — Lean-like explicit-type spelling.
                ;; (have name := proof)         — Lean-like inferred-type spelling.
                (let [hyp-name (str (first args))
                      argc (count args)]
                  (cond
                    (and (= argc 3) (= ':= (second args)))
                    (basic/have-infer-tac ps hyp-name (nth args 2))

                    (and (= argc 4) (= ':= (nth args 2)))
                    (let [g (proof/current-goal ps)
                          hyp-type (elab/elaborate-in-context (:env ps) (:lctx g) (second args) nil {:type-position true})]
                      (basic/exact-form (basic/have-tac ps hyp-name hyp-type) (nth args 3)))

                    (>= argc 2)
                    (let [g (proof/current-goal ps)
                          hyp-type (elab/elaborate-in-context (:env ps) (:lctx g) (second args) nil {:type-position true})
                          ps' (basic/have-tac ps hyp-name hyp-type)]
                      (if (>= argc 3)
                        ;; have-tac made the type-subgoal the current goal (sub1 first); close it with the
                        ;; proof term, leaving the body goal current.
                        (basic/exact-form ps' (nth args 2))
                        ps'))

                    :else
                    (throw (ex-info "have: expected (have name type), (have name type proof), or (have name := proof)"
                                    {:kind :tactic-error :args args})))))
   'replace   (fn [ps args]
                ;; Lean-style `replace`: `have` the new declaration, then try to clear the old local
                ;; with the same user-facing name from the body goal.
                (let [hyp-name (str (first args))
                      argc (count args)
                      g (proof/current-goal ps)
                      old-fid (latest-local-id-by-name (:lctx g) hyp-name)]
                  (cond
                    (and (= argc 3) (= ':= (second args)))
                    (basic/replace-infer-tac ps old-fid hyp-name (nth args 2))

                    (and (= argc 4) (= ':= (nth args 2)))
                    (let [hyp-type (elab/elaborate-in-context (:env ps) (:lctx g) (second args) nil {:type-position true})]
                      (basic/replace-tac ps old-fid hyp-name hyp-type (nth args 3)))

                    (>= argc 2)
                    (let [hyp-type (elab/elaborate-in-context (:env ps) (:lctx g) (second args) nil {:type-position true})]
                      (if (>= argc 3)
                        (basic/replace-tac ps old-fid hyp-name hyp-type (nth args 2))
                        (basic/replace-tac ps old-fid hyp-name hyp-type)))

                    :else
                    (throw (ex-info "replace: expected (replace name type), (replace name type proof), or (replace name := proof)"
                                    {:kind :tactic-error :args args})))))
   ;; Lean 4 `simp only [...]` / `simp_all only [...]`: a leading `only` token strips the default
   ;; @[simp] corpus, using ONLY the given lemmas (+ reflexive-closer builtins). See simp/simp opts.
   'simp      (fn [ps args]
                ;; Lean SimpArith.lean adds +arith to simp's simproc config.
                ;; Omega reconstructs closed proofs, not normalization equalities;
                ;; keep this known gap explicit until arithmetic simprocs exist.
                (when (some #{'+arith} args)
                  (throw (ex-info "Tactic error: simp +arith: arithmetic normalization simprocs are not implemented"
                                  {:kind :tactic-error :config '+arith})))
                (let [only? (= 'only (first args))
                      args (if only? (rest args) args)
                      [args locs] (split-with #(not= 'at %) args)]
                  (if (seq locs)
                    (simp-location ps args (rest locs) {:only? only?})
                    (let [lemma-args (simp-lemma-args ps args)]
                      (simp/report-simp-arg-warnings! (:env ps) lemma-args {:only? only?})
                      (simp/simp ps lemma-args {:only? only?})))))
   'simp_all  (fn [ps args]
                (let [only? (= 'only (first args))
                      args  (if only? (rest args) args)
                      _ (when (some #{'at} args)
                          (throw (ex-info "Tactic error: simp_all does not accept locations" {:kind :tactic-error})))]
                  (cond
                    ;; Elab/Tactic/Simp.lean:808 simp_all: eraseLocal := true, `*` ignored
                    (seq args)
                    ;; reported once, before any round can close the goal
                    (let [lemma-args (simp-lemma-args ps args {:erase-local? true})]
                      (simp/report-simp-arg-warnings! (:env ps) lemma-args {:only? only?})
                      (simp/simp-all ps lemma-args {:only? only?}))
                    only?      (simp/simp-all ps [] {:only? true})
                    :else      (simp/simp-all ps))))
   'dsimp     (fn [ps args]
                (let [only? (= 'only (first args))
                      args (if only? (rest args) args)
                      [args locs] (split-with #(not= 'at %) args)]
                  (simp-location ps args (when (seq locs) (rest locs)) {:dsimp? true :only? only?})))
   'intro     (fn [ps args] (if (seq args) (intro-names ps args) (intro-inaccessible ps)))
   'intros    (fn [ps args]
                (if (seq args) (intro-names ps args)
                    (loop [ps ps]
                      (let [g (proof/current-goal ps)]
                        (if (and g (e/forall? (#'basic/whnf-in-goal ps (:lctx g) (:type g))))
                          (recur (intro-inaccessible ps)) ps)))))
   'rename_i  (fn [ps names]
                ;; Lean RenameInaccessibles.lean renameInaccessibles: consume the
                ;; newest inaccessible or shadowed locals, with names in context order.
                (let [g (or (proof/current-goal ps)
                            (throw (ex-info "Tactic error: No goals" {:kind :tactic-error})))
                      [fields _] (reduce (fn [[ids seen] [fid d]]
                                           [(cond-> ids
                                              (or (:inaccessible d) (contains? seen (red/user-name-key d)))
                                              (conj fid))
                                            (conj seen (red/user-name-key d))])
                                         [[] #{}] (reverse (sort-by key (:lctx g))))]
                  (if (every? #{'_} names) ps
                      (rename-branch-locals ps (:id g)
                                            (reverse (take (count names) fields)) names))))
   ;; Lean evalApplyLikeTactic: elaborate postponing default instances, apply, then
   ;; synthesizeSyntheticMVarsNoPostponing — `(apply (Exists.intro 0))` on an Int goal
   ;; gives the numeral Int, not the Nat default.
   'apply     (fn [ps args]
                (let [g (proof/current-goal ps)
                      from-id (max 1000000 (:next-id ps 1))
                      [ps' term] (elab-apply-arg ps (:lctx g) (term-arg args) true)]
                  (basic/synthesize-pending-instances (basic/apply-tac ps' term) from-id (:lctx g))))
   ;; Lean 4 `funext` tactic (Init/NotationExtra.lean): a macro over `apply funext; intro`. Proves a
   ;; function-equality goal `f = g` by function extensionality (∀x, f x = g x → f = g):
   ;;   (funext)        => repeat (apply funext; intro)        — peel all function binders
   ;;   (funext x)      => apply funext; intro x
   ;;   (funext x y …)  => apply funext; intro x; funext y …
   'funext    (fn [ps args]
                (if (seq args)
                  (reduce (fn [ps x] (basic/intros (basic/apply-funext ps) [(str x)])) ps args)
                  (loop [ps ps i 0]
                    (if (>= i 64) ps
                        (if-let [ps' (try (basic/intro (basic/apply-funext ps)) (catch Throwable _ nil))]
                          (recur ps' (inc i)) ps)))))
   ;; Lean 4's two tactics, faithfully split (Init/Tactics.lean rwSeq — `rw` ≡ `rewrite; try (with_reducible rfl)`):
   ;;   (rewrite h) / (rewrite <- lemma) / (rewrite (lemma a b)) — rewrite ONLY, leaves the goal.
   ;;   (rw …)                                                   — rewrite, then `try (with_reducible rfl)`.
   'rewrite   (fn [ps args] (do-rewrite ps args))
   'rw        (fn [ps args]
                ;; Init/Tactics.lean rwSeq: `rewrite …; try (with_reducible rfl)`. The closing
                ;; reflexivity unfolds only reducible definitions, so a goal such as
                ;; `65536 + (n - 65536) = n` stays open, as in Lean.
                (let [ps' (do-rewrite ps args)]
                  (if (seq (:goals ps'))
                    (basic/try-tac ps' #(binding [meta/*transparency* :reducible] (basic/rfl %)))
                    ps')))
   ;; Init/Tactics.lean `with_reducible tacs`: run the tactics at reducible transparency
   ;; (meta/*transparency*, which `rfl` and the meta-level unifier follow)
   'with_reducible (fn [ps args]
                     (binding [meta/*transparency* :reducible] (reduce run-tactic ps args)))
   'rcases    (fn [ps args]
                (let [[term & pats] args
                      pat (if (= 'with (first pats)) (second pats) (first pats))
                      g (proof/current-goal ps)
                      expr (elab/elaborate-in-context (:env ps) (:lctx g) term)]
                  (basic/rcases-term ps expr pat)))
   'obtain    (fn [ps args]
                ;; Lean RCases.lean evalObtain: type ascription supplies the
                ;; expected type before destructing the supplied value.
                (let [[pat & args] args
                      typed? (= :- (first args))
                      ty (when typed? (second args))
                      args (if typed? (drop 2 args) args)]
                  (when-not (and (= := (first args)) (= 2 (count args)))
                    (throw (ex-info "Tactic error: obtain: expected pattern [:- type] := term"
                                    {:kind :tactic-error :args args})))
                  ;; RCases.lean evalObtain/generalizeExceptFVar: keep a local
                  ;; target itself, so cases substitutes its constructor in the goal.
                  (let [g (proof/current-goal ps)
                        ty (when typed?
                             (elab/elaborate-in-context (:env ps) (:lctx g) ty nil {:type-position true}))
                        term (elab/elaborate-in-context (:env ps) (:lctx g) (second args) ty)]
                    (basic/rcases-term ps term pat))))
   'trivial   (fn trivial [ps _]
                ;; Init/Tactics.lean trivial macro alternatives (last rule first).
                (let [attempt (fn [f]
                                (try (f ps)
                                     (catch clojure.lang.ExceptionInfo ex
                                       (if (= :tactic-error (:kind (ex-data ex))) nil
                                           (throw ex)))))
                      apply-name (fn [ps nm]
                                   (basic/apply-tac ps (e/const' (name/from-string nm) [])))]
                  (or (attempt #(let [ps (apply-name % "And.intro")
                                      outer (vec (rest (:goals %)))
                                      gs (remove (set outer) (:goals ps))
                                      ps (reduce (fn [ps gid]
                                                   (trivial (assoc ps :goals [gid]) nil)) ps gs)]
                                  (assoc ps :goals outer)))
                      (attempt #(apply-name % "True.intro"))
                      (attempt #(let [g (proof/current-goal %)
                                      env (:env %)
                                      st (tc/attach-lctx (tc/mk-tc-state env) (:lctx g))
                                      prop (:type g)
                                      dec (e/app (e/const' (name/from-string "Decidable") []) prop)
                                      inst (instance/synthesize* st env (instance/index-for env) dec 0)
                                      bt (e/const' (name/from-string "Bool.true") [])]
                                  ;; Decide in the local context (decide/decide
                                  ;; currently synthesizes in an empty context).
                                  (when-not (and inst
                                                 (tc/is-def-eq st
                                                               (e/app* (e/const' (name/from-string "Decidable.decide") []) prop inst)
                                                               bt))
                                    (throw (ex-info "Tactic error: trivial: decide failed"
                                                    {:kind :tactic-error})))
                                  (basic/exact %
                                               (e/app* (e/const' (name/from-string "of_decide_eq_true") []) prop inst
                                                       (e/app* (e/const' (name/from-string "Eq.refl") [(lvl/succ lvl/zero)])
                                                               (e/const' (name/from-string "Bool") []) bt)))))
                      (attempt basic/contradiction)
                      (attempt basic/rfl)
                      (attempt basic/assumption)
                      (throw (ex-info "Tactic error: trivial failed" {:kind :tactic-error})))))
   'cases     (fn [ps args]
                ;; (cases h)      — case-split on hypothesis `h` (by name)
                ;; (cases hp e)   — faithful `cases hp : e`: substitute inductive discriminant `e`,
                ;;                  adding `hp : e = ctor …` per branch (Lean's idiom)
                (let [[args alts] (split-with #(not= :with %) args)
                      rest-args (rest args)
                      tail (vec (rest (:goals ps)))
                      original-fids (set (keys (:lctx (proof/current-goal ps))))
                      result
                      (if (seq rest-args)
                        (let [hname (str (first args))
                              g (proof/current-goal ps)
                              cond-expr (elab/elaborate-in-context (:env ps) (:lctx g) (first rest-args))]
                          (basic/cases-eq ps cond-expr hname))
                        (let [nm (str (first args))
                              fid (latest-local-id-by-name (:lctx (proof/current-goal ps)) nm)]
                          (basic/cases ps fid)))]
                  (if (seq alts) (eval-alts result (rest alts) tail original-fids) result)))
   'generalize (fn [ps args]
                 ;; (generalize x h e) — Lean's `generalize h : e = x`: abstract term `e` in the goal
                 ;; as fresh var `x` (+ hyp `h : e = x`), so `cases`/`induction` can split a NESTED
                 ;; scrutinee (the RAWREC case).
                 (let [xname (str (first args))
                       hname (str (second args))
                       g (proof/current-goal ps)
                       e-expr (elab/elaborate-in-context (:env ps) (:lctx g) (nth args 2))]
                   (basic/generalize ps e-expr xname hname)))
   'induction (fn [ps args]
                ;; (induction x) or (induction x generalizing acc …) — Lean's `generalizing`:
                ;; revert the named hyps INTO the goal first (so the induction motive becomes
                ;; ∀ acc…, P x and the IH is the ∀-quantified `∀ acc…, P tail` foldl proofs need),
                ;; do induction on x, then re-intro acc… in every resulting case.
                (let [[args alts] (split-with #(not= :with %) args)
                      tail (vec (rest (:goals ps)))
                      original-fids (set (keys (:lctx (proof/current-goal ps))))
                      find-fid (fn [ps nm]
                                 (latest-local-id-by-name (:lctx (proof/current-goal ps)) nm))
                      gen? (= 'generalizing (second args))
                      gen-syms (when gen? (vec (drop 2 args)))
                      gen-ids (mapv (fn [sym]
                                      (or (find-fid ps (str sym))
                                          (throw (ex-info "Tactic error: unknown generalizing variable"
                                                          {:kind :tactic-error :variable sym})))) gen-syms)
                      ps (basic/induction ps (find-fid ps (str (first args))) gen-ids)]
                  (if (seq alts) (eval-alts ps (rest alts) tail original-fids) ps)))
   'whnf      (fn [ps _args] (basic/whnf-goal ps))
   'delta     (fn [ps args]
                (basic/delta-in-goal ps (mapv str args)))
   'unfold    (fn [ps args]
                (let [[names locs] (split-with #(not= 'at %) args)]
                  (unfold-location ps names (when (seq locs) (rest locs)))))
   'by_cases  (fn [ps args]
                (let [[hname form] (if (= ':- (second args))
                                     [(str (first args)) (nth args 2)]
                                     [nil (first args)])
                      g (proof/current-goal ps)
                      expr (elab/elaborate-in-context (:env ps) (:lctx g) form)
                      st (tc/attach-lctx (tc/mk-tc-state (:env ps)) (:lctx g))
                      ty (tc/infer-type st expr)]
                  (if (tc/is-def-eq st ty (e/const' (name/from-string "Bool") []))
                    (basic/by-cases ps expr (or hname "hc"))
                    (basic/by-cases-prop ps expr (or hname "h")))))
   ;; Combinators — these receive inner tactic forms as s-expressions
   'try       (fn [ps args]
                ;; (try (tactic args)) — try the inner tactic; on failure, leave state unchanged
                (basic/try-tac ps (fn [ps'] (reduce run-tactic ps' args))))
   'all_goals (fn [ps args]
                ;; (all_goals (tactic args)) — apply inner tactic to every open goal
                (basic/all-goals ps (fn [ps'] (reduce run-tactic ps' args))))
   'any_goals (fn [ps args] (basic/any-goals ps #(reduce run-tactic % args)))
   ;; Init/Tactics.lean `repeat seq` = first | (seq; repeat seq) | skip: run the tactic sequence
   ;; until it fails (bounded, and stopping when it no longer changes the goals)
   'repeat    (fn [ps args] (basic/repeat-tac ps #(reduce run-tactic % args)))
   'trace_state (fn [ps _args] (eval-trace-state ps))
   'case'     (fn [ps args]
                (let [[pattern & body] args
                      [tag & names] (if (sequential? pattern) pattern [pattern])]
                  (eval-case' ps (if (nil? tag) "nil" tag) names body)))
   'case      (fn [ps args]
                (let [[pattern & body] args
                      [tag & names] (if (sequential? pattern) pattern [pattern])]
                  (eval-case ps (if (nil? tag) "nil" tag) names body)))
   'next      (fn [ps args]
                (let [names (if (vector? (first args)) (first args) [])
                      body (if (vector? (first args)) (rest args) args)]
                  (eval-case ps nil names body)))
   'first     (fn [ps args]
                ;; (first (tac1 args) (tac2 args) ...) — try each tactic in order
                (apply basic/first-tac ps
                       (map (fn [tac-form] (fn [ps'] (run-tactic ps' tac-form))) args)))
   'and_then  (fn [ps args]
                ;; (and_then (tac1 args) (tac2 args) ...) — run tac1, then apply remaining tactics to all goals
                ;; Semantics of Lean 4's <;> operator
                (let [tail (vec (rest (:goals ps)))
                      ps' (run-tactic (assoc ps :goals (vec (take 1 (:goals ps)))) (first args))
                      ps' (basic/all-goals ps' #(reduce run-tactic % (rest args)))]
                  (update ps' :goals into (remove #(proof/mvar-assigned? ps' %) tail))))
   (symbol "<;>") (fn [ps args] (run-tactic ps (cons 'and_then args)))
   ;; Decision procedures
   'decide    (fn [ps _args]
                (let [f (requiring-resolve 'ansatz.tactic.decide/decide)] (f ps)))
   'norm_num  (fn [ps _args]
                (let [f (requiring-resolve 'ansatz.tactic.norm-num/norm-num)] (f ps)))
   ;; Mathlib's `linarith [t₁, …]`, `linarith only [h₁, …]`, `nlinarith [...]`: the terms
   ;; are elaborated in the goal's context and added to its comparisons.
   'linarith  (fn [ps args] (run-linarith-tactic ps args false))
   'nlinarith (fn [ps args] (run-linarith-tactic ps args true))
   'ring      (fn [ps _args]
                (let [f (requiring-resolve 'ansatz.tactic.ring/ring)] (f ps)))
   ;; Inequality automation
   'positivity (fn [ps _args]
                 (let [f (requiring-resolve 'ansatz.tactic.positivity/positivity)] (f ps)))
   'gcongr    (fn [ps _args]
                (let [f (requiring-resolve 'ansatz.tactic.gcongr/gcongr)] (f ps)))
   'grind     (fn [ps args]
                (let [f (requiring-resolve 'ansatz.tactic.grind/grind)
                      ;; Lean Elab/Tactic/Grind/Param.lean: elaborate each hint separately.
                      hints (if (and (= 1 (count args)) (vector? (first args)))
                              (first args) args)]
                  (f ps (mapv str hints))))
   'solve_by_elim (fn [ps args]
                    ;; Lean 4 `solve_by_elim [lemmas]`: backtracking apply over the hypotheses PLUS
                    ;; the given lemma set. We resolve each lemma arg to a TERM the way `apply` does
                    ;; (bare symbol → `@`-explicit elaboration; compound form → elaborate in context),
                    ;; then hand the term vector to basic/solve-by-elim as extra apply-candidates.
                    ;; Closes e.g. the `induction h` (List.Perm) cases by applying the Perm
                    ;; constructors (nil/cons/swap/trans) + assumption on the IHs.
                    (let [g (proof/current-goal ps)
                          flat (if (and (= 1 (count args)) (vector? (first args))) (first args) args)
                          [ps' lemmas] (reduce (fn [[p acc] a]
                                                 (let [[p' t] (elab-apply-arg p (:lctx g) a)]
                                                   [p' (conj acc t)]))
                                               [ps []] flat)]
                      (if (seq lemmas)
                        (basic/solve-by-elim ps' 6 lemmas)
                        (basic/solve-by-elim ps'))))
   'split_ifs (fn [ps _args] (basic/split-ifs ps))
   'split     (fn [ps args]
                ;; Lean Elab/Tactic/Split.lean evalSplit accepts one location.
                (cond
                  (empty? args) (basic/split-tac ps)
                  (and (= 'at (first args)) (= 2 (count args)))
                  (cond
                    (= '* (second args)) (basic/split-at-wildcard ps)
                    (#{'⊢ '|-} (second args)) (basic/split-tac ps)
                    :else (let [fid (latest-local-id-by-name (:lctx (proof/current-goal ps)) (second args))]
                            (when-not fid
                              (throw (ex-info "Tactic error: split: unknown hypothesis" {:kind :tactic-error})))
                            (basic/split-local-decl ps fid)))
                  :else (throw (ex-info "Tactic error: split: expected a single location" {:kind :tactic-error}))))
   'clear     (fn [ps args]
                (let [fid (latest-local-id-by-name (:lctx (proof/current-goal ps)) (first args))]
                  (basic/clear ps fid)))
   'revert    (fn [ps args]
                (let [fid (latest-local-id-by-name (:lctx (proof/current-goal ps)) (first args))]
                  (basic/revert ps fid)))
   'subst     (fn [ps args]
                ;; (subst h) — Lean's `subst h`: given `h : x = e` / `e = x`, eliminate the variable.
                (reduce (fn [ps arg]
                          (let [fid (latest-local-id-by-name (:lctx (proof/current-goal ps)) (str arg))]
                            (basic/subst ps fid)))
                        ps args))
   'subst_vars (fn [ps _args]
                 ;; (subst_vars) — Lean's `subst_vars`: subst every variable-equality hypothesis.
                 (basic/subst-vars ps))})

;; Initialize registry with built-in tactics
(when (empty? @tactic-registry)
  (reset! tactic-registry builtin-tactics))

(declare run-tactic)

(clojure.core/defn- warn-if-uses-sorry!
  "Lean's warnIfUsesSorry (AddDecl.lean): a declaration whose type or value
   mentions `sorryAx` is reported as using `sorry`."
  [decl-name & exprs]
  (when (some #(and % (e/uses-const? % (name/from-string "sorryAx"))) exprs)
    (binding [*out* *err*]
      (println (str "warning: declaration uses `sorry`: " decl-name)))))

(clojure.core/defn- run-tactic-reporting
  "A top-level tactic step. Lean reports a failing tactic with the goals it ran on, so the
   error carries them (message and :goal-state); nested failures inside combinators such as
   `first`/`try` are left to those combinators."
  [ps tac]
  (try
    (run-tactic ps tac)
    (catch clojure.lang.ExceptionInfo ex
      (if (or (:goal-state (ex-data ex)) (proof/solved? ps))
        (throw ex)
        (let [goals (proof/format-goals ps)]
          (throw (ex-info (str (.getMessage ex) "\n" goals)
                          (assoc (ex-data ex) :goal-state goals :failed-tactic tac) ex)))))
    ;; Lean's maxRecDepth (Core.lean throwMaxRecDepthAt): a runtime exception, which `try` and
    ;; `first` do not catch (try-tac catches Exception only), reported with its message and the
    ;; goals. The JVM signals it as a StackOverflowError, which carries no message.
    (catch StackOverflowError ex
      (let [goals (proof/format-goals ps)]
        (throw (ex-info (str "maximum recursion depth has been reached\n" goals)
                        {:kind :tactic-error :limit :max-rec-depth :goal-state goals :failed-tactic tac}
                        ex))))))

(def ^:private equation-tactics
  "Tactics whose definition arguments request the definition's equations (Lean: simp/dsimp args →
   mkSimpEntryOfDeclToUnfold → getEqnsFor?; rw → getEqnsFor?; grind [f] → getEqnsFor?)."
  '#{simp simp_all dsimp rewrite rw grind})

(clojure.core/defn- realize-tactic-equations
  "Realize the equations a tactic requests into the proof's env before it runs (Lean realizes a
   reserved equation name on first use, ReservedNameAction / getEqnsFor?): the lazily realized
   definitions named as arguments of an equation-consuming tactic (getEqnsFor?), the unfold
   equation of a recursive definition `unfold` names (getUnfoldEqnFor?), and every reserved name
   the tactic mentions (`f.eq_<i>`, `f.eq_def`, `f.eq_unfold`, a matcher's `m.eq_<i>`). The new
   declarations are recorded in `:realized-decls`, so a matcher split that restarts from the
   session env carries them over; they reach the session env with the proof."
  [ps tac]
  (if-not (seq? tac)
    ps
    (let [syms (filter #(or (symbol? %) (string? %)) (tree-seq coll? seq (rest tac)))
          ps (elab-eqns/realize-requested
              ps (if (contains? equation-tactics (first tac))
                   syms
                   (filter #(re-find #"\.(eq_\d+|eq_def|eq_unfold|splitter)$" (str %)) syms)))]
      ;; Lean `unfold f` (Meta.unfold): getUnfoldEqnFor? f, `f.eq_def` of a recursive definition
      (if (= 'unfold (first tac))
        (elab-eqns/realize-unfold-requested ps syms)
        ps))))

(clojure.core/defn- with-realized
  "`ps'` with the declarations its tactic's elaborations realized (`cis`, Lean realizeConst into
   the command's env): in its env and in `:realized-decls`."
  [ps' cis]
  (if (empty? cis)
    ps'
    (-> ps'
        (update :env elab-eqns/add-realized-decls cis)
        (update :realized-decls (fnil into []) (map #(.name ^ConstantInfo %) cis)))))

(clojure.core/defn run-tactic [ps tac]
  (try
    (let [registry @tactic-registry
          ps (realize-tactic-equations ps tac)
          realized (atom [])
          ps' (binding [elab-eqns/*on-realized* #(swap! realized into %)]
                (if (symbol? tac)
                  (if-let [f (get registry tac)] (f ps nil)
                          (throw (ex-info (str "Unknown tactic: " tac) {:kind :tactic-error :available (keys registry)})))
                  (let [[name & args] tac]
                    (if-let [f (get registry name)] (f ps (vec args))
                            (throw (ex-info (str "Unknown tactic: " name) {:kind :tactic-error :available (keys registry)}))))))]
      (with-realized ps' @realized))
    (catch clojure.lang.ExceptionInfo ex
      ;; Elaborating a tactic argument can fail before its meta operation runs.
      ;; Lean reports these as tactic failures too (e.g. any_goals (exact h)).
      (if (= :elab-error (:kind (ex-data ex)))
        (throw (ex-info (str "Tactic error: " (.getMessage ex))
                        (assoc (ex-data ex) :kind :tactic-error) ex))
        (throw ex)))))

;; ============================================================
;; Param parsing — handles :- and :inst markers
;; ============================================================

;; Re-exported from ansatz.surface.ingest (shared, breaks the core↔elaborate cycle).
(def binder-type ingest/binder-type)
(def metadata-params? ingest/metadata-params?)
(def parse-params ingest/parse-params)

;; ============================================================
;; Well-Founded Recursion → ansatz.wf
;; ============================================================
;; The lean4-faithful WellFounded.Nat.fix encoding, GuessLex measure inference, guard-aware decrease
;; checking and sizeOf derivation live in ansatz.wf now. Re-export the entry points core's
;; dispatcher / macros call (define-verified-wf, elab-signature, wf-guess-measure, wf-derive-sizeof!).
(clojure.core/defn- atomic-definition [compile-fn]
  (locking state/session-lock
    (let [before-env @ansatz-env
          before-arities @arity-registry
          before-instances @ansatz-instance-index]
      (try
        ;; a reserved name the definition's elaboration realizes (Lean realizeConst) joins the
        ;; session env, which a failure below rolls back
        (binding [elab-eqns/*on-realized* #(swap! ansatz-env elab-eqns/add-realized-decls %)]
          (compile-fn))
        (catch Throwable t
          ;; Admission, equation generation, and runtime emission share global state.
          ;; A failed emitter must not strand a verified name or its calling convention.
          (reset! ansatz-env before-env)
          (reset! arity-registry before-arities)
          (reset! ansatz-instance-index before-instances)
          (throw t))))))

(clojure.core/defn define-verified-wf
  [fn-name params ret-type-form body-form measure-form]
  (atomic-definition
   #(wf/define-verified-wf fn-name params ret-type-form body-form measure-form)))
(def elab-signature wf/elab-signature)
(def wf-guess-measure wf/wf-guess-measure)
(def wf-derive-sizeof! wf/wf-derive-sizeof!)

;; ============================================================
;; Partial / Foreign definers (the recursion-ladder fallbacks)
;; ============================================================

(clojure.core/defn define-partial
  "Define a PARTIAL (trusted, opaque) function — the recursion ladder's lenient fallback, for recursion
   we can't or won't prove total. The kernel gets an AXIOM at the function's type: trusted, NOT verified,
   and never usable in proofs (data-only). The runtime is the compiled ELABORATED body (not the source
   text), with self-calls going to the def'd var. Mark with ^:partial. Mirrors Lean's `partial def`."
  [fn-name params ret-type-form body-form]
  (atomic-definition
   (fn []
     (let [env (env)
           pairs (parse-params params)
           n (count pairs)
        ;; function type  ∀ params → ret  (same construction as define-verified)
           {ret-ansatz :ret-ansatz type-ansatz :type-ansatz} (elab-signature env pairs ret-type-form)
           cname (name/from-string (str fn-name))
        ;; trusted axiom at the type; the body is elaborated with a local self
        ;; reference so generated matchers do not depend on the axiom.
           ax (env/mk-axiom cname [] type-ansatz)
           body-result (build-telescope-fvar env pairs ret-type-form body-form
                                             {:lean-matchers? true
                                              :matcher-prefix (str fn-name)
                                              :self-name fn-name
                                              :self-type type-ansatz})
           body-ansatz (e/instantiate1
                        (e/abstract1 (:expr body-result) (:self-fvar-id body-result))
                        (e/const' cname []))
           ;; The axiom is trusted, the body is not: kernel-check it at the axiom's type (self-calls
           ;; go to the axiom) so an ill-typed elaboration is rejected instead of compiled.
           _ (env/check-constant (env/add-constant (:env body-result) ax)
                                 (env/mk-def (name/from-string (str fn-name "._partial_body")) []
                                             type-ansatz body-ansatz))]
    ;; install the trusted axiom + arity in the real env (NOT a verified def — opaque, no body)
       (reset! ansatz-env (:env body-result))
       (swap! ansatz-env env/add-constant ax)
       (decl/plan! env (str fn-name) type-ansatz (count pairs))
       (println "⚠ partial:" fn-name "— trusted (axiom at its type), NOT verified; not usable in proofs")
    ;; codegen the recursive body — body-ansatz already IS the direct-recursion term
    ;; (self-calls as the axiom const), so the unified storedef emitter applies as-is:
    ;; `recur` at tail self-calls, named self-call otherwise, flat + curried methods.
    ;; Fallback: the classic curried-wrapper path (self-calls resolve via the var).
    ;; Nullary surface definitions are values, not zero-argument thunks.
       (let [direct-fn (when (pos? n)
                         (try
                           (let [{:keys [arity erased]} (get @arity-registry (str fn-name))
                                 emit (requiring-resolve 'ansatz.codegen.storedef/emit-direct-recursion)
                                 emitted (emit @ansatz-env (str fn-name) body-ansatz
                                               {:erased (or erased 0) :arity (or arity n)})]
                             (when emitted
                               (decl/register! (str fn-name)
                                               (update emitted :convention assoc :provenance :surface))
                               (:fn emitted)))
                           (catch Exception _ nil)))
             clj-fn (if direct-fn direct-fn
                        (decl/emit-classic! (str fn-name)
                                            #(ansatz->clj @ansatz-env body-ansatz [])))]
         clj-fn)))))

(clojure.core/defn define-foreign
  "Declare a TRUSTED FOREIGN function: an arbitrary Clojure fn asserted at the given
   kernel type (installed as an AXIOM — trusted, not verified, never usable in proofs).
   Unlike `define-partial`, the body is NOT elaborated — the Clojure implementation is
   wrapped using the compiled declaration parameter list.
   In a verified body the foreign name resolves as a constant of its asserted type, so the
   optimizer reasons PARAMETRICALLY around it (fusion/relational laws hold for ANY function),
   and codegen lowers it like any user fn (FAP via the arity registry → calls the def'd var).
   The asserted type is the entire trust boundary — the gradual escape hatch / typed FFI hole."
  ([fn-name params ret-type-form]
   (let [env (env)
         pairs (parse-params params)
         {type-ansatz :type-ansatz} (elab-signature env pairs ret-type-form)
         cname (name/from-string (str fn-name))
         ax (env/mk-axiom cname [] type-ansatz)]
     (swap! ansatz-env env/add-constant ax)
     (decl/plan! env (str fn-name) type-ansatz (count pairs))
     (println "⚠ foreign:" fn-name "— trusted Clojure fn asserted at its type, NOT verified")
     :foreign))
  ([fn-name params ret-type-form impl]
   (define-foreign fn-name params ret-type-form)
   (decl/emit-foreign! (str fn-name) impl)))

;; ============================================================
;; Public API
;; ============================================================

(clojure.core/defn- build-telescope-fvar
  "fvar-first body elaboration via surface/elaborate: params become fvars in the
   lctx, the body elaborates with full inference (instances/levels/match), then the
   fvars are abstracted back into the lambda telescope — same shape as build-telescope."
  ([env pairs ret-type-form body-form]
   (:expr (build-telescope-fvar env pairs ret-type-form body-form nil)))
  ([env pairs ret-type-form body-form opts]
   (let [n (count pairs)
         fids (mapv inc (range n))
        ;; Elaborate param types in an ACCUMULATING context (a dependent telescope), so a later
        ;; binder's type can reference an earlier binder — e.g. `[S :- Type, m :- (WAddMonoid S)]`
        ;; resolves S. (elab-signature already does this for the ∀-type; the body-lambda must match,
        ;; else polymorphic/dependent signatures fail with "Unknown constant: S".)
         ptypes (loop [i 0 lctx {} acc []]
                  (if (= i n) acc
                      (let [p (nth pairs i)
                           ;; Lean/Elab/Binders.lean elabBinderViews uses elabType
                           ;; for annotations even while elaborating a computational body.
                            pt (elab/elaborate-in-context env lctx (second p) nil {:type-position true})]
                        (recur (inc i)
                               (assoc lctx (nth fids i) {:name (name/binder (first p)) :type pt :tag :local})
                               (conj acc pt)))))
        ;; A Subtype-typed param (e.g. a malli [:int {:min k}] refinement) registers with an
        ;; :as-term coercion: body references elaborate as `Subtype.val T P p`, so refined
        ;; params are used directly as their carrier (the refinement is erased at runtime;
        ;; the .property remains available to proof machinery from the binder type).
         subtype-val (fn [fid pt]
                       (let [[h as] (e/get-app-fn-args pt)]
                         (when (and (e/const? h) (= "Subtype" (name/->string (e/const-name h)))
                                    (= 2 (count as)))
                           (e/app* (e/const' (name/from-string "Subtype.val")
                                             (vec (e/const-levels h)))
                                   (nth as 0) (nth as 1) (e/fvar fid)))))
         lctx (into {} (map (fn [fid p pt]
                              [fid (cond-> {:name (name/binder (first p)) :type pt :tag :local}
                                     (subtype-val fid pt) (assoc :as-term (subtype-val fid pt)))])
                            fids pairs ptypes))
         ;; Lean elaborates recursive predefinitions with the recursive name in the
         ;; local context, then Structural.replaceRecApps removes it before admission.
         ;; A local avoids carrying a temporary self axiom into matcher declarations.
         self-id (when (:self-name opts) (inc n))
         lctx (if self-id
                (assoc lctx self-id {:name (name/binder (:self-name opts))
                                     :type (:self-type opts) :tag :local})
                lctx)
         ;; a mutual block: every function of the block is a local ([id name type])
         lctx (reduce (fn [lctx [id nm t]] (assoc lctx id {:name (name/binder nm) :type t :tag :local}))
                      lctx (:selves opts))
         expected (when (and opts ret-type-form (not= '_ ret-type-form))
                    (elab/elaborate-in-context env lctx ret-type-form nil {:type-position true}))
         ;; a/defn bodies are Clojure (ansatz.config/*clj-surface*, off under ^:lean or :ansatz/lean ns)
         body-result (if opts
                       (elab/elaborate-in-context-with-env
                        env lctx body-form expected
                        (assoc opts :definition-body body-form :definition-ret expected
                               :clj-surface? config/*clj-surface*))
                       {:env env :expr (elab/elaborate-in-context env lctx body-form nil
                                                                  {:clj-surface? config/*clj-surface*})})
         ;; Clojure faithfulness obligations (Nat `-` that may go below 0) are discharged here,
         ;; under the parameters and the guards in scope, and their marks removed — so every
         ;; later consumer sees the term it always saw.
         body-expr (if (and config/*clj-surface* (obligations/has-obligations? (:expr body-result)))
                     (obligations/discharge (:env body-result) (:expr body-result)
                                            (cond-> (into (mapv (fn [fid pt] [fid pt]) fids ptypes)
                                                          (map (fn [[id _ t]] [id t]) (:selves opts)))
                                              self-id (conj [self-id (:self-type opts)])))
                     (:expr body-result))
        ;; abstract-many maps V[k] → bvar (len-1-k) (last → bvar 0), so pass fids in
        ;; param order (fids[0]=outermost param → highest bvar). Do NOT reverse.
         body-bvar (e/abstract-many body-expr fids)]
     {:env (:env body-result)
      :self-fvar-id self-id
      :expr (loop [i (dec n) acc body-bvar]
              (if (< i 0) acc
                  (let [[pn _ binfo] (nth pairs i)]
            ;; A dependent param type may reference earlier binders' fvars; abstract those
            ;; (fids[0..i-1]) into bvars so the lambda binding type is closed (mirrors
            ;; elab-signature's mkForallFVars), else the type leaks "Unknown free variable".
                    (recur (dec i) (e/lam (str pn)
                                          (e/abstract-many (nth ptypes i) (subvec fids 0 i))
                                          acc (or binfo :default))))))})))

(clojure.core/defn- mentions-const?
  "Does expr reference the constant named nm anywhere?"
  [expr nm]
  (case (e/tag expr)
    :const  (= (e/const-name expr) nm)
    :app    (or (mentions-const? (e/app-fn expr) nm) (mentions-const? (e/app-arg expr) nm))
    :lam    (or (mentions-const? (e/lam-type expr) nm) (mentions-const? (e/lam-body expr) nm))
    :forall (or (mentions-const? (e/forall-type expr) nm) (mentions-const? (e/forall-body expr) nm))
    :let    (or (mentions-const? (e/let-type expr) nm) (mentions-const? (e/let-value expr) nm)
                (mentions-const? (e/let-body expr) nm))
    :proj   (mentions-const? (e/proj-struct expr) nm)
    false))

(declare define-verified-impl)
(declare define-verified)

(clojure.core/defn- hoist-loops!
  "Desugar general (loop [x e1 y e2 …] body) forms in an a/defn body into synthesized local
   WF helper functions: the loop becomes (helper e1 e2 … encl…), `recur` becomes a self-call,
   and the helper goes through the SAME verified pipeline — structural recursion, auto-measure
   (single Nat or lexicographic GuessLex), kernel-enforced WellFounded.fix. Loop vars and the
   loop result are assumed Nat (the WF machinery is Nat-gated); enclosing fn params referenced
   by the body are closure-converted into extra constant helper params. Innermost loops hoist
   first, so each `recur` belongs to its own loop. If a helper cannot be defined (non-Nat loop,
   unprovable termination), the loop form is left intact for the legacy counting-shape
   elaboration (elab-loop) — strictly more programs verify, none regress."
  [fn-name param-syms body-form]
  (letfn [(subst-recur [form helper-sym extra-args]
            ;; rewrite (recur a …) → (helper a … extra…); inner loops were already hoisted,
            ;; so every remaining recur belongs to the current loop
            (cond
              (and (seq? form) (= 'recur (first form)))
              (list* helper-sym (concat (map #(subst-recur % helper-sym extra-args) (rest form))
                                        extra-args))
              (seq? form) (apply list (map #(subst-recur % helper-sym extra-args) form))
              (vector? form) (mapv #(subst-recur % helper-sym extra-args) form)
              :else form))
          (occurs? [sym form]
            (cond (= sym form) true
                  (or (seq? form) (vector? form)) (boolean (some #(occurs? sym %) form))
                  :else false))
          (walk [form]
            (cond
              ;; a single body form only: several forms are refused by the elaborator
              ;; (:multi-form-body), never hoisted with the extra forms dropped
              (and (seq? form) (= 'loop (first form)) (vector? (second form)) (= 3 (count form)))
              (let [bindings (second form)
                    lbody0 (nth form 2)
                    lbody (walk lbody0)                       ; hoist inner loops first
                    loop-vars (vec (take-nth 2 bindings))
                    inits (mapv walk (take-nth 2 (rest bindings)))
                    encl (vec (for [p param-syms
                                    :when (and (not (some #{p} loop-vars)) (occurs? p lbody))]
                                p))
                    helper-sym (gensym (str fn-name "-loop"))
                    helper-params (vec (mapcat (fn [v] [v :- 'Nat]) (concat loop-vars encl)))
                    helper-body (subst-recur lbody helper-sym encl)]
                (try
                  (let [f (define-verified helper-sym helper-params 'Nat helper-body)]
                    (intern *ns* helper-sym f)
                    (list* helper-sym (concat inits encl)))
                  (catch clojure.lang.ExceptionInfo ex
                    ;; A non-Nat helper or unproved decrease may still fit
                    ;; elab-loop's typed counting shape. Compiler failures and
                    ;; programming errors must not retry a kernel encoding.
                    (if (#{:elab-error :non-structural-recursion
                           :termination-decrease-failed :termination-wf-encode-failed}
                         (:kind (ex-data ex)))
                      (do
                        (when *verbose*
                          (println (str "  loop hoisting unavailable (" (.getMessage ex)
                                        ") — falling back to counting-shape elaboration")))
                        form)
                      (throw ex)))))
              (seq? form) (apply list (map walk form))
              (vector? form) (mapv walk form)
              :else form))]
    (walk body-form)))

(clojure.core/defn- expand-explicit-ih
  "Translate the older `ih_field` shorthand into a recursive call before
   elaboration. Lean elaborates recursive names in predefinitions and lets
   Structural.replaceRecApps obtain the induction hypothesis from `below`."
  [environment fn-name param-names body-form]
  (let [has-ih? (some #(and (symbol? %)
                            (.startsWith (name %) "ih_"))
                      (tree-seq coll? seq body-form))]
    (if-not has-ih?
      body-form
      (letfn [(binder-symbols [form]
                (set (filter symbol? (tree-seq coll? seq form))))
              (rewrite-rhs [form ih-fields rec-pos shadowed]
                (cond
                  (and (symbol? form) (contains? ih-fields form)
                       (not (contains? shadowed form)))
                  (list* fn-name (assoc param-names rec-pos (get ih-fields form)))
                  (and (seq? form) (= 'quote (first form))) form
                  (and (seq? form) (= 'let (first form)) (vector? (second form)))
                  (let [[bindings scoped]
                        (reduce (fn [[out scoped] [binder value]]
                                  [(conj out binder
                                         (rewrite-rhs value ih-fields rec-pos scoped))
                                   (into scoped (binder-symbols binder))])
                                [[] shadowed] (partition 2 (second form)))]
                    (apply list 'let (vec bindings)
                           (map #(rewrite-rhs % ih-fields rec-pos scoped) (drop 2 form))))
                  (and (seq? form) (= 'fn (first form)) (vector? (second form)))
                  (apply list 'fn (second form)
                         (map #(rewrite-rhs % ih-fields rec-pos
                                            (into shadowed (binder-symbols (second form))))
                              (drop 2 form)))
                  (and (seq? form) (#{'match 'match-as} (first form)))
                  (let [explicit? (= 'match-as (first form))
                        prefix (if explicit? 4 2)
                        arms (drop prefix form)
                        rewritten (if explicit?
                                    (map (fn [alt]
                                           (let [[_ fields body] (surface-match/explicit-arm alt)]
                                             (apply list (concat (butlast alt)
                                                                 [(rewrite-rhs body ih-fields rec-pos
                                                                               (into shadowed (binder-symbols fields)))]))))
                                         arms)
                                    (mapcat (fn [[pat rhs]]
                                              [pat (rewrite-rhs rhs ih-fields rec-pos
                                                                (into shadowed (binder-symbols pat)))])
                                            (surface-match/flat-arms arms)))]
                    (apply list (first form)
                           (rewrite-rhs (second form) ih-fields rec-pos shadowed)
                           (concat (when explicit? (take 2 (drop 2 form))) rewritten)))
                  (seq? form) (apply list (map #(rewrite-rhs % ih-fields rec-pos shadowed) form))
                  (vector? form) (mapv #(rewrite-rhs % ih-fields rec-pos shadowed) form)
                  :else form))
              (rewrite-leading [form]
                (cond
                  (and (seq? form) (= 'let (first form)) (= 3 (count form)))
                  (list 'let (second form) (rewrite-leading (nth form 2)))
                  (and (seq? form) (= 'match-as (first form))
                       (<= 0 (.indexOf param-names (second form))))
                  (let [rec-pos (.indexOf param-names (second form))
                        type-form (nth form 2)
                        ind-name (str (if (seq? type-form) (first type-form) type-form))
                        alts (map (fn [alt]
                                    (let [[ctor fields body] (surface-match/explicit-arm alt)
                                          ctor-name (name/from-string
                                                     (let [c (str (or ctor 'nil))]
                                                       (if (.startsWith c (str ind-name ".")) c (str ind-name "." c))))
                                          ci (env/lookup environment ctor-name)
                                          ;; the matcher's own field-consumption rules decide
                                          ;; which written name is which field
                                          ih-fields
                                          (when (and ci fields)
                                            (into {} (map (fn [[field-name binder]]
                                                            [(symbol (str "ih_" field-name)) binder])
                                                          (surface-match/written-field-names
                                                           environment ctor-name fields))))]
                                      (apply list (concat (butlast alt)
                                                          [(rewrite-rhs body ih-fields rec-pos
                                                                        (binder-symbols fields))]))))
                                  (drop 4 form))]
                    (apply list (concat (take 4 form) alts)))
                  :else form))]
        (rewrite-leading body-form)))))

(clojure.core/defn define-verified
  "Define a verified function. Auto-detects structural recursion; if the recursion is not
   structural, tries lean4's GuessLex (single Nat measure, then lexicographic pairs) and
   redirects to well-founded recursion when a decreasing measure is found. General loop/recur
   forms are hoisted into synthesized WF helper functions first. Returns the compiled Clojure fn;
   the structural path records equation-generation exceptions at metadata :equation-generation/:errors."
  [fn-name params ret-type-form body-form]
  (atomic-definition
   (fn []
     (let [param-names (mapv first (parse-params params))
           ;; a long explicit List.cons spine (generated code writes one) becomes Lean's
           ;; balanced let tree before any pass recurses over it
           body-form (list-literal/shallow-spines body-form)
           body-form (hoist-loops! fn-name param-names body-form)
           body-form (expand-explicit-ih (env) fn-name param-names body-form)]
       (try
         (define-verified-impl fn-name params ret-type-form body-form)
         (catch clojure.lang.ExceptionInfo e
           (if (= ::redirect-wf (:kind (ex-data e)))
             (define-verified-wf fn-name params ret-type-form body-form (:measure (ex-data e)))
             (throw e))))))))

(clojure.core/defn- recursor-app-info [env head args]
  ;; Lean Meta/Match/MatcherInfo.lean isMatcherAppCore? accepts >= arity;
  ;; Eqns.lean findMatchToSplit? reads discriminants at their recorded positions.
  (when (and (e/const? head)
             (.endsWith ^String (name/->string (e/const-name head)) ".rec"))
    (when-let [^ConstantInfo ci (env/lookup env (e/const-name head))]
      (when (= :recursor (env/ci-tag ci))
        (let [major-pos (+ (.numParams ci) (.numMotives ci) (.numMinors ci) (.numIndices ci))
              arity (inc major-pos)]
          (when (>= (count args) arity)
            {:major-pos major-pos :major (nth args major-pos) :arity arity}))))))

(clojure.core/defn- recursive-implementation-app? [env head]
  ;; Eqns.lean findMatchToSplit? does not descend into recursive implementations.
  ;; Surface matches use .rec instead of named MatcherInfo declarations: only
  ;; eliminations without recursive fields may play that matcher role here.
  (when (e/const? head)
    (let [nm (name/->string (e/const-name head))
          ^ConstantInfo ci (env/lookup env (e/const-name head))]
      (or (= nm "WellFounded.fix")
          (re-find #"\.brecOn(_\d+)?$" nm)
          (and ci (= :recursor (env/ci-tag ci))
               (some (fn [rule]
                       (let [^ConstantInfo ctor (env/lookup! env (.ctor ^ansatz.kernel.ConstantInfo$RecursorRule rule))
                             ^ConstantInfo ind (env/lookup! env (.inductName ctor))]
                         (.isRec ind)))
                     (.rules ci)))))))

(clojure.core/defn- recursor-equations?
  "Is `body` (the definition's value, `n` parameters) a recursor application on one of its
   parameters (an explicit-IH or expression-only definition), whose equations are per constructor?"
  [env body n]
  (let [peeled (loop [e body i 0] (if (and (< i n) (e/lam? e)) (recur (e/lam-body e) (inc i)) e))
        [rec-head rec-args] (e/get-app-fn-args peeled)
        major (:major (recursor-app-info env rec-head rec-args))]
    (boolean (and major (e/bvar? major) (< (e/bvar-idx major) n)))))

(clojure.core/defn- equation-whnf [env lctx expr allowed]
  ;; Lean Eqns.lean findMatchToSplit? avoids unfolding nested recursive calls.
  (let [tc (ansatz.kernel.TypeChecker. env)]
    (.setFuel tc (int config/*default-fuel*))
    (.setTransparency tc 0)
    (.setDeltaAllowSet tc (java.util.HashSet. ^java.util.Collection allowed))
    (doseq [[fid decl] lctx]
      (.addLocal tc (long fid) (:name decl) (:type decl)))
    (.whnf (.getReducer tc) expr)))

(clojure.core/defn- install-unfold-equation! [eqn-env fn-name body]
  ;; Lean Elab/PreDefinition/Eqns.lean unfoldThmType opens the VALUE's lambdaTelescope;
  ;; its result may itself be a function represented by a recursor application.
  (let [[binders rhs]
        (loop [rhs body binders []]
          (if (e/lam? rhs)
            (let [fid (+ 8300000 (count binders)) fv (e/fvar fid)]
              (recur (e/instantiate1 (e/lam-body rhs) fv)
                     (conj binders [fid (e/lam-name rhs) (e/lam-type rhs) (e/lam-info rhs)])))
            [binders rhs]))
        st (reduce (fn [st [fid nm ty]] (update st :lctx red/lctx-add-local fid (str nm) ty))
                   (tc/mk-tc-state @eqn-env) binders)
        ret (tc/infer-type st rhs)
        sort (tc/infer-type st ret)
        u (e/sort-level (red/whnf @eqn-env sort (:lctx st)))
        lhs (reduce e/app (e/const' (name/from-string (str fn-name)) [])
                    (map (comp e/fvar first) binders))
        close (fn [mk expr]
                (reduce (fn [expr [fid nm ty info]]
                          (mk nm ty (e/abstract1 expr fid) info))
                        expr (reverse binders)))
        eq-type (close e/forall' (e/app* (e/const' (name/from-string "Eq") [u]) ret lhs rhs))
        eq-proof (close e/lam (e/app* (e/const' (name/from-string "Eq.refl") [u]) ret lhs))]
    (let [eqn-name (name/from-string (str fn-name ".eq_1"))]
      (swap! eqn-env env/check-constant (env/mk-thm eqn-name [] eq-type eq-proof))
      eqn-name)))

(clojure.core/defn- report-equation-error! [errors lemma cause]
  ;; Lean Elab/PreDefinition/Eqns.lean mkEqnProof reports generation errors.
  ;; Keep the verified definition available, but always report failed equations.
  (let [error (ex-info (str "Equation generation failed for " lemma ": " (.getMessage cause))
                       {:kind :equation-generation-error :lemma (str lemma)} cause)]
    (swap! errors conj error)
    (binding [*out* *err*] (println "WARNING:" (.getMessage error)))))

(clojure.core/defn- expr-fvar-ids [expr]
  (if-not (e/has-fvar-flag expr)
    #{}
    (case (e/tag expr)
      :fvar #{(e/fvar-id expr)}
      :app (into (expr-fvar-ids (e/app-fn expr)) (expr-fvar-ids (e/app-arg expr)))
      :lam (into (expr-fvar-ids (e/lam-type expr)) (expr-fvar-ids (e/lam-body expr)))
      :forall (into (expr-fvar-ids (e/forall-type expr)) (expr-fvar-ids (e/forall-body expr)))
      :let (into (expr-fvar-ids (e/let-type expr))
                 (concat (expr-fvar-ids (e/let-value expr))
                         (expr-fvar-ids (e/let-body expr))))
      :proj (expr-fvar-ids (e/proj-struct expr))
      :mdata (expr-fvar-ids (e/mdata-expr expr))
      #{})))

(clojure.core/defn- definition-equations
  "Lean getEqnsFor? for a recursive (or recursor-elaborated) definition of `define-verified`
   (Structural/Eqns.lean mkEqns; the explicit-IH recursor path is Ansatz's own): its equations
   realized into `environment`, with their inventory registered (registerEqnThms). `info` is what
   the definition recorded at admission (its :eqn-info). Returns {:env :added}."
  [environment {:keys [fn-name n pairs body-ansatz body-expr self-fvar-id structural-matcher?
                       leading-match-body rec-pos generalized-self-params?] :as info}]
  (let [cname (name/from-string (str fn-name))
        eqn-env (atom environment)
        equation-errors (atom [])
        equation-names (atom [])
        equation-auxiliaries (atom [])
        ;; Generate equation theorems for simp (Lean 4's getEqnsFor? pattern).
        ;; Uses fvar-based open/close: create fvars for params+fields,
        ;; WHNF-reduce with fvars, then abstract-many to get correct bvars.
        _ (try
            (let [env' @eqn-env
                  ;; Find the outermost recursor in the body
                  peeled (loop [e body-ansatz i 0]
                           (if (and (< i n) (e/lam? e))
                             (recur (e/lam-body e) (inc i))
                             e))
                  [rec-head rec-args] (e/get-app-fn-args peeled)
                  rec-info (recursor-app-info env' rec-head rec-args)
                  major (:major rec-info)
                  ;; A generalized motive overapplies the recursor with its varying
                  ;; parameters. The major premise still selects constructor equations.
                  ctor-eq? (and rec-info
                                (e/bvar? major) (< (e/bvar-idx major) n))
                  _ (when (and (not ctor-eq?) (not structural-matcher?))
                      (let [eqn (install-unfold-equation! eqn-env fn-name body-ansatz)]
                        (swap! equation-names conj [cname eqn])))]
              (when ctor-eq?
                (let [^ConstantInfo rci (env/lookup env' (e/const-name rec-head))
                      np (.numParams rci)
                      ind-name-str (subs (name/->string (e/const-name rec-head)) 0
                                         (- (count (name/->string (e/const-name rec-head))) 4))
                      ^ConstantInfo ind-ci (env/lookup env' (name/from-string ind-name-str))
                      ctor-names (.ctors ind-ci)
                      ;; Determine discriminant position from recursor major premise.
                      ;; bvar(k) in the peeled body = param at position (n - 1 - k).
                      discr-pos (- n 1 (e/bvar-idx major))
                      n-non-discr (dec n)
                      ;; positions of the non-discriminant params (the fixed prefix + any
                      ;; trailing carried params), in order — used to map a loose param-bvar
                      ;; in the peeled body back to the eq-gen's param fvar.
                      non-discr-indices (vec (remove #{discr-pos} (range n)))]
                  (doseq [i (range (count ctor-names))]
                    (try
                      (let [ctor-name (nth ctor-names i)
                            ^ConstantInfo ctor-ci (env/lookup env' ctor-name)
                            nf (.numFields ctor-ci)
                            cnp (.numParams ctor-ci)
                            ;; Create fvars for non-discriminant params and ctor fields
                            fv-base 8200000
                            param-fvids (mapv #(+ fv-base %) (range n-non-discr))
                            field-fvids (mapv #(+ fv-base n-non-discr %) (range nf))
                            all-fvids (vec (concat param-fvids field-fvids))
                            param-fvars (mapv e/fvar param-fvids)
                            field-fvars (mapv e/fvar field-fvids)
                            ;; Inductive type params (e.g. `S` in `List S`) = the args applied to the
                            ;; inductive in the DISCRIMINANT's type. Derive the discriminant's type by
                            ;; peeling the fn type telescope, instantiating each earlier binder with
                            ;; its eq-gen param fvar — for a polymorphic fn this resolves `S` to the S
                            ;; param fvar (no loose bvar, no placeholder fvar leak into field-types).
                            fn-type (.type ^ConstantInfo (env/lookup env' cname))
                            discr-type (loop [t fn-type p 0]
                                         (cond (not (e/forall? t)) t
                                               (= p discr-pos) (e/forall-type t)
                                               :else (recur (e/instantiate1 (e/forall-body t)
                                                                            (nth param-fvars (.indexOf ^java.util.List non-discr-indices p)))
                                                            (inc p))))
                            ind-type-params (vec (take np (e/get-app-args discr-type)))
                            ;; Constructor levels
                            ctor-levels (let [clps (vec (.levelParams ctor-ci))
                                              rlps (vec (.levelParams rci))
                                              rlevs (e/const-levels rec-head)]
                                          (mapv (fn [clp]
                                                  (let [idx (.indexOf rlps clp)]
                                                    (if (>= idx 0) (nth rlevs idx) lvl/zero)))
                                                clps))
                            ;; Build ctor-app and LHS with fvars.
                            ;; Place ctor-app at the discriminant position, other params around it.
                            ctor-app (reduce e/app (e/const' ctor-name ctor-levels)
                                             (concat ind-type-params field-fvars))
                            lhs-args (let [pv (vec param-fvars)]
                                       (into (into (subvec pv 0 discr-pos) [ctor-app])
                                             (subvec pv discr-pos)))
                            lhs (reduce e/app (e/const' cname []) lhs-args)
                            ;; Get field types by peeling ctor type (with levels instantiated)
                            ctor-type-inst (let [clps (vec (.levelParams ctor-ci))
                                                 subst (zipmap clps ctor-levels)]
                                             (if (seq subst)
                                               (e/instantiate-level-params (.type ctor-ci) subst)
                                               (.type ctor-ci)))
                            field-types (loop [t ctor-type-inst skip cnp j 0 acc []]
                                          (if (or (not (e/forall? t)) (>= j nf)) acc
                                              (if (pos? skip)
                                                (let [sub (if (< (- cnp skip) (count ind-type-params))
                                                            (nth ind-type-params (- cnp skip))
                                                            (e/sort' lvl/zero))]
                                                  (recur (e/instantiate1 (e/forall-body t) sub) (dec skip) j acc))
                                                (recur (e/instantiate1 (e/forall-body t) (nth field-fvars j))
                                                       0 (inc j) (conj acc (e/forall-type t))))))
                            ;; Non-discriminant param types, for the WHNF lctx. Peel the FUNCTION's
                            ;; type telescope instantiating each binder with its eq-gen repr (param
                            ;; fvar, or the ctor-app at the discriminant) — this yields the correctly
                            ;; DEPENDENT types (e.g. m : WAddMonoid S with S the eq-gen's S fvar).
                            ;; Re-elaborating the surface form standalone fails on polymorphic /
                            ;; instance params (`(WAddMonoid S)` → "Unknown constant: S").
                            reprs (mapv (fn [p]
                                          (if (= p discr-pos) ctor-app
                                              (nth param-fvars (.indexOf ^java.util.List non-discr-indices p))))
                                        (range n))
                            param-types (loop [t fn-type p 0 acc []]
                                          (if (or (>= p n) (not (e/forall? t))) acc
                                              (recur (e/instantiate1 (e/forall-body t) (nth reprs p))
                                                     (inc p)
                                                     (if (= p discr-pos) acc (conj acc (e/forall-type t))))))
                            ;; Return type in THIS eq-gen's param fvars (peel all binders). The
                            ;; elaborator's :ret-ansatz references elab-signature's own param fvars
                            ;; (wf-fix-fresh ids) which are NOT abstracted — for a polymorphic fn
                            ;; (ret = S) that fvar would leak into the equation as "Unknown free
                            ;; variable". Reconstruct ret over param-fvars so it abstracts cleanly.
                            ret-eq (loop [t fn-type p 0]
                                     (if (or (>= p n) (not (e/forall? t))) t
                                         (recur (e/instantiate1 (e/forall-body t) (nth reprs p)) (inc p))))
                            st' (reduce (fn [s [fid nm tp]]
                                          (update s :lctx red/lctx-add-local fid nm tp))
                                        (tc/mk-tc-state env')
                                        (concat (map vector param-fvids
                                                     (map #(str (first (nth (vec pairs) (nth non-discr-indices %)))) (range n-non-discr))
                                                     param-types)
                                                (map vector field-fvids
                                                     (map #(str "f" %) (range nf))
                                                     field-types)))
                            ;; Build RHS using RESTRICTED WHNF (Lean 4: withReducible).
                            ;; Use transparency mode 0 (reducible) with only the function
                            ;; being defined + its recursor in the allow set.
                            ;; This reduces the match/recursor (iota) but NOT + or other fns.
                            rhs-raw
                            (let [tc-eq (ansatz.kernel.TypeChecker. env')
                                  allow-set (java.util.HashSet.)
                                  rec-name-obj (e/const-name rec-head)]
                              ;; Allow ONLY the function being defined to be delta-unfolded.
                              ;; Iota reduction (recursor matching) is always allowed — it's
                              ;; not delta. This means: llen unfolds → List.rec exposed →
                              ;; iota selects cons branch → result has 1 + llen tail.
                              ;; The + is NOT unfolded because it's not in the allow set.
                              (.add allow-set cname)
                              (.setFuel tc-eq 5000000)
                              (.setTransparency tc-eq 0)
                              (.setDeltaAllowSet tc-eq allow-set)
                              ;; Add fvars to lctx
                              (doseq [[fid nm tp] (concat
                                                   (map vector param-fvids
                                                        (map #(str (first (nth (vec pairs) (nth non-discr-indices %)))) (range n-non-discr))
                                                        param-types)
                                                   (map vector field-fvids
                                                        (map #(str "f" %) (range nf))
                                                        field-types))]
                                (.addLocal tc-eq (long fid) (str nm) tp))
                              ;; WHNF with restricted transparency
                              (.whnf (.getReducer tc-eq) lhs))
                            ;; Replace recursive recursor patterns with function calls.
                            ;; Lean 4: equation theorems show f(args) not raw recursors.
                            ;; The rec parameter in the cons-case gets substituted during
                            ;; iota reduction with the full recursor applied to the tail.
                            ;; We compute that exact expression and replace all occurrences
                            ;; with f(tail_fvar). This is Lean 4's replaceRecApps equivalent.
                            rec-args (vec (e/get-app-args peeled))
                            ;; The rec value = full recursor applied to the tail fvar.
                            ;; It's the same as the function body but with tail fvar as scrutinee.
                            ;; Replace every recursive field, including both subtrees of a tree.
                            rec-field-indices (keep-indexed
                                               (fn [j ft]
                                                 (let [[fh _] (e/get-app-fn-args ft)]
                                                   (when (and (e/const? fh)
                                                              (= (name/->string (e/const-name fh)) ind-name-str))
                                                     j)))
                                               field-types)
                            rhs-clean
                            (reduce
                             (fn [rhs rec-field-idx]
                               (try
                              ;; Build the rec-value by instantiating the body with the
                              ;; ACTUAL constructor args (including l=ctor-app), then
                              ;; replacing the major premise with tail-fvar.
                              ;; Lean 4: replaceRecApps finds .brecOn/.below references.
                              ;; Our approach: the rec-value has l=ctor-app baked in
                              ;; (from the outer beta reduction), matching the RHS.
                                 (let [tail-fvar (nth field-fvars rec-field-idx)
                                    ;; Instantiate body with params + ctor-app for the discriminant
                                       ^ConstantInfo fn-ci (env/lookup env' cname)
                                       fn-body (.value fn-ci)
                                    ;; Instantiate outer lambdas with param fvars and ctor-app
                                    ;; Args in original parameter order: insert ctor-app at discr-pos
                                       inst-args (let [pv (vec param-fvars)]
                                                   (into (into (subvec pv 0 discr-pos) [ctor-app])
                                                         (subvec pv discr-pos)))
                                       inst-body (loop [b fn-body fvs inst-args]
                                                   (if (empty? fvs) b
                                                       (recur (e/instantiate1 (e/lam-body b) (first fvs))
                                                              (rest fvs))))
                                    ;; inst-body is the rec application with all params substituted.
                                    ;; The major premise precedes generalized motive arguments.
                                       [inst-head inst-args] (e/get-app-fn-args inst-body)
                                       rec-val (reduce e/app inst-head
                                                       (assoc (vec inst-args) (:major-pos rec-info) tail-fvar))
                                    ;; The function call to replace with
                                    ;; Place tail-fvar at discriminant position
                                       f-call-args (let [pv (vec param-fvars)]
                                                     (into (into (subvec pv 0 discr-pos) [tail-fvar])
                                                           (subvec pv discr-pos)))
                                       f-call (reduce e/app (e/const' cname []) f-call-args)
                                    ;; Find and replace rec-val with f-call in the RHS
                                       replace-fn (fn replace-rv [expr]
                                                    (let [[eh ea] (e/get-app-fn-args expr)
                                                          generalized-args
                                                          (when (and generalized-self-params?
                                                                     (= eh inst-head)
                                                                     (>= (count ea) (:arity rec-info))
                                                                     (= (subvec (vec ea) 0 (:major-pos rec-info))
                                                                        (subvec (vec inst-args) 0 (:major-pos rec-info)))
                                                                     (= (nth ea (:major-pos rec-info)) tail-fvar)
                                                                     (= (- (count ea) (:arity rec-info)) n-non-discr))
                                                            (subvec (vec ea) (:arity rec-info)))]
                                                      (cond
                                                        generalized-args
                                                        (reduce e/app (e/const' cname [])
                                                                (into (into (subvec generalized-args 0 discr-pos)
                                                                            [tail-fvar])
                                                                      (subvec generalized-args discr-pos)))
                                                        (= expr rec-val) f-call
                                                        :else
                                                        (case (e/tag expr)
                                                          :app (let [nf (replace-rv (e/app-fn expr))
                                                                     na (replace-rv (e/app-arg expr))]
                                                                 (if (and (identical? nf (e/app-fn expr))
                                                                          (identical? na (e/app-arg expr)))
                                                                   expr (e/app nf na)))
                                                          :lam (let [nb (replace-rv (e/lam-body expr))]
                                                                 (if (identical? nb (e/lam-body expr))
                                                                   expr (e/lam (e/lam-name expr) (e/lam-type expr)
                                                                               nb (e/lam-info expr))))
                                                          expr))))]
                                   (replace-fn rhs))
                                 (catch Exception ex
                                   (report-equation-error! equation-errors (str fn-name ".eq_" (inc i) " recursive calls") ex)
                                   rhs)))
                             rhs-raw rec-field-indices)
                            ;; Create auxiliary matcher definitions for stuck inner recursors
                            ;; (Lean 4: each match expression becomes a named matcher).
                            ;; Replace stuck recursors in the RHS with calls to auxiliaries.
                            ;; Each auxiliary gets its own equation theorems.
                            rhs-with-aux
                            (try
                              (let [aux-counter (atom 0)
                                    create-aux (fn create-aux [st rhs]
                                                 (let [[h as] (e/get-app-fn-args rhs)
                                                       blocked? (recursive-implementation-app? @eqn-env h)
                                                       rec-info (when-not blocked? (recursor-app-info @eqn-env h as))]
                                                   (if blocked?
                                                     rhs
                                                     (if (and rec-info (e/fvar? (:major rec-info)))
                                            ;; Found a stuck recursor — create auxiliary definition
                                                       (let [scrut-fvar-id (e/fvar-id (:major rec-info))
                                                  ;; Collect all fvars actually used in this stuck expression.
                                                  ;; This ensures deeper recursive calls capture the right context.
                                                             expr-fvars (let [acc (atom #{})]
                                                                          (letfn [(walk [e]
                                                                                    (when (e/has-fvar-flag e)
                                                                                      (case (e/tag e)
                                                                                        :fvar (swap! acc conj (e/fvar-id e))
                                                                                        :app (do (walk (e/app-fn e)) (walk (e/app-arg e)))
                                                                                        :lam (do (walk (e/lam-type e)) (walk (e/lam-body e)))
                                                                                        :forall (do (walk (e/forall-type e)) (walk (e/forall-body e)))
                                                                                        nil)))]
                                                                            (walk rhs))
                                                                          @acc)
                                                             all-fv-ids (vec (remove #{scrut-fvar-id}
                                                                                     (sort (disj expr-fvars scrut-fvar-id))))
                                                  ;; The auxiliary takes: all free vars + the scrutinee as last param
                                                             aux-fvids (conj all-fv-ids scrut-fvar-id)
                                                             aux-n (swap! aux-counter inc)
                                                             aux-name-str (str fn-name "._match_" aux-n)
                                                             aux-cname (name/from-string aux-name-str)
                                                  ;; Build aux body: abstract fvars from rhs, wrap in lambdas
                                                             aux-body-abs (e/abstract-many rhs aux-fvids)
                                                             aux-fvar-types (mapv (fn [fid]
                                                                                    (let [d (get-in st [:lctx fid])]
                                                                                      (or (:type d) (e/sort' lvl/zero))))
                                                                                  aux-fvids)
                                                             aux-body (loop [j (dec (count aux-fvids)) body aux-body-abs]
                                                                        (if (< j 0) body
                                                                            (let [fid (nth aux-fvids j)
                                                                                  ft (nth aux-fvar-types j)
                                                                                  nm (or (:name (get-in st [:lctx fid])) (str "x" j))]
                                                                              (recur (dec j) (e/lam nm (e/abstract-many ft (subvec aux-fvids 0 j)) body :default)))))
                                                  ;; Infer aux type from body
                                                             aux-type (try
                                                                        (let [tc-aux (ansatz.kernel.TypeChecker. @eqn-env)]
                                                                          (.setFuel tc-aux (int config/*default-fuel*))
                                                                          (.inferType tc-aux aux-body))
                                                                        (catch Exception ex
                                                                          (report-equation-error! equation-errors aux-name-str ex)
                                                                          nil))]
                                                         (if-not aux-type
                                                           rhs  ;; fallback: return original stuck expr
                                                           (do ;; Register the auxiliary definition
                                                             (swap! eqn-env env/check-constant
                                                                    (env/mk-def aux-cname [] aux-type aux-body))
                                                             (swap! equation-auxiliaries conj aux-cname)
                                                ;; Generate equation theorems for the auxiliary
                                                ;; (Use a simple approach: the aux matches on its last param)
                                                             (try
                                                               (let [irci (env/lookup @eqn-env (e/const-name h))
                                                                     iind-str (let [s (name/->string (e/const-name h))]
                                                                                (subs s 0 (- (count s) 4)))
                                                                     iind-ci (env/lookup @eqn-env (name/from-string iind-str))
                                                                     ictors (.ctors iind-ci) inp (.numParams irci)
                                                                     iparams (vec (take inp as))
                                                                     ilevels (e/const-levels h)
                                                                     n-aux (count aux-fvids)]
                                                                 (doseq [ci-idx (range (count ictors))]
                                                                   (try
                                                                     (let [icn (nth ictors ci-idx)
                                                                           ^ConstantInfo icci (env/lookup @eqn-env icn)
                                                                           inf (.numFields icci) icnp (.numParams icci)
                                                              ;; Create fvars for ctor fields
                                                                           cf-base (+ fv-base 5000000 (* aux-n 10000) (* ci-idx 100))
                                                                           cf-fvids (mapv #(+ cf-base %) (range inf))
                                                                           cf-fvars (mapv e/fvar cf-fvids)
                                                              ;; Ctor field types
                                                                           ict-sub (zipmap (vec (.levelParams icci)) (vec (rest ilevels)))
                                                                           ict-inst (if (seq ict-sub) (e/instantiate-level-params (.type icci) ict-sub) (.type icci))
                                                                           cf-types (loop [t ict-inst sk icnp j 0 acc []]
                                                                                      (if (or (not (e/forall? t)) (>= j inf)) acc
                                                                                          (if (pos? sk)
                                                                                            (recur (e/instantiate1 (e/forall-body t)
                                                                                                                   (if (< (- icnp sk) (count iparams))
                                                                                                                     (nth iparams (- icnp sk)) (e/sort' lvl/zero)))
                                                                                                   (dec sk) j acc)
                                                                                            (recur (e/instantiate1 (e/forall-body t) (nth cf-fvars j))
                                                                                                   0 (inc j) (conj acc (e/forall-type t))))))
                                                              ;; Build ctor application
                                                                           ica (reduce e/app (e/const' icn (vec (rest ilevels)))
                                                                                       (concat iparams cf-fvars))
                                                              ;; LHS: aux(params..., ctor-app)
                                                                           aux-lhs (reduce e/app (e/const' aux-cname [])
                                                                                           (concat (mapv e/fvar all-fv-ids) [ica]))
                                                              ;; RHS: WHNF of aux applied to concrete ctor.
                                                              ;; Use CURRENT env (includes aux def) for TC state.
                                                                           st-cf (reduce (fn [s [fid nm tp]]
                                                                                           (update s :lctx red/lctx-add-local fid nm tp))
                                                                                         (assoc (tc/mk-tc-state @eqn-env) :lctx (:lctx st))
                                                                                         (map vector cf-fvids
                                                                                              (map #(str "cf" %) (range inf)) cf-types))
                                                                           aux-rhs-raw (equation-whnf @eqn-env (:lctx st-cf) aux-lhs [aux-cname])
                                                              ;; Recursively replace stuck recursors in the aux RHS
                                                                           aux-rhs (create-aux st-cf aux-rhs-raw)
                                                              ;; Build equation: ∀ params fields, aux(params, ctor) = rhs
                                                                             ;; MatchEqs.lean getEquationsForImpl builds mkEq in
                                                                             ;; the alternative telescope, using this auxiliary's result.
                                                                           aux-ret (tc/infer-type st-cf aux-lhs)
                                                                           aux-sort (red/whnf @eqn-env (tc/infer-type st-cf aux-ret) (:lctx st-cf))
                                                                           aux-level (e/sort-level aux-sort)
                                                                           eq-body (e/app* (e/const' (name/from-string "Eq") [aux-level])
                                                                                           aux-ret aux-lhs aux-rhs)
                                                                           all-eq-fvids (vec (distinct (concat all-fv-ids cf-fvids)))
                                                                           all-eq-types (vec (concat (mapv (fn [fid] (or (:type (get-in st-cf [:lctx fid])) (e/sort' lvl/zero))) all-fv-ids)
                                                                                                     cf-types))
                                                                           abs-eq2 (e/abstract-many eq-body all-eq-fvids)
                                                                           full-eq-type (loop [j (dec (count all-eq-fvids)) body abs-eq2]
                                                                                          (if (< j 0) body
                                                                                              (recur (dec j) (e/forall' (str "p" j) (e/abstract-many (nth all-eq-types j) (subvec all-eq-fvids 0 j)) body :default))))
                                                                           rfl-pf (e/app* (e/const' (name/from-string "Eq.refl") [aux-level])
                                                                                          aux-ret aux-lhs)
                                                                           abs-pf (e/abstract-many rfl-pf all-eq-fvids)
                                                                           full-pf (loop [j (dec (count all-eq-fvids)) body abs-pf]
                                                                                     (if (< j 0) body
                                                                                         (recur (dec j) (e/lam (str "p" j) (e/abstract-many (nth all-eq-types j) (subvec all-eq-fvids 0 j)) body :default))))
                                                                           eqn-nm (name/from-string (str aux-name-str ".eq_" (inc ci-idx)))]
                                                          ;; Verify and register
                                                                       (let [tc-v (ansatz.kernel.TypeChecker. @eqn-env)]
                                                                         (.setFuel tc-v (int config/*default-fuel*))
                                                                         (.inferType tc-v full-pf)
                                                                         (swap! eqn-env env/check-constant (env/mk-thm eqn-nm [] full-eq-type full-pf))
                                                                         (swap! equation-names conj [aux-cname eqn-nm])
                                                                         (when *verbose* (println (str "  ✓ " aux-name-str ".eq_" (inc ci-idx))))))
                                                                     (catch Exception ex
                                                                       (report-equation-error! equation-errors
                                                                                               (str aux-name-str ".eq_" (inc ci-idx)) ex)))))
                                                               (catch Exception ex
                                                                 (report-equation-error! equation-errors (str aux-name-str ".eq_*") ex)))
                                                ;; Return call to the auxiliary instead of the stuck recursor
                                                             (reduce e/app (e/const' aux-cname []) (mapv e/fvar aux-fvids)))))
                                            ;; No stuck recursor at top — recurse into sub-expressions
                                                       (if (e/app? rhs)
                                                         (let [f (create-aux st (e/app-fn rhs))
                                                               a (create-aux st (e/app-arg rhs))]
                                                           (if (and (identical? f (e/app-fn rhs)) (identical? a (e/app-arg rhs)))
                                                             rhs (e/app f a)))
                                                         rhs)))))]
                                (create-aux st' rhs-clean))
                              (catch Exception ex
                                (report-equation-error! equation-errors (str fn-name ".eq_" (inc i) " auxiliaries") ex)
                                rhs-clean))
                            ;; Split inner stuck recursors (Lean 4: mkEqnTypes splitMatch?).
                            ;; KEEP the general equation (matches opaque args via star-key)
                            ;; AND add split variants (match concrete constructors).
                            split-equations
                            (try
                              (let [split-counter (atom 0)]
                                (letfn [(find-stuck [expr]
                                          (let [[h as] (e/get-app-fn-args expr)
                                                rec-info (recursor-app-info env' h as)]
                                            (cond
                                              (recursive-implementation-app? env' h) nil
                                              (and rec-info (e/fvar? (:major rec-info)))
                                              {:rec-head h :rec-args (vec as) :scrut-fvar (e/fvar-id (:major rec-info))}
                                              (e/app? expr)
                                              (or (find-stuck (e/app-fn expr)) (find-stuck (e/app-arg expr)))
                                              :else nil)))
                                        (split-rec [st rhs the-lhs xfvids xtypes sfx depth]
                                          (when-let [{:keys [rec-head rec-args scrut-fvar]} (find-stuck rhs)]
                                            (let [irci (env/lookup env' (e/const-name rec-head))
                                                  iind-str (let [s (name/->string (e/const-name rec-head))]
                                                             (subs s 0 (- (count s) 4)))
                                                  iind-ci (env/lookup env' (name/from-string iind-str))
                                                  ictors (.ctors iind-ci) inp (.numParams irci)
                                                  iparams (vec (take inp rec-args))
                                                  ilevels (e/const-levels rec-head)]
                                              (vec (mapcat
                                                    (fn [ci-idx]
                                                      (try
                                                        (let [icn (nth ictors ci-idx)
                                                              ^ConstantInfo icci (env/lookup env' icn)
                                                              inf (.numFields icci) icnp (.numParams icci)
                                                              base (+ fv-base n-non-discr nf (count xfvids)
                                                                      (* ci-idx 100) (* depth 1000))
                                                              iffids (mapv #(+ base %) (range inf))
                                                              iffvars (mapv e/fvar iffids)
                                                              ict-sub (zipmap (vec (.levelParams icci)) (vec (rest ilevels)))
                                                              ict-inst (let [raw (.type icci)]
                                                                         (if (seq ict-sub) (e/instantiate-level-params raw ict-sub) raw))
                                                              iftypes (loop [t ict-inst sk icnp j 0 acc []]
                                                                        (if (or (not (e/forall? t)) (>= j inf)) acc
                                                                            (if (pos? sk)
                                                                              (recur (e/instantiate1 (e/forall-body t)
                                                                                                     (if (< (- icnp sk) (count iparams))
                                                                                                       (nth iparams (- icnp sk)) (e/sort' lvl/zero)))
                                                                                     (dec sk) j acc)
                                                                              (recur (e/instantiate1 (e/forall-body t) (nth iffvars j))
                                                                                     0 (inc j) (conj acc (e/forall-type t))))))
                                                              ica (reduce e/app (e/const' icn (vec (rest ilevels)))
                                                                          (concat iparams iffvars))
                                                              rhs' (e/instantiate1 (e/abstract1 rhs scrut-fvar) ica)
                                                              lhs' (e/instantiate1 (e/abstract1 the-lhs scrut-fvar) ica)
                                                              st' (reduce (fn [s [fid nm tp]]
                                                                            (update s :lctx red/lctx-add-local fid nm tp))
                                                                          st (map vector iffids
                                                                                  (map #(str "g" %) (range inf)) iftypes))
                                                              rhs-r (equation-whnf env' (:lctx st') rhs' [])]
                                                           ;; Recurse for deeper splits
                                                          (or (split-rec st' rhs-r lhs' (vec (concat xfvids iffids))
                                                                         (vec (concat xtypes iftypes))
                                                                         (+ (* sfx 10) (inc ci-idx)) (inc depth))
                                                               ;; Leaf: use flat sequential numbering (Lean 4 style)
                                                              (let [n (swap! split-counter inc)]
                                                                [{:rhs rhs-r :lhs lhs' :extra-fvids (vec (concat xfvids iffids))
                                                                  :extra-types (vec (concat xtypes iftypes))
                                                                  :suffix (str "s" n)}])))
                                                        (catch Exception ex
                                                          (report-equation-error! equation-errors (str fn-name ".eq_" (inc i) " split " (inc ci-idx)) ex)
                                                          nil)))
                                                    (range (count ictors)))))))]
                                  (split-rec st' rhs-clean lhs [] [] 0 0)))
                              (catch Exception ex
                                (report-equation-error! equation-errors (str fn-name ".eq_" (inc i) " splits") ex)
                                nil))
                            ;; Following Lean 4 (mkEqnTypes/splitMatch?): when leaf-level
                            ;; split equations exist, use ONLY them — each has a concrete
                            ;; constructor pattern. Falls back to general equation only
                            ;; when no splits exist (e.g., Bool inner match).
                            equations (if (seq split-equations)
                                        (vec split-equations)
                                        [{:rhs rhs-clean :condition nil :suffix nil}])]
                        ;; Build and register each equation using abstract-many
                        (doseq [[_ {:keys [rhs lhs extra-fvids extra-types condition suffix]
                                    :or {lhs lhs extra-fvids [] extra-types []}}]
                                (map-indexed vector equations)]
                          (let [;; Collect fvars actually used in LHS and RHS.
                                ;; Split equations may have "phantom" field fvars replaced
                                ;; by inner constructors. Exclude these (Lean 4 style).
                                used-fvars (let [acc (atom #{})]
                                             (letfn [(walk [e]
                                                       (when (e/has-fvar-flag e)
                                                         (case (e/tag e)
                                                           :fvar (swap! acc conj (e/fvar-id e))
                                                           :app (do (walk (e/app-fn e)) (walk (e/app-arg e)))
                                                           :lam (do (walk (e/lam-type e)) (walk (e/lam-body e)))
                                                           :forall (do (walk (e/forall-type e)) (walk (e/forall-body e)))
                                                           nil)))]
                                               (walk lhs) (walk rhs))
                                             @acc)
                                all-fv-pairs (filterv (fn [[fid _]] (contains? used-fvars fid))
                                                      (map vector
                                                           (concat field-fvids extra-fvids)
                                                           (concat field-types extra-types)))
                                all-fvids (mapv first all-fv-pairs)
                                all-ftypes (mapv second all-fv-pairs)
                                all-nf (count all-fvids)
                                ;; Eq ret_type lhs rhs (all with fvars)
                                eq-body (e/app* (e/const' (name/from-string "Eq") [(lvl/succ lvl/zero)])
                                                ret-eq lhs rhs)
                                eq-body (if condition (e/arrow condition eq-body) eq-body)
                                abstracted-type
                                (e/abstract-many eq-body (vec (concat param-fvids all-fvids)))
                                ;; Wrap in foralls: all fields then params (right to left). A binder
                                ;; TYPE may depend on earlier binders (a polymorphic field `head : S`,
                                ;; an instance param `m : WAddMonoid S`); abstract those earlier fvars
                                ;; out of each binder type — params are outermost, then fields — so the
                                ;; telescope is well-scoped (else S leaks as "Unknown free variable").
                                full-type (loop [j (dec all-nf) body abstracted-type]
                                            (if (< j 0) body
                                                (recur (dec j)
                                                       (e/forall' (if (< j nf) (str "f" j) (str "g" (- j nf)))
                                                                  (e/abstract-many (nth all-ftypes j)
                                                                                   (vec (concat param-fvids (subvec all-fvids 0 j))))
                                                                  body :default))))
                                full-type (loop [j (dec n-non-discr) body full-type]
                                            (if (< j 0) body
                                                (recur (dec j)
                                                       (e/forall' (str (first (nth (vec pairs) (nth non-discr-indices j))))
                                                                  (e/abstract-many (nth param-types j) (subvec (vec param-fvids) 0 j))
                                                                  body :default))))
                                ;; Proof: rfl (with fvars), then abstract
                                rfl-proof (e/app* (e/const' (name/from-string "Eq.refl") [(lvl/succ lvl/zero)])
                                                  ret-eq lhs)
                                proof-body (if condition (e/lam "h" condition rfl-proof :default) rfl-proof)
                                abstracted-proof (e/abstract-many proof-body
                                                                  (vec (concat param-fvids all-fvids)))
                                full-proof (loop [j (dec all-nf) body abstracted-proof]
                                             (if (< j 0) body
                                                 (recur (dec j)
                                                        (e/lam (if (< j nf) (str "f" j) (str "g" (- j nf)))
                                                               (e/abstract-many (nth all-ftypes j)
                                                                                (vec (concat param-fvids (subvec all-fvids 0 j))))
                                                               body :default))))
                                full-proof (loop [j (dec n-non-discr) body full-proof]
                                             (if (< j 0) body
                                                 (recur (dec j)
                                                        (e/lam (str (first (nth (vec pairs) (nth non-discr-indices j))))
                                                               (e/abstract-many (nth param-types j) (subvec (vec param-fvids) 0 j))
                                                               body :default))))
                                eqn-name (name/from-string (str fn-name ".eq_" (inc i) (or suffix "")))]
                            (try
                              (let [tc-v (ansatz.kernel.TypeChecker. @eqn-env)]
                                (.setFuel tc-v (int config/*default-fuel*))
                                (.inferType tc-v full-proof)
                                (swap! eqn-env env/check-constant (env/mk-thm eqn-name [] full-type full-proof))
                                (swap! equation-names conj [cname eqn-name])
                                (when *verbose* (println (str "  ✓ " fn-name ".eq_" (inc i) (or suffix "")))))
                              (catch Exception e
                                (report-equation-error! equation-errors eqn-name e))))))
                      (catch Exception e
                        (report-equation-error! equation-errors (str fn-name ".eq_" (inc i)) e)))))))
            (catch Exception ex
              (report-equation-error! equation-errors (str fn-name ".eq_1") ex)))
        _ (when structural-matcher?
            (try
              (if (and leading-match-body
                       (= rec-pos (.indexOf (mapv first pairs) (second leading-match-body))))
                (let [{:keys [env names errors]}
                      (structural-eqns/constructor-equations
                       @eqn-env fn-name body-expr
                       self-fvar-id rec-pos n)]
                  (reset! eqn-env env)
                  (swap! equation-names into (mapv (fn [eqn] [cname eqn]) names))
                  (doseq [[eqn ex] errors]
                    (report-equation-error! equation-errors eqn ex)))
                (let [eqn (install-unfold-equation! eqn-env fn-name body-ansatz)]
                  (swap! equation-names conj [cname eqn])))
              (catch Exception ex
                (report-equation-error! equation-errors (str fn-name ".eq_1") ex))))
        ;; Lean Meta/Eqns.lean registerEqnThms/getEqnsFor?: record the names at
        ;; installation with each matcher owning its own equations.
        ;; Preserve equation order within each owner; retain
        ;; failures so consumers cannot mistake a partial inventory for a complete one.
        _ (swap! eqn-env
                 (fn [env]
                   (let [own (fn [owner] (mapv second (filter #(= owner (first %)) @equation-names)))
                         env (eqns/register-eqn-thms env cname (own cname) @equation-errors)]
                     (reduce (fn [env aux]
                               (eqns/register-eqn-thms env aux (own aux) @equation-errors))
                             env @equation-auxiliaries))))]
    {:env @eqn-env
     :added (vec (distinct (concat @equation-auxiliaries (map second @equation-names))))}))

(clojure.core/defn- definition-unfold-equation
  "Lean getUnfoldEqnFor? for a structurally recursive definition of `define-verified`
   (Structural/Eqns.lean mkUnfoldEq): `f.eq_def` realized into `environment`. A failure is
   reported and recorded under :unfold-eqn-errors, apart from the equation inventory (whose errors
   make simp/grind refuse the definition). Returns {:env :added}."
  [environment {:keys [fn-name n body-expr self-fvar-id structural-matcher? rec-pos]}]
  (let [cname (name/from-string (str fn-name))
        eqn-env (atom environment)
        ;; Lean getUnfoldEqnFor? generates `f.eq_def` (what `unfold f` rewrites with). Not part
        ;; of the equation inventory; without it `unfold` keeps its delta fallback.
        _ (when structural-matcher?
            (try
              (swap! eqn-env structural-eqns/unfold-equation fn-name body-expr
                     self-fvar-id rec-pos n)
              ;; reported, and recorded apart from the constructor-equation inventory (whose
              ;; errors make simp/grind refuse the definition): not swallowed
              (catch Exception ex
                (let [msg (str "Equation generation failed for " fn-name ".eq_def: " (.getMessage ex))]
                  (binding [*out* *err*] (println "WARNING:" msg))
                  (swap! eqn-env env/update-extension :unfold-eqn-errors {} assoc cname
                         {:kind :equation-generation-error :lemma (str fn-name ".eq_def") :message msg})))))]
    {:env @eqn-env
     :added (if (env/lookup @eqn-env (name/mk-str cname "eq_def")) [(name/mk-str cname "eq_def")] [])}))

(elab-eqns/register-eqns-generator!
 :define-verified
 {:eqns (fn [environment _ info] (definition-equations environment info))
  :unfold (fn [environment _ info] (definition-unfold-equation environment info))})

(clojure.core/defn- define-verified-impl
  "Structural-recursion path. Throws {:kind ::redirect-wf :measure m} when recursion is
   non-structural but a WF measure was synthesized (handled by define-verified)."
  [fn-name params ret-type-form body-form]
  (let [env (env)
        pairs (parse-params params)
        n (count pairs)
        cname (name/from-string (str fn-name))
        source-symbols (filter symbol? (tree-seq coll? seq body-form))
        source-name (fn [x] (let [nm (name x)]
                              (if (.startsWith nm "@") (subs nm 1) nm)))
        recursive? (some #(= (source-name %) (str fn-name)) source-symbols)
        explicit-ih? (some #(.startsWith (source-name %) "ih_") source-symbols)
        leading-match-body (loop [form body-form]
                             (cond
                               (and (seq? form) (#{'match 'match-as} (first form))) form
                               (and (seq? form) (= 'let (first form)) (= 3 (count form)))
                               (recur (nth form 2))
                               :else nil))
        ;; Lean FindRecArg.getRecArgInfos tries each function parameter. The
        ;; elaborated structural compiler checks recursive applications and
        ;; rejects candidates whose below dictionary cannot justify them.
        candidate-positions (vec (range n))
        structural-candidate? (and config/*lean-matchers*
                                   config/*lean-structural-matchers*
                                   recursive? (not explicit-ih?)
                                   (seq candidate-positions))
        matcher-elaboration? (and config/*lean-matchers*
                                  (or structural-candidate?
                                      (and (not recursive?) (not explicit-ih?))))
        matcher-opts (when matcher-elaboration? {:lean-matchers? true :matcher-prefix (str fn-name)})
        inferred-body (when (and matcher-elaboration? (= '_ ret-type-form))
                        (build-telescope-fvar env pairs nil body-form matcher-opts))
        ;; Build type ∀ params → ret-type up front (the self-axiom below needs it).
        ;; `_` return type = INFER it from the body (non-recursive fns only — e.g. a
        ;; select-keys terminal whose synthesized projection-record type is unnameable):
        ;; elaborate the body once without a self-axiom and read its type.
        {ret-ansatz :ret-ansatz type-ansatz :type-ansatz}
        (if inferred-body
          (let [ft (.inferType (ansatz.kernel.TypeChecker. (:env inferred-body)) (:expr inferred-body))
                ret (loop [t ft k n] (if (zero? k) t (recur (e/forall-body t) (dec k))))]
            {:ret-ansatz ret :type-ansatz ft})
          (if (= '_ ret-type-form)
          ;; a surface elaborator may SYNTHESIZE constants into the global env mid-flight
          ;; (select-keys' projection record) — the snapshot the elaboration started with
          ;; can't see them, so retry once against the refreshed env (synthesis is idempotent)
            (let [build (fn [e] (build-telescope-fvar e pairs nil body-form))
                  body-lam (try (build env) (catch Exception _ (build @ansatz-env)))
                  tc0 (doto (ansatz.kernel.TypeChecker. ^ansatz.kernel.Env @ansatz-env)
                        (.setFuel (long config/*default-fuel*)))
                  ft (.inferType tc0 body-lam)
                  ret (loop [t ft, k n]
                        (if (zero? k) t (recur (e/forall-body t) (dec k))))]
              {:ret-ansatz ret :type-ansatz ft})
            (elab-signature env pairs ret-type-form)))
        ;; the inference pass may have EXTENDED the global env (e.g. select-keys
        ;; synthesizing its projection record) — re-read it for the real elaboration
        env (if (= '_ ret-type-form) @ansatz-env env)
        ;; Structural predefinitions elaborate with a local self-reference and
        ;; replace recursive applications using the below dictionary. The
        ;; expression-only fallback uses a temporary axiom; surviving calls
        ;; redirect to well-founded recursion before kernel admission.
        tmp-env (env/add-constant (env/fork env) (env/mk-axiom cname [] type-ansatz))
        top-match? (and (seq? body-form) (#{'match 'match-as} (first body-form)))
        ;; Lean FixedParams: a parameter changed by a structural self-call belongs
        ;; in the recursor motive. Keep the ordinary, smaller motive for definitions
        ;; whose nonrecursive arguments are fixed.
        generalized-self-params?
        (and top-match?
             (let [discr (second body-form)
                   param-names (mapv first pairs)
                   rec-pos (.indexOf param-names discr)]
               (and (<= 0 rec-pos)
                    (some (fn [form]
                            (and (seq? form)
                                 (= (first form) fn-name)
                                 (<= n (dec (count form)))
                                 (some (fn [i]
                                         (and (not= i rec-pos)
                                              (not= (nth (vec (rest form)) i)
                                                    (nth param-names i))))
                                       (range n))))
                          (tree-seq coll? seq body-form)))))
        ;; Lean FindRecArg: indices are distinct parameter variables, and each
        ;; index type may depend on other indices, but not varying arguments.
        structural-positions
        (when structural-candidate?
          (let [param-types (loop [ty type-ansatz i 0 acc []]
                              (if (= i n)
                                acc
                                (recur (e/instantiate1 (e/forall-body ty) (e/fvar (inc i)))
                                       (inc i) (conj acc (e/forall-type ty)))))]
            (let [positions (vec (filter
                                  (fn [rec-pos]
                                    (let [[head ind-args] (e/get-app-fn-args
                                                           (red/whnf env (nth param-types rec-pos) {}))
                                          ind-name (when (e/const? head) (e/const-name head))
                                          ci (when ind-name (env/lookup env ind-name))
                                          ind-params (when ci (subvec ind-args 0 (.numParams ^ConstantInfo ci)))
                                          indices (when ci (subvec ind-args (.numParams ^ConstantInfo ci)))
                                          index-positions (when (every? e/fvar? indices)
                                                            (mapv #(dec (e/fvar-id %)) indices))]
                                      (and ci
                                           (= (count indices) (.numIndices ^ConstantInfo ci))
                                           (= (count indices) (count (distinct indices)))
                                           (every? #(and (<= 0 %) (< % n) (not= % rec-pos)) index-positions)
                                           (every? #(every? (set (map e/fvar-id indices))
                                                            (expr-fvar-ids (nth param-types %)))
                                                   index-positions)
                                           (every? #(or (not (e/has-fvar-flag %))
                                                        (some #{%} (map e/fvar (range 1 (inc n)))))
                                                   ind-params)
                                           ;; the data `below` (a definition); an inductive
                                           ;; predicate's below is itself inductive and needs
                                           ;; Lean's below-matcher transformation (not ported)
                                           (some-> (env/lookup env (name/mk-str ind-name "below")) .isDef)
                                           (env/lookup env (name/mk-str ind-name "brecOn")))))
                                  candidate-positions))
                  index-positions
                  (set (mapcat (fn [pos]
                                 (let [[head args] (e/get-app-fn-args
                                                    (red/whnf env (nth param-types pos) {}))
                                       ci (env/lookup env (e/const-name head))]
                                   (map #(dec (e/fvar-id %))
                                        (drop (.numParams ^ConstantInfo ci) args))))
                               positions))]
              ;; Lean FindRecArg.sortRecArgInfos: prefer data arguments over
              ;; parameters used as indices of another eligible argument.
              (vec (sort-by #(if (contains? index-positions %) 1 0) positions)))))
        structural-matcher? (boolean (seq structural-positions))
        lean-matchers? (and matcher-elaboration?
                            (or structural-matcher?
                                (and (not recursive?) (not explicit-ih?))))
        body-result (when lean-matchers?
                      (or inferred-body
                          (build-telescope-fvar
                           env pairs ret-type-form body-form
                           (cond-> matcher-opts
                             structural-matcher?
                             (assoc :self-name fn-name :self-type type-ansatz)))))
        compiled-structural
        (when structural-matcher?
          (let [failures (atom [])
                result (some (fn [pos]
                               (try
                                 {:pos pos
                                  :expr (structural/compile-recursive-match
                                         (:env body-result) (:expr body-result) type-ansatz
                                         (:self-fvar-id body-result) pos n)}
                                 (catch Exception ex
                                   (swap! failures conj ex)
                                   nil)))
                             structural-positions)]
            (or result
                (let [unexpected (first (remove #(= :non-structural-recursion
                                                    (:kind (ex-data %))) @failures))
                      ex (or unexpected (last @failures))
                      measure (when-not unexpected
                                (wf-guess-measure pairs body-form fn-name n))]
                  (if measure
                    (throw (ex-info "auto-measure WF"
                                    {:kind ::redirect-wf :measure measure} ex))
                    (if unexpected
                      (throw ex)
                      (throw (ex-info
                              (str "Cannot auto-verify recursive function `" fn-name
                                   "`: no structural parameter or decreasing measure was found. "
                                   "Add :termination-by for well-founded recursion, or ^:partial "
                                   "for trusted recursion.")
                              {:fn fn-name :kind :non-structural-recursion} ex))))))))
        rec-pos (:pos compiled-structural)
        body-ansatz (if structural-matcher?
                      (:expr compiled-structural)
                      (if lean-matchers? (:expr body-result)
                          (build-telescope-fvar tmp-env pairs ret-type-form body-form)))
        ;; If a self-call survived as the axiom, structural auto-detection didn't apply — give an
        ;; actionable error (the recursion lane prompt) instead of a cryptic kernel "unknown constant".
        _ (when (mentions-const? body-ansatz cname)
            ;; Not structural. Try lean4's GuessLex (single Nat measure) — if a measure makes
            ;; every recursive call provably decrease, redirect to well-founded recursion;
            ;; otherwise give the actionable recursion-lane prompt.
            (if-let [m (wf-guess-measure pairs body-form fn-name n)]
              (throw (ex-info "auto-measure WF" {:kind ::redirect-wf :measure m}))
              (throw (ex-info
                      (str "Cannot auto-verify recursive function `" fn-name "`: its recursive call isn't "
                           "structurally decreasing on a parameter, and no Nat measure (single or "
                           "lexicographic pair) was found to be decreasing. Add `:termination-by <measure>` "
                           "(a vector for lexicographic, e.g. [m n]) for well-founded recursion, or "
                           "`^:partial` for trusted (unverified) recursion.")
                      {:fn fn-name :kind :non-structural-recursion}))))
        ;; Type-check on the REAL env (no axiom — every self-call must have become an IH).
        definition-env (if lean-matchers? (:env body-result) env)
        tc (ansatz.kernel.TypeChecker. definition-env)
        _ (.inferType tc body-ansatz)
        ci (env/mk-def cname [] type-ansatz body-ansatz)
        _ (if lean-matchers?
            (reset! ansatz-env (env/check-constant definition-env ci))
            (swap! ansatz-env env/check-constant ci))
        _ (warn-if-uses-sorry! fn-name type-ansatz body-ansatz)
        _ (when (or structural-matcher? recursive? explicit-ih?)
            (swap! ansatz-env rec-ext/mark-as-recursive cname))
        ;; Lean Structural/Main.lean: addSmartUnfoldingDef. Without it Meta unfolding (simp's
        ;; `unfold?`) has no fallback when no split equation matches, e.g. `f best (h :: t)`
        ;; whose equations are per constructor of a nested `match best`. Its absence only
        ;; loses that fallback, so a failure is reported, never fatal to the definition.
        _ (when structural-matcher?
            (try
              (swap! ansatz-env sunfold/add-smart-unfolding-def cname [] type-ansatz
                     (e/instantiate1 (e/abstract1 (:expr body-result) (:self-fvar-id body-result))
                                     (e/const' cname []))
                     rec-pos)
              (catch Exception ex
                (when *verbose*
                  (println (str "  ⚠ " fn-name "._sunfold not added: " (ex-message ex)))))))
        ;; Register arity for Clojure compilation (FAP/PAP dispatch)
        _ (decl/plan! env (str fn-name) type-ansatz (count pairs))
        ;; Lean addDecl creates no equation theorem (Meta/Eqns.lean): `f.eq_<i>` and `f.eq_def`
        ;; are reserved names realized on first request (getEqnsFor?/getUnfoldEqnFor?). A
        ;; non-recursive definition's are split at its matchers (elab-eqns/nonrec-equations); a
        ;; recursive one records what its equations are built from (:eqn-info, generator
        ;; `definition-equations`).
        _ (swap! ansatz-env
                 (fn [environment]
                   (if (and (not structural-matcher?) (not recursive?) (not explicit-ih?)
                            (not (recursor-equations? environment body-ansatz n)))
                     (elab-eqns/mark-lazy-eqns environment cname)
                     (elab-eqns/mark-eqn-info
                      environment cname
                      {:kind :define-verified :fn-name (str fn-name) :n n :pairs pairs
                       :body-ansatz body-ansatz :body-expr (:expr body-result)
                       :self-fvar-id (:self-fvar-id body-result)
                       :structural-matcher? structural-matcher?
                       :leading-match-body leading-match-body :rec-pos rec-pos
                       :generalized-self-params? generalized-self-params?}))))
        equation-errors (atom [])
        ;; Lean Structural/Main.lean structuralRecursion and Basic.lean
        ;; addAndCompilePartialRec compile the predefinition, never its kernel
        ;; recursion encoding. Keep direct emission mandatory for recursive bodies,
        ;; including matches nested under let/if and non-Nat inductives.
        direct-fn (when (or structural-matcher? recursive?)
                    (let [direct (if structural-matcher?
                                   (e/instantiate1
                                    (e/abstract1 (:expr body-result) (:self-fvar-id body-result))
                                    (e/const' cname []))
                                   (build-telescope-fvar @ansatz-env pairs ret-type-form body-form))
                          {:keys [arity erased]} (get @arity-registry (str fn-name))
                          emit (requiring-resolve 'ansatz.codegen.storedef/emit-direct-recursion!)
                          emitted (emit @ansatz-env (str fn-name) direct
                                        {:erased (or erased 0) :arity (or arity n)})]
                      (decl/register! (str fn-name)
                                      (update emitted :convention assoc :provenance :surface))
                      (when *verbose* (println "✓" fn-name ":" (pr-str (:fn-form emitted))))
                      (:fn emitted)))
        ;; Optimizer seam: a runtime (wandler) may rewrite the body to a kernel-EQUAL, faster term
        ;; just for codegen — the original stays the proven definition in the env. The hook
        ;; receives (env name term) so the runtime can key its explain/plan reports.
        runtime-body (when-not direct-fn
                       (if-let [opt @optimize-hook]
                         (or (opt @ansatz-env (str fn-name) body-ansatz) body-ansatz)
                         body-ansatz))
        ;; Lean compiles a closed term as an initializer, never as code to re-run. A closed
        ;; nullary definition that is already DATA of a type the codec carries (constructors,
        ;; literals, data lets) gets its runtime value decoded from the kernel term instead:
        ;; compiled, a large literal is one JVM method over the 64 KB limit, nested past the
        ;; Clojure compiler's stack (ansatz.codegen.value).
        data-value (when (and (not direct-fn) (zero? n))
                     (value/closed-data-value @ansatz-env type-ansatz body-ansatz))
        clj-fn (cond
                 direct-fn direct-fn
                 data-value (decl/register-value! (str fn-name) (:value data-value))
                 :else (decl/emit-classic! (str fn-name)
                                           #(ansatz->clj @ansatz-env runtime-body [])))]
    ;; a nullary definition compiles to a plain value (Long, Boolean, …) that cannot carry
    ;; metadata; its equation-generation errors were already printed as warnings
    (if (instance? clojure.lang.IObj clj-fn)
      (with-meta clj-fn (assoc (meta clj-fn) :equation-generation
                               {:errors @equation-errors}))
      clj-fn)))

(clojure.core/defn prove-theorem
  "Prove a theorem. Returns nil (side-effect: adds to env).
   Optional ctx: ProofContext for isolated proving (no global mutation)."
  ([thm-name params prop-form tactic-forms]
   (prove-theorem thm-name params prop-form tactic-forms nil))
  ([thm-name params prop-form tactic-forms ctx]
   (let [env (if ctx (:env ctx) (env))
         ;; L3: prop-form may be a PRECOMPUTED kernel Expr goal (the full Π-telescoped statement)
         ;; rather than a surface s-expr — this lets generic/generated laws use the high-level
         ;; tactic block instead of hand-building the whole proof TERM. In that mode `params` is a
         ;; vector of binder NAMES to intro (or empty, letting the tactic block control intros).
         expr-goal? (instance? ansatz.kernel.Expr prop-form)
         pairs (when-not expr-goal? (parse-params params))
         ;; P3 of the elaborator unification: the goal telescope (binders may depend on
         ;; earlier binders — hypothesis Props routinely do — and the prop on all of them)
         ;; elaborates fvar-first via elab-signature; binder types and the statement go
         ;; through the SAME elaborator as function bodies (lean4: one elaborator for
         ;; terms and tactic goals).
         ;; a reserved name the statement mentions is realized into the theorem's env, which
         ;; reaches the session only with the proof (Lean realizeConst in the command's env)
         realized (atom [])
         goal-type (if expr-goal? prop-form
                       (binding [elab-eqns/*on-realized* #(swap! realized into %)]
                         (:type-ansatz (elab-signature env pairs prop-form))))
         env (elab-eqns/add-realized-decls env @realized)
         intro-names (if expr-goal? (mapv str params) (mapv (comp str first) pairs))
         cname (name/from-string (str thm-name))
         ;; A cached proof term (ansatz.proof-cache) replaces the tactic run; the kernel still
         ;; checks it, and a rejected entry falls through to the tactics.
         ;; not in an isolated ProofContext: its result does not reach the global env
         cache-key (when-not ctx (proof-cache/entry-key thm-name goal-type intro-names tactic-forms))
         cached-env (when cache-key
                      (proof-cache/replay cache-key env cname goal-type env/check-constant env/mk-thm))]
     (if cached-env
       (do (when-not ctx (swap! ansatz-env (fn [_] cached-env)))
           (warn-if-uses-sorry! thm-name goal-type (.value ^ConstantInfo (env/lookup cached-env cname))))
       (let [[ps _] (proof/start-proof env goal-type)
             ps (if (seq intro-names) (basic/intros ps intro-names) ps)
             ps (reduce run-tactic-reporting ps tactic-forms)]
         (when-not (proof/solved? ps)
           (let [mctx (:meta-mctx ps)
                 diagnostic (diagnostics/first-instance-diagnostic (:env ps) mctx (:goals ps))]
             (throw (ex-info (or (:message diagnostic)
                                 (str "Proof incomplete\n" (proof/format-goals ps)))
                             (merge {:ps ps} diagnostic)))))
         (extract/verify ps)
         (let [term (extract/extract ps)
               final-env (:env ps)
               ci (env/mk-thm cname [] goal-type term)]
           ;; When using a context, add to context's env.
           ;; When using global, swap! to avoid stale env race.
           (if ctx
             (env/check-constant final-env ci)
             (swap! ansatz-env (fn [_] (env/check-constant final-env ci))))
           (when cache-key
             (let [aux (try (proof-cache/added-constants env final-env)
                            (catch Exception _ ::proof-cache/uncacheable)
                            (catch StackOverflowError _ ::proof-cache/uncacheable))]
               (if (= ::proof-cache/uncacheable aux)
                 (swap! proof-cache/stats update :uncacheable (fnil inc 0))
                 (proof-cache/store! cache-key aux ci))))
           (warn-if-uses-sorry! thm-name goal-type term))))
     (when *verbose* (println "✓" thm-name "proved")))))

(clojure.core/defn prove-law
  "Like `prove-theorem`, but RETURNS `[goal-type proof-term]` and does NOT install — for callers that
   register the law themselves (e.g. wandler's `thm!` = `(mk-thm name [] goal proof)`). Lets a
   hand-built `[goal proof]` proof migrate to the thin tactic surface without touching the
   registration plumbing. `params`+`prop-form` are surface forms (or `prop-form` a precomputed Expr
   goal with `params` = binder names); `tactic-forms` is the tactic block. Verifies before returning."
  [params prop-form tactic-forms]
  (let [env (env)
        expr-goal? (instance? ansatz.kernel.Expr prop-form)
        pairs (when-not expr-goal? (parse-params params))
        goal-type (if expr-goal? prop-form (:type-ansatz (elab-signature env pairs prop-form)))
        [ps _] (proof/start-proof env goal-type)
        intro-names (if expr-goal? (mapv str params) (mapv (comp str first) pairs))
        ps (if (seq intro-names) (basic/intros ps intro-names) ps)
        ps (reduce run-tactic-reporting ps tactic-forms)]
    (when-not (proof/solved? ps)
      (let [mctx (:meta-mctx ps)
            diagnostic (diagnostics/first-instance-diagnostic (:env ps) mctx (:goals ps))]
        (throw (ex-info (or (:message diagnostic)
                            (str "Proof incomplete\n" (proof/format-goals ps)))
                        (merge {:ps ps} diagnostic)))))
    (extract/verify ps)
    [goal-type (extract/extract ps)]))

;; ============================================================
;; Law registration — idempotent + NON-SWALLOWING (the registry helper)
;; ============================================================
;; Runtime law libraries (e.g. wandler) install proven theorems into the global
;; env as a side effect of loading. Lean does this at elaboration time and fails
;; LOUDLY; we install at runtime, so callers grew an ad-hoc
;;   (when-not (has? "X") (try (eval '(theorem …)) (catch Throwable _ nil)))
;; around every law. The `catch _ nil` silently swallows proof failures — a broken
;; law just never gets admitted, surfacing only as a missed optimization. This
;; helper is the clean replacement: idempotent via `has-constant?`, and it
;; RE-RAISES by default so a regression is seen, not hidden.

(def ^:dynamic *install-ledger*
  "When bound to an atom, `install-theorem!` conj's an entry
   {:name s, :status :present|:admitted|:failed [, :error msg]} per call, so an
   installer can report admitted-vs-skipped counts. nil = no ledger (default)."
  nil)

(clojure.core/defn has-constant?
  "True if constant `s` (string or symbol) is already in the current env. The
   idempotency predicate behind `install-theorem!` — replaces the open-coded
   `(some? (env/lookup (env) (name/from-string s)))` each law file repeats."
  [s]
  (some? (env/lookup (env) (name/from-string (str s)))))

(clojure.core/defn- record-install!
  [nm status err]
  (when *install-ledger*
    (swap! *install-ledger* conj (cond-> {:name nm :status status}
                                   err (assoc :error (.getMessage ^Throwable err)))))
  (when (and *verbose* (= status :failed))
    (println "✗" nm "failed to install:" (.getMessage ^Throwable err)))
  status)

(clojure.core/defn install-theorem!
  "Idempotent, NON-SWALLOWING law registration — the clean replacement for the
   `(when-not (has? \"X\") (try (eval '(theorem …)) (catch Throwable _ nil)))`
   pattern. If `thm-name` is already present, no-op (returns :present). Otherwise
   prove it via `prove-theorem` (verifies + installs). On proof failure: RE-RAISE
   by default (a broken law must not silently vanish); under `:lenient? true`,
   record the failure to `*install-ledger*` and return :failed instead of throwing.

   `params`/`prop-form`/`tactic-forms` are exactly what `prove-theorem` takes
   (surface forms, or a precomputed Expr goal with `params` = binder names). No
   `eval` needed for literal forms — pass the quoted data directly; reserve `eval`
   only for programmatically-assembled tactic blocks. Returns the status keyword."
  [thm-name params prop-form tactic-forms & {:keys [lenient?]}]
  (let [nm (str thm-name)]
    (if (has-constant? nm)
      (record-install! nm :present nil)
      (if lenient?
        (try (prove-theorem thm-name params prop-form tactic-forms)
             (record-install! nm :admitted nil)
             (catch Throwable e (record-install! nm :failed e)))
        (do (prove-theorem thm-name params prop-form tactic-forms)
            (record-install! nm :admitted nil))))))

(defmacro install-guarded!
  "Idempotent, NON-SWALLOWING guard for PROGRAMMATIC law installs that don't fit `deftheorem` —
   raw-term `env/check-constant` admits, `admit!`s of generated equations, programmatically-assembled
   `theorem`/`defn` forms. `(install-guarded! \"Name\" body...)` runs `body` (which must add the
   constant `Name` to the env) only when `Name` is absent, and RE-RAISES on failure — replacing the
   silent `(when-not (has? \"Name\") (try body (catch Throwable _ nil)))` that hid proof regressions.
   For a genuinely-deferred install, catch + log explicitly at the call site instead of using this."
  [name & body]
  `(when-not (has-constant? ~name)
     ~@body))

;; ============================================================
;; Macros
;; ============================================================

;; ============================================================
;; Public macros — clean names (preferred) and legacy c-prefixed
;; ============================================================

(clojure.core/defn tag-kernel-name
  "Attach the kernel constant name to a compiled fn (no-op for non-IObj values)."
  ([f fn-name]
   (if (instance? clojure.lang.IObj f)
     (vary-meta f assoc :ansatz.core/kernel-name (str fn-name))
     f))
  ([f fn-name runtime-sym]
   ;; LCNF Decl.name identifies a global independently of its caller. Capture
   ;; the Clojure Var's namespace at macro expansion, since *ns* at execution
   ;; may be a test runner or REPL namespace instead of the defining namespace.
   (swap! arity-registry update (str fn-name) assoc :sym runtime-sym)
   (tag-kernel-name f fn-name)))

(clojure.core/defn- csimp-head
  "The const-name head of one side of a csimp equation: a bare symbol `f`, or the head of an
   application `(f …)`. Used to read the f→g of a proven `f = g`."
  [term]
  (cond
    (symbol? term) (str term)
    (seq? term)    (recur (first term))
    :else          nil))

(clojure.core/defn define-csimp
  "Register a kernel-VERIFIED compiler replacement — ansatz's @[csimp]. Proves `f = g` via
   prove-theorem (which kernel-checks it via env/check-constant, throwing if invalid), then records
   f→g in the :csimp Env extension. Codegen (ansatz.codegen/csimp-target) then emits g wherever f
   appears, GUARDED by lowerability — exactly Lean's @[csimp]: the proof is the licence, the swap
   happens in COMPILED code only. f and g are the const heads of the equation's two sides. Returns [f g]."
  [eq-name params prop-form tactic-forms]
  (prove-theorem eq-name params prop-form tactic-forms)
  (let [f (csimp-head (nth prop-form 2 nil))
        g (csimp-head (nth prop-form 3 nil))]
    (when (and f g)
      (swap! ansatz-env env/update-extension :csimp {} assoc f g)
      (when *verbose* (println "✓ csimp:" f "→" g "(verified replacement)")))
    [f g]))

(clojure.core/defn- mutual-equations
  "Lean Structural/Eqns.lean getEqnsFor? for a member of a mutual block: its constructor
   equations realized into `environment` and registered. Returns {:env :added}."
  [environment {:keys [fn-name source self-id rec-pos n]}]
  (let [cname (name/from-string fn-name)
        errors (atom [])
        {:keys [env names] errs :errors}
        (try (structural-eqns/constructor-equations environment fn-name source self-id rec-pos n)
             (catch Exception ex
               (report-equation-error! errors (str fn-name ".eq_1") ex)
               {:env environment :names [] :errors []}))]
    (doseq [[eqn ex] errs] (report-equation-error! errors eqn ex))
    {:env (eqns/register-eqn-thms env cname (vec names) @errors) :added (vec names)}))

(elab-eqns/register-eqns-generator!
 :structural-mutual {:eqns (fn [environment _ info] (mutual-equations environment info))})

(clojure.core/defn define-mutual-verified
  "Lean `mutual … end` for structurally recursive functions (Elab/PreDefinition/Structural):
   each function recurses on one argument whose type belongs to one inductive group (a mutual
   block, or a nested type and its auxiliaries), and becomes that type's `brecOn` with the
   block's motives and functionals (ansatz.elab.structural/compile-mutual-recursive-match).
   `fns` is a vector of [fn-name params ret-type-form body-form] or {:name :params :ret :body
   :clj-surface :sym} (`:sym` the qualified runtime symbol, default `*ns*`/runtime-name; its
   Var is interned before emission so siblings can call it, and removed again on failure).
   Returns the compiled Clojure fns, in order."
  [fns]
  (let [fns (mapv (fn [f] (if (map? f) f (zipmap [:name :params :ret :body] f))) fns)
        syms (mapv (fn [{:keys [name sym]}]
                     (or sym (symbol (str (ns-name *ns*)) (str (decl/runtime-name name)))))
                   fns)
        _ (when-not (= (count syms) (count (distinct syms)))
            (throw (ex-info "a/mutual: two members share a runtime symbol" {:kind :clj/refused :syms syms})))
        ;; every target namespace exists before anything is reserved
        target-ns (mapv #(the-ns (symbol (namespace %))) syms)]
    (atomic-definition
     (fn []
       ;; the Vars siblings call, reserved (and released on failure) under the session lock
       (let [fresh (vec (remove #(resolve %) syms))]
         (doseq [[sym ns] (map vector syms target-ns)] (intern ns (symbol (name sym))))
         (try
           (let [env0 (env)
                 specs (mapv (fn [k {fn-name :name :keys [params ret body clj-surface]} sym]
                               (binding [config/*clj-surface* (if (some? clj-surface) clj-surface config/*clj-surface*)]
                                 (let [pairs (parse-params params)
                                       {type-ansatz :type-ansatz} (elab-signature env0 pairs ret)]
                                   {:fn-name fn-name :pairs pairs :n (count pairs) :ret ret :body body
                                    :clj-surface clj-surface :sym sym
                                    :cname (name/from-string (str fn-name)) :type type-ansatz
                                    :self-id (+ 900001 k)})))
                             (range) fns syms)
                 all-names (mapv :cname specs)
               ;; each body sees the block's functions as locals, unless a parameter shadows one
                 [env specs]
                 (reduce (fn [[env acc] {:keys [fn-name pairs ret body clj-surface] :as spec}]
                           (let [shadowed (set (map (comp str first) pairs))
                                 selves (vec (keep (fn [{:keys [self-id fn-name type]}]
                                                     (when-not (shadowed (str fn-name)) [self-id fn-name type]))
                                                   specs))
                                 r (binding [config/*clj-surface* (if (some? clj-surface) clj-surface config/*clj-surface*)]
                                     (build-telescope-fvar env pairs ret body
                                                           {:lean-matchers? true :matcher-prefix (str fn-name)
                                                            :selves selves}))]
                             [(:env r) (conj acc (assoc spec :source (:expr r)))]))
                         [env0 []] specs)
               ;; the recursion argument: the discriminant of a leading match, else the first
               ;; parameter (Lean FindRecArg tries each)
                 rec-pos (fn [{:keys [pairs body]}]
                           (let [names (mapv first pairs)
                                 discr (when (and (seq? body) (#{'match 'match-as} (first body))) (second body))
                                 i (if discr (.indexOf ^java.util.List names discr) -1)]
                             (if (neg? i) 0 i)))
                 values (structural/compile-mutual-recursive-match
                         env (mapv (fn [{:keys [source type self-id n] :as spec}]
                                     {:source source :self-type type :self-id self-id
                                      :rec-pos (rec-pos spec) :arity n})
                                   specs))
               ;; Lean Structural/Main.lean: every member records the whole block in `all`
                 env (reduce (fn [env [{:keys [cname type]} value]]
                               (env/check-constant env (env/mk-def cname [] type value :all all-names)))
                             env (map vector specs values))
                 _ (reset! ansatz-env env)
                 _ (doseq [[{:keys [fn-name cname type]} value] (map vector specs values)]
                     (swap! ansatz-env rec-ext/mark-as-recursive cname)
                     (warn-if-uses-sorry! fn-name type value))
               ;; the source with the block's functions as constants (but `keep`)
                 as-constants (fn [source keep]
                                (reduce (fn [x {:keys [self-id cname]}]
                                          (if (= self-id keep) x
                                              (e/instantiate1 (e/abstract1 x self-id) (e/const' cname []))))
                                        source specs))
               ;; Lean Structural/Eqns: constructor equations for every function of the block,
               ;; realized on request (mutual-equations)
                 _ (doseq [{:keys [fn-name cname self-id n source] :as spec} specs]
                     (swap! ansatz-env elab-eqns/mark-eqn-info cname
                            {:kind :structural-mutual :fn-name (str fn-name)
                             :source (as-constants source self-id) :self-id self-id
                             :rec-pos (rec-pos spec) :n n}))
                 emit (requiring-resolve 'ansatz.codegen.storedef/emit-direct-recursion!)
                 conventions (fn [] (mapv #(select-keys (get @arity-registry (str (:fn-name %))) [:arity :erased :value?])
                                          specs))]
           ;; Lean compiles the predefinitions (direct mutual recursion), never the brecOn
           ;; encoding. A member's convention (which leading arguments it erases) is only known
           ;; once it is emitted, and a sibling's call is compiled against it: emit until the
           ;; conventions the calls were compiled against are the emitted ones.
             (doseq [{:keys [fn-name type n sym]} specs]
               (decl/plan! env0 (str fn-name) type n)
               (swap! arity-registry update (str fn-name) assoc :sym sym))
             (loop [round 0
                    budget (+ 2 (reduce + (map #(or (:erased %) 0) (conventions))))]
               (let [planned (conventions)
                     emitted (mapv (fn [{:keys [fn-name n source sym]}]
                                     (let [{:keys [arity erased]} (get @arity-registry (str fn-name))]
                                       (emit @ansatz-env (str fn-name) (as-constants source nil)
                                             {:erased (or erased 0) :arity (or arity n)})))
                                   specs)]
                 (doseq [[{:keys [fn-name sym]} e] (map vector specs emitted)]
                   (decl/register! (str fn-name) (update e :convention assoc :provenance :surface :sym sym)))
                 (cond
                   (= planned (conventions))
                   (mapv (fn [{:keys [sym]} e]
                           (intern (the-ns (symbol (namespace sym))) (symbol (name sym)) (:fn e))
                           (:fn e))
                         specs emitted)
                 ;; each round only retains arguments (erased prefixes shrink): bounded
                   (< round budget) (recur (inc round) budget)
                   :else (throw (ex-info "a/mutual: the members' runtime conventions do not settle"
                                         {:kind :codegen-error}))))))
           (catch Throwable t
             (doseq [sym fresh] (ns-unmap (the-ns (symbol (namespace sym))) (symbol (name sym))))
             (throw t))))))))

(declare mutual-inductive-form mutual-defns-form)

(clojure.core/defn- mutual-member-kind
  "What a `mutual` member declares (Lean Elab/Declaration.lean isMutualDefLike /
   isMutualInductive): :def for an a/defn, :inductive for an a/inductive, a/structure or a/class."
  [form]
  (let [head (when (seq? form) (first form))
        v (when (symbol? head) (try (resolve head) (catch Exception _ nil)))
        core-var (when (and (var? v) (= 'ansatz.core (ns-name (:ns (meta v))))) (:name (meta v)))]
    (cond
      (or ('#{defn a/defn ansatz.core/defn} head) (= 'defn core-var)) :def
      (or ('#{a/inductive ansatz.core/inductive a/structure ansatz.core/structure a/class ansatz.core/class} head)
          ('#{inductive structure class} core-var))
      :inductive
      :else nil)))

(defmacro mutual
  "Lean `mutual … end`. Either every member is an a/defn, or every member is an a/inductive,
   a/structure or a/class (Lean: \"either all elements of the block must be inductive/structure
   declarations, or they must all be definitions/theorems/abbrevs\").

   Structurally recursive functions: a block of a/defn forms (legacy `[x :- T] Ret body` or
   metadata binders) whose recursion is structural over the types of one inductive group, e.g. a
   mutual block or a nested type with its auxiliaries:
     (a/mutual
       (a/defn tree-size [t :- Tree] Nat (match t (leaf) 1 (node t f) (+ (tree-size t) (forest-size f) 1)))
       (a/defn forest-size [f :- Forest] Nat (match f (nil) 0 (cons t f) (+ (tree-size t) (forest-size f)))))
   A member is an a/defn with one body form; `^:lean` / `{:lean false}` on its name and the
   namespace's `:ansatz/lean` choose its surface mode as for a/defn. Not supported in a block:
   :termination-by, ^:partial, ^:check, Malli-signature (untyped) parameters.

   A mutual inductive block (Lean Elab/MutualInductive.lean): ONE kernel declaration for every
   type, a structure being its one-constructor member, then everything an a/inductive or
   a/structure gets, per type:
     (a/mutual
       (a/inductive Tm [] (var [i Nat]) (app [f Tm] [as (List Tm)]) (lam [ar Arity]))
       (a/structure Arity [] (n Nat) (body Tm)))
   The members write the same parameters and share one result universe."
  [& defns]
  (let [kinds (mapv mutual-member-kind defns)]
    (when (and (some #{:inductive} kinds) (not-every? #{:inductive} kinds))
      (throw (ex-info (str "invalid mutual block: either all elements of the block must be inductive/structure "
                           "declarations, or they must all be definitions/theorems/abbrevs")
                      {:kind :clj/refused :forms (mapv #(take 2 %) defns)}))))
  (if (and (seq defns) (every? #(= :inductive (mutual-member-kind %)) defns))
    (mutual-inductive-form defns)
    (mutual-defns-form defns)))

(clojure.core/defn- mutual-defns-form
  "a/mutual over a/defn members: the structural mutual recursion block."
  [defns]
  (let [parsed
        (mapv (fn [form]
                (let [[head fn-name params & more] form
                      _ (when-not (and (seq? form) ('#{defn a/defn ansatz.core/defn} head) (symbol? fn-name) (vector? params))
                          (throw (ex-info (str "a/mutual expects a/defn forms, got " (pr-str (take 3 form)))
                                          {:kind :clj/refused :form form})))
                      meta? (metadata-params? params)
                      ret (if meta? (binder-type fn-name) (first more))
                      body-forms (if meta? more (rest more))
                      _ (when (some #{:termination-by} body-forms)
                          (throw (ex-info (str "a/mutual: :termination-by is not supported in a block (" fn-name ")")
                                          {:kind :clj/refused :fn fn-name})))
                      _ (when-not (= 1 (count body-forms))
                          (throw (ex-info (str "Refused a/mutual member " fn-name ": a body with several forms")
                                          {:kind :clj/refused :reason :multi-form-body :fn fn-name})))
                      _ (when (some #(get (meta fn-name) %) [:partial :check])
                          (throw (ex-info (str "a/mutual: ^:partial / ^:check are not supported in a block (" fn-name ")")
                                          {:kind :clj/refused :fn fn-name})))
                      clj-surface (cond (contains? (meta fn-name) :lean) (not (:lean (meta fn-name)))
                                        (config/lean-namespace? *ns*) false
                                        :else nil)
                      nm (vary-meta fn-name dissoc :- :tag :lean)]
                  {:name nm :params params :ret ret :body (first body-forms) :clj-surface clj-surface
                   :sym (symbol (str (ns-name *ns*)) (str (decl/runtime-name nm)))}))
              defns)
        fns (gensym "fns")]
    ;; (the Vars are interned at run time, so a block that fails leaves none behind)
    `(let [~fns (define-mutual-verified '~parsed)]
       ~(vec (map-indexed (fn [i {:keys [name sym]}]
                            ;; (the name's metadata, e.g. ^:private, goes to the Var, as def does)
                            `(intern (the-ns '~(symbol (namespace sym)))
                                     (with-meta '~(symbol (clojure.core/name sym)) '~(dissoc (meta name) :line :column))
                                     (tag-kernel-name (nth ~fns ~i) '~name '~sym)))
                          parsed)))))

(def ^:private large-form-chars
  "Above this printed size a macro argument is emitted as a string read at load time: a quoted
   constant is built by bytecode in the class initializer, which the JVM caps at 64 KB
   (\"Method code too large\")."
  16384)

(clojure.core/defn- read-symbol-literal
  "The data reader of `#ansatz/sym [name meta]`: the symbol `name` with metadata `meta`."
  [[n m]]
  (cond-> (symbol n) m (with-meta m)))

(clojure.core/defn read-form-literal
  "Read the form `large-form-literal` printed (the reader never evaluates)."
  [& chunks]
  (binding [*read-eval* false
            *data-readers* (assoc *data-readers* 'ansatz/sym read-symbol-literal)]
    (read-string (apply str chunks))))

(def ^:private symbol-reads-back?
  "Does the symbol named `s` print as text the reader turns back into that symbol? Lean's
   explicit application `@T.rec` does not: the reader makes it `(clojure.core/deref T.rec)`."
  (memoize (fn [^String s]
             (= (symbol s) (try (binding [*read-eval* false] (read-string s))
                                (catch Exception _ ::unreadable))))))

(clojure.core/defn- protect-symbols
  "`x` with every symbol that would not read back as itself replaced by the tagged literal
   `#ansatz/sym [name meta]` (read-form-literal's data reader restores it, metadata included)."
  [x]
  (walk/postwalk (fn [v]
                   (if (and (symbol? v) (not (symbol-reads-back? (str v))))
                     (tagged-literal 'ansatz/sym [(str v) (meta v)])
                     v))
                 x))

(clojure.core/defn- large-form-literal
  "Code yielding the form `x`: a quote, or for a large form its printed text (metadata
   included) as string constants of at most 16 K characters, read once when the code runs.
   Symbols the reader would not give back unchanged travel as `#ansatz/sym` literals."
  [x]
  (let [print-form (fn [f] (binding [*print-meta* true *print-dup* false *print-length* nil
                                     *print-level* nil]
                             (pr-str f)))
        text (print-form x)]
    (if (< (count text) large-form-chars)
      (list 'quote x)
      (list* `read-form-literal (map #(apply str %) (partition-all large-form-chars
                                                                   (print-form (protect-symbols x))))))))

(defmacro defn
  "Define a verified function. Types are METADATA on the binders and the name — the binding vector
   stays a normal Clojure vector, so typing composes (add types without reshaping the form):
     (a/defn ^Nat double [^Nat n] (+ n n))
     (a/defn ^{:- (List Nat)} squares [^{:- (List Nat)} xs] (map (fn [x] (* x x)) xs))
   ^Type is the simple-type shorthand; ^{:- T} carries compound types. The legacy :- separator form
   is still accepted (auto-detected):
     (a/defn double [n :- Nat] Nat (+ n n))
   Runtime names escape `.` as `$dot$` and `$` as `$dollar$`: call Reach.mem as
   Reach$dot$mem from Clojure; verified bodies keep Reach.mem. Qualified dotted vars
   remain available as compatibility aliases (my.ns/Reach.mem).
   Well-founded recursion: put  :termination-by <measure>  before the body.
   The body is in Clojure surface mode (doc/clojure-contract.md): Clojure spellings keep
   clojure.core's meaning or are refused. `^:lean` on the name elaborates it in Lean style instead
   (Nat `-` truncates, tests need not be Bool, …). A namespace declared with `:ansatz/lean`
   metadata, `(ns ^:ansatz/lean my.model …)`, makes Lean style the default for every a/defn in it;
   `^{:lean false}` on a name there opts that definition back into Clojure surface mode."
  [fn-name params & more]
  (let [meta?    (metadata-params? params)
        ;; Gradual-typing surface: a PLAIN parameter vector (bare symbols, no ^Type metadata,
        ;; no :- forms, no return annotation) consults the malli function-schema registry —
        ;; (m/=> foo [:=> [:cat …] …]) or ^{:malli/schema …} on the name — so ordinary
        ;; instrumented Clojure ports by changing `defn` to `a/defn` with schemas unchanged.
        ;; ansatz.malli loads lazily; without malli on the classpath this probe is a no-op
        ;; (requiring-resolve at the optionality seam). A registered-but-untranslatable
        ;; schema THROWS honestly rather than lifting approximately.
        msig     (when (and (vector? params) (seq params) (every? symbol? params)
                            (not meta?) (nil? (binder-type fn-name)))
                   (try (when-let [f (requiring-resolve 'ansatz.malli/signature-for)]
                          (f (ns-name *ns*) fn-name (count params)))
                        (catch java.io.FileNotFoundException _ nil)))
        params   (if msig
                   (vec (mapcat (fn [p t] [p :- t]) params (:param-types msig)))
                   params)
        ret-type (cond meta? (binder-type fn-name)
                       msig  (:ret-type msig)
                       :else (first more))
        body-and-opts (if (or meta? msig) more (rest more))
        [opts body extra] (if (= :termination-by (first body-and-opts))
                            [{:termination-by (second body-and-opts)} (nth body-and-opts 2)
                             (drop 3 body-and-opts)]
                            [{} (first body-and-opts) (rest body-and-opts)])
        _ (when (seq extra)
            (throw (ex-info (str "Refused a/defn " fn-name ": a body with several forms — the "
                                 "forms before the last would only run for effects, and Ansatz "
                                 "bodies are pure")
                            {:kind :clj/refused :reason :multi-form-body :form (cons body extra)
                             :hint "keep only the value form"})))
        ;; a long explicit List.cons spine becomes Lean's balanced let tree here, before the
        ;; body is quoted: a deeply nested quoted constant overflows the Clojure compiler
        body (list-literal/shallow-spines body)
        ;; a large body is emitted as text read at load time (64 KB class-initializer limit)
        body-literal (large-form-literal body)
        partial? (:partial (meta fn-name))
        check? (:check (meta fn-name))
        ;; Surface mode: the name's :lean wins, else the namespace's :ansatz/lean
        ;; (config/lean-namespace?); nil leaves *clj-surface* as the caller bound it.
        clj-surface (cond (contains? (meta fn-name) :lean) (not (:lean (meta fn-name)))
                          (config/lean-namespace? *ns*) false
                          :else nil)
        nm (vary-meta fn-name dissoc :- :tag :partial :check :lean)
        runtime-name (decl/runtime-name nm)
        runtime-sym (symbol (str (ns-name *ns*)) (str runtime-name))]
    ;; the compiled fn carries its kernel constant name as metadata — runtimes use it
    ;; to find the definition from the VALUE (e.g. generative checkers)
    (let [definition
          (cond
            partial?
            `(def ~runtime-name (tag-kernel-name (define-partial '~nm '~params '~ret-type ~body-literal) '~nm '~runtime-sym))
            (:termination-by opts)
            `(def ~runtime-name (tag-kernel-name (define-verified-wf '~nm '~params '~ret-type ~body-literal '~(:termination-by opts)) '~nm '~runtime-sym))
            :else
            `(def ~runtime-name (tag-kernel-name (define-verified '~nm '~params '~ret-type ~body-literal) '~nm '~runtime-sym)))]
      ;; Qualified Clojure callers can already resolve dotted vars. Preserve
      ;; that spelling as an alias; generated references use the escaped name.
      ;; The quoted source is recorded for ansatz.clj-check (the Clojure reading of the body);
      ;; ^:check on the name runs check-clojure! once the definition is in place.
      `(do (ingest/record-source! '~nm {:ns '~(ns-name *ns*) :params '~params :ret '~ret-type
                                        :body ~body-literal :raw-name '~nm})
           ~@(let [definition (if (some? clj-surface)
                                ;; false: a Lean-style body (Nat truncation, …), not Clojure
                                `(binding [config/*clj-surface* ~clj-surface] ~definition)
                                definition)]
               (if (.contains (str nm) ".")
                 [definition `(def ~nm ~runtime-name)]
                 [definition]))
           ~@(when check?
               [`((requiring-resolve 'ansatz.clj-check/check-clojure!) (var ~runtime-name))])
           (var ~runtime-name)))))

(defmacro foreign
  "Declare a TRUSTED FOREIGN function — an arbitrary Clojure fn asserted at a kernel type,
   the gradual escape hatch / typed FFI hole. The body is NOT elaborated or verified: the
   type is admitted as an axiom (trusted) and `impl` is the runtime. Usable in verified
   bodies — the optimizer fuses/rewrites PARAMETRICALLY around it (the laws hold for any
   function), and codegen calls `impl`. The asserted type is the entire trust boundary.
     (a/foreign sqrt [x :- Float] Float (fn [x] (Math/sqrt x)))
     (a/foreign upper [s :- String] String clojure.string/upper-case)
   Then `(map (fn [x] (sqrt x)) xs)` in an a/defn body verifies + optimizes the pipeline
   structure while `sqrt` stays a trusted hole.

   `^:model` on the name translates `impl` — an inline `(fn [x …] body)` of plain Clojure, or a
   function defined with `a/defmodel` (or any defn with a source file) — into
   the kernel model of Clojure (ansatz.clj-model), so `f` becomes a DEFINITION from its source
   instead of an axiom; `impl` stays the runtime. Conformance to the declared types starts
   :tested (checked on every result) and becomes :proved with `a/conforms`.
   The :tested gap: `f` is a definition that proofs can unfold, so a theorem about `f` holds of
   the MODEL, which answers the default d_R where it makes no claim — for
   `(fn [x] (+ x 1))` at Int, `f Long/MAX_VALUE = 0` is provable while the impl throws.
   :proved closes the gap for inputs of the declared types (the model answers on all of them).
   `^:paranoid` (with `^:model`) also runs the model on every call and throws where it answers
   differently from the impl.
     (a/foreign ^:model clamp [x :- Int, lo :- Int, hi :- Int] Int
       (fn [x lo hi] (cond (< x lo) lo (> x hi) hi :else x)))"
  [fn-name params ret-type impl]
  (let [nm (vary-meta fn-name dissoc :- :tag :model :paranoid)
        runtime-sym (symbol (str (ns-name *ns*)) (str nm))]
    (if (:model (meta fn-name))
      `(def ~nm (tag-kernel-name ((requiring-resolve 'ansatz.clj-model.boundary/define-modelled)
                                  '~nm '~params '~ret-type '~impl ~impl '~(ns-name *ns*)
                                  {:paranoid? ~(boolean (:paranoid (meta fn-name)))})
                                 '~nm '~runtime-sym))
      `(def ~nm (tag-kernel-name (define-foreign '~nm '~params '~ret-type ~impl) '~nm '~runtime-sym)))))

(defmacro defmodel
  "A drop-in `defn` that records its source for the Clojure model: `(a/foreign ^:model g
   [x :- T …] R f)` with `f` defined here translates `f`'s source (the definition `g` gets),
   and `f` stays the runtime. A function a model calls is modelled from its a/defmodel source
   too (recursive and mutually recursive ones included). `^{:fuel form}` on the name sets the
   fuel of a recursive function: a Clojure form over its parameters (default: the weight of the
   arguments, ansatz.clj-model.translate/default-fuel).
     (a/defmodel total [m] (+ (:a m 0) (:b m 0)))
     (a/foreign ^:model total-of [m :- Value] Int total)"
  [fname & fdecl]
  (let [src ((requiring-resolve 'ansatz.clj-model.translate/defn->fn) (list* 'defn fname fdecl))]
    `(do (clojure.core/defn ~(vary-meta fname dissoc :fuel) ~@fdecl)
         (ansatz.surface.ingest/record-model-source!
          '~(symbol (str (ns-name *ns*)) (str fname))
          {:ns '~(ns-name *ns*) :form '~src :from :defmodel})
         (var ~fname))))

(defmacro conforms
  "Prove that the `a/foreign ^:model` function `f` conforms to its declared types:
   `f.conforms : ∀ x…, Option.isSome (Option.bind (f.clj (enc x)…) dec_R) = true`, with the
   given tactics, or without any by the default script (ansatz.clj-model.proof/default-script:
   simp with the `clj_model` set, split the `if`s, omega). Also adds
   `f.spec : ∀ x…, Option.bind (f.clj (enc x)…) dec_R = some (f x)`; `f`'s status becomes :proved.
     (a/conforms clamp)"
  [f & tactics]
  `((requiring-resolve 'ansatz.clj-model.boundary/prove-conforms!) '~f '~(vec tactics)))

(defmacro port
  "Port the :proved `a/foreign ^:model` function `f` to the DSL function `g` (an `a/defn` of the
   same type): proves `f.ported : f = g` (with the tactics, or by default the conformance
   computation with `f`, its model and `g` unfolded), registers it as `a/csimp` so compiled code
   calls `g`, and makes `g` the runtime of `f`. `f`'s status becomes :ported: its trusted base is
   the kernel and codegen.
     (a/defn clamp' [x :- Int, lo :- Int, hi :- Int] Int (if (< x lo) lo (if (> x hi) hi x)))
     (a/port clamp clamp')"
  [f g & tactics]
  `((requiring-resolve 'ansatz.clj-model.boundary/port!) '~f '~g ~g '~(vec tactics)))

(defmacro trust-report
  "What the declaration `decl` rests on beyond the kernel: the axioms in its dependency closure
   (Lean's standard ones apart) and the `a/foreign ^:model` functions it reaches with their status;
   `:tested` lists those whose conformance is not proved (ansatz.clj-model.proof/trust-report).
     (a/trust-report my-theorem)"
  [decl]
  `((requiring-resolve 'ansatz.clj-model.proof/trust-report) '~decl))

(defmacro implemented_by
  "Lean's @[implemented_by] / @[extern] correspondence, named to match — an alias of `a/foreign`:
   assert a Clojure `impl` at a kernel type as a trusted hole. The type is the entire trust boundary;
   `impl` is the runtime. Verified bodies reason parametrically around it; codegen calls `impl`.
     (a/implemented_by sqrt [x :- Float] Float (fn [x] (Math/sqrt x)))"
  [fn-name params ret-type impl]
  `(foreign ~fn-name ~params ~ret-type ~impl))

(defmacro csimp
  "Register a kernel-VERIFIED compiler replacement — ansatz's @[csimp]. Prove `f = g`; codegen then
   emits g wherever f appears (g the faster/runnable form, justified by the proof). Like Lean's
   @[csimp]: the proof is the licence, and the swap is in COMPILED code only (never in proofs).
     (a/csimp len-eq [] (= (-> (List Nat) Nat) List.length List.lengthTR) (rfl))
   The replacement only fires when g is lowerable, so inherited compiler-internal targets are skipped."
  [eq-name params prop & tactics]
  `(define-csimp '~eq-name '~params '~prop '~(vec tactics)))

;; ── Unification hints (Lean's `unif_hint` command, Init/NotationExtra.lean) ───────────────────

(clojure.core/defn- hint-telescope
  "The value `fun xs => body` and type `∀ xs, Prop` of a hint whose statement elaborated to the
   ∀-telescope `t` over `n` binders (Lean: `def name binders : Sort _ := body`, where `Sort _` is
   `Prop` since `body` is an equation or an implication between equations)."
  [t n]
  (if (zero? n)
    [t (e/sort' lvl/zero)]
    (let [[v ty] (hint-telescope (e/forall-body t) (dec n))]
      [(e/lam (e/forall-name t) (e/forall-type t) v (e/forall-info t))
       (e/forall' (e/forall-name t) (e/forall-type t) ty (e/forall-info t))])))

(clojure.core/defn add-unif-hint!
  "Lean's `unif_hint name binders where c₁ ≟ d₁, … ⊢ lhs ≟ rhs` (Init/NotationExtra.lean): the
   definition `name binders : Sort _ := c₁ = d₁ → … → lhs = rhs` with the `@[unification_hint]`
   attribute (meta/add-unification-hint validates it and enters it in the env's discrimination
   tree). `constraints` are [c d] pairs, `pattern` is [lhs rhs]. Returns the declaration name."
  [hint-name params constraints [lhs rhs]]
  (atomic-definition
   (fn []
     (let [environment (env)
           pairs (parse-params params)
           body (reduce (fn [acc [c d]] (list '=> (list '= c d) acc))
                        (list '= lhs rhs) (reverse constraints))
           statement (:type-ansatz (elab-signature environment pairs body))
           [value type] (hint-telescope statement (count pairs))
           cname (name/from-string (str hint-name))
           height (inc ((requiring-resolve 'ansatz.meta.constructions.util/get-max-height) environment value))]
       (swap! ansatz-env
              (fn [environment]
                (-> (env/check-constant environment (env/mk-def cname [] type value :hints {:regular height}))
                    (meta/add-unification-hint cname))))
       cname))))

(clojure.core/defn- unif-constraint [form]
  (if (and (seq? form) (= 3 (count form)) (contains? #{'=?= '≟} (first form)))
    (vec (rest form))
    (throw (ex-info (str "unif-hint: expected (=?= lhs rhs), got " (pr-str form)) {:form form}))))

(defmacro unif-hint
  "Lean's `unif_hint` command: declare and register a unification hint.
     (a/unif-hint not-hint [p :- Prop] (=?= (Not p) (=> p False)))
   Every form is `(=?= a b)` (or `(≟ a b)`); the last is the pattern (Lean's `⊢ lhs ≟ rhs`), the
   ones before it the constraints (Lean's `where c ≟ d, …`):
     (a/unif-hint h [n :- Nat, m :- Nat] (=?= m (+ n 1)) (=?= (f m) (g n)))
   The meta unifier tries a hint when a comparison fails (Lean's isDefEqOnFailure)."
  [hint-name params & forms]
  (when (empty? forms)
    (throw (ex-info "unif-hint: a pattern (=?= lhs rhs) is required" {:name hint-name})))
  (let [cs (mapv unif-constraint forms)]
    `(add-unif-hint! '~hint-name ~(large-form-literal params) ~(large-form-literal (pop cs))
                     ~(large-form-literal (peek cs)))))

(defmacro theorem
  "Prove a theorem.
   (a/theorem add-zero [n :- Nat] (= Nat (+ n 0) n) (simp Nat.add_zero))"
  [thm-name params prop & tactics]
  `(prove-theorem '~thm-name ~(large-form-literal params) ~(large-form-literal prop)
                  ~(large-form-literal (vec tactics))))

(defmacro deftheorem
  "Idempotent, NON-SWALLOWING `theorem`: proves + installs `thm-name` unless it is
   already present; RE-RAISES on failure. Sugar over `install-theorem!` for literal
   forms — the drop-in for `(theorem …)` in runtime install paths (no eval/try/catch
   needed). For the ledger / lenient mode, call `install-theorem!` directly.
   (a/deftheorem add-zero [n :- Nat] (= Nat (+ n 0) n) (simp Nat.add_zero))"
  [thm-name params prop & tactics]
  `(install-theorem! '~thm-name ~(large-form-literal params) ~(large-form-literal prop)
                     ~(large-form-literal (vec tactics))))

(clojure.core/defn derive-injectivity!
  "Lean's mkInjectiveTheorems for a DSL inductive or structure (ansatz.meta.constructions.injective):
   `C.inj` and `C.injEq`, the latter registered as a simp lemma (Injective.lean addSimpTheorem).
   One env update or none; a failure is reported (Lean's elaborator would fail the declaration)."
  [type-name]
  (try
    (swap! ansatz-env
           (fn [env]
             (let [env' (injective/mk-injective-theorems env type-name)
                   ctors (some-> (env/lookup env' (name/from-string type-name)) (.ctors))
                   new (filter #(and (env/lookup env' (name/mk-str % "injEq")) (not (env/lookup env (name/mk-str % "injEq"))))
                               ctors)]
               (first ((requiring-resolve 'ansatz.attrs/import-attr-tuples)
                       env' (mapv (fn [c] ["simp" (str c ".injEq") nil 1000]) new) {})))))
    (catch Throwable t
      (throw (ex-info (str "failed to generate injectivity theorems for " type-name ": " (.getMessage t))
                      {:kind :injectivity-error :type type-name} t)))))

(clojure.core/defn- inductive-view
  "The view (Lean InductiveView) an `a/inductive` form declares: its name, parameters,
   constructors and options, as data for elab-inductive-views!."
  [type-name params body]
  (let [;; Split :in option from body
        [opts body] (if (= :in (first body))
                      [{:in (second body)} (drop 2 body)]
                      [{} body])
        ;; Split :indices option from body
        [opts body] (if (= :indices (first body))
                      [(assoc opts :indices (second body)) (drop 2 body)]
                      [opts body])
        ;; Lean's `set_option inductive.autoPromoteIndices false`
        [opts body] (if (= :promote-indices? (first body))
                      [(assoc opts :promote-indices? (second body)) (drop 2 body)]
                      [opts body])
        ;; Split :deriving option from end of body
        body-vec (vec body)
        [opts body-vec] (let [n (count body-vec)]
                          (if (and (>= n 2)
                                   (= :deriving (nth body-vec (- n 2))))
                            [(assoc opts :deriving (nth body-vec (- n 1)))
                             (subvec body-vec 0 (- n 2))]
                            [opts body-vec]))
        ;; Parse a single constructor form, splitting off :where clause
        parse-ctor (fn [c]
                     (if (sequential? c)
                       (let [cname (first c)
                             parts (rest c)
                             ;; Split fields and :where clause
                             where-idx (.indexOf (vec parts) :where)
                             [fields where-exprs]
                             (if (neg? where-idx)
                               [parts nil]
                               [(take where-idx parts)
                                (first (drop (inc where-idx) parts))])
                             flat-fields (vec (apply concat fields))]
                         (if where-exprs
                           [cname flat-fields (vec where-exprs)]
                           [cname flat-fields]))
                       [c []]))]
    (merge {:kind :inductive :name (str type-name) :params params :ctors (mapv parse-ctor body-vec)}
           opts)))

(defmacro inductive
  "Define an inductive type with constructors.
   (a/inductive Color [] (red) (green) (blue))
   (a/inductive Color [] (red) (green) (blue) :deriving [DecidableEq])

   Indexed families use :indices and :where clauses:
   (a/inductive Vec [α Type] :indices [n Nat]
     (nil :where [0])
     (cons [a α] [m Nat] [tail (Vec α m)] :where [(+ m 1)]))

   Several types defined together are a member each of an a/mutual block (Lean `mutual … end`)."
  [type-name params & body]
  `(do (elab-inductive-views! ~(large-form-literal [(inductive-view type-name params body)]))
       nil))

;; ============================================================
;; structure — single-constructor inductive with projections
;; ============================================================
;; Following Lean 4: structures are single-constructor inductives with
;; auto-generated projection functions. At the kernel level, projections
;; use Expr.proj (the kernel projection primitive).
;;
;; (a/structure Pair [α Type β Type] (fst α) (snd β))
;; Generates:
;;   - Pair inductive type with mk constructor
;;   - Pair.fst : ∀ {α β}, Pair α β → α  (projection using Expr.proj)
;;   - Pair.snd : ∀ {α β}, Pair α β → β

(clojure.core/defn add-inherited-accessors!
  "For a structure CHILD that `:extends` PARENT (embedded as the packed subobject field
   `to{PARENT}`), generate the inherited field accessors — following Lean 4's subobject model
   (../lean4 Structure.lean: `fromSubobject` fields have no own projection; access is the parent
   projection composed with the subobject projection). Lean inlines this at elaboration; we have
   no subobject-aware dot-notation, so we materialize each as an `:abbrev` def
     CHILD.f := λ {params} (s : CHILD params) => PARENT.f parentArgs (CHILD.to{PARENT} params s)
   which unfolds to exactly that composition; `parentArgs` (and the levels) are those of the
   subobject's type (`Child α extends Parent (List α)`: `Parent.f (List α) (Child.toParent α s)`).
   Parent field names come from the structure-registry
   (the parent was defined via `a/structure`). Skips any field the child overrides (its own
   projection wins) and the already-generated `to{PARENT}` projection. `n-params` = carrier arity."
  ([child-str parent-str to-field n-params] (add-inherited-accessors! child-str parent-str to-field n-params false))
  ([child-str parent-str to-field n-params class?]
   (let [env0 (env)
         child-name (name/from-string child-str)
         parent-fields (get-in @@(requiring-resolve 'ansatz.core/structure-registry)
                               [parent-str :fields])
         ci (env/lookup env0 child-name)
         lvl-params (vec (.levelParams ^ConstantInfo ci))
         lvl-levels (mapv lvl/param lvl-params)
         ind-type (.type ^ConstantInfo ci)
         param-types (loop [t ind-type i 0 acc []]
                       (if (and (< i n-params) (e/forall? t))
                         (recur (e/forall-body t) (inc i) (conj acc (e/forall-type t)))
                         acc))
        ;; the parameters' binder kinds (an instance parameter stays instance-implicit)
         param-infos (loop [t ind-type i 0 acc []]
                       (if (and (< i n-params) (e/forall? t))
                         (recur (e/forall-body t) (inc i)
                                (conj acc (meta-structure/projection-binder-info (e/forall-info t) class?)))
                         acc))
        ;; Self's type: CHILD p…, at depth n-params (self not yet bound) → param i = bvar(n-params-i-1)
         ind-applied (reduce (fn [a i] (e/app a (e/bvar (- n-params i 1))))
                             (e/const' child-name lvl-levels) (range n-params))
        ;; Inside (λ {params} (self) => BODY): self = bvar 0, param i = bvar(n-params - i)
         param-bvar (fn [i] (e/bvar (- n-params i)))
        ;; CHILD.to{PARENT} params self  : PARENT p…
         to-name (name/from-string (str child-str "." to-field))
         to-app (e/app (reduce (fn [a i] (e/app a (param-bvar i)))
                               (e/const' to-name lvl-levels)
                               (range n-params))
                       (e/bvar 0))
        ;; The subobject's type `PARENT args` (`Child α extends Parent (List α)` gives
        ;; `Parent (List α)`): its arguments and levels, read off the projection's own type under
        ;; the binders {params} (self), whose bvars are the ones inside the accessor body.
         [parent-head parent-args] (e/get-app-fn-args
                                    (loop [t (.type ^ConstantInfo (env/lookup! env0 to-name)) k 0]
                                      (if (<= k n-params) (recur (e/forall-body t) (inc k)) t)))]
     (doseq [f parent-fields
             :let [child-f (name/from-string (str child-str "." f))]
             :when (not (env/lookup (env) child-f))]
       (let [parent-f (reduce e/app (e/const' (name/from-string (str parent-str "." f))
                                              (e/const-levels parent-head))
                              parent-args)
             body (e/app parent-f to-app)
             val  (e/lam "self" ind-applied body :default)
             val  (loop [i (dec n-params) b val]
                    (if (< i 0) b (recur (dec i) (e/lam "p" (nth param-types i) b (nth param-infos i)))))
             ty   (tc/infer-type (tc/mk-tc-state (env)) val)
             cidef (env/mk-def child-f lvl-params ty val :hints :abbrev)]
         ;; reducible, so that it unfolds to the composition Lean elaborates in its place
         (reset! @(requiring-resolve 'ansatz.core/ansatz-env)
                 (meta/set-reducible (env/check-constant (env) cidef) child-f)))))))

(clojure.core/defn rewrite-inherited-field-refs
  "Rewrite references to a parent's field names inside a child structure field-type form into
   explicit subobject projections — Lean's `fromSubobject` resolution (Elab/Structure.lean: the
   parent fields are local declarations of the child's field context, so they are in scope exactly
   where no inner binder shadows them). A free reference to parent field `f` becomes
   `(@Parent.f carrier… toField)`: the parent projection applied (carrier args explicit) to the
   embedded subobject.

   Binders the walk knows (spellings it recognizes; whether one elaborates is the elaborator's
   business): `forall`/`lam`/`∀`/`λ`/`exists`/`∃` binder vectors
   `[x T y U …]` (with optional `:-`/`,`), each type in the scope of the binders before it;
   `fn`/`fn*` parameters (any parse-params form, a name and a single wrapped arity allowed);
   `let` as a typed `[x T v]` or Clojure name/value pairs. A name bound there is that binder in its
   scope. A binder that shadows the subobject field or a carrier symbol, with an inherited field
   referenced in its scope, is refused: the generated projection would be captured.
   `field-set` = parent field-name strings; `carrier-args` = the carrier s-exprs from
   `:extends (Parent carrier…)`; `to-field` = the subobject field symbol."
  [form field-set parent-sym carrier-args to-field]
  (let [generated (into #{(str to-field)}
                        (map str) (filter symbol? (tree-seq coll? seq (vec carrier-args))))
        sep? #(contains? #{":" ":-" ","} (str %))]
    (letfn [(bind [scope n]
              (let [n (str n)]
                (cond-> (update scope :fields disj n)
                  (generated n) (update :captured conj n))))
            (rw [form scope]
              (cond
                (and (symbol? form) (contains? (:fields scope) (str form)))
                (if (seq (:captured scope))
                  (throw (ex-info (str "structure: the inherited field `" form "` is referenced under a binder "
                                       "that shadows " (pr-str (vec (:captured scope))))
                                  {:field (str form) :shadowed (:captured scope)}))
                  (apply list (symbol (str "@" parent-sym "." form)) (concat carrier-args [to-field])))

                (and (seq? form) (symbol? (first form)) (vector? (second form))
                     (contains? #{"forall" "∀" "lam" "λ" "exists" "∃"} (str (first form))))
                ;; each binder's type in the incoming scope, then its name shadows
                (let [[head binders & body] form
                      [out scope'] (loop [ts binders out [] scope scope pending nil]
                                     (if-let [t (first ts)]
                                       (cond
                                         (sep? t) (recur (rest ts) (conj out t) scope pending)
                                         (nil? pending) (recur (rest ts) (conj out t) scope [t])
                                         :else (recur (rest ts) (conj out (rw t scope))
                                                      (bind scope (first pending)) nil))
                                       [out scope]))]
                  (apply list head out (map #(rw % scope') body)))

                (and (seq? form) (contains? #{"fn" "fn*"} (str (first form))))
                (let [[head & more] form
                      [self more] (if (symbol? (first more)) [(first more) (rest more)] [nil more])
                      [wrapped? params body] (cond
                                               (vector? (first more)) [false (first more) (rest more)]
                                               (and (seq? (first more)) (vector? (ffirst more)) (nil? (next more)))
                                               [true (ffirst more) (rest (first more))]
                                               :else [nil nil nil])]
                  (if (nil? params)
                    (apply list (map #(rw % scope) form))
                    (let [[params' scope'] (reduce (fn [[out scope] [n t binfo]]
                                                     [(cond-> (conj out n :- (rw t scope))
                                                        (= binfo :inst-implicit) (conj :inst)
                                                        (= binfo :implicit) (conj :implicit))
                                                      (bind scope n)])
                                                   ;; the elaborator does not bind a fn's self name
                                                   [[] scope]
                                                   (ingest/parse-params params))
                          body' (map #(rw % scope') body)]
                      (apply list head (concat (when self [self])
                                               (if wrapped? [(apply list params' body')] (cons params' body')))))))

                (and (seq? form) (= "let" (str (first form))) (vector? (second form)))
                (let [[head bindings & body] form
                      ;; the elaborator's rule: a typed surface let is [x T v] (with `:`/`:-`/`=`/`,`
                      ;; separators) and one body; anything else is Clojure's let
                      typed (vec (remove #(contains? #{":" ":-" "=" ","} (str %)) bindings))]
                  (if (and (= 3 (count typed)) (= 1 (count body)))
                    (let [[n t v] typed]
                      (apply list head [n (rw t scope) (rw v scope)] (map #(rw % (bind scope n)) body)))
                    ;; Clojure let: sequential name/value pairs (an odd trailing token stays as it is)
                    (let [[out scope'] (reduce (fn [[out scope] [n & v]]
                                                 (if (seq v)
                                                   [(conj out n (rw (first v) scope)) (bind scope n)]
                                                   [(conj out n) scope]))
                                               [[] scope] (partition-all 2 bindings))]
                      (apply list head out (map #(rw % scope') body)))))

                (seq? form) (apply list (map #(rw % scope) form))
                (vector? form) (mapv #(rw % scope) form)
                :else form))]
      (rw form {:fields (set field-set) :captured #{}}))))

(clojure.core/defn add-parent-instances!
  "Lean Elab/Structure.lean:addParentInstances (v4.33.1), for one direct parent.
   The resolution-order ancestor filter is vacuous with single inheritance."
  [child parent projection]
  (let [classes (env/get-extension (env) :classes #{})]
    (when (and (contains? classes child) (contains? classes parent))
      ;; registerInstance: global attribute, default priority 1000.
      (swap! ansatz-env instance/register-instance (name/from-string projection)))))

(clojure.core/defn- structure-view
  "The view an `a/structure` form declares (Lean StructView): name, parameters, the fields as
   written, the options, and the runtime record names, as data for elab-inductive-views!."
  [type-name params fields]
  (let [runtime-name (decl/runtime-name type-name)
        ;; Consume leading option pairs (:in, :extends, :class, :deriving) in any order
        [opts fields] (loop [o {} fs fields]
                        (if (and (keyword? (first fs)) (#{:in :extends :class :deriving} (first fs)))
                          (recur (assoc o (first fs) (second fs)) (drop 2 fs))
                          [o fs]))
        ;; a trailing `:deriving [C …]`, as a/inductive (and Lean) write it
        [opts fields] (let [fs (vec fields) n (count fs)]
                        (if (and (>= n 2) (= :deriving (nth fs (- n 2))))
                          [(assoc opts :deriving (nth fs (dec n))) (subvec fs 0 (- n 2))]
                          [opts fields]))
        extends-form (:extends opts)
        _ (when (and extends-form (not (and (sequential? extends-form) (symbol? (first extends-form)))))
            (throw (ex-info "structure :extends expects a single (Parent carrier…) form; multiple inheritance not yet implemented"
                            {:extends extends-form})))
        parent-sym (when extends-form (first extends-form))
        to-field   (when parent-sym (symbol (str "to" parent-sym)))
        ;; Parse fields: (name type) pairs
        base-field-specs (mapv (fn [f]
                                 (if (sequential? f)
                                   [(first f) (second f)]
                                   (throw (ex-info "structure field must be (name type)" {:field f}))))
                               fields)]
    (cond-> {:kind :structure :name (str type-name) :params params :fields base-field-specs
             ;; the packed subobject field (Lean's `subobject` kind) comes first when extending
             :field-names (mapv str (cond->> (map first base-field-specs) to-field (cons to-field)))
             :class? (boolean (:class opts))
             :runtime-name runtime-name
             :ctor-sym (symbol (str (ns-name *ns*)) (str "->" runtime-name))}
      extends-form (assoc :extends extends-form :parent parent-sym :to-field to-field)
      (:in opts) (assoc :in (:in opts))
      (:deriving opts) (assoc :deriving (:deriving opts)))))

(clojure.core/defn- structure-ctor-spec
  "A structure's one constructor `mk` (Lean mkCtor) as a define-inductive constructor spec. When
   extending, the packed parent `to<Parent>` is field 0 and references to the parent's fields in
   the new fields' types are rewritten to subobject projections (the parent's field names come
   from the registry, available once the parent is defined)."
  [{:keys [fields extends parent to-field]}]
  (let [fields (if extends
                 (let [pfields (set (get-in @structure-registry [(str parent) :fields]))]
                   (into [[to-field extends]]
                         (map (fn [[f t]] [f (rewrite-inherited-field-refs t pfields parent (vec (rest extends)) to-field)]))
                         fields))
                 fields)]
    [(symbol "mk") (vec (mapcat identity fields))]))

(clojure.core/defn elab-inductive-views!
  "Lean Elab/MutualInductive.lean elabInductiveViews, elabInductiveViewsFinalize and
   elabInductiveViewsPostprocessing (v4.36.0) for the views of one a/inductive or a/structure
   (one view) or of an a/mutual block of them (several). In Lean's order:
     1. mkInductiveDecl and mkAuxConstructions (ansatz.inductive/define-inductives): ONE kernel
        declaration; per type casesOn, recOn, ctorIdx, ctorElim, noConfusion, below, then brecOn;
        IndPredBelow.mkBelow;
     2. unless a class: mkSizeOfInstances for the block, mkInjectiveTheorems per type
        (`C.inj`/`C.injEq`); a failure here installs nothing;
     3. prefinalize, per structure: its projections (Meta/Structure.lean mkProjections; reducible,
        a proof field projected by a theorem), the inherited accessors of an :extends parent, the
        structure registry (registerStructure; codegen builds the record with it);
     4. the class attribute, then finalize: a class's parent instances;
     5. deriving handlers, one class at a time over every view that derives it
        (applyDerivingHandlers).
   A structure may not extend a type of its own block (Structure.lean). Returns nil."
  [views]
  (let [names (mapv :name views)
        _ (when-let [v (first (filter #(and (:parent %) (some #{(str (:parent %))} names)) views))]
            (throw (ex-info "Structure cannot extend types defined in the same mutual block"
                            {:structure (:name v) :parent (str (:parent v))})))
        views (mapv (fn [v] (if (= :structure (:kind v))
                              (assoc v :ctors [(structure-ctor-spec v)]
                                     :projections (mapv #(str (:name v) "." %) (:field-names v)))
                              v))
                    views)
        class? (boolean (:class? (first views)))
        before @ansatz-env]
    (inductive/define-inductives (env) (mapv #(select-keys % [:name :params :ctors :in :indices :class? :projections]) views)
      :promote-indices? (not-any? #(false? (:promote-indices? %)) views))
    ;; Lean: `unless view0.isClass` — SizeOf for the block, then each type's injectivity theorems.
    ;; Lean fails the declaration when its injectivity theorems fail: nothing stays installed
    ;; (unless another writer published meanwhile: then only the error is raised)
    (when-not class?
      (wf-derive-sizeof! (first names))
      (let [published (volatile! @ansatz-env)]
        (try (doseq [n names]
               (derive-injectivity! n)
               (vreset! published @ansatz-env))
             (catch Throwable t (compare-and-set! ansatz-env @published before) (throw t)))))
    ;; prefinalize: each structure's projections, inherited accessors, registration
    (doseq [{n :name :keys [kind projections extends parent to-field field-names ctor-sym]} views
            :when (= :structure kind)
            :let [np (.numParams ^ConstantInfo (env/lookup! (env) (name/from-string n)))]]
      ;; Lean Meta/Structure.lean:mkProjections threads named projections through the
      ;; constructor telescope, preserving them in dependent accessor types.
      (swap! ansatz-env meta-structure/mk-projections n projections np class?)
      ;; Inherited accessors for the embedded parent (Lean subobject `fromSubobject` access),
      ;; once Child.to{Parent} exists.
      (when extends (add-inherited-accessors! n (str parent) (str to-field) np class?))
      ;; for ansatz->clj compilation: the record's fields and constructor
      (swap! structure-registry assoc n {:fields field-names :ctor-sym ctor-sym}))
    ;; Lean's class extension is environment-local (the @[class] attribute, applied after type
    ;; checking); finalize: the parent projection is an instance. A class is never one of several.
    (when class?
      (let [{n :name :keys [extends parent to-field]} (first views)]
        (swap! ansatz-env env/with-extension :classes (conj (env/get-extension (env) :classes #{}) n))
        (when extends (add-parent-instances! n (str parent) (str n "." to-field)))))
    ;; applyDerivingHandlers: each class once, over the views deriving it (the handlers' documented
    ;; ctor-specs: the constructors as declared; a structure's `to<Parent>` field leads)
    (doseq [c (distinct (mapcat :deriving views))
            v views :when (some #{c} (:deriving v))]
      (reset! ansatz-env ((requiring-resolve 'ansatz.deriving/run-deriving!) @ansatz-env (:name v) (:ctors v) [c])))
    nil))

(clojure.core/defn- structure-record-form
  "The Clojure runtime representation of a structure: a defrecord with keyword-accessible fields,
   (:x point). Idempotent across namespaces/re-installs: a record class cannot be re-imported into
   a namespace, so a second definition of the same structure (e.g. an env reset then re-install)
   would throw \"already refers to\"; an existing class is kept."
  [{:keys [runtime-name field-names]}]
  `(when-not (instance? Class (resolve '~runtime-name))
     (defrecord ~runtime-name ~(mapv symbol field-names))))

(defmacro structure
  "Define a structure (single-constructor inductive with projections).

   (a/structure Pair [α Type β Type] (fst α) (snd β))

   Fields are specified as (name type) pairs. The constructor is always 'mk'.
   Projection functions are automatically generated. Kernel names stay unchanged; runtime
   record names escape `.` as `$dot$` and `$` as `$dollar$` (Gap.Pair → Gap$dot$Pair,
   constructed in Clojure with ->Gap$dot$Pair).

   Inheritance (Lean-4 subobject model):
     (a/structure WSemiring [S Type] :extends (WAddMonoid S)
       (mul (=> S S S)) (mul_add ...) ...)
   The parent is embedded as a packed `to{Parent}` field (field 0); `Child.to{Parent}` is its
   projection and inherited accessors `Child.<parentField>` are generated (see EXTENDS_DESIGN.md).
   Single inheritance only for now — multiple `:extends` parents are rejected.

   A structure whose fields mention types defined with it is a member of an a/mutual block."
  [type-name params & fields]
  (let [view (structure-view type-name params fields)]
    `(do (elab-inductive-views! ~(large-form-literal [view]))
         ~(structure-record-form view)
         nil)))

(clojure.core/defn- mutual-inductive-form
  "a/mutual over a/inductive, a/structure and a/class members (Lean elabMutualInductive): one
   elab-inductive-views! over their views, then each structure's runtime record."
  [forms]
  (let [views (mapv (fn [[head type-name params & body]]
                      (case (clojure.core/name head)
                        "inductive" (inductive-view type-name params body)
                        "structure" (structure-view type-name params body)
                        "class" (structure-view type-name params (list* :class true body))))
                    forms)]
    `(do (elab-inductive-views! ~(large-form-literal views))
         ~@(map structure-record-form (filter #(= :structure (:kind %)) views))
         nil)))

(defmacro class
  "Define a typeclass structure; class parents supply inherited instances."
  [type-name params & fields]
  `(structure ~type-name ~params :class true ~@fields))

;; ============================================================
;; do-notation — monadic syntax sugar
;; ============================================================
;; Pure desugaring to Bind.bind and Pure.pure applications.
;; Following Lean 4: no kernel support needed.

(clojure.core/defn do*
  "Desugar do-notation into Bind.bind / Pure.pure s-expressions.
   Used inside a/defn bodies (s-expression level, not macro).

   Syntax:
     (a/do* [x <- expr1]
            [_ <- expr2]
            (Pure.pure result))

   Desugars to:
     (Bind.bind expr1 (fn [x] (Bind.bind expr2 (fn [_] (Pure.pure result)))))

   The Bind.bind and Pure.pure constants come from the store (Init/Mathlib).
   Works with any monad that has Bind and Pure instances."
  [& steps]
  (if (= 1 (count steps))
    ;; Last step: return as-is (should be a pure/return expression)
    (first steps)
    (let [step (first steps)
          rest-steps (rest steps)]
      (if (and (vector? step) (= '<- (second step)))
        ;; Bind step: [x <- expr] => (Bind.bind expr (fn [x] rest))
        (let [var-name (first step)
              expr (nth step 2)]
          (list 'Bind.bind expr (list 'fn [var-name] (apply do* rest-steps))))
        ;; Statement step (no binding): expr => (Bind.bind expr (fn [_] rest))
        (list 'Bind.bind step (list 'fn ['_] (apply do* rest-steps)))))))
