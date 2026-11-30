;; Ansatz kernel for Clojure — Type checker: infer, check, is-def-eq.

(ns ansatz.kernel.tc
  "Type checker implementing bidirectional type inference and
   definitional equality for the Calculus of Inductive Constructions.
   Follows Lean v4.33.1 kernel/type_checker.cpp and Meta/InferType.lean."
  (:require [ansatz.kernel.expr :as e]
            [ansatz.kernel.env :as env]
            [ansatz.kernel.level :as lvl]
            [ansatz.kernel.reduce :as red]
            [clojure.set :as set])
  (:import [ansatz.kernel Name ConstantInfo Env Level TypeChecker ExprMap]))

;; ============================================================
;; Type checker state
;; ============================================================

(defn mk-tc-state
  "Create a fresh type checker state."
  [env]
  {:env env
   :lctx (red/empty-lctx)
   :next-id (atom 0)
   :whnf-cache (atom {})
   :def-eq-cache (atom #{})
   :def-neq-cache (atom #{})
   ;; per-lctx Java TypeChecker instances (lazy) — the kernel defeq with
   ;; lazyDeltaReduction + failure caches (see `java-tc`).
   :java-tc-cache (atom {})
   ;; instance-synthesis memo (goal-type → instance-term|nil), Lean's
   ;; synthInstance cache: failures memoize too, collapsing the repeated
   ;; exploration of the same class goal across candidates.
   :synth-memo (atom {})
   ;; One expression cache per environment, shared across binder extensions.
   :infer-cache (java.util.IdentityHashMap.)
   :infer-fvars (java.util.IdentityHashMap.)})

(defn- lctx-max-id
  "Largest fvar id present in an lctx map (-1 if empty)."
  [lctx]
  (reduce-kv (fn [m id _] (if (> (long id) m) (long id) m)) -1 lctx))

(defn attach-lctx
  "Attach `lctx` to a tc-state, bumping `:next-id` above the lctx's max fvar id.
   Without this, `fresh-id!` (which starts from 0) hands out binder fvar ids that
   collide with existing context fvars — and when infer-type abstracts such a
   binder it also abstracts the colliding context fvar, corrupting the term
   (e.g. a fold step `λ acc x:K. …` losing its `K`). Lean keeps FVarIds globally
   fresh via the MetaContext; this is the same guarantee at lctx-attach time."
  [st lctx]
  (let [mx (lctx-max-id lctx)]
    (swap! (:next-id st) (fn [v] (if (> (inc mx) v) (inc mx) v)))
    (assoc st :lctx (red/ordered-lctx lctx))))

(defn mk-tc-state-with-locals
  "A tc-state with `lctx-map` (a {fvar-id → {:name :type ...}} map, e.g. core's
   *current-lctx*) registered as locals, so `infer-type` of a term mentioning those
   fvars resolves their types."
  [env lctx-map]
  (let [st (mk-tc-state env)
        lctx (reduce-kv (fn [l id {:keys [name type]}]
                          (if type (red/lctx-add-local l id name type) l))
                        (:lctx st) lctx-map)]
    (attach-lctx st lctx)))

(defn- fresh-id! [st]
  (swap! (:next-id st) inc)
  @(:next-id st))

(declare infer-type is-def-eq)

(defn- cached-whnf [st e]
  (let [opts {:infer-fn (fn [e] (#'infer-type st e))
              :is-def-eq-fn (fn [a b] (#'is-def-eq st a b))}]
    (if (e/has-fvar-flag e)
      (red/whnf (:env st) e (:lctx st) opts)
      (if-let [cached (get @(:whnf-cache st) e)]
        cached
        (let [result (red/whnf (:env st) e (:lctx st) opts)]
          (swap! (:whnf-cache st) assoc e result)
          result)))))

;; ============================================================
;; Error helpers
;; ============================================================

(defn- tc-error! [msg data]
  ;; construct ExceptionInfo directly: clojure.core/ex-info's elide-top-frames
  ;; MATERIALIZES the full stack (getStackTrace) on every throw — measurable on
  ;; the search-time failure path, where inference failures are control flow.
  (throw (clojure.lang.ExceptionInfo. (str "Type error: " msg)
                                      (merge {:kind :type-error} data))))

;; ============================================================
;; Type inference
;; ============================================================

(declare infer-type is-def-eq is-def-eq* is-def-eq-fallback ensure-sort ensure-pi try-eta)

(defn- infer-type-cache
  ;; Lean Meta/InferType.lean:checkInferTypeCache and kernel/type_checker.cpp:
  ;; infer_type_core share an expression cache across binder extensions.
  ^ExprMap [st]
  (let [^java.util.IdentityHashMap environments (:infer-cache st)]
    (or (.get environments (:env st))
        (let [cache (ExprMap. 64)]
          (.put environments (:env st) cache)
          cache))))

(defn- infer-fvars [st expr]
  ;; Stack-safe dependency footprint: visit each shared node once. Reuse
  ;; previously collected subtrees without recursing on expression depth.
  (let [^java.util.IdentityHashMap cache (:infer-fvars st)]
    (or (.get cache expr)
        (let [seen (java.util.IdentityHashMap.)
              ids (loop [todo [expr] ids #{}]
                    (if-let [node (peek todo)]
                      (let [todo (pop todo)]
                        (cond
                          (or (not (e/has-fvar-flag node)) (.put seen node true))
                          (recur todo ids)

                          (.get cache node)
                          (recur todo (set/union ids (.get cache node)))

                          (e/fvar? node)
                          (recur todo (conj ids (e/fvar-id node)))

                          :else
                          (let [children (case (e/tag node)
                                           :app [(e/app-fn node) (e/app-arg node)]
                                           :lam [(e/lam-type node) (e/lam-body node)]
                                           :forall [(e/forall-type node) (e/forall-body node)]
                                           :let [(e/let-type node) (e/let-value node) (e/let-body node)]
                                           :proj [(e/proj-struct node)]
                                           :mdata [(e/mdata-expr node)] [])]
                            (recur (into todo children) ids))))
                      ids))]
          (.put cache expr ids)
          ids))))

(defn- infer-dependencies [st expr]
  ;; Lean's globally fresh locals make this check unnecessary. Surface tactics
  ;; can rebind IDs: record only mentioned declarations and their transitive
  ;; type/let-value dependencies, not the entire local context. Closed terms
  ;; have no dependencies and reuse their cached types in every extension.
  (loop [todo (vec (infer-fvars st expr)) dependencies {}]
    (if-let [id (peek todo)]
      (if (contains? dependencies id)
        (recur (pop todo) dependencies)
        (let [decl (get (:lctx st) id)
              ids (reduce set/union #{}
                          (map #(infer-fvars st %) (keep #(get decl %) [:type :value])))]
          (recur (into (pop todo) ids) (assoc dependencies id decl))))
      dependencies)))

(defn- infer-fvar-type [st expr]
  ;; Lean Meta/InferType.lean:inferFVarType and kernel/type_checker.cpp:infer_fvar.
  ;; The declared type is already available; do not scan it or cache the lookup.
  (if-let [decl (red/lctx-lookup (:lctx st) (e/fvar-id expr))]
    (:type decl)
    (tc-error! "Unknown free variable" {:id (e/fvar-id expr)})))

(defn- infer-type-core
  [st e]
  (let [^ExprMap cache (infer-type-cache st)
        cached (.get cache e)]
    (if (and cached
             (every? (fn [[id decl]] (identical? decl (get (:lctx st) id)))
                     (:dependencies cached)))
      (:type cached)
      (let [result
            (case (e/tag e)
              :bvar (tc-error! "Loose bound variable in infer-type" {:expr e})

              :sort (e/sort' (lvl/succ (e/sort-level e)))

              :const (let [^ConstantInfo ci (env/lookup! (:env st) (e/const-name e))
                           levels (e/const-levels e)
                           expected-params (alength (.levelParams ci))
                           actual-params (count levels)]
                       (when (not= expected-params actual-params)
                         (tc-error! "Universe level mismatch"
                                    {:name (e/const-name e)
                                     :expected expected-params
                                     :actual actual-params}))
                       (let [subst (into {} (map vector (vec (.levelParams ci)) levels))]
                         (e/instantiate-level-params (.type ci) subst)))

              :app (let [fn-type (cached-whnf st (infer-type st (e/app-fn e)))
                         [dom-name dom-type body info] (ensure-pi st fn-type)
                         arg-type (infer-type st (e/app-arg e))]
                     (when-not (is-def-eq st arg-type dom-type)
                       (tc-error! "Type mismatch in application"
                                  {:expected dom-type :actual arg-type :fn (e/app-fn e) :arg (e/app-arg e)}))
                     (e/instantiate1 body (e/app-arg e)))

              :lam (let [dom-type (e/lam-type e)
                         _ (ensure-sort st (infer-type st dom-type))
                         fv-id (fresh-id! st)
                         fv (e/fvar fv-id)
                         st' (update st :lctx red/lctx-add-local fv-id (e/lam-name e) dom-type)
                         body (e/instantiate1 (e/lam-body e) fv)
                         body-type (infer-type st' body)
                         abs-body-type (e/abstract1 body-type fv-id)]
                     (e/forall' (e/lam-name e) dom-type abs-body-type (e/lam-info e)))

              :forall (let [dom-type (e/forall-type e)
                            dom-sort (ensure-sort st (infer-type st dom-type))
                            dom-level (e/sort-level dom-sort)
                            fv-id (fresh-id! st)
                            fv (e/fvar fv-id)
                            st' (update st :lctx red/lctx-add-local fv-id (e/forall-name e) dom-type)
                            body (e/instantiate1 (e/forall-body e) fv)
                            cod-sort (ensure-sort st' (infer-type st' body))
                            cod-level (e/sort-level cod-sort)]
                        (e/sort' (lvl/imax dom-level cod-level)))

              :let (let [val-type (infer-type st (e/let-value e))
                         _ (ensure-sort st (infer-type st (e/let-type e)))
                         _ (when-not (is-def-eq st val-type (e/let-type e))
                             (tc-error! "Let value type mismatch"
                                        {:expected (e/let-type e) :actual val-type}))
                         fv-id (fresh-id! st)
                         fv (e/fvar fv-id)
                         st' (update st :lctx red/lctx-add-let fv-id (e/let-name e) (e/let-type e) (e/let-value e))
                         body (e/instantiate1 (e/let-body e) fv)
                         body-type (infer-type st' body)]
                     (e/instantiate1 (e/abstract1 body-type fv-id) (e/let-value e)))

              :lit-nat (e/const' Name/NAT [])

              :lit-str (e/const' Name/STRING [])

              :mdata (let [body (loop [body (e/mdata-expr e)]
                                  (if (e/mdata? body) (recur (e/mdata-expr body)) body))]
                       ;; Metadata is type-transparent (Lean infer_type_core).
                       (infer-type st body))

              :proj (let [struct-type (cached-whnf st (infer-type st (e/proj-struct e)))
                          [head args] (e/get-app-fn-args struct-type)]
                      (when-not (e/const? head)
                        (tc-error! "Projection target not an inductive" {:type struct-type :proj e}))
                      (let [^ConstantInfo ind-ci (env/lookup! (:env st) (e/const-name head))]
                        (when-not (.isInduct ind-ci)
                          (tc-error! "Projection target not an inductive" {:type struct-type}))
                        (when (not= 1 (alength (.ctors ind-ci)))
                          (tc-error! "Projection on non-structure inductive" {:name (e/const-name head)}))
                        (let [ctor-name (aget (.ctors ind-ci) 0)
                              ^ConstantInfo ctor-ci (env/lookup! (:env st) ctor-name)
                              ctor-type (.type ctor-ci)
                              subst (into {} (map vector (vec (.levelParams ctor-ci)) (e/const-levels head)))
                              ctor-type (e/instantiate-level-params ctor-type subst)
                              num-params (.numParams ctor-ci)
                              params (subvec (vec args) 0 (min num-params (count args)))
                              peeled (loop [t ctor-type ps params]
                                       (if (and (seq ps) (e/forall? t))
                                         (recur (e/instantiate1 (e/forall-body t) (first ps))
                                                (rest ps))
                                         t))
                              field-idx (e/proj-idx e)]
                          (loop [t peeled i 0]
                            (if (and (e/forall? t) (< i field-idx))
                              (recur (e/instantiate1 (e/forall-body t) (e/proj (e/proj-type-name e) i (e/proj-struct e)))
                                     (inc i))
                              (if (e/forall? t)
                                (e/forall-type t)
                                (tc-error! "Not enough fields in constructor" {:idx field-idx :type t}))))))))]
        (.put cache e {:type result :dependencies (infer-dependencies st e)})
        result))))

(defn infer-type
  "Infer the type of expression e in type checker state st.
   Lean Meta/InferType.lean:checkInferTypeCache memoizes by expression/config.
   ExprMap uses Lean expression hash/equality, so separately allocated equal
   subterms share results across binder extensions. Open entries are reused only
   while their referenced declarations (including dependencies) are identical."
  [st e]
  (if (e/fvar? e)
    (infer-fvar-type st e)
    (infer-type-core st e)))

(defn ensure-sort
  "Ensure e is (or reduces to) a Sort. Returns the sort."
  [st e]
  (let [e' (cached-whnf st e)]
    (if (e/sort? e')
      e'
      (tc-error! "Expected a sort (Type/Prop)" {:got e'}))))

(defn ensure-pi
  "Ensure e is (or reduces to) a Pi/forall type."
  [st e]
  (let [e' (cached-whnf st e)]
    (if (e/forall? e')
      [(e/forall-name e') (e/forall-type e') (e/forall-body e') (e/forall-info e')]
      (tc-error! "Expected a function type (Pi/forall)" {:got e'}))))

;; ============================================================
;; Definitional equality
;; ============================================================

(defn- is-sort-zero?
  "Check if expr reduces to Sort 0 (Prop)."
  [st expr]
  (let [t (cached-whnf st expr)]
    (and (e/sort? t) (lvl/level-zero? (e/sort-level t)))))

(defn- is-prop?
  "Check if expr is a proposition, i.e., its type is Prop.
   Matches Lean 4: is_prop(e) = (whnf(infer_type(e)) == mk_Prop()).
   A proposition is something like (Eq Nat 1 1) whose type is Prop."
  [st expr]
  (is-sort-zero? st (infer-type st expr)))

(defn- proof-irrelevant?
  "Check if both terms are proofs of the same Prop.
   Lean 4: two terms t,s are proof-irrelevant equal iff
   type(t) is a proposition (lives in Prop) and type(t) = type(s).
   This means t and s are PROOFS (values of propositions), not propositions themselves."
  [st t s]
  (try
    (let [tt (infer-type st t)]
      (when (is-prop? st tt)
        (let [ts (infer-type st s)]
          (is-def-eq st tt ts))))
    (catch Exception _ false)))

(defn java-tc
  "The Java kernel TypeChecker for `st`'s env+lctx, cached on the tc-state
   (`:java-tc-cache`, keyed by lctx). This is the mathlib-proven defeq:
   whnfCore + lazyDeltaReduction (unfold by definitional height, same-head
   isDefEqArgs first) + failure caches. Returns nil when the lctx has
   non-`:local` entries (let-bindings), which the public TC API cannot
   register — callers then use the Clojure fallback."
  ^TypeChecker [st]
  (let [cache (:java-tc-cache st)
        lctx (:lctx st)]
    (or (when cache
          ;; The lctx of a tc-state is usually the very key it was cached under. A map lookup
          ;; compares keys entry by entry (Clojure map equality has no identity shortcut), so a
          ;; caller issuing many defeq checks in one goal paid O(|lctx|) per check.
          (let [c @cache]
            (or (reduce-kv (fn [_ k tc] (when (identical? k lctx) (reduced tc))) nil c)
                (get c lctx))))
        (when (every? (fn [[_ d]] (= :local (:tag d))) lctx)
          (let [tc (TypeChecker. ^Env (:env st))]
            (doseq [[id d] lctx]
              (when (:type d)
                (.addLocal tc (long id) (:name d) ^ansatz.kernel.Expr (:type d))))
            (when cache (swap! cache assoc lctx tc))
            tc)))))

(defn- restricted-tc
  [st cache-key ^java.util.function.Predicate pred setup]
  (let [cache (:java-tc-cache st)
        lctx (:lctx st)
        k [cache-key lctx]]
    (or (when cache (get @cache k))
        (when (every? (fn [[_ d]] (= :local (:tag d))) lctx)
          (let [tc (TypeChecker. ^Env (:env st))]
            (.setTransparency tc 0)
            (.setDeltaAllowPredicate tc pred)
            (setup tc)
            (doseq [[id d] lctx]
              (when (:type d)
                (.addLocal tc (long id) (:name d) (:type d))))
            (when cache (swap! cache assoc k tc))
            tc)))))

(defn java-tc-restricted
  "Like `java-tc`, but the TypeChecker unfolds only the definitions `pred` (a
   java.util.function.Predicate on Names) accepts: the kernel's defeq at a restricted
   transparency (Reducer transparency 0 with an allow predicate; beta, iota, projections and
   Nat literal arithmetic are not delta and stay; Int has no native arithmetic — it reduces
   through its definitions, which are delta). Cached on the tc-state under
   [`cache-key` lctx]; nil when the lctx has let-bindings."
  ^TypeChecker [st cache-key pred]
  (restricted-tc st cache-key pred (fn [_])))

(defn java-tc-meta-restricted
  "`java-tc-restricted` for a Meta-level comparison (Lean's isDefEq at a restricted
   transparency): Nat numerals and offsets are compared by value at every subterm (Lean's
   isDefEqOffset, TypeChecker.setMetaOffsetCnstrs), and, with `implicit-pred`, implicit and
   instance-implicit arguments by a companion checker that unfolds what `implicit-pred` accepts
   (Lean's isDefEqArgs raising their transparency to `.implicit`;
   TypeChecker.newImplicitArgChecker), and, with `unif-hints` (TypeChecker$UnifHint[]), a failed
   comparison tries the unification hints (Lean's isDefEqOnFailure)."
  ^TypeChecker [st cache-key pred implicit-pred & [unif-hints]]
  (restricted-tc st cache-key pred
                 (fn [^TypeChecker tc]
                   (when implicit-pred
                     (.newImplicitArgChecker tc implicit-pred))
                   (.setMetaOffsetCnstrs tc true)
                   ;; Lean's isDefEqOnFailure → tryUnificationHints (TypeChecker.setUnifHints)
                   (when unif-hints
                     (.setUnifHints tc unif-hints)))))

(defn is-def-eq
  "Check definitional equality of two expressions. Delegates to the Java
   kernel TypeChecker (lazy delta reduction) whenever the lctx permits — the
   Clojure implementation below is a naive whnf-both-sides check that cliffs
   exponentially on deep Mathlib definition stacks (E0: multi-minute single
   candidate confirms in instance synthesis); it remains as the fallback for
   let-binding lctxs."
  [st t s]
  (if-let [jtc (java-tc st)]
    (.isDefEq jtc t s)
    (is-def-eq-fallback st t s)))

(defn- is-def-eq-fallback
  [st t s]
  (or (identical? t s)
      (= t s)
      (contains? @(:def-eq-cache st) [t s])
      (contains? @(:def-eq-cache st) [s t])
      (when-not (or (contains? @(:def-neq-cache st) [t s])
                    (contains? @(:def-neq-cache st) [s t]))
        (let [result (is-def-eq* st t s)]
          (if result
            (swap! (:def-eq-cache st) conj [t s])
            (swap! (:def-neq-cache st) conj [t s]))
          result))))

(defn- is-def-eq*
  "Core definitional equality check."
  [st t s]
  (let [t' (cached-whnf st t)
        s' (cached-whnf st s)]
    (or
     (= t' s')

     (and (= (e/tag t') (e/tag s'))
          (case (e/tag t')
            ;; levels by is_equivalent, as the Java kernel and Lean's type checker
            :sort (Level/isEquivalent ^Level (e/sort-level t') ^Level (e/sort-level s'))

            :const (and (= (e/const-name t') (e/const-name s'))
                        (= (count (e/const-levels t')) (count (e/const-levels s')))
                        (every? true? (map #(Level/isEquivalent ^Level %1 ^Level %2) (e/const-levels t') (e/const-levels s'))))

            :app (and (is-def-eq st (e/app-fn t') (e/app-fn s'))
                      (is-def-eq st (e/app-arg t') (e/app-arg s')))

            :lam (let [fv-id (fresh-id! st)
                       fv (e/fvar fv-id)
                       st' (update st :lctx red/lctx-add-local fv-id nil (e/lam-type t'))]
                   (and (is-def-eq st (e/lam-type t') (e/lam-type s'))
                        (is-def-eq st'
                                   (e/instantiate1 (e/lam-body t') fv)
                                   (e/instantiate1 (e/lam-body s') fv))))

            :forall (let [fv-id (fresh-id! st)
                          fv (e/fvar fv-id)
                          st' (update st :lctx red/lctx-add-local fv-id nil (e/forall-type t'))]
                      (and (is-def-eq st (e/forall-type t') (e/forall-type s'))
                           (is-def-eq st'
                                      (e/instantiate1 (e/forall-body t') fv)
                                      (e/instantiate1 (e/forall-body s') fv))))

            :proj (and (= (e/proj-type-name t') (e/proj-type-name s'))
                       (= (e/proj-idx t') (e/proj-idx s'))
                       (is-def-eq st (e/proj-struct t') (e/proj-struct s')))

            :fvar (= (e/fvar-id t') (e/fvar-id s'))

            (:lit-nat :lit-str :bvar) (= t' s')

            false))

     (try-eta st t' s')
     (try-eta st s' t')

     (proof-irrelevant? st t' s'))))

(defn- try-eta
  "Try eta expansion."
  [st t s]
  (cond
    (and (e/lam? s) (not (e/lam? t)))
    (let [fv-id (fresh-id! st)
          fv (e/fvar fv-id)
          st' (update st :lctx red/lctx-add-local fv-id nil (e/lam-type s))]
      (is-def-eq st'
                 (e/app (e/lift t 1 0) fv)
                 (e/instantiate1 (e/lam-body s) fv)))
    :else false))
