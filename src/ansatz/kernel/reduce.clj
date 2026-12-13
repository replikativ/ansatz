;; Ansatz kernel for Clojure — Reduction machinery (WHNF).

(ns ansatz.kernel.reduce
  "WHNF reduction: beta, delta, iota (recursor), zeta (let),
   projection reduction, nat/string literal reduction, and quotient reduction.
   Follows Lean 4's kernel type_checker.cpp reduction strategy and Lean 4.33.1
   Meta/WHNF.lean toCtorWhenStructure for meta reduction."
  (:require [ansatz.kernel.expr :as e]
            [ansatz.kernel.env :as env]
            [ansatz.kernel.level :as lvl]
            [ansatz.kernel.name :as name]
            [ansatz.config :as config])
  (:import [ansatz.kernel Name ConstantInfo ConstantInfo$RecursorRule Env Reducer]))

;; ============================================================
;; Local context (for fvars during type checking)
;; ============================================================

;; Lean 4.33.1 Lean/LocalContext.lean: decls are traversed by declaration
;; index. Ansatz allocates monotonically increasing fvar ids for declarations.
(defn ordered-lctx [lctx]
  (if (and (sorted? lctx)
           (identical? (.comparator ^clojure.lang.Sorted lctx)
                       (.comparator ^clojure.lang.Sorted (sorted-map))))
    lctx
    (into (sorted-map) lctx)))

(defn lctx-decls [lctx]
  (seq (ordered-lctx lctx)))

(defn find-from-user-name?
  "Lean LocalContext.findFromUserName?: newest accessible declaration wins.
   :inaccessible represents the macro scope of mkFreshUserName. `user-name` is a Name, or a
   symbol or string as the surface writes one (name/binder)."
  [lctx user-name]
  (let [user-name (name/binder user-name)]
    (some (fn [[id decl]]
            (when (and (not (:inaccessible decl))
                       (= user-name (:name decl)))
              (assoc decl :id id)))
          (rseq (ordered-lctx lctx)))))

(defn with-user-names
  "`lctx` with every declaration's `:name` a Name (name/binder). The lctx the elaborator and
   the tactics build already holds Names; this is for a caller's lctx at a public entry point
   (elaborate-in-context), which may spell user names as strings or symbols."
  [lctx]
  (if (every? (fn [[_ d]] (instance? Name (:name d))) lctx)
    lctx
    (reduce-kv (fn [m id d] (assoc m id (update d :name name/binder))) lctx lctx)))

(defn user-name-key
  "Lean Name equality includes macro scopes, not only the printed base name."
  [decl]
  [(:name decl) (when (:inaccessible decl) (or (:user-name-scope decl) (:id decl)))])

(defn preserve-user-name
  "Lean introNP preserves the original complete user name across reintroduction."
  [decl original]
  (cond-> (assoc (dissoc decl :user-name-scope)
                 :name (:name original) :inaccessible (boolean (:inaccessible original)))
    (:inaccessible original)
    (assoc :user-name-scope (second (user-name-key original)))))

(defn empty-lctx [] (sorted-map))

(defn lctx-add-local
  "Add a local declaration (assumption) to the local context. Its `:name` is Lean's
   `LocalDecl.userName : Name` (name/binder)."
  [lctx id user-name type]
  (assoc (ordered-lctx lctx) id {:tag :local :id id :name (name/binder user-name) :type type}))

(defn lctx-add-let
  "Add a let-binding to the local context (`:name` as in lctx-add-local)."
  [lctx id user-name type value]
  (assoc (ordered-lctx lctx) id {:tag :let-decl :id id :name (name/binder user-name) :type type :value value}))

(defn lctx-lookup [lctx id]
  (get lctx id))

;; ============================================================
;; Level parameter instantiation helper
;; ============================================================

(defn- make-level-subst
  "Create a level substitution map from level-param-names and concrete levels."
  [param-names levels]
  (into {} (map vector param-names levels)))

;; ============================================================
;; Nat literal reduction
;; ============================================================

(def ^:private nat-binop-names
  #{Name/NAT_ADD Name/NAT_SUB Name/NAT_MUL Name/NAT_DIV Name/NAT_MOD
    Name/NAT_POW Name/NAT_GCD Name/NAT_BEQ Name/NAT_BLE
    Name/NAT_LAND Name/NAT_LOR Name/NAT_XOR
    Name/NAT_SHIFT_LEFT Name/NAT_SHIFT_RIGHT})

(defn- nat-lit->constructor
  "Convert a Nat literal to constructor form for recursor matching.
   0 → Nat.zero, n → Nat.succ (n-1)"
  [n]
  (if (zero? n)
    (e/const' Name/NAT_ZERO [])
    (e/app (e/const' Name/NAT_SUCC []) (e/lit-nat (dec n)))))

(defn- nat-const?
  "`e` is the constant `n` with no universe arguments: Lean's reduce_nat compares complete
   constants, so `Nat.add.{0}` is not the primitive."
  [e ^Name n]
  (and (e/const? e) (identical? n (e/const-name e)) (empty? (e/const-levels e))))

(defn- nat-succ-lit
  "The literal after `n` (a lit-nat), size-checked as the kernel's `Nat.succ` reduction."
  [n]
  (Reducer/natBinop Name/NAT_ADD (biginteger (e/lit-nat-val n)) BigInteger/ONE Reducer/NAT_MAX_BYTES))

(defn- reduce-nat-binop
  "Reduce a nat binary operation on two literals: the Java kernel's primitive
   (Reducer/natBinop — Lean's reduce_nat rules and LEAN_NAT_MAX_SIZE limits)."
  [^Name op-name a b]
  (when (and (e/lit-nat? a) (e/lit-nat? b))
    (Reducer/natBinop op-name (biginteger (e/lit-nat-val a)) (biginteger (e/lit-nat-val b))
                      Reducer/NAT_MAX_BYTES)))

(defn- whnf-to-nat
  "Fully normalize an expression to a lit-nat, following Nat.succ chains."
  [whnf-fn e]
  (let [e' (whnf-fn e)]
    (cond
      (e/lit-nat? e') e'
      (and (e/app? e') (nat-const? (e/app-fn e') Name/NAT_SUCC))
      (when-let [inner (whnf-to-nat whnf-fn (e/app-arg e'))]
        (nat-succ-lit inner))
      (nat-const? e' Name/NAT_ZERO)
      (e/lit-nat 0)
      :else nil)))

(defn- try-reduce-nat
  "Try to reduce a nat operation."
  [head args whnf-fn]
  (when (and (e/const? head) (empty? (e/const-levels head)) (= 2 (count args)))
    (let [op-name (e/const-name head)]
      (when (nat-binop-names op-name)
        ;; reduce_bin_nat_op: the right operand is normalized only once the left is a literal
        (when-let [a (whnf-to-nat whnf-fn (first args))]
          (when-let [b (whnf-to-nat whnf-fn (second args))]
            (reduce-nat-binop op-name a b)))))))

;; ============================================================
;; Iota reduction (recursor application)
;; ============================================================

(defn- mk-nullary-cnstr
  "For K-recursors: create the nullary constructor from the major premise's type."
  [^Env env major-type num-params]
  (let [[type-head type-args] (e/get-app-fn-args major-type)]
    (when (and (e/const? type-head) (>= (count type-args) num-params))
      (let [ind-name (e/const-name type-head)
            ^ConstantInfo ind-ci (env/lookup env ind-name)]
        (when (and ind-ci (.isInduct ind-ci) (= 1 (alength (.ctors ind-ci))))
          (let [ctor-name (aget (.ctors ind-ci) 0)
                ^ConstantInfo ctor-ci (env/lookup env ctor-name)]
            (when (and ctor-ci (.isCtor ctor-ci) (zero? (.numFields ctor-ci)))
              (let [params (subvec (vec type-args) 0 num-params)]
                (reduce e/app (e/const' ctor-name (e/const-levels type-head)) params)))))))))

(defn- use-eta-struct [env induct-name opts]
  ;; Lean 4.33.1 Meta/Basic.lean useEtaStruct.
  (case (:eta-struct opts :all)
    :none false
    :not-classes (not (or (contains? (env/get-extension env :classes #{}) (str induct-name))
                          (contains? (env/get-extension env :instances {}) induct-name)))
    :all true))

(defn- to-ctor-when-structure
  "Lean 4.33.1 Meta/WHNF.lean toCtorWhenStructure (raw projections when no
   structure projection declarations are registered, as for structure-like inductives)."
  [env ^ConstantInfo rec-ci major whnf-fn infer-fn opts]
  (if-not (and infer-fn whnf-fn) major
          (let [major-idx (+ (.numParams rec-ci) (.numMotives rec-ci)
                             (.numMinors rec-ci) (.numIndices rec-ci))
                domain (loop [ty (.type rec-ci) n major-idx]
                         (when (e/forall? ty)
                           (if (zero? n) (e/forall-type ty)
                               (recur (e/forall-body ty) (dec n)))))
                ind-head (when domain (e/get-app-fn domain))
                ind-name (when (and ind-head (e/const? ind-head)) (e/const-name ind-head))
                ^ConstantInfo ind-ci (when ind-name (env/lookup env ind-name))
                head (e/get-app-fn major)
                ^ConstantInfo head-ci (when (e/const? head) (env/lookup env (e/const-name head)))]
            (if-not (and ind-ci (.isInduct ind-ci) (= 1 (alength (.ctors ind-ci)))
                         (zero? (.numIndices ind-ci)) (not (.isRec ind-ci))
                         (use-eta-struct env ind-name opts)
                         (not (and head-ci (.isCtor head-ci))))
              major
              (let [major-type (whnf-fn env (infer-fn major))
                    [type-head params] (e/get-app-fn-args major-type)]
                (if-not (and (e/const? type-head) (= ind-name (e/const-name type-head))) major
                        (let [sort (whnf-fn env (infer-fn major-type))]
                          (when-not (e/sort? sort)
                            (throw (ex-info "Type expected during structure eta reduction"
                                            {:kind :type-error :expr major-type :type sort})))
                          (if (= lvl/zero (e/sort-level sort)) major
                              (let [ctor-name (aget (.ctors ind-ci) 0)
                                    ^ConstantInfo ctor-ci (env/lookup! env ctor-name)]
                                (reduce e/app (e/const' ctor-name (e/const-levels type-head))
                                        (concat (take (.numParams ctor-ci) params)
                                                (map #(e/proj ind-name % major) (range (.numFields ctor-ci))))))))))))))

(defn- try-reduce-recursor
  "Try iota reduction: apply a recursor to a constructor."
  [^Env env head args whnf-fn infer-fn is-def-eq-fn opts]
  (when (e/const? head)
    (when-let [^ConstantInfo ci (env/lookup env (e/const-name head))]
      (when (.isRecursor ci)
        (let [num-params (.numParams ci)
              num-motives (.numMotives ci)
              num-minors (.numMinors ci)
              num-indices (.numIndices ci)
              ^"[Lansatz.kernel.ConstantInfo$RecursorRule;" rules (.rules ci)
              is-k (.isK ci)
              expected-args (+ num-params num-motives num-minors num-indices 1)]
          (when (>= (count args) expected-args)
            (let [major-idx (+ num-params num-motives num-minors num-indices)
                  major (if whnf-fn (whnf-fn env (nth args major-idx)) (nth args major-idx))
                  major (to-ctor-when-structure env ci major whnf-fn infer-fn opts)
                  extra-args (subvec (vec args) (inc major-idx))
                  [ctor-head ctor-args] (e/get-app-fn-args major)
                  ctor-head (if (e/lit-nat? major)
                              (let [expanded (nat-lit->constructor (e/lit-nat-val major))]
                                (e/get-app-fn expanded))
                              ctor-head)
                  ;; Find matching rule
                  direct-rule (when (e/const? ctor-head)
                                (let [cn (e/const-name ctor-head)]
                                  (loop [i 0]
                                    (when (< i (alength rules))
                                      (let [^ConstantInfo$RecursorRule r (aget rules i)]
                                        (if (= cn (.ctor r))
                                          r
                                          (recur (inc i))))))))
                  [major ctor-head ctor-args]
                  (if (and is-k (not direct-rule) infer-fn is-def-eq-fn)
                    (try
                      (let [major-type (whnf-fn env (infer-fn major))
                            new-cnstr (mk-nullary-cnstr env major-type num-params)]
                        (if (and new-cnstr
                                 (let [new-type (infer-fn new-cnstr)]
                                   (is-def-eq-fn major-type new-type)))
                          (let [[ch ca] (e/get-app-fn-args new-cnstr)]
                            [new-cnstr ch ca])
                          [major ctor-head ctor-args]))
                      (catch Exception _ [major ctor-head ctor-args]))
                    [major ctor-head ctor-args])]
              (when (e/const? ctor-head)
                (let [ctor-name (e/const-name ctor-head)
                      ^ConstantInfo$RecursorRule rule
                      (or direct-rule
                          (loop [i 0]
                            (when (< i (alength rules))
                              (let [^ConstantInfo$RecursorRule r (aget rules i)]
                                (if (= ctor-name (.ctor r))
                                  r
                                  (recur (inc i)))))))]
                  ;; inductive_reduce_rec: the recursor's universe arity must match
                  (when (and rule (= (alength (.levelParams ci)) (count (e/const-levels head))))
                    (let [subst (make-level-subst (vec (.levelParams ci)) (e/const-levels head))
                          rhs (e/instantiate-level-params (.rhs rule) subst)
                          params (subvec (vec args) 0 num-params)
                          motives (subvec (vec args) num-params (+ num-params num-motives))
                          minors (subvec (vec args) (+ num-params num-motives) (+ num-params num-motives num-minors))
                          actual-ctor-args (if (e/lit-nat? major)
                                             (let [expanded (nat-lit->constructor (e/lit-nat-val major))]
                                               (e/get-app-args expanded))
                                             (let [^ConstantInfo ci-ctor (env/lookup env ctor-name)
                                                   ctor-num-params (if ci-ctor (.numParams ci-ctor) num-params)]
                                               (subvec (vec ctor-args) ctor-num-params)))
                          result (reduce e/app rhs (concat params motives minors actual-ctor-args))]
                      (reduce e/app result extra-args))))))))))))

;; ============================================================
;; Quotient reduction
;; ============================================================

(defn- try-reduce-quot
  "Quotient reduction, Lean's quot_reduce_rec: Quot.lift's major is argument 5 of 6 and its
   function argument 3; Quot.ind's major is argument 4 of 5 and its function argument 3. The
   major is reduced with `whnf-fn` — the caller's major reducer: `(:proj-whnf-fn opts)`, the meta
   layer's whnf at the current transparency, else full whnf — and must be `Quot.mk` applied to
   exactly three arguments; arguments after the major are reapplied."
  [^Env env head args whnf-fn]
  (when (and (e/const? head) (env/quot-enabled? env))
    (let [^Name name (e/const-name head)
          mk-pos (cond (identical? name Name/QUOT_LIFT) 5
                       (identical? name Name/QUOT_IND) 4)]
      (when (and mk-pos (> (count args) mk-pos))
        (let [mk (whnf-fn env (nth args mk-pos))
              [mk-head mk-args] (e/get-app-fn-args mk)]
          (when (and (e/const? mk-head)
                     (identical? Name/QUOT_MK (e/const-name mk-head))
                     (= 3 (count mk-args)))
            (reduce e/app (e/app (nth args 3) (nth mk-args 2))
                    (subvec (vec args) (inc mk-pos)))))))))

;; ============================================================
;; Projection reduction
;; ============================================================

(defn- try-reduce-proj
  "Try to reduce a projection."
  [^Env env e whnf-fn]
  ;; to_proj_idx: an index past 32 unsigned bits is no projection (the field count is checked
  ;; after the constructor lookup)
  (when (and (e/proj? e) (<= 0 (e/proj-idx e) 0xffffffff))
    (let [struct (whnf-fn env (e/proj-struct e))
          [head args] (e/get-app-fn-args struct)]
      (when (e/const? head)
        ;; reduce_proj_core: env.get on the head (an unknown constant is an error), and only a
        ;; constructor of the projection's own structure
        (let [^ConstantInfo ci (env/lookup! env (e/const-name head))]
          (when (and (.isCtor ci) (= (.inductName ci) (e/proj-type-name e)))
            ;; compare before adding, so a huge index cannot overflow (Reducer.projField)
            (let [field-start (.numParams ci)
                  i (long (e/proj-idx e))]
              (when (and (<= 0 i) (< i (- (count args) field-start)))
                (nth args (+ field-start i))))))))))

;; ============================================================
;; Delta reduction (definition unfolding)
;; ============================================================

(defn- try-unfold-def
  "Try to unfold a definition. Returns the unfolded body or nil. Like the kernel's is_delta,
   a constant applied to the wrong number of universes is not unfolded."
  [^Env env head]
  (when (e/const? head)
    (when-let [^ConstantInfo ci (env/lookup env (e/const-name head))]
      (when-let [value (when (= (alength (.levelParams ci)) (count (e/const-levels head)))
                         (.getValue ci))]
        (let [subst (make-level-subst (vec (.levelParams ci)) (e/const-levels head))]
          (e/instantiate-level-params value subst))))))

;; ============================================================
;; WHNF: Weak Head Normal Form
;; ============================================================

(declare whnf)

(def ^:dynamic *whnf-fuel* nil)

(def ^:private ^ThreadLocal whnf-depth-tl
  (ThreadLocal/withInitial (reify java.util.function.Supplier (get [_] (int-array 1)))))
;; Use config/*max-whnf-depth* (default 512) — read at call site via deref

(defn- check-fuel! []
  (when *whnf-fuel*
    (let [remaining (swap! *whnf-fuel* dec)]
      (when (neg? remaining)
        (throw (ex-info "WHNF reduction fuel exhausted" {:cause :fuel-exhausted}))))))

(defn- apply-beta
  "Consume consecutive lambdas in one instantiateRev, in application order.
   Continue if substitution exposes another lambda. Only simp's betaRev
   looks through metadata, and only while arguments remain."
  [f args strip-mdata?]
  (let [args (vec args)
        n (count args)]
    (loop [f f start 0 i 0]
      (cond
        (and (< i n) (e/lam? f)) (recur (e/lam-body f) start (inc i))
        (and strip-mdata? (< i n) (e/mdata? f)) (recur (e/mdata-expr f) start i)
        (< start i) (let [body (if (= (inc start) i)
                                 (e/instantiate1 f (nth args start))
                                 (e/instantiate f (subvec args start i)))]
                      (recur body i i))
        (= i n) f
        :else (reduce e/app f (subvec args i))))))

(defn- whnf-core
  "Reduce to WHNF without delta unfolding."
  [env e lctx opts]
  (case (e/tag e)
    (:bvar :sort :lam :forall :lit-nat :lit-str :mvar) e
    :fvar (if-let [decl (when lctx (lctx-lookup lctx (e/fvar-id e)))]
            (if-let [v (:value decl)]
              (do (check-fuel!) (recur env v lctx opts))
              e)
            e)
    :const (if (nat-const? e Name/NAT_ZERO)
             (e/lit-nat 0)
             e)
    :mdata (do (check-fuel!) (recur env (e/mdata-expr e) lctx opts))
    :let (do (check-fuel!) (recur env (e/instantiate1 (e/let-body e) (e/let-value e)) lctx opts))
    ;; the structure is reduced by `whnf`, or by `(:proj-whnf-fn opts)` — the meta layer's whnf at a
    ;; restricted transparency (Lean's whnfCore reduces it at the current transparency)
    :proj (if-let [r (try-reduce-proj env e (or (:proj-whnf-fn opts) (fn [env e] (whnf env e lctx opts))))]
            (recur env r lctx opts)
            e)
    :app (let [[head args] (e/get-app-fn-args e)
               head' (whnf-core env head lctx opts)]
           (cond
             (e/lam? head')
             (do (check-fuel!)
                 (recur env (apply-beta head' args false) lctx opts))
             :else
             (if-let [reduced (or (try-reduce-recursor env head' args nil nil nil opts)
                                  (try-reduce-quot env head' args (or (:proj-whnf-fn opts) (fn [env e] (whnf env e lctx opts)))))]
               (do (check-fuel!) (recur env reduced lctx opts))
               (if (and (nat-const? head' Name/NAT_SUCC)
                        (= 1 (count args)))
                 (let [arg (first args)]
                   (cond
                     (e/lit-nat? arg) (nat-succ-lit arg)
                     :else (let [arg' (whnf-core env arg lctx opts)]
                             (if (e/lit-nat? arg')
                               (nat-succ-lit arg')
                               (if (= head head')
                                 e
                                 (reduce e/app head' args))))))
                 (if (= head head')
                   e
                   (reduce e/app head' args))))))))

(defn whnf-no-delta
  "Reduce to WHNF without delta unfolding (definition expansion).
   Does: beta, let expansion, fvar-let, projection, iota (recursor on ctor),
   Nat.succ folding, Nat.zero → lit 0.
   Does NOT: unfold named constants (delta).
   Note: this is the NO-transparency variant. For Lean 4's *reducible* transparency
   (which unfolds reducible projection-accessor abbrevs), use `whnf-reducible`."
  ([env e] (whnf-no-delta env e nil))
  ([env e lctx] (whnf-no-delta env e lctx nil))
  ([env e lctx opts] (whnf-core env e lctx opts)))

(defn unfold-head-once
  "ONE step of Lean's `lazyDeltaReduction` (Meta/ExprDefEq.lean): `whnf-core` (beta/iota/proj/let
   — no delta), then delta-unfold the HEAD constant once and `whnf-core` again. Returns the
   reduct, or nil when the head is not an unfoldable definition.

   Unlike `whnf` this does not run reduction to completion, which is exactly the point: a
   def-eq check can step the two sides until their heads AGREE and then compare arguments.
   Running both sides to whnf instead takes `HAdd.hAdd Nat Nat Nat inst ?m ?n` down to a
   `brecOn` stuck on `?n` and `Nat.add 7 1` down to `8`, and the two never meet."
  ([env e] (unfold-head-once env e nil nil))
  ([env e lctx opts]
   (let [e' (whnf-core env e lctx opts)
         [head args] (e/get-app-fn-args e')]
     (cond
       (e/const? head)
       (when-let [body (try-unfold-def env head)]
         (whnf-core env (reduce e/app body args) lctx opts))

       ;; A projection stuck on a constant structure — `(instHAdd ℕ instAddNat).1 a b`, the shape
       ;; the step above leaves a class operator in. Unfold the STRUCTURE's head so the next
       ;; `whnf-core` can iota-reduce the projection.
       (e/proj? head)
       (let [struct (e/proj-struct head)
             [sh sargs] (e/get-app-fn-args struct)]
         (when (e/const? sh)
           (when-let [body (try-unfold-def env sh)]
             (let [struct' (whnf-core env (reduce e/app body sargs) lctx opts)]
               (whnf-core env
                          (reduce e/app
                                  (e/proj (e/proj-type-name head) (e/proj-idx head) struct')
                                  args)
                          lctx opts)))))))))

(defn- reducible-head?
  "Is the head of `e` a reducible (`:abbrev`) constant?"
  [^Env env e]
  (let [head (e/get-app-fn e)]
    (and (e/const? head)
         (when-let [^ConstantInfo ci (env/lookup env (e/const-name head))]
           (= :abbrev (env/get-reducibility-hints ci))))))

(defn- unfold-accessor-to-proj
  "If `e` is a chain of reducible (`:abbrev`) accessor wrappers that bottoms out at a
   projection-headed term, return that fully-unfolded term; else nil. Canonicalizes
   class/structure projection accessors (`WSemiring.mul S inst` → `inst.1`, and inherited
   `WSemiring.zero S inst` → `(WSemiring.toWAddMonoid …).zero` → nested `.proj`) to the
   projection form their lemma types already carry — WITHOUT touching reducible defs that are
   NOT projection accessors (whose unfolding would change existing discr-tree keys)."
  [env e lctx opts]
  (loop [e e fuel 32]
    (cond
      (neg? fuel) nil
      (e/proj? (e/get-app-fn e)) e
      (reducible-head? env e)
      (let [[head args] (e/get-app-fn-args e)]
        (if-let [body (try-unfold-def env head)]
          (recur (whnf-core env (reduce e/app body args) lctx opts) (dec fuel))
          nil))
      :else nil)))

(defn whnf-reducible
  "Reduce to WHNF at (a projection-restricted slice of) Lean 4's *reducible* transparency:
   `whnf-no-delta` (beta/iota/proj/let/Nat) PLUS unfolding of reducible (`:abbrev`)
   PROJECTION-ACCESSOR wrappers to their underlying `.proj` form. Faithful analog of Lean's
   `DiscrTree.reduce`/`withReducible` (DiscrTree/Main.lean:203) used for discrimination-tree keying,
   so a named accessor abbrev (`WSemiring.mul S inst`) and the projection it unfolds to (`inst.1`)
   key to the same path. DEVIATION from Lean: Lean unfolds ALL reducible defs at key time; we unfold
   only those that bottom out at a projection, because ansatz's existing lemma corpus / grind were
   authored against no-delta keying and unfolding general reducible defs would change their keys."
  ([env e] (whnf-reducible env e nil nil))
  ([env e lctx] (whnf-reducible env e lctx nil))
  ([env e lctx opts]
   (let [e' (whnf-core env e lctx opts)]
     (or (when (reducible-head? env e')
           (unfold-accessor-to-proj env e' lctx opts))
         e'))))

(defn- beta-head
  "Iterated HEAD beta-reduction ONLY (no delta/iota/proj/zeta): peel `(λ.body) arg` redexes at the
   head, leaving every argument exactly as given (un-reduced)."
  [e]
  (loop [e e fuel 128]
    (let [[head args] (e/get-app-fn-args e)]
      (if (and (pos? fuel) (e/lam? head) (seq args))
        (recur (apply e/app* (e/instantiate1 (e/lam-body head) (first args)) (rest args)) (dec fuel))
        e))))

(defn accessor->stuck-proj
  "Disc-tree keying canonicalization. Like `unfold-accessor-to-proj` (unfold the reducible
   (`:abbrev`) class/structure-projection accessor chain `@WSemiring.mul S inst …` down to its
   underlying `(proj T idx struct) …`), but BETA-ONLY: the struct (the instance) is substituted
   WITHOUT being reduced through. So a CONCRETE-instance query (`@BEq.beq Nat instConcrete a b`) and a
   SYMBOLIC-instance lemma pattern (`@BEq.beq α inst a b`) both bottom at the SAME `proj T idx` head —
   their struct subtrees differ but a lemma pattern stars its symbolic struct. (`whnf-reducible` would
   `whnf-core` the concrete struct THROUGH to a bad lambda/op key, so a symbolic-instance lemma and a
   concrete-instance goal key differently and never match — correct for real reduction, wrong for
   keys.) Returns the proj-headed term, or nil if the head is not a reducible-accessor chain bottoming
   at a projection. Used ONLY for discrimination-tree keys."
  [^Env env e]
  (loop [e e fuel 32]
    (cond
      (neg? fuel) nil
      (e/proj? (e/get-app-fn e)) e
      (reducible-head? env e)
      (if-let [body (try-unfold-def env (e/get-app-fn e))]
        (let [[_ args] (e/get-app-fn-args e)]
          (recur (beta-head (apply e/app* body args)) (dec fuel)))
        nil)
      :else nil)))

(defn whnf
  "Reduce expression to weak head normal form."
  ([env e] (whnf env e nil))
  ([env e lctx] (whnf env e lctx nil))
  ([env e lctx opts]
   (let [^ints depth-arr (.get whnf-depth-tl)
         d (aget depth-arr 0)]
     (when (>= d config/*max-whnf-depth*)
       (throw (ex-info "WHNF depth limit exceeded" {:cause :depth-exceeded})))
     (aset depth-arr 0 (inc d))
     (try
       (let [infer-fn (:infer-fn opts)
             is-def-eq-fn (:is-def-eq-fn opts)
             whnf-fn (fn [env e] (whnf env e lctx opts))]
         (loop [e (whnf-core env e lctx opts)]
           (let [[head args] (e/get-app-fn-args e)
                 nat-result (try-reduce-nat head args #(whnf env % lctx opts))]
             (if nat-result
               (recur (whnf-core env nat-result lctx opts))
               ;; `(:can-unfold? opts)` restricts delta like Lean's `withCanUnfoldPred`
               ;; (Meta/WHNF.lean whnfMatcher); it applies to every nested whnf (discriminants,
               ;; projected structures), since they share these opts.
               (let [can-unfold? (:can-unfold? opts)
                     unfolded (when (or (nil? can-unfold?)
                                        (and (e/const? head) (can-unfold? (e/const-name head))))
                                (try-unfold-def env head))]
                 (if unfolded
                   (do (check-fuel!)
                       (recur (whnf-core env (reduce e/app unfolded args) lctx opts)))
                   (let [iota-result (try-reduce-recursor env head args
                                                          whnf-fn infer-fn is-def-eq-fn opts)]
                     (if iota-result
                       (do (check-fuel!) (recur (whnf-core env iota-result lctx opts)))
                       (if (and (nat-const? head Name/NAT_SUCC)
                                (= 1 (count args)))
                         (let [arg-whnf (whnf env (first args) lctx opts)]
                           (if (e/lit-nat? arg-whnf)
                             (nat-succ-lit arg-whnf)
                             e))
                         e)))))))))
       (finally
         (aset depth-arr 0 d))))))
