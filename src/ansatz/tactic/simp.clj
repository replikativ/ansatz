;; Tactic layer — simp: simplification by term rewriting.
;;
;; Follows Lean 4.33.1 (55f80e10a3) Lean/Meta/Tactic/Simp/Main.lean (simpGoal, dsimpGoal),
;; Lean/Elab/Tactic/Simp.lean (simpLocation), and the simp architecture:
;;
;; Core concepts:
;; - SimpResult: {:expr Expr, :proof? (Option Expr)} where proof? is an
;;   equality proof old = new (nil means rfl / definitional equality)
;; - Step: 3-way return type (:done/:visit/:continue) matching Lean 4
;; - Pre/post rewriting phases (pre before subterm descent, post after)
;; - Simprocs: custom simplification procedures for arithmetic, etc.
;; - Congruence: proper descent into subterms with proof construction
;; - Contextual: hypotheses added as rewrite lemmas
;; - Discharge: recursive simp for conditional rewrite side-conditions
;;
;; Algorithm (following Lean 4's Simp.Main.lean):
;; 1. Pre-phase: try pre-rewrite rules and simprocs
;;    - :done → return immediately (terminal, no further processing)
;;    - :visit → recurse simpLoop on result
;;    - :continue → proceed to reduction + structural descent
;; 2. Reduce (beta/iota/zeta/proj/unfold/fvar)
;; 3. Structural descent (simpStep) with congruence proofs
;; 4. Post-phase: try post-rewrite rules and simprocs
;; 5. If not single-pass and changed: re-enter simpLoop

(ns ansatz.tactic.simp
  "Simplification tactic by term rewriting.

   Supports:
   - Rewriting with equality lemmas (∀ x y ..., lhs = rhs)
   - Iff lemmas (∀ x y ..., P ↔ Q)
   - Definitional simplification (beta, iota, projection)
   - Pre/post rewriting phases with Step type
   - Built-in simprocs for Nat/Int arithmetic reduction
   - Contextual rewriting (hypotheses as lemmas)
   - simp_all (simplify goal + all hypotheses)
   - Discharge for conditional rewrites (recursive simp)
   - implies_congr/forall_congr proof terms
   - Discrimination tree indexing (Lean 4's DiscrTree)
   - Proof construction via Eq.trans/congrArg/congrFun/congr chains"
  (:require [ansatz.kernel.expr :as e]
            [ansatz.kernel.env :as env]
            [ansatz.kernel.name :as name]
            [ansatz.tactic.discr-tree :as dt]
            [ansatz.tactic.simp.simproc :as simproc]
            [ansatz.meta :as meta]
            [ansatz.meta.rec-ext :as rec-ext]
            [ansatz.elab.eqns :as elab-eqns]
            [ansatz.elab.structural-smart-unfolding :as sunfold]
            [ansatz.kernel.level :as lvl]
            [ansatz.kernel.tc :as tc]
            [ansatz.meta.match.matcher-info :as matcher-info]
            [ansatz.kernel.reduce :as red]
            [ansatz.tactic.proof :as proof]
            [ansatz.tactic.instance :as inst]
            [ansatz.simp-index :as si]
            [ansatz.attrs :as attrs]
            [ansatz.eqns :as eqns]
            [ansatz.meta.app-builder :as app-builder]
            [ansatz.meta.constructions.util :as construction]
            [ansatz.tactic.simp.simp-theorems :as simp-theorems]
            [ansatz.config :as config])
  (:import [ansatz.kernel ConstantInfo ExprMap LeanExprKey]))

;; ============================================================
;; Names
;; ============================================================

(def ^:private eq-name (name/from-string "Eq"))
(def ^:private iff-name (name/from-string "Iff"))
(def ^:private true-name (name/from-string "True"))
(def ^:private false-name (name/from-string "False"))

(defn- true-const? [t] (and (e/const? t) (= "True" (name/->string (e/const-name t)))))
(defn- false-const? [t] (and (e/const? t) (= (e/const-name t) false-name)))
(def ^:private eq-refl-name (name/from-string "Eq.refl"))
(def ^:private eq-trans-name (name/from-string "Eq.trans"))
(def ^:private eq-symm-name (name/from-string "Eq.symm"))
(def ^:private true-intro-name (name/from-string "True.intro"))
(def ^:private congr-arg-name (name/from-string "congrArg"))
(def ^:private congr-fun-name (name/from-string "congrFun"))
(def ^:private congr-name (name/from-string "congr"))
(def ^:private funext-name (name/from-string "funext"))
(def ^:private implies-congr-name (name/from-string "implies_congr"))
(def ^:private forall-prop-domain-congr-name (name/from-string "forall_prop_domain_congr"))
(def ^:private of-eq-true-name (name/from-string "of_eq_true"))
(def ^:private eq-true-name (name/from-string "eq_true"))
(def ^:private eq-false-name (name/from-string "eq_false"))
(def ^:private eq-mpr-name (name/from-string "Eq.mpr"))
(def ^:private propext-name (name/from-string "propext"))
(def ^:private and-name (name/from-string "And"))
(def ^:private and-left-name (name/from-string "And.left"))
(def ^:private and-right-name (name/from-string "And.right"))

;; simpUsingDecide names
(def ^:private eq-true-of-decide-name (name/from-string "eq_true_of_decide"))
(def ^:private eq-false-of-decide-name (name/from-string "eq_false_of_decide"))
(def ^:private decidable-decide-name (name/from-string "Decidable.decide"))
(def ^:private decidable-name (name/from-string "Decidable"))
(def ^:private decidable-istrue-name (name/from-string "Decidable.isTrue"))
(def ^:private decidable-isfalse-name (name/from-string "Decidable.isFalse"))
(def ^:private decidable-intro-name (name/from-string "Decidable.intro"))
(def ^:private bool-name (name/from-string "Bool"))

;; ============================================================
;; Step type — Lean 4's Simp.Step
;; ============================================================
;; {:tag :done/:visit/:continue, :result SimpResult-or-nil}

;; ============================================================
;; SimpResult — the core output type
;; ============================================================

(defn- mk-result
  "Create a simp result. proof?=nil means definitional equality (rfl)."
  ([expr] {:expr expr :proof? nil :cache true})
  ([expr proof] {:expr expr :proof? proof :cache true}))

(declare tactic-error!)

(defn- mk-eq-trans
  "Compose two simp results via Eq.trans.
   r1 proves a = b, r2 proves b = c, returns a = c."
  [st r1 r2]
  (cond
    (nil? (:proof? r1)) r2
    (nil? (:proof? r2)) (assoc r1 :expr (:expr r2))
    :else
    (let [ty (tc/infer-type st (:proof? r1))
          ty-whnf (when ty (#'tc/cached-whnf st ty))
          [head args] (when ty-whnf (e/get-app-fn-args ty-whnf))
          alpha (when (and head (e/const? head) (= (e/const-name head) eq-name)
                           (= 3 (count args)))
                  (nth args 0))
          u (when alpha
              (let [s (tc/infer-type st alpha)
                    sw (when s (#'tc/cached-whnf st s))]
                (when (and sw (e/sort? sw)) (e/sort-level sw))))]
      (if (and alpha u)
        {:expr (:expr r2)
         :proof? (e/app* (e/const' eq-trans-name [u])
                         alpha (nth args 1) (nth args 2) (:expr r2)
                         (:proof? r1) (:proof? r2))
         :cache (and (:cache r1) (:cache r2))}
        ;; Lean Simp/Types.lean Result.mkEqTrans requires both equality proofs.
        (tactic-error! "cannot compose equality proofs" {:proof-construction true :result r1})))))

;; ============================================================
;; Congruence proof builders — following Lean 4's Types.lean
;; ============================================================

(defn- safe-infer
  "The type of a proof or term simp builds a congruence over: Lean's Meta `inferType`
   (Simp/Types.lean mkCongr, mkCongrArg, … call `inferType`), which instantiates the head's type
   with the arguments and checks nothing. The kernel checks the finished proof. A checking
   inference compares every argument with its domain at default transparency, which unfolds
   `(hi - 55296) * 1024` through its literals."
  [st e]
  (meta/infer-type meta/empty-context st e))

(defn- beta-redexes
  "`x` with its beta-redexes reduced. Lean's inferType instantiates a function type with its
   arguments by instantiateBetaRevRange, which reduces the redexes an instantiated lambda forms
   (`motive t` with `motive := fun _ => Bool` is `Bool`); our inference leaves them."
  [x]
  (case (e/tag x)
    :app (let [[f args] (e/get-app-fn-args x)
               f (beta-redexes f)
               args (mapv beta-redexes args)]
           (if (e/lam? f)
             (beta-redexes (reduce (fn [g a] (if (e/lam? g) (e/instantiate1 (e/lam-body g) a) (e/app g a))) f args))
             (reduce e/app f args)))
    :lam (e/lam (e/lam-name x) (beta-redexes (e/lam-type x)) (beta-redexes (e/lam-body x)) (e/lam-info x))
    :forall (e/forall' (e/forall-name x) (beta-redexes (e/forall-type x)) (beta-redexes (e/forall-body x))
                       (e/forall-info x))
    x))

(defn- arrow-codomain
  "Lean `Expr.arrow?`'s codomain of the function type `t`, or nil when `t` is not a
   non-dependent arrow."
  [t]
  (when (e/forall? t)
    (let [body (e/forall-body t)
          body (if (e/has-loose-bvars? body 0) (beta-redexes body) body)]
      (when-not (e/has-loose-bvars? body 0) (e/instantiate1 body (e/sort' lvl/zero))))))

(defn- app-builder-error!
  "Lean AppBuilder.lean throwAppBuilderException. Its `:type-error` kind makes simp's congruence
   step discard the rewrite it cannot transport (simp-subterms, the matcher-discriminant
   congruence), as an ill-typed term would have been."
  [op msg e]
  (throw (ex-info (str "AppBuilder for `" op "`, " msg)
                  {:kind :type-error :app-builder op :expr e})))

(defn- safe-whnf [st e]
  (#'tc/cached-whnf st e))

(defn- get-sort-level [st e]
  (let [ty (safe-infer st e)
        sw (when ty (safe-whnf st ty))]
    (if (and sw (e/sort? sw)) (e/sort-level sw) lvl/zero)))

(defn- mk-congr-fun
  "congrFun h a : f₁ a = f₂ a, given h : f₁ = f₂.
   congrFun : {α : Sort u} {β : α → Sort v} {f₁ f₂ : ∀ a, β a} (h : f₁ = f₂) (a : α) → f₁ a = f₂ a"
  ([st f-result a] (mk-congr-fun st f-result a nil nil))
  ([st f-result a orig-f1 orig-f2]
   (if (nil? (:proof? f-result))
     (mk-result (e/app (:expr f-result) a))
     (let [h (:proof? f-result)
           h-type (safe-infer st h)
           h-whnf (when h-type (safe-whnf st h-type))
           [head args] (when h-whnf (e/get-app-fn-args h-whnf))
            ;; Fallback: infer fn-type from f1 directly
           [fn-type f1 f2]
           (if (and head (e/const? head) (= (e/const-name head) eq-name) (= 3 (count args)))
             [(nth args 0) (nth args 1) (nth args 2)]
              ;; Fallback: use orig-f1/orig-f2 if available, infer type from f1
             (let [f1 (or orig-f1 (:expr f-result))
                   f2 (or orig-f2 (:expr f-result))
                   ft (safe-infer st f1)]
               (when ft [ft f1 f2])))]
       (if fn-type
         (let [fn-type-whnf (or (safe-whnf st fn-type) fn-type)
               alpha (if (e/forall? fn-type-whnf) (e/forall-type fn-type-whnf) fn-type-whnf)
               beta-body (if (e/forall? fn-type-whnf) (e/forall-body fn-type-whnf) fn-type-whnf)
               beta (e/lam "a" alpha beta-body :default)
               u (get-sort-level st alpha)
               result-type (safe-infer st (e/app f1 a))
               v (if result-type (get-sort-level st result-type) lvl/zero)]
           {:expr (e/app (:expr f-result) a)
             ;; congrFun.{u,v} {α} {β} {f₁} {f₂} h a
            :proof? (e/app* (e/const' congr-fun-name [u v])
                            alpha beta f1 f2 h a)
            :cache true})
         (tactic-error! "cannot build congrFun proof" {:proof-construction true}))))))

(defn- mk-congr-arg
  "congrArg f h : f a₁ = f a₂, given h : a₁ = a₂.
   congrArg : {α : Sort u} {β : Sort v} {a₁ a₂ : α} (f : α → β) (h : a₁ = a₂) → f a₁ = f a₂"
  ([st f a-result]
   (mk-congr-arg st f a-result nil nil))
  ([st f a-result orig-a1 orig-a2]
   (if (nil? (:proof? a-result))
     (mk-result (e/app f (:expr a-result)))
     (let [h (:proof? a-result)
             ;; Try to get alpha, a1, a2 from proof type
           h-type (safe-infer st h)
           h-whnf (when h-type (safe-whnf st h-type))
           [head args] (when h-whnf (e/get-app-fn-args h-whnf))
             ;; Fall back to inferring alpha from orig-a1 if proof type unavailable
           [alpha a1 a2]
           (if (and head (e/const? head) (= (e/const-name head) eq-name) (= 3 (count args)))
             [(nth args 0) (nth args 1) (nth args 2)]
               ;; Fallback: use orig-a1/orig-a2 and infer alpha from the argument type
             (let [a1 (or orig-a1 (:orig a-result))
                   a2 (or orig-a2 (:expr a-result))
                   alpha (when a1 (safe-infer st a1))]
               (when (and alpha a1 a2) [alpha a1 a2])))]
       (if (and alpha a1 a2)
         (let [u (get-sort-level st alpha)
               ;; Lean AppBuilder.lean mkCongrArg: `f` must be a non-dependent function
               ;; (`fType.arrow?`); β is its codomain
               beta (arrow-codomain (safe-whnf st (safe-infer st f)))
               _ (when-not beta
                   (app-builder-error! "congrArg" "non-dependent function expected" f))
               v (get-sort-level st beta)]
           {:expr (e/app f (:expr a-result))
            :proof? (e/app* (e/const' congr-arg-name [u v])
                            alpha beta a1 a2 f h)
            :cache true})
         (tactic-error! "cannot build congrArg proof" {:proof-construction true}))))))

(defn- mk-congr
  "congr hf ha : f₁ a₁ = f₂ a₂. Optimizes reflexivity cases."
  [st f-result a-result orig-f orig-a]
  (cond
    (and (nil? (:proof? f-result)) (nil? (:proof? a-result)))
    (mk-result (e/app (:expr f-result) (:expr a-result)))

    (nil? (:proof? a-result))
    (mk-congr-fun st f-result (:expr a-result) orig-f (:expr f-result))

    (nil? (:proof? f-result))
    (mk-congr-arg st (:expr f-result) a-result orig-a (:expr a-result))

    :else
    (let [ha (:proof? a-result)
          ha-type (safe-infer st ha)
          ha-whnf (when ha-type (safe-whnf st ha-type))
          [head args] (when ha-whnf (e/get-app-fn-args ha-whnf))]
      (if (and head (e/const? head) (= (e/const-name head) eq-name) (= 3 (count args)))
        (let [alpha (nth args 0)       ;; α (arg type)
              u (get-sort-level st alpha)
              ;; Lean AppBuilder.lean mkCongr: the functions' type ρ (from hf : f₁ = f₂),
              ;; whnfD'd, must be a non-dependent arrow; β is its codomain
              hf-type (safe-whnf st (safe-infer st (:proof? f-result)))
              [hf-head hf-args] (e/get-app-fn-args hf-type)
              rho (when (and (e/const? hf-head) (= (e/const-name hf-head) eq-name) (= 3 (count hf-args)))
                    (safe-whnf st (nth hf-args 0)))
              beta (when rho (arrow-codomain rho))  ;; β (result type)
              _ (when-not beta
                  (app-builder-error! "congr" "non-dependent function expected" (:proof? f-result)))
              v (get-sort-level st beta)]
          {:expr (e/app (:expr f-result) (:expr a-result))
             ;; congr.{u,v} {α} {β} {f₁} {f₂} {a₁} {a₂} hf ha
           :proof? (e/app* (e/const' congr-name [u v])
                           alpha beta
                           orig-f (:expr f-result)
                           orig-a (:expr a-result)
                           (:proof? f-result) (:proof? a-result))
           :cache true})
        (tactic-error! "cannot build congr proof" {:proof-construction true})))))

(defn- mk-imp-congr
  "implies_congr hp hq : (p₁ → q₁) = (p₂ → q₂).
   Lean 4.33.1 Meta/Tactic/Simp/Types.lean mkImpCongr for arrow types."
  [st src p-result q-result]
  (let [orig-p (e/forall-type src) orig-q (e/forall-body src)
        expr (e/forall' (e/forall-name src) (:expr p-result) (:expr q-result) (e/forall-info src))]
    (cond
      (and (nil? (:proof? p-result)) (nil? (:proof? q-result)))
      (mk-result expr)

      :else

        ;; implies_congr.{u,v} (a₁ a₂ : Sort u) (b₁ b₂ : Sort v) (ha)(hb) : (a₁→b₁)=(a₂→b₂)
        ;; u,v are the sorts of the antecedent p and consequent q (Lean's mkImpCongr).
        ;; ha : Eq.{u+1} (Sort u) p₁ p₂, so refl fallback is Eq.refl.{u+1} (Sort u) p.
      (let [u (get-sort-level st orig-p)
            v (get-sort-level st orig-q)
            hp (or (:proof? p-result)
                   (e/app* (e/const' eq-refl-name [(lvl/succ u)])
                           (e/sort' u) orig-p))
            hq (or (:proof? q-result)
                   (e/app* (e/const' eq-refl-name [(lvl/succ v)])
                           (e/sort' v) orig-q))]
        {:expr expr
         :proof? (e/app* (e/const' implies-congr-name [u v])
                         orig-p (:expr p-result)
                         orig-q (:expr q-result) hp hq)
         :cache true}))))

;; ============================================================
;; Error helpers
;; ============================================================

(defn- tactic-error! [msg data]
  (throw (ex-info (str "Tactic error: simp: " msg) (merge {:kind :tactic-error} data))))

(def ^:dynamic ^:private *simp-recursion* {:rec-depth 0})

(def ^:dynamic *max-rec-depth* 512)

(defn- check-rec-depth! [depth expr]
  (when (> depth *max-rec-depth*)
    (tactic-error! (str "maximum recursion depth exceeded (maxRecDepth = " *max-rec-depth* ")")
                   {:expr expr :limit :max-rec-depth :max-rec-depth *max-rec-depth*})))

(defmacro ^:private with-inc-rec-depth [frames expr & body]
  ;; Lean/Exception.lean withIncRecDepth; Simp/Main.lean simpImpl/simpLoop
  ;; and Meta/Transform.lean transformWithCache share one recursion context.
  `(let [context# (update *simp-recursion* :rec-depth + ~frames)]
     (check-rec-depth! (:rec-depth context#) ~expr)
     (binding [*simp-recursion* context#]
       ~@body)))

;; ============================================================
;; Perm detection — Lean 4's isPerm (SimpTheorems.lean:261-273)
;; ============================================================
;; A theorem is permutative if its LHS and RHS are structurally identical
;; modulo permutation of bound variables. For commutativity (a*b = b*a)
;; this returns true; for associativity ((a*b)*c = a*(b*c)) this returns
;; false because the nesting structure differs.
;;
;; In Lean 4, mvars can be swapped via isDefEq.
;; In our extracted lemmas, the analogous role is played by bvars
;; (forall-bound parameters).

(defn- is-perm?
  "Lean 4's isPerm: check if two expressions are structurally identical
   modulo permutation of bound variables (bvars).
   Returns true if a and b differ only in which bvar appears where."
  [a b]
  (with-inc-rec-depth 1 a
    (cond
    ;; Both apps — recurse on fn and arg (Lean 4: .app f₁ a₁, .app f₂ a₂)
      (and (e/app? a) (e/app? b))
      (and (is-perm? (e/app-fn a) (e/app-fn b))
           (is-perm? (e/app-arg a) (e/app-arg b)))

    ;; Both bvars — permutable (Lean 4: .mvar, .mvar => isDefEq)
      (and (e/bvar? a) (e/bvar? b)) true

    ;; Both foralls — recurse on domain and body
      (and (e/forall? a) (e/forall? b))
      (and (is-perm? (e/forall-type a) (e/forall-type b))
           (is-perm? (e/forall-body a) (e/forall-body b)))

    ;; Both lambdas — recurse on domain and body
      (and (e/lam? a) (e/lam? b))
      (and (is-perm? (e/lam-type a) (e/lam-type b))
           (is-perm? (e/lam-body a) (e/lam-body b)))

    ;; Both projs — same index, recurse on struct
      (and (e/proj? a) (e/proj? b))
      (and (= (e/proj-idx a) (e/proj-idx b))
           (is-perm? (e/proj-struct a) (e/proj-struct b)))

    ;; Strip mdata
      (e/mdata? a) (is-perm? (e/mdata-expr a) b)
      (e/mdata? b) (is-perm? a (e/mdata-expr b))

    ;; Default — strict structural equality (Lean 4: s == t)
      :else (= a b))))

;; ============================================================
;; Simp lemma representation and extraction
;; ============================================================

(defn- is-rfl-proof?
  "Check if a constant's value is an rfl proof (Eq.refl applied to args).
   Lean 4: isRflTheorem checks if proof is definitionally rfl.
   Peels lambda wrappers to find the Eq.refl inside."
  [^ConstantInfo ci]
  (when-let [v (.value ci)]
    (let [body (loop [e v]
                 (if (e/lam? e) (recur (e/lam-body e)) e))
          head (e/get-app-fn body)]
      (and (e/const? head)
           (= (e/const-name head) eq-refl-name)))))

(defn- extract-from-conclusion
  "Extract simp lemma(s) from a conclusion type (after forall stripping).
   Returns a vector of lemma maps. Handles Eq, Iff, Not P (→ P = False),
   Ne a b (→ (a = b) = False), And P Q (split into separate lemmas),
   and general prop→True.
   Lean 4: SimpTheorems.lean:324-359 — preprocess + shouldPreprocess.
   `prop?` says the conclusion is known to be a proposition (a preprocessed proof's leaf,
   Lean's checkTypeIsProp of the whole type): its `P = True` rule then needs no constant head
   (`h : B`, `h : q x` for local `B`, `q`)."
  ([env cname level-params num-params rfl-flag priority ty]
   (extract-from-conclusion env cname level-params num-params rfl-flag priority ty false))
  ([env cname level-params num-params rfl-flag priority ty prop?]
   (with-inc-rec-depth 1 ty
     (let [[head args] (e/get-app-fn-args ty)]
       (cond
      ;; Eq: standard rewrite lemma (lhs = rhs)
         (and (e/const? head) (= (e/const-name head) eq-name) (= 3 (count args)))
         (let [lhs (nth args 1) rhs (nth args 2)
               [lhs-head _] (e/get-app-fn-args lhs)
               lhs-nargs (count (e/get-app-args lhs))
               head-name (when (e/const? lhs-head) (e/const-name lhs-head))
            ;; Detect perm: LHS and RHS are identical modulo variable permutation
            ;; Lean 4: isPerm (SimpTheorems.lean:261-273)
               perm (is-perm? lhs rhs)]
           [{:name cname :level-params level-params :num-params num-params
             :lhs-pattern lhs :rhs rhs :eq-type (nth args 0)
             :kind :eq :priority priority :perm perm :rfl rfl-flag
             :head-name head-name :lhs-nargs lhs-nargs}])

      ;; Iff: bidirectional rewrite (P ↔ Q)
         (and (e/const? head) (= (e/const-name head) iff-name) (= 2 (count args)))
         (let [lhs (nth args 0) rhs (nth args 1)
               [lhs-head _] (e/get-app-fn-args lhs)
               lhs-nargs (count (e/get-app-args lhs))
               head-name (when (e/const? lhs-head) (e/const-name lhs-head))
            ;; Detect perm: Lean 4's isPerm
               perm (is-perm? lhs rhs)]
           [{:name cname :level-params level-params :num-params num-params
             :lhs-pattern lhs :rhs rhs :eq-type nil
             :kind :iff :priority priority :perm perm :rfl false
             :head-name head-name :lhs-nargs lhs-nargs}])

      ;; Not P → P = False
      ;; In Ansatz, Not P = ∀ _ : P, False. After stripping all outer foralls,
      ;; if ty is itself a forall whose body is False, it's Not P.
      ;; Special case: if P is @Eq α a b, this is Ne α a b → (a = b) = False.
      ;; num-params stays as the outer forall count — the Not-forall is NOT a
      ;; matchable param. raw-proof applied to outer params yields ¬P, then
      ;; we wrap with eq_false.
         (and (e/forall? ty)
              (let [body (e/forall-body ty)]
                (and (e/const? body) (= (e/const-name body) false-name))))
         (let [p (e/forall-type ty)
               [p-head p-args] (e/get-app-fn-args p)]
           (if (and (e/const? p-head) (= (e/const-name p-head) eq-name) (= 3 (count p-args)))
          ;; Ne a b → (a = b) = False
          ;; P is @Eq α a b, so lhs = @Eq α a b, rhs = False
             (let [lhs p  ;; @Eq α a b
                   rhs (e/const' false-name [])
                   [lhs-head _] (e/get-app-fn-args lhs)
                   lhs-nargs (count (e/get-app-args lhs))
                   head-name (when (e/const? lhs-head) (e/const-name lhs-head))]
               [{:name cname :level-params level-params
                 :num-params num-params
                 :lhs-pattern lhs :rhs rhs
                 :eq-type (e/sort' lvl/zero)
                 :kind :ne-false :priority priority :perm false :rfl false
                 :head-name head-name :lhs-nargs lhs-nargs}])
          ;; General Not P → P = False
             (let [lhs p
                   rhs (e/const' false-name [])
                   [lhs-head _] (e/get-app-fn-args lhs)
                   lhs-nargs (count (e/get-app-args lhs))
                   head-name (when (e/const? lhs-head) (e/const-name lhs-head))]
               [{:name cname :level-params level-params
                 :num-params num-params
                 :lhs-pattern lhs :rhs rhs
                 :eq-type (e/sort' lvl/zero)
                 :kind :not-false :priority priority :perm false :rfl false
                 :head-name head-name :lhs-nargs lhs-nargs}])))

      ;; And P Q: split into two lemmas by recursing on each conjunct
      ;; Lean 4: SimpTheorems.lean:337-344 (preprocess And)
      ;; Proof wrapping: And.left {P} {Q} proof / And.right {P} {Q} proof
      ;; We store :and-proj — a vector of {:side :left/:right, :args [P Q]}
      ;; steps to support nested And (e.g. And (And P Q) R).
         (and (e/const? head) (= (e/const-name head) and-name) (= 2 (count args)))
         (let [p (nth args 0)
               q (nth args 1)
               proj-step-left {:side :left :args [p q]}
               proj-step-right {:side :right :args [p q]}
               left-lemmas (extract-from-conclusion env cname level-params num-params
                                                    rfl-flag priority p prop?)
               right-lemmas (extract-from-conclusion env cname level-params num-params
                                                     rfl-flag priority q prop?)
            ;; Prepend this level's projection step to any existing :and-proj chain
               add-proj (fn [step lemma]
                          (update lemma :and-proj #(into [step] %)))]
           (into (vec (map #(add-proj proj-step-left %) left-lemmas))
                 (map #(add-proj proj-step-right %)) right-lemmas))

      ;; General proposition P (not Eq/Iff/Not/Ne/And): preprocess to P = True
      ;; Lean 4: SimpTheorems.lean:353-359 (preprocess else branch)
      ;; Guard: only for Prop-typed conclusions (not Type like Bool, List, etc.)
      ;; Without this guard, functions returning Bool (like sorted) generate
      ;; Bool → True rewrites that corrupt motive bodies.
         (if (e/const? head)
           (and (not= (e/const-name head) true-name)
                (not= (e/const-name head) false-name)
                (or prop?
           ;; Check the conclusion lives in Prop: look up head constant,
           ;; if it IS a type (its own type is Sort u, u > 0), skip it.
                    (not (when-let [^ConstantInfo ci-head (env/lookup env (e/const-name head))]
                           (let [ht (.type ci-head)]
                             (or (e/sort? ht)
                        ;; If head type starts with a forall, check result sort
                        ;; (e.g., List : Type → Type is NOT Prop)
                                 (and (e/forall? ht)
                                      (let [result-type (loop [t ht]
                                                          (if (e/forall? t) (recur (e/forall-body t)) t))]
                                        (and (e/sort? result-type)
                                             (not= (e/sort-level result-type) lvl/zero))))))))))
           prop?)
         (let [lhs ty  ;; The whole proposition becomes the LHS
               rhs (e/const' true-name [])
               [lhs-head _] (e/get-app-fn-args lhs)
               lhs-nargs (count (e/get-app-args lhs))
               head-name (when (e/const? lhs-head) (e/const-name lhs-head))]
           [{:name cname :level-params level-params :num-params num-params
             :lhs-pattern lhs :rhs rhs
             :eq-type (e/sort' lvl/zero)  ;; Prop = Sort 0
             :kind :prop-true :priority priority :perm false :rfl false
             :head-name head-name :lhs-nargs lhs-nargs}])

         :else nil)))))

(defn- reducible-whnf
  "`whnfR` for simp's theorem preprocessing (Lean `withSimpGlobalConfig`, reducible
   transparency)."
  [st x]
  (try (meta/whnf-at meta/empty-context st x :reducible)
       (catch clojure.lang.ExceptionInfo _ x)))

(defn- simp-whnf-opts
  "whnfCore options for simp's meta configuration: a projection's structure is reduced at
   reducible transparency (see simp-whnf-core)."
  [st]
  {:proj-whnf-fn (fn [_ y] (reducible-whnf st y))})

(defn- simp-whnf-core
  "Lean `whnfCore` under simp's meta configuration (Simp/Types.lean mkMetaConfig:
   `proj := .yesWithDelta`, `transparency := .reducible`): beta, iota, zeta and projection
   steps without unfolding the head. A projection's structure (and a quotient major) is
   reduced by `whnf` at the CURRENT transparency (Meta/WHNF.lean whnfCore, `.proj _ i c`
   with `.yesWithDelta`), which in simp is reducible: `(f x).1` with an ordinary
   definition `f` stays stuck, as in Lean. `red/whnf-no-delta` alone reduces that
   structure at default transparency."
  [st x]
  (red/whnf-no-delta (:env st) x (:lctx st) (simp-whnf-opts st)))

(defn- inverse-error! [what n]
  (tactic-error! (str "Invalid `←` modifier: " what) {:name n}))

(defn- beta-rev
  "Lean Expr.betaRev (Expr.lean:1591): apply `f` to `args`, instantiating its lambdas and looking
   through metadata between them while arguments remain."
  [f args]
  (loop [f f args (seq args)]
    (cond (and args (e/lam? f)) (recur (e/instantiate1 (e/lam-body f) (first args)) (next args))
          (and args (e/mdata? f)) (recur (e/mdata-expr f) args)
          :else (reduce e/app f args))))

(defn- simp-global-whnf-core
  "Lean `whnfCore` under simpGlobalConfig (SimpTheorems.lean:282-287: iota := false,
   proj := .no, zetaDelta := false): mdata, `let` zeta and head beta — no recursor, matcher or
   projection step. Each zeta and beta step calls `tick!`."
  [tick! x]
  (cond
    (e/mdata? x) (recur tick! (e/mdata-expr x))
    (e/let? x) (do (tick!) (recur tick! (e/instantiate1 (e/let-body x) (e/let-value x))))
    (e/app? x) (let [[f args] (e/get-app-fn-args x)
                     f' (simp-global-whnf-core tick! f)]
                 (cond (e/lam? f') (do (tick!) (recur tick! (beta-rev f' args)))
                       (identical? f f') x
                       :else (reduce e/app f' args)))
    :else x))

(def ^:private bad-rewrite-max-steps
  "The step limit of checkBadRewrite's reduction. Lean bounds it only by heartbeats: it
   rejects `d₁₂ x = x` for a chain of reducible `dᵢ₊₁ x := dᵢ (dᵢ x)` (2¹³ unfoldings, checked
   with Lean v4.36.0) and runs for minutes on d₄₀. 2¹⁶ steps keeps Lean's verdict on the former
   and stops the latter."
  65536)

(defn- simp-global-reduce-root
  "Lean DiscrTree.reduceDT at the root (reduceUntilBadKey, DiscrTree/Main.lean:231-242) under
   simpGlobalConfig: whnfCore, unfold a reducible head (delta then betaRev, which looks through
   metadata) unless that exposes a bad key, then strict eta, until none applies. Every zeta,
   beta, unfolding and contraction counts against one step limit."
  [env x]
  (let [steps (volatile! 0)
        tick! #(when (> (vswap! steps inc) bad-rewrite-max-steps)
                 (tactic-error! "discrimination tree maxRecDepth exceeded"
                                {:limit :max-rec-depth :max-rec-depth bad-rewrite-max-steps}))
        whnf-core #(simp-global-whnf-core tick! %)
        unfold (fn [x]
                 (let [[h args] (e/get-app-fn-args x)]
                   (when (and (e/const? h) (meta/reducible-const? env (e/const-name h)))
                     (when-let [body (#'red/try-unfold-def env h)]
                       (beta-rev body args)))))
        step (fn [x]
               (loop [x (whnf-core x)]
                 (let [x' (unfold x)]
                   (cond (nil? x') x
                         (dt/bad-key? x') x
                         :else (do (tick!) (recur (whnf-core x')))))))]
    (loop [x (step x)]
      (if-let [x' (dt/eta-expanded-strict x)] (do (tick!) (recur (step x'))) x))))

(defn- check-bad-rewrite!
  "Lean SimpTheorems.lean:306-309 checkBadRewrite: an equation whose lhs reduces (DiscrTree
   reduceDT at the root, under simpGlobalConfig) to the variable `x` it equals is no simp
   theorem — `x = x`, also spelled `(fun y => y) x = x` or `(fun y => f y) = f`, whose rule would
   loop. A recursor application is not reduced (iota := false). `x` is a binder opened by
   preprocess-inverse."
  [env l r n]
  (let [l (simp-global-reduce-root env l)]
    (when (and (e/fvar? l) (= l r))
      (tactic-error! "Invalid simp theorem: Equation is equivalent to `x = x`" {:name n}))))

(defn- check-type-is-prop!
  "Lean SimpTheorems.lean:392-394 checkTypeIsProp."
  [st type n]
  (when-not (try (let [s (#'tc/cached-whnf st (tc/infer-type st type))]
                   (and (e/sort? s) (= lvl/zero (e/sort-level s))))
                 (catch clojure.lang.ExceptionInfo _ false))
    (tactic-error! "Invalid simp theorem: Expected a proposition" {:name n})))

(defn- not-forall?
  "`¬ P` in its unfolded spelling `P → False`: rule extraction keeps it a leaf (`P = False`)."
  [t]
  (and (e/forall? t) (let [b (e/forall-body t)] (and (e/const? b) (= (e/const-name b) false-name)))))

(defn- preprocess-forward
  "Lean SimpTheorems.lean:319-390 `preprocess e type (inv := false)`, the splitting part of
   `go`: the proof `e : type` as closed [proof type] pairs, one per conjunct. Each step weak-head
   reduces at reducible transparency (:328) and then
     opens a ∀-telescope, re-abstracting proof and type (:329-334),
     And `p ∧ q` → both conjuncts, via `And.left/right e` (:380-383),
   so a conjunct under binders, or binders under a conjunct (`h : (A → B) ∧ C`), becomes the
   rule `fun xs => (h xs).1 : ∀ xs, B`: projection before the conjunct's own parameters. Every
   other type is a leaf, kept as written; extract-from-conclusion turns it into the rule for
   Eq/Iff/Ne/Not/`P = True`. A telescope without a conjunct below it returns `e` unchanged."
  [st proof type]
  (letfn [(go [st e t]
              (let [w (reducible-whnf st t)
                    [head args] (e/get-app-fn-args w)]
                (cond
                  (and (e/forall? w) (not (not-forall? w)))
                  (let [id (swap! (:next-id st) inc)
                        x (e/fvar id)
                        st' (assoc st :lctx (red/lctx-add-local (:lctx st) id (e/forall-name w) (e/forall-type w)))
                        body (e/instantiate1 (e/forall-body w) x)
                        inner (go st' (e/app e x) body)]
                    (if (= inner [[(e/app e x) body]])
                      [[e t]]
                      (mapv (fn [[p ty]]
                              [(e/lam (e/forall-name w) (e/forall-type w) (e/abstract1 p id) (e/forall-info w))
                               (e/forall' (e/forall-name w) (e/forall-type w) (e/abstract1 ty id) (e/forall-info w))])
                            inner)))

                  (and (e/const? head) (= (e/const-name head) and-name) (= 2 (count args)))
                  (let [[p q] args]
                    (into (go st (e/app* (e/const' and-left-name []) p q e) p)
                          (go st (e/app* (e/const' and-right-name []) p q e) q)))

                  :else [[e t]])))]
    (go st proof type)))

(defn- preprocess-inverse
  "Lean SimpTheorems.lean:319-390 `preprocess e type (inv := true)`: the converse rules of the
   proof `e : type`, as closed [proof type] pairs with type `∀ xs, rhs = lhs`. Each step
   weak-head reduces at reducible transparency (:328) and then
     opens a ∀-telescope, re-abstracting proof and type (:329-334),
     Eq  `l = r`      → `Eq.symm e : r = l` (:335-343),
     Iff `l ↔ r`      → `Eq.symm (propext e) : r = l` (:344-354),
     And `p ∧ q`      → both conjuncts, via `And.left/right e` (:380-383),
   and rejects `a ≠ b`, `¬ P` and anything else (a rule to True) (:355-357, :368-369, :385-387).
   `n` names the origin for the error. Only a global declaration (`global?`, Lean `isGlobal`) is
   checked for `x = x` (:337, :345); a local proof such as `h : x = x` is accepted."
  [st proof type n global?]
  (letfn [(go [st e t]
              (let [t (reducible-whnf st t)
                    [head args] (e/get-app-fn-args t)
                    hname (when (e/const? head) (name/->string (e/const-name head)))]
                (cond
                  (e/forall? t)
                  (let [id (swap! (:next-id st) inc)
                        x (e/fvar id)
                        st' (assoc st :lctx (red/lctx-add-local (:lctx st) id (e/forall-name t) (e/forall-type t)))]
                    (mapv (fn [[p ty]]
                            [(e/lam (e/forall-name t) (e/forall-type t) (e/abstract1 p id) (e/forall-info t))
                             (e/forall' (e/forall-name t) (e/forall-type t) (e/abstract1 ty id) (e/forall-info t))])
                          (go st' (e/app e x) (e/instantiate1 (e/forall-body t) x))))

                  (and (= "Eq" hname) (= 3 (count args)))
                  (let [[alpha l r] args]
                    (when global? (check-bad-rewrite! (:env st) l r n))
                    [[(e/app* (e/const' eq-symm-name (e/const-levels head)) alpha l r e)
                      (e/app* head alpha r l)]])

                  (and (= "Iff" hname) (= 2 (count args)))
                  (let [[l r] args
                        prop (e/sort' lvl/zero)]
                    (when global? (check-bad-rewrite! (:env st) l r n))
                    [[(e/app* (e/const' eq-symm-name [(lvl/succ lvl/zero)]) prop l r
                              (e/app* (e/const' propext-name []) l r e))
                      (e/app* (e/const' eq-name [(lvl/succ lvl/zero)]) prop r l)]])

                  (and (= "Ne" hname) (= 3 (count args)))
                  (inverse-error! "Cannot be applied to simp theorems of the form `a ≠ b`" n)

                  (and (= "Not" hname) (= 1 (count args)))
                  (inverse-error! "Cannot be applied to simp theorems of the form `¬ P`" n)

                  (and (= "And" hname) (= 2 (count args)))
                  (let [[p q] args]
                    (into (go st (e/app* (e/const' and-left-name []) p q e) p)
                          (go st (e/app* (e/const' and-right-name []) p q e) q)))

                  :else
                  (inverse-error! "Cannot be applied to a rule that rewrites to `True`" n))))]
    (go st proof type)))

(declare extract-simp-lemma-term is-prop-type?)

(defn- inverse-rules
  "Lean mkSimpTheoremFromConst/mkSimpTheoremFromExpr with `inv` (SimpTheorems.lean:453-502):
   preprocess-inverse, then one Eq rule per resulting theorem — keyed on the original rhs,
   matched and proved like any equation (Lean's aux lemma is an Eq even for an Iff). The rules
   keep the origin's identity (`:name`, `:inv true`, `:post`) and proof `:level-params`; an rfl
   theorem stays rfl (`defeq := inv && defeqAttr…`, :469) — Ansatz's convention detects rfl from the
   proof body (is-rfl-proof?), not from Lean's `[defeq]` tag."
  [st value type priority {:keys [post name level-params rfl global?] :or {post true}}]
  (vec (mapcat (fn [[proof ty]]
                 (map #(assoc % :name name :inv true :post (boolean post)
                              :level-params (or level-params []) :rfl (boolean rfl))
                      (extract-simp-lemma-term (:env st) ty priority proof {:st st})))
               (preprocess-inverse st value type (some-> name name/->string) global?))))

(defn- preprocess-rules
  "Tag extracted rules with their origin's phase (Lean `SimpTheorem.post`) and forward direction."
  [rules {:keys [post] :or {post true}}]
  (mapv #(assoc % :post (boolean post) :inv false) rules))

(declare extract-simp-lemma*)

(defn- extract-simp-lemma
  "Extract simp lemma(s) from a constant's type.
   Returns a vector of lemma maps (possibly multiple for And splitting).
   Handles Eq, Iff, Not P (→ P = False), Ne a b (→ (a = b) = False),
   And P Q (split), and general propositions (→ P = True).
   Lean 4: SimpTheorems.lean — preprocess + shouldPreprocess + mkSimpTheoremKeys.
   `opts` {:post :inv} is the origin's phase and direction (mkSimpTheoremFromConst post inv);
   an inverse origin goes through inverse-rules."
  ([env ci priority] (extract-simp-lemma env ci priority nil))
  ([env ^ConstantInfo ci priority opts]
   (if (:inv opts)
     (let [lps (vec (.levelParams ci))
           st (tc/mk-tc-state env)]
       ;; Lean checkTypeIsProp (SimpTheorems.lean:461)
       (check-type-is-prop! st (.type ci) (name/->string (.name ci)))
       (inverse-rules (tc/mk-tc-state env) (e/const' (.name ci) (mapv lvl/param lps)) (.type ci) priority
                      {:post (:post opts true) :name (.name ci) :level-params lps
                       :rfl (is-rfl-proof? ci) :global? true}))
     (preprocess-rules (extract-simp-lemma* env ci priority) opts))))

(defn- extract-simp-lemma*
  [env ^ConstantInfo ci priority]
  (let [ctype (.type ci)
        cname (.name ci)
        level-params (vec (.levelParams ci))
        rfl-flag (is-rfl-proof? ci)]
    (loop [ty ctype num-params 0]
      (if (e/forall? ty)
        ;; Check for Not P pattern: forall whose body is False
        (let [body (e/forall-body ty)]
          (if (and (e/const? body) (= (e/const-name body) false-name))
            ;; This forall is Not P — handle via extract-from-conclusion
            (extract-from-conclusion env cname level-params num-params
                                     rfl-flag priority ty)
            ;; Regular forall parameter — continue stripping
            (recur body (inc num-params))))
        (extract-from-conclusion env cname level-params num-params
                                 rfl-flag priority ty)))))

(defn- extract-simp-lemma-term
  "Like extract-simp-lemma, but from a proof TERM and its (already-inferred) type `ty`, rather than a
   named constant. The resulting lemma map carries `:proof-term` (the term) instead of `:name`, so the
   rewrite proof is the term applied to the matched params — NOT a fresh `(const name levels)`. This is
   what lets `simp [<term>]` accept any proof term (Lean's `simp [h]`), e.g. a projected typeclass axiom
   `WSemiring.mul_zero S inst`. The term is level-closed (its universe args are already concrete), so
   `:level-params []` and level inference is a no-op. `opts` {:post :inv :st} as extract-simp-lemma
   (Lean mkSimpTheoremFromExpr → preprocessProof, SimpTheorems.lean:486-502); an inverse term is
   preprocessed in `:st`'s local context."
  ([env ty priority proof-term] (extract-simp-lemma-term env ty priority proof-term nil))
  ([env ty priority proof-term opts]
   (if (:inv opts)
     (let [st (or (:st opts) (tc/mk-tc-state env))]
       ;; Lean preprocessProof (SimpTheorems.lean:486-490): checkTypeIsProp, preprocess isGlobal := false
       (check-type-is-prop! st ty nil)
       (mapv #(assoc % :name nil)
             (inverse-rules st proof-term ty priority {:post (:post opts true)})))
     ;; Lean preprocessProof (SimpTheorems.lean:486-490): one rule per preprocessed proof.
     ;; Every leaf of a proposition is one (a ∀ over a Prop body, a conjunct), so a known
     ;; proposition's leaves all get their rule (Lean's `type = True` branch, :384-389).
     (let [st (or (:st opts) (tc/mk-tc-state env))
           prop? (boolean (when (:st opts)
                            (try (is-prop-type? st ty) (catch clojure.lang.ExceptionInfo _ false))))]
       (vec (mapcat (fn [[proof t]]
                      (let [mk (fn [t np]
                                 (preprocess-rules
                                  (mapv #(assoc % :proof-term proof :name nil)
                                        (extract-from-conclusion env nil [] np false priority t prop?))
                                  opts))]
                        (loop [t t np 0]
                          (if (and (e/forall? t) (not (not-forall? t)))
                            (recur (e/forall-body t) (inc np))
                            (mk t np)))))
                    (preprocess-forward st proof-term ty)))))))

;; ============================================================
;; Discrimination tree index — Lean 4's DiscrTree
;; ============================================================

(defn build-lemma-index
  "Build a discrimination tree from simp lemmas.
   Each lemma's LHS pattern is flattened to keys and inserted.
   BVar patterns become star wildcards (match anything).
   With st/env: filters instance-implicit args to stars for polymorphic matching."
  ([lemmas] (dt/make-simp-tree lemmas))
  ([st env lemmas]
   (let [sorted (sort-by (comp - :priority) lemmas)]
     (dt/make-simp-tree st env sorted))))

(defn build-simp-indexes
  "Lean SimpTheorems {pre, post} (SimpTheorems.lean:599-610) filled by addSimpTheorem (:643-652):
   a rule goes into `pre` when its origin is `↓` (`:post false`), else into `post`. Returns
   [post-index pre-index] — the post tree is the `lemma-index` threaded through simp; the pre tree
   (nil when empty) rides in the config as `:pre-index`."
  [st env rules]
  (let [{pre false post true} (group-by #(boolean (:post % true)) rules)]
    [(build-lemma-index st env post) (when (seq pre) (build-lemma-index st env pre))]))

(defn- registration-key
  "A simp-set entry's identity for replacement: declaration, phase and direction."
  [entry]
  (if (map? entry)
    [(simp-theorems/name-str (:name entry)) (boolean (:post entry true)) (boolean (:inv entry false))]
    [(simp-theorems/name-str entry) true false]))

(defn- lookup-lemmas
  "Look up candidate lemmas from the discrimination tree.
   Expands query nodes on demand while walking exact and wildcard branches;
   a wildcard skips its entire query subtree.
   With st/env: filters instance-implicit args for correct matching.
   With `config`: when the call carries the store's persistent @[simp] index (`:ext-trie`,
   ansatz.simp-index), ALSO returns the inherited @[simp] candidates for `expr`, each lemma
   resolved+extracted on first match and cached — the ~91k-name Mathlib corpus is never
   keyed eagerly. Nil `:ext-trie` (simp only, a store without the artifact, the expression-level
   API) means the eager index is the whole candidate set, as before."
  ([lemma-index expr] (dt/lookup-simp-tree lemma-index expr))
  ([st env lemma-index expr] (dt/lookup-simp-tree st env lemma-index expr))
  ([st env lemma-index expr config]
   (let [;; An empty trie has no candidates and needs no type-forcing keying.
         eager (when (or (seq (:children lemma-index)) (seq (:values lemma-index)))
                 (dt/lookup-simp-tree st env lemma-index expr))]
     (if-let [trie (:ext-trie config)]
       (let [eager-origins (:eager-origins config)]
         ;; a declaration re-registered for this call replaces its inherited entry (insertVal)
         (concat eager (cond->> (si/candidate-rules trie st env expr)
                         (seq eager-origins) (remove #(contains? eager-origins (registration-key %))))))
       eager))))

;; ============================================================
;; Pattern matching for rewrite rules
;; ============================================================

(def ^:private ofnat-name (name/from-string "OfNat.ofNat"))
(defn- extract-ofnat-value
  "If expr is OfNat.ofNat _ n _, extract n as a Nat literal value. Else nil."
  [e]
  (let [[head args] (e/get-app-fn-args e)]
    (when (and (e/const? head)
               (= (e/const-name head) ofnat-name)
               (= 3 (count args)))
      (let [n-arg (nth args 1)]
        (when (e/lit-nat? n-arg)
          (e/lit-nat-val n-arg))))))

(defn- reducible-defeq?
  "`x =?= y` as simp decides it: simp runs under `withReducible` (Simp/Types.lean
   withSimpContext), so a comparison never unfolds a semireducible definition. The kernel's
   unrestricted defeq would, and on terms that mention a recursive definition at a symbolic
   argument that is unbounded work (see meta/closed-defeq-at-transparency)."
  [st x y]
  (some? (binding [meta/*transparency* :reducible]
           (meta/is-def-eq meta/empty-context st x y))))

(defn- instances-whnf
  "whnf at `.instances` transparency, for simp's own reductions of terms (a recursor's major
   premise, a `Decidable` instance): Lean's simp never reduces a term at default transparency.
   Default transparency would unfold any definition, and on a recursive definition applied to a
   symbolic argument and a large literal (`Nat.sub n 9223372036854775807`) that is structural
   recursion on the literal, as deep as its value."
  [st x]
  (if (meta/legacy-reducibility? (:env st))
    ;; a legacy store cannot say what is reducible (see meta/closed-defeq-at-transparency)
    (#'tc/cached-whnf st x)
    (try (meta/whnf-at meta/empty-context st x :instances)
         (catch clojure.lang.ExceptionInfo _ x))))

(defn- match-lemma
  "Try to match a simp lemma's LHS pattern against a target expression.
   Returns a substitution map {bvar-idx → Expr} or nil.
   Handles OfNat.ofNat ↔ literal matching (Lean 4's foldRawNatLit).
   Skips instance-implicit arguments (matched by def-eq or ignored).
   A non-linear parameter or a differently spelled subterm is compared at simp's reducible
   transparency, as Lean's tryTheoremCore unifies."
  [st pattern target num-params]
  (let [subst (atom {})
        ok (atom true)
        env (:env st)
        ;; Lean tryTheoremCore unifies under simp's meta configuration: a projection's
        ;; structure is reduced at reducible transparency, so `(f x).1` with an ordinary
        ;; definition `f` matches only itself.
        whnf-opts (simp-whnf-opts st)
        defeq? (fn [x y] (reducible-defeq? st x y))]
    (letfn [(go [p t depth]
                (with-inc-rec-depth 1 p
                  (when @ok
                  ;; Lean tryTheoremCore matches with reducible isDefEq. Normalize
                  ;; both heads with the same reduction used by the index first.
                    (let [t-written t
                          p (dt/reduce-dt env p false whnf-opts)
                          t (dt/reduce-dt env t false whnf-opts)]
                      (cond
                        (and (e/bvar? p) (>= (e/bvar-idx p) depth))
                        (let [param-idx (- (e/bvar-idx p) depth)]
                      ;; Lean's scoped metavariables cannot capture a binder
                      ;; introduced while matching. Extracted pattern bvars are
                      ;; telescope parameters, so their values must be closed.
                      ;; A parameter is bound to the subterm as written, as Lean's isDefEq
                      ;; assigns `?x := t`: the index's reduced spelling (an a/structure
                      ;; class field as its raw projection) is not defeq to it at reducible
                      ;; transparency, where a class field does not unfold.
                          (if (e/has-loose-bvars? t-written)
                            (reset! ok false)
                            (if-let [existing (get @subst param-idx)]
                              (when-not (defeq? existing t-written)
                                (reset! ok false))
                              (swap! subst assoc param-idx t-written))))

                  ;; OfNat.ofNat pattern vs literal target
                        (and (e/app? p) (e/lit-nat? t))
                        (if-let [pv (extract-ofnat-value p)]
                          (when-not (= pv (e/lit-nat-val t))
                            (reset! ok false))
                          (reset! ok false))

                  ;; Literal pattern vs OfNat.ofNat target
                        (and (e/lit-nat? p) (e/app? t))
                        (if-let [tv (extract-ofnat-value t)]
                          (when-not (= (e/lit-nat-val p) tv)
                            (reset! ok false))
                          (reset! ok false))

                        (= (e/tag p) (e/tag t))
                        (case (e/tag p)
                          :bvar (when-not (= (e/bvar-idx p) (e/bvar-idx t)) (reset! ok false))
                          :sort nil
                          :const (when-not (= (e/const-name p) (e/const-name t)) (reset! ok false))
                          :app (let [;; Check if this arg is instance-implicit by looking at head function
                                     [p-head p-args] (e/get-app-fn-args p)
                                     [t-head t-args] (e/get-app-fn-args t)
                                     p-infos (when (and env (e/const? p-head))
                                               (dt/get-param-infos env p-head))
                               ;; If the last arg is inst-implicit, skip matching its sub-tree
                                     last-idx (dec (count p-args))
                                     skip-last (and p-infos (< last-idx (count p-infos))
                                                    (= :inst-implicit (nth p-infos last-idx)))]
                                 (go (e/app-fn p) (e/app-fn t) depth)
                                 (if skip-last
                               ;; Bind parameters inside instance arguments while
                               ;; tolerating definitionally equal instance spellings.
                                   (let [pa (e/app-arg p)]
                                 ;; Lean Rewrite.lean tryTheoremCore unifies the
                                 ;; entire instance argument. Parameters can occur
                                 ;; INSIDE it: instBEqOfDecidableEq α dec is the only
                                 ;; occurrence of `dec` in lookup_filter_ne's LHS.
                                 ;; Preserve the defeq-instance fallback if the
                                 ;; structural spelling does not expose parameters.
                                     (when (and @ok (e/has-loose-bvars? pa))
                                       (let [saved @subst]
                                         (go pa (e/app-arg t) depth)
                                         (when-not @ok
                                           (reset! subst saved)
                                           (reset! ok true)))))
                                   (go (e/app-arg p) (e/app-arg t) depth)))
                          :lam (do (go (e/lam-type p) (e/lam-type t) depth)
                                   (go (e/lam-body p) (e/lam-body t) (inc depth)))
                          :forall (do (go (e/forall-type p) (e/forall-type t) depth)
                                      (go (e/forall-body p) (e/forall-body t) (inc depth)))
                          :fvar (when-not (= (e/fvar-id p) (e/fvar-id t)) (reset! ok false))
                          (:lit-nat :lit-str) (when-not (= p t) (reset! ok false))
                          :proj (do (when-not (and (= (e/proj-type-name p) (e/proj-type-name t))
                                                   (= (e/proj-idx p) (e/proj-idx t)))
                                      (reset! ok false))
                                    (go (e/proj-struct p) (e/proj-struct t) depth))
                          (reset! ok false))

                  ;; Tags don't match structurally — try def-eq as fallback
                  ;; This handles instance-implicit args where the pattern has
                  ;; AddCommMagma.toAdd but the target has Real.instAdd (def-eq via chain)
                    ;; Extracted patterns contain loose parameter bvars; they are
                    ;; placeholders, not terms the kernel can compare (Lean uses mvars).
                        :else (when-not (and (not (e/has-loose-bvars? p))
                                             (not (e/has-loose-bvars? t))
                                             (defeq? p t))
                                (reset! ok false)))))))]
      (go pattern target 0))
    (when @ok @subst)))

(defn- apply-subst
  "Apply a substitution to an expression."
  [expr subst num-params]
  (if (empty? subst)
    expr
    (letfn [(go [e depth]
                (with-inc-rec-depth 1 e
                  (case (e/tag e)
                    :bvar (let [idx (e/bvar-idx e)]
                            (if (>= idx depth)
                              (let [param-idx (- idx depth)]
                                (if-let [val (get subst param-idx)]
                                  (if (zero? depth) val (e/lift val depth 0))
                                  e))
                              e))
                    :app (let [f (go (e/app-fn e) depth) a (go (e/app-arg e) depth)]
                           (if (and (identical? f (e/app-fn e)) (identical? a (e/app-arg e)))
                             e (e/app f a)))
                    :lam (let [t (go (e/lam-type e) depth) b (go (e/lam-body e) (inc depth))]
                           (if (and (identical? t (e/lam-type e)) (identical? b (e/lam-body e)))
                             e (e/lam (e/lam-name e) t b (e/lam-info e))))
                    :forall (let [t (go (e/forall-type e) depth) b (go (e/forall-body e) (inc depth))]
                              (if (and (identical? t (e/forall-type e)) (identical? b (e/forall-body e)))
                                e (e/forall' (e/forall-name e) t b (e/forall-info e))))
                    ;; Lean Simp/Rewrite.lean tryTheoremCore (55f80e10a3) instantiates the entire
                    ;; RHS, including lets. Only the body is under the let binder.
                    :let (let [t (go (e/let-type e) depth)
                               v (go (e/let-value e) depth)
                               b (go (e/let-body e) (inc depth))]
                           (if (and (identical? t (e/let-type e))
                                    (identical? v (e/let-value e))
                                    (identical? b (e/let-body e)))
                             e (e/update-let e t v b)))
                    :proj (let [s (go (e/proj-struct e) depth)]
                            (if (identical? s (e/proj-struct e)) e
                                (e/proj (e/proj-type-name e) (e/proj-idx e) s)))
                    :mdata (go (e/mdata-expr e) depth)
                    e)))]
      (go expr 0))))

;; ============================================================
;; Level inference
;; ============================================================

(defn- unify-pattern-levels!
  "Structurally align `pattern` (the lemma LHS, carrying the lemma's level params)
   with the concrete matched `target`; for each const-with-levels in common, bind
   any still-unresolved level param to the target's corresponding level. This
   recovers universes the telescope walk misses — e.g. `eq_self_iff_true.{u}`'s
   implicit `{α : Sort u}` is starred by the discr tree, but the LHS `Eq.{u} α a a`
   matched against `Eq.{1} (List _) …` pins u=1 directly. `levels`/`resolved` are
   atoms; `lpset` is the set of the lemma's level-param names."
  [levels resolved lpset pattern target]
  (with-inc-rec-depth 1 pattern
    (when (and pattern target)
      (cond
        (and (e/const? pattern) (e/const? target)
             (= (e/const-name pattern) (e/const-name target)))
        (doseq [[pl tl] (map vector (e/const-levels pattern) (e/const-levels target))]
          (when (lvl/param? pl)
            (let [nm (lvl/param-name pl)]
              (when (and (lpset nm) (not (@resolved nm)))
                (swap! levels assoc nm tl)
                (swap! resolved conj nm)))))
        (and (e/app? pattern) (e/app? target))
        (do (unify-pattern-levels! levels resolved lpset (e/app-fn pattern) (e/app-fn target))
            (unify-pattern-levels! levels resolved lpset (e/app-arg pattern) (e/app-arg target)))
        (and (e/lam? pattern) (e/lam? target))
        (do (unify-pattern-levels! levels resolved lpset (e/lam-type pattern) (e/lam-type target))
            (unify-pattern-levels! levels resolved lpset (e/lam-body pattern) (e/lam-body target)))
        :else nil))))

(defn- infer-level-params
  "Infer universe level assignments from matched parameter values.
   Solves level equations: if param has type Sort(succ u), and value has
   type Sort n, then u = n-1. This handles the common Sort(u+1) pattern.
   When `target` (the matched expression) is given, levels the telescope walk
   leaves unresolved are recovered by unifying the lemma LHS-pattern against the
   target's concrete levels — needed when an implicit type param is starred by
   the discr tree (e.g. eq_self_iff_true)."
  ([st lemma subst] (infer-level-params st lemma subst nil))
  ([st lemma subst target]
   (let [lparams (:level-params lemma)]
     (if (empty? lparams)
       []
       (let [levels (atom {})
             resolved (atom #{})
             lpset (set lparams)
             ^ConstantInfo ci (env/lookup (:env st) (:name lemma))
             ctype (when ci (.type ci))]
         (loop [i 0 ty ctype]
           (when (and (< i (:num-params lemma)) ty (e/forall? ty))
             (when-let [val (get subst i)]
               (let [expected-sort (e/forall-type ty)
                     val-ty (tc/infer-type st val)
                     val-tw (#'tc/cached-whnf st val-ty)]
                 (when (and (e/sort? expected-sort) (e/sort? val-tw))
                   (let [expected-level (e/sort-level expected-sort)
                         actual-level (e/sort-level val-tw)]
                     (doseq [lp lparams]
                       (when-not (@resolved lp)
                         (let [param-lvl (lvl/param lp)
                               put! (fn [v] (swap! levels assoc lp v) (swap! resolved conj lp))]
                           (cond
                               ;; Sort(u) = Sort(n) → u = n
                             (= expected-level param-lvl) (put! actual-level)
                               ;; Sort(succ u) = Sort(n) → u = n-1
                             (and (lvl/succ? expected-level)
                                  (= (lvl/succ-pred expected-level) param-lvl)
                                  (lvl/succ? actual-level))
                             (put! (lvl/succ-pred actual-level))
                               ;; Sort(succ(succ u)) = Sort(n) → u = n-2
                             (and (lvl/succ? expected-level)
                                  (lvl/succ? (lvl/succ-pred expected-level))
                                  (= (lvl/succ-pred (lvl/succ-pred expected-level)) param-lvl)
                                  (lvl/succ? actual-level)
                                  (lvl/succ? (lvl/succ-pred actual-level)))
                             (put! (lvl/succ-pred (lvl/succ-pred actual-level)))))))))))
             (recur (inc i) (e/forall-body ty))))
         ;; Fallback: recover any unresolved levels by unifying the LHS pattern
         ;; against the concrete matched target.
         (when (and target (:lhs-pattern lemma) (not= (count @resolved) (count lparams)))
           (unify-pattern-levels! levels resolved lpset (:lhs-pattern lemma) target))
         (mapv (fn [lp] (get @levels lp lvl/zero)) lparams))))))

;; ============================================================
;; Discharge — recursive simp for conditional rewrites
;; ============================================================
;; Lean 4: Rewrite.lean dischargeDefault? tries:
;; 1. Find matching hypothesis in local context
;; 2. Try eqn-theorem hypothesis discharge
;; 3. Recursive simp (with depth limit)

(declare simp-expr* ac-lt? make-hyp-lemmas is-prop-type?)

(defn- try-discharge
  "Try to discharge a Prop-typed obligation (conditional rewrite side condition).
   Following Lean 4's dischargeDefault? (Rewrite.lean:626-637).

   Strategies:
   1. Find matching hypothesis in local context (assumption)
   2. Typeclass synthesis (for instance obligations)
   3. Recursive simp with fresh cache (depth-limited):
      a. If simplified to True → of_eq_true proof
      b. If simplified to Eq with def-eq sides → Eq.mpr simp-proof rfl (Lean 4: dischargeRfl)
   4. Omega fallback (for linear arithmetic side conditions)

   Returns a proof term or nil."
  [st env lemma-index config obligation-type depth]
  (let [max-depth (get config :max-discharge-depth 2)]
    (when (< depth max-depth)
      ;; Strategy 1: find matching hypothesis in local context (Lean dischargeUsingAssumption?,
      ;; Rewrite.lean:576-589): the most recent declaration first (findDeclRevM?), compared
      ;; under simp's meta config, i.e. at reducible transparency (Simp/Types.lean
      ;; mkMetaConfig). A hypothesis that only matches after unfolding a definition is not
      ;; an assumption: synthesize-args would reject it (it assigns at :reducible), and an
      ;; earlier such hypothesis must not hide a later one that does match.
      (or (some (fn [[id decl]]
                  ;; an erased hypothesis (`[*, -h]`, `simp_all [-h]`) is not an assumption
                  ;; simp may use; the local context itself stays for type checking
                  (when (and (= :local (:tag decl))
                             (not (contains? (:erased config) [:fvar id]))
                             (reducible-defeq? st (:type decl) obligation-type))
                    (e/fvar id)))
                (sort-by key #(compare %2 %1) (:lctx st)))
          ;; Strategy 2: typeclass synthesis (Lean 4: synthesizeInstance)
          (let [inst-index (if-let [idx (:inst-index config)]
                             (if (instance? clojure.lang.Delay idx) @idx idx)
                             (inst/index-for env))]
            (inst/synthesize* st env inst-index obligation-type 0))
          ;; Strategy 3: recursive simp with fresh cache (Lean 4: withPreservedCache)
          (let [r (simp-expr* st env lemma-index obligation-type
                              (assoc config
                                     :max-depth (min 8 (:max-depth config))
                                     :discharge-depth (inc depth)
                                       ;; Fresh cache per discharge (Lean 4: withPreservedCache)
                                     :cache (atom {})
                                     :max-steps (atom 0)))
                rw (#'tc/cached-whnf st (:expr r))]
            (cond
                ;; 3a. Simplified to True → of_eq_true
                ;; of_eq_true : {p : Prop} → (p = True) → p
              (and (e/const? rw) (= (e/const-name rw) true-name))
              (if (:proof? r)
                (e/app* (e/const' of-eq-true-name []) obligation-type (:proof? r))
                  ;; Def-eq to True: True.intro proves it
                (e/const' true-intro-name []))

                ;; 3b. Simplified to Eq with def-eq sides → dischargeRfl
                ;; Lean 4: Rewrite.lean:631 — if let some p ← dischargeRfl r.expr
              (let [[h args] (e/get-app-fn-args rw)]
                (and (e/const? h) (= (e/const-name h) eq-name) (= 3 (count args))
                     (tc/is-def-eq st (nth args 1) (nth args 2))))
              (let [[_ args] (e/get-app-fn-args rw)
                    rfl-proof (e/app* (e/const' eq-refl-name
                                                (e/const-levels (e/get-app-fn rw)))
                                      (nth args 0) (nth args 1))]
                (if (:proof? r)
                    ;; Eq.mpr (simp-proof : obligation = (a = a)) rfl
                  (e/app* (e/const' eq-mpr-name [lvl/zero])
                          obligation-type (:expr r) (:proof? r) rfl-proof)
                  rfl-proof))

              :else nil))
          ;; Strategy 4: omega + decide (for linear arithmetic obligations)
          ;; Lean 4 doesn't do this in dischargeDefault?, but it's essential for
          ;; our use case (inductive proofs with arithmetic side conditions).

            ;; `omega-proof/decides?` runs the REAL engine's reifier and solver and
            ;; skips only the proof extraction — so this filter agrees with the tactic
            ;; by construction. (It used to call a second, proof-free omega whose
            ;; verdicts could silently disagree with it.)
          (let [omega-decides? (requiring-resolve 'ansatz.tactic.omega-proof/decides?)]
            (when (omega-decides? env obligation-type (:lctx st))
                ;; Omega says provable — try decide to certify the proof term
              (let [inst-index (if-let [idx (:inst-index config)]
                                 (if (instance? clojure.lang.Delay idx) @idx idx)
                                 (inst/index-for env))
                    decidable-goal (e/app (e/const' decidable-name [])
                                          obligation-type)
                    inst (inst/synthesize* st env inst-index decidable-goal 0)]
                (when inst
                  (let [bt-name (name/from-string "Bool.true")
                        decide-term (e/app* (e/const' decidable-decide-name [])
                                            obligation-type inst)
                        ;; Use the checker reducer's string-literal/structure iota
                  ;; support (kernel/type_checker.cpp, inductive_reduce_rec).
                        result (if-let [^ansatz.kernel.TypeChecker checker (tc/java-tc st)]
                                 (.whnf (.getReducer checker) decide-term)
                                 (#'tc/cached-whnf st decide-term))
                        bool-true-val (e/const' bt-name [])]
                    (when (and (e/const? result)
                               (= (e/const-name result) bt-name))
                        ;; of_decide_eq_true P inst (Eq.refl true)
                      (let [of-decide-name (name/from-string "of_decide_eq_true")
                            u1 (lvl/succ lvl/zero)
                            bool-type (e/const' bool-name [])
                            eq-refl-proof (e/app* (e/const' eq-refl-name [u1])
                                                  bool-type bool-true-val)]
                        (e/app* (e/const' of-decide-name [])
                                obligation-type inst eq-refl-proof))))))))))))

;; ============================================================
;; Rewriting engine
;; ============================================================

(declare find-eqn-theorems)

(defn- forall-meta-telescope
  "Lean forallMetaTelescopeReducing for the preprocessed rule's parameter prefix.
   Stop before a Not/And conclusion that preprocessing has already converted."
  [mctx lctx id-base type num-params]
  (loop [ty type xs [] bis []]
    (if (= (count xs) num-params)
      [xs bis]
      (let [id (+ id-base (count xs))
            info (e/forall-info ty)
            _ (swap! mctx meta/add-expr-mvar-decl id (e/forall-type ty) lctx
                     {:kind (if (= info :inst-implicit) :synthetic :natural)
                      :inst-implicit? (= info :inst-implicit)})]
        (recur (e/instantiate1 (e/forall-body ty) (e/mvar id))
               (conj xs (e/mvar id)) (conj bis info))))))

(defn- synthesize-args
  "Lean Simp/Rewrite.lean synthesizeArgs: after matching, try class synthesis
   and then Prop discharge, assigning each answer in the same metacontext."
  [mctx st env lemma-index config xs bis]
  (every?
   true?
   (map
    (fn [x bi]
      (if-not (e/mvar? (meta/zonk-expr @mctx x))
        true
        (let [type (meta/infer-type @mctx st x)
              head (e/get-app-fn (meta/whnf @mctx st type))
              class? (or (= bi :inst-implicit)
                         (and (e/const? head) (meta/class-name? env (e/const-name head))))
              _ (when class?
                  (let [index (if-let [idx (:inst-index config)]
                                (if (instance? clojure.lang.Delay idx) @idx idx)
                                (inst/index-for env))]
                    (when-let [[next-context value] (inst/synth-instance @mctx st index type)]
                      (when-let [assigned (binding [meta/*transparency* :instances]
                                            (meta/is-def-eq next-context st x value))]
                        (reset! mctx assigned)))))
              type (meta/infer-type @mctx st x)]
          (if (and (e/mvar? (meta/zonk-expr @mctx x))
                   (meta/closed-expr? @mctx type) (is-prop-type? st type))
            (boolean
             (when-let [value (try-discharge st env lemma-index config type
                                             (or (:discharge-depth config) 0))]
               (when-let [assigned (binding [meta/*transparency* :reducible]
                                     (meta/is-def-eq @mctx st x value))]
                 (reset! mctx assigned)
                 true)))
            ;; A later instance argument may determine an earlier data parameter.
            ;; Check residual metavariables only after the whole synthesis pass.
            true))))
    xs bis)))

(defn- try-theorem
  "Lean Simp/Rewrite.lean tryTheoremWithExtraArgs?/tryTheoremCore: fresh universe
   and expression metavariables, isDefEq, synthesizeArgs, then the residual-mvar
   and permutation checks. All indexed rules use this theorem-application path."
  [st env lemma-index expr config lemma]
  (let [structural (match-lemma st (:lhs-pattern lemma) expr (:num-params lemma))]
    ;; A candidate the structural matcher rejects is unified at reducible transparency, as
    ;; Lean's isDefEq does (the Nat-offset case, eta, beta); a permutation rule keeps the
    ;; structural match only. Both matches then use the same typed telescope, synthesis and
    ;; proof construction.
    (when (or structural (not (:perm lemma)))
      (let [mctx (atom (meta/inc-depth meta/empty-context))
            lparams (:level-params lemma)
            level-base (inc (reduce max 9000000 (meta/unassigned-level-mvars @mctx expr)))
            level-ids (range level-base (+ level-base (count lparams)))
            _ (swap! mctx #(reduce meta/add-level-mvar-decl % level-ids))
            levels (mapv lvl/mvar level-ids)
            level-subst (zipmap lparams levels)
            instantiate-levels #(if (seq level-subst) (e/instantiate-level-params % level-subst) %)
            ;; A preprocessed constant proof (an inverse rule's `Eq.symm (c xs)`) carries the
            ;; constant's universe parameters, instantiated like the rule's patterns.
            value (cond (:proof-term lemma) (instantiate-levels (:proof-term lemma))
                        (:hyp-fvar-id lemma) (e/fvar (:hyp-fvar-id lemma))
                        (:name lemma) (e/const' (:name lemma) levels))
            type (when value (meta/infer-type @mctx st value))]
        (when type
          (let [id-base (inc (reduce max 9000000 (meta/collect-expr-mvars expr)))
                [xs bis] (forall-meta-telescope mctx (:lctx st) id-base type (:num-params lemma))
                subst (zipmap (reverse (range (count xs))) xs)
                instantiate #(meta/zonk-expr @mctx
                                             (apply-subst (instantiate-levels %) subst (count xs)))
                lhs (instantiate (:lhs-pattern lemma))
                seeded (if structural
                         (reduce (fn [ctx [i x]]
                                   (when ctx
                                     (if-let [value (get structural (- (count xs) i 1))]
                                       (binding [meta/*transparency* :reducible]
                                         (meta/is-def-eq ctx st x value))
                                       ctx)))
                                 @mctx (map-indexed vector xs))
                         @mctx)]
            (when-let [matched (when seeded (binding [meta/*transparency* :reducible]
                              ;; Keep the index's raw-Nat.add/accessor normalization on
                              ;; both inputs (older exports use the raw spelling).
                                              (meta/is-def-eq seeded st
                                                              (dt/reduce-dt env lhs false (simp-whnf-opts st))
                                                              (dt/reduce-dt env expr false (simp-whnf-opts st)))))]
              (reset! mctx matched)
              (when (synthesize-args mctx st env lemma-index config xs bis)
                (let [rhs (instantiate (:rhs lemma))
                      base-proof (meta/zonk-expr @mctx (reduce e/app value xs))]
                  (when (and (not (meta/has-assignable-mvar? @mctx base-proof))
                             (not (meta/has-assignable-mvar? @mctx rhs))
                             (not= rhs expr)
                             (or (not (:perm lemma)) (ac-lt? env rhs expr)))
                    (if (:rfl lemma)
                      (mk-result rhs)
                      (let [raw-proof (reduce (fn [proof {:keys [side args]}]
                                                (let [[p q] (mapv instantiate args)]
                                                  (e/app* (e/const' (case side :left and-left-name :right and-right-name) [])
                                                          p q proof)))
                                              base-proof (:and-proj lemma))
                            proof (case (:kind lemma)
                                    :iff (e/app* (e/const' propext-name []) (instantiate (:lhs-pattern lemma)) rhs raw-proof)
                                    :prop-true (e/app* (e/const' eq-true-name []) expr raw-proof)
                                    (:not-false :ne-false) (e/app* (e/const' eq-false-name []) expr raw-proof)
                                    raw-proof)]
                        (mk-result rhs proof)))))))))))))

(declare ^:dynamic *simp-trace* rewrite-sets)

(defn- erased?
  "Lean Rewrite.lean:283-284 `inErasedSet thm := erased.contains thm.origin`: a candidate whose
   origin (name and direction, SimpTheorems.lean:105-112) is in its SimpTheorems' erased set is
   skipped. Erasure filters candidates instead of removing them, so it also covers the lazily
   served persistent index."
  [erased rule]
  (when (seq erased)
    (contains? erased (simp-theorems/rule-origin-key rule))))

(defn- rewrite?
  "Lean Simp/Rewrite.lean:207-288 rewrite?/rewriteUsingIndex?: sort the candidates by priority
   once (:220), skip erased ones (:224), and apply each theorem through the same matching,
   synthesis and proof-construction path. `phase` (:pre/:post) only labels trace entries,
   like Lean's `tag`. The candidates come from the query's keys modulo eta (the tree
   normalizes each node it inspects, dt/lookup-simp-tree); each is matched against `expr`
   itself, so progress is judged against the original term. `erased` is the erased set of the
   SimpTheorems the candidates come from."
  [st env lemma-index expr config candidates phase erased]
  (some (fn [rule]
          (when-not (erased? erased rule)
            (when-let [r (try-theorem st env lemma-index expr config rule)]
              (when *simp-trace*
                (swap! *simp-trace* conj
                       {:phase phase
                        :origin (some-> (simp-theorems/rule-origin rule) simp-theorems/pp-origin)
                        :before expr :after (:expr r)}))
              r)))
        (sort-by (comp - :priority) candidates)))

(defn- try-rewrite-step
  "Lean Rewrite.lean:395-399 rewritePost: rewrite? over SimpTheorems.post — the eager post
   tree `lemma-index` plus the lazily served persistent index (lookup-lemmas)."
  ([st env lemma-index expr config]
   (try-rewrite-step st env lemma-index expr config :post))
  ([st env lemma-index expr config phase]
   (or (rewrite? st env lemma-index expr config (lookup-lemmas st env lemma-index expr config) phase
                 (:erased config))
       (rewrite-sets st env lemma-index expr config :post phase))))

(defn- empty-index? [index]
  (not (or (seq (:children index)) (seq (:values index)))))

(defn- rewrite-sets
  "Lean rewritePre/rewritePost loop over the SimpTheoremsArray (Rewrite.lean:389-399): after the
   main set, each simp set given as an argument (`:ext-sets`, in argument order), each with its
   own trees and its own erased set."
  [st env lemma-index expr config tree phase]
  (some (fn [ext]
          (let [index (get ext tree)]
            (when (and index (not (empty-index? index)))
              (rewrite? st env lemma-index expr config (dt/lookup-simp-tree st env index expr) phase
                        (:erased ext)))))
        (:ext-sets config)))

(defn- rewrite-pre
  "Lean Rewrite.lean:389-393 rewritePre: rewrite? over SimpTheorems.pre (`:pre-index`, the
   `@[simp ↓]` / `simp [↓ h]` rules) only; the caller treats a result as `.visit`. The default
   (post) set is never tried top-down (preDefault, Rewrite.lean:536-540)."
  [st env lemma-index expr config]
  (or (when-let [pre (:pre-index config)]
        (when-not (empty-index? pre)
          (rewrite? st env lemma-index expr config (dt/lookup-simp-tree st env pre expr) :pre
                    (:erased config))))
      (rewrite-sets st env lemma-index expr config :pre :pre)))

;; ============================================================
;; Built-in simprocs — arithmetic reduction
;; ============================================================

;; Nat simproc names
(def ^:private nat-add-name (name/from-string "Nat.add"))
(def ^:private nat-mul-name (name/from-string "Nat.mul"))
(def ^:private nat-sub-name (name/from-string "Nat.sub"))
(def ^:private nat-div-name (name/from-string "Nat.div"))
(def ^:private nat-mod-name (name/from-string "Nat.mod"))
(def ^:private nat-succ-name (name/from-string "Nat.succ"))
(def ^:private nat-ble-name (name/from-string "Nat.ble"))
(def ^:private nat-beq-name (name/from-string "Nat.beq"))
(def ^:private bool-true-name (name/from-string "Bool.true"))
(def ^:private bool-false-name (name/from-string "Bool.false"))

;; Int simproc names (Lean 4: BuiltinSimprocs/Int.lean)
(def ^:private int-add-name (name/from-string "Int.add"))
(def ^:private int-mul-name (name/from-string "Int.mul"))
(def ^:private int-sub-name (name/from-string "Int.sub"))
(def ^:private int-neg-name (name/from-string "Int.neg"))
(def ^:private int-div-name (name/from-string "Int.ediv"))
(def ^:private int-mod-name (name/from-string "Int.emod"))

(defn- int-emod
  "Lean `Int.emod` (Init/Data/Int/DivMod/Basic.lean): Euclidean modulus, `0 ≤ a % b < |b|`
   for `b ≠ 0`, and `a % 0 = a`."
  [a b]
  (if (zero? b) a (mod a (abs b))))

(defn- int-ediv
  "Lean `Int.ediv`, the `/` on Int: the unique quotient with `emod a b + ediv a b * b = a`
   for `b ≠ 0`, and `a / 0 = 0`."
  [a b]
  (if (zero? b) 0 (quot (- a (int-emod a b)) b)))
(def ^:private int-ofnat-name (name/from-string "Int.ofNat"))
(def ^:private int-negsucc-name (name/from-string "Int.negSucc"))

(defn- get-nat-value? [st expr]
  ;; Meta/LitValues.lean getNatValue?: recognize literals, do not normalize
  ;; arbitrary operands. Simp visits/simplifies their children separately.
  (let [expr (loop [e expr] (if (e/mdata? e) (recur (e/mdata-expr e)) e))
        [head args] (e/get-app-fn-args expr)]
    (cond
      (e/lit-nat? expr) (e/lit-nat-val expr)
      (and (e/const? expr) (= "Nat.zero" (name/->string (e/const-name expr)))) 0
      (and (e/const? head) (= "OfNat.ofNat" (name/->string (e/const-name head)))
           (= 3 (count args)) (= (first args) (e/const' (name/from-string "Nat") []))
           (e/lit-nat? (second args))) (e/lit-nat-val (second args)))))

(defn- get-int-value? [st expr]
  ;; LitValues.getIntValue? with the surface's canonical Int.ofNat/negSucc
  ;; representation. As for Nat, no eager WHNF of an open arithmetic DAG.
  (let [expr (loop [e expr] (if (e/mdata? e) (recur (e/mdata-expr e)) e))
        [head args] (e/get-app-fn-args expr)]
    (cond
      (e/lit-nat? expr) (e/lit-nat-val expr)
      (and (e/const? head) (= 1 (count args)) (= (e/const-name head) int-ofnat-name))
      (get-nat-value? st (first args))
      (and (e/const? head) (= 1 (count args)) (= (e/const-name head) int-negsucc-name))
      (when-let [n (get-nat-value? st (first args))] (- (inc n)))
      (and (e/const? head) (= "OfNat.ofNat" (name/->string (e/const-name head)))
           (= 3 (count args)) (= (first args) (e/const' (name/from-string "Int") []))
           (e/lit-nat? (second args))) (e/lit-nat-val (second args))
      ;; Int.ofNat_eq_natCast rewrites the surface's canonical positive
      ;; constructor to Nat.cast during ordinary simp; retain literal recognition.
      (and (e/const? head) (= "Nat.cast" (str (e/const-name head)))
           (= 3 (count args)) (= (first args) (e/const' (name/from-string "Int") [])))
      (get-nat-value? st (nth args 2))
      (and (e/const? head) (= "Neg.neg" (str (e/const-name head)))
           (= 3 (count args)) (= (first args) (e/const' (name/from-string "Int") [])))
      (when-let [n (get-int-value? st (nth args 2))] (- n)))))

(defn- int-to-expr
  "Convert a Clojure integer to a Ansatz Int expression."
  [n]
  (if (>= n 0)
    (e/app (e/const' int-ofnat-name []) (e/lit-nat n))
    (e/app (e/const' int-negsucc-name []) (e/lit-nat (dec (- n))))))

(defn builtin-simproc? [n]
  ;; Elab/Tactic/Simp.lean resolveSimpIdTheorem?: registry membership is
  ;; independent of whether the simproc's execution has been ported.
  (simproc/is-builtin-simproc n))

(def ^:dynamic ^:private *simproc-phase*
  "The phase whose simprocs run: :pre (preDefault's userPreSimprocs) or :post."
  :post)

(def ^:private builtin-pre-simprocs
  "Ported builtin simprocs Lean registers as pre (`builtin_simproc ↓`,
   BuiltinSimprocs/Core.lean:15, :27); every other one is post."
  #{"reduceIte" "reduceDIte"})

(def ported-simprocs
  "The builtin simprocs whose execution is ported (each gated by name below)."
  (into #{"reduceIte" "reduceDIte" "reduceCtorEq"
          "Nat.reduceSucc" "Nat.reduceAdd" "Nat.reduceMul" "Nat.reduceSub" "Nat.reduceDiv"
          "Nat.reduceMod" "Nat.reduceBEq" "Nat.reduceBNe" "Nat.reduceLeDiff" "Nat.reduceLT"
          "Nat.reduceGT" "Nat.reducePow" "Nat.reduceEqDiff"
          "Int.reduceNeg" "Int.reduceAdd" "Int.reduceMul" "Int.reduceSub" "Int.reduceDiv"
          "Int.reduceMod"}
        (for [carrier ["Int" "Char" "String"] op ["LE" "LT" "GT" "GE" "Eq" "Ne" "BEq" "BNe"]]
          (str carrier ".reduce" op))))

(defn- simproc-phases
  "The phases simproc `proc-name` is registered in for this call (Lean's SimprocsArray): its
   own registration (pre for `builtin_simproc ↓`, else post) when the default simprocs are on —
   `simp only` starts from none (Elab/Tactic/Simp.lean:572) — plus every phase `simp [p]` /
   `simp [↓ p]` / `simp [↑ p]` added (`simprocs.add declName post`, :367, 448-449)."
  [config proc-name]
  (cond-> (get (:simproc-phases config) proc-name #{})
    (get config :simprocs? true) (conj (if (builtin-pre-simprocs proc-name) :pre :post))))

(defn- main-simproc-enabled? [config proc-name]
  ;; Simproc.lean:230-238 simprocCore: the simproc is registered in the running phase's tree
  ;; and not erased (`-p`, Simproc.lean:112-113; re-adding clears it, :153-154).
  (and (not (contains? (:simproc-erased config) proc-name))
       (contains? (simproc-phases config proc-name) *simproc-phase*)))

(defn- set-simproc-enabled?
  "Lean SimprocsArray (Simproc.lean:269-303): a simp set given as an argument joins as its own
   Simprocs — its members in the phases they were registered in, with its own erased set. `-p`
   erases p from every set present at that point (SimprocsArray.erase), a later `p` re-adds it
   to the main set only."
  [config proc-name]
  (boolean (some #(and (not (contains? (:erased %) proc-name))
                       (contains? (get (:phases %) proc-name #{}) *simproc-phase*))
                 (:simproc-sets config))))

(defn- simproc-enabled? [config proc-name]
  (or (main-simproc-enabled? config proc-name) (set-simproc-enabled? config proc-name)))

(defn- try-nat-literal-reduce
  "Reduce arithmetic on Nat literals.
   Lean 4: BuiltinSimprocs/Nat.lean."
  [st expr config]
  (let [[head args] (e/get-app-fn-args expr)]
    (when (e/const? head)
      (let [hname (e/const-name head) nargs (count args)]
        (cond
          (and (= hname nat-succ-name) (= 1 nargs) (simproc-enabled? config "Nat.reduceSucc"))
          (when-let [n (get-nat-value? st (nth args 0))]
            (mk-result (e/lit-nat (inc n))))

          (and (= 2 nargs)
               (contains? #{nat-add-name nat-mul-name nat-sub-name nat-div-name nat-mod-name
                            nat-ble-name nat-beq-name} hname)
               (simproc-enabled? config
                                 (get {nat-add-name "Nat.reduceAdd" nat-mul-name "Nat.reduceMul"
                                       nat-sub-name "Nat.reduceSub" nat-div-name "Nat.reduceDiv"
                                       nat-mod-name "Nat.reduceMod" nat-beq-name "Nat.reduceBEq"
                       ;; The surface emits Nat.ble for Boolean comparisons.
                                       nat-ble-name "Nat.reduceLeDiff"} hname)))
          (when-let [a (get-nat-value? st (nth args 0))]
            (when-let [b (get-nat-value? st (nth args 1))]
              (cond
                (= hname nat-add-name) (mk-result (e/lit-nat (+ a b)))
                (= hname nat-mul-name) (mk-result (e/lit-nat (* a b)))
                (= hname nat-sub-name) (mk-result (e/lit-nat (max 0 (- a b))))
                (= hname nat-div-name) (when (pos? b) (mk-result (e/lit-nat (quot a b))))
                (= hname nat-mod-name) (when (pos? b) (mk-result (e/lit-nat (mod a b))))
                (= hname nat-ble-name)
                (mk-result (e/const' (if (<= a b) bool-true-name bool-false-name) []))
                (= hname nat-beq-name)
                (mk-result (e/const' (if (= a b) bool-true-name bool-false-name) []))
                :else nil)))

          ;; Lean Nat.reduceAdd/reduceMul/... use the overloaded operator spelling.
          ;; The surface also emits direct Nat applications, handled above.
          (and (= 6 nargs) (= (first args) (e/const' (name/from-string "Nat") [])))
          (when-let [op (get {"HAdd.hAdd" nat-add-name "HMul.hMul" nat-mul-name
                              "HSub.hSub" nat-sub-name "HDiv.hDiv" nat-div-name
                              "HMod.hMod" nat-mod-name} (str hname))]
            (try-nat-literal-reduce st (e/app* (e/const' op []) (nth args 4) (nth args 5)) config))

          :else nil)))))

(defn- try-int-literal-reduce
  "Reduce arithmetic on Int literals.
   Lean 4: BuiltinSimprocs/Int.lean."
  [st expr config]
  (let [[head args] (e/get-app-fn-args expr)]
    (when (e/const? head)
      (let [hname (e/const-name head) nargs (count args)]
        (cond
          ;; Unary: Int.neg
          (and (= hname int-neg-name) (= 1 nargs) (simproc-enabled? config "Int.reduceNeg"))
          (when-let [n (get-int-value? st (nth args 0))]
            (mk-result (int-to-expr (- n))))

          ;; Binary: Int.add, Int.mul, Int.sub, Int.div, Int.mod
          (and (= 2 nargs)
               (contains? #{int-add-name int-mul-name int-sub-name int-div-name int-mod-name} hname)
               (simproc-enabled? config
                                 (get {int-add-name "Int.reduceAdd" int-mul-name "Int.reduceMul"
                                       int-sub-name "Int.reduceSub" int-div-name "Int.reduceDiv"
                                       int-mod-name "Int.reduceMod"} hname)))
          (when-let [a (get-int-value? st (nth args 0))]
            (when-let [b (get-int-value? st (nth args 1))]
              (cond
                (= hname int-add-name) (mk-result (int-to-expr (+ a b)))
                (= hname int-mul-name) (mk-result (int-to-expr (* a b)))
                (= hname int-sub-name) (mk-result (int-to-expr (- a b)))
                (= hname int-div-name) (mk-result (int-to-expr (int-ediv a b)))
                (= hname int-mod-name) (mk-result (int-to-expr (int-emod a b)))
                :else nil)))

          (and (= 6 nargs) (= (first args) (e/const' (name/from-string "Int") [])))
          (when-let [op (get {"HAdd.hAdd" int-add-name "HMul.hMul" int-mul-name
                              "HSub.hSub" int-sub-name "HDiv.hDiv" int-div-name
                              "HMod.hMod" int-mod-name} (str hname))]
            (try-int-literal-reduce st (e/app* (e/const' op []) (nth args 4) (nth args 5)) config))

          :else nil)))))

;; ============================================================
;; AC-compatible LPO term ordering — Lean Meta/ACLt.lean, checkout 55f80e10a3.
;; ============================================================
;; Prevents infinite loops for commutative rewrites (e.g., a + b = b + a)
;; by only allowing the rewrite if RHS < LHS in a term ordering.
;;
;; This is a proper Lexicographic Path Ordering (LPO) following Lean 4:
;; - Flattens applications and compares arg-by-arg
;; - Skips instance-implicit arguments (avoids issue #972)
;; - Uses proper LPO conditions: someChildGe + allChildrenLt + lexSameCtor

(def ^:private ctor-weight
  "Lean 4's Expr.ctorWeight — constructor weights for term ordering."
  {:bvar 0 :fvar 1 :mvar 2 :sort 3 :const 4 :lit-nat 5 :lit-str 5
   :mdata 6 :proj 7 :app 8 :lam 9 :forall 10 :let 11})

(defn- name-cmp
  "Lean Data/Name.lean Name.cmp (prefix first, numeric before string)."
  [a b]
  (cond
    (= a b) 0
    (name/anonymous? a) -1
    (name/anonymous? b) 1
    (and (name/num-name? a) (name/str-name? b)) -1
    (and (name/str-name? a) (name/num-name? b)) 1
    :else (let [c (name-cmp (name/name-prefix a) (name/name-prefix b))]
            (if (zero? c) (compare (name/name-component a) (name/name-component b)) c))))

(defn- level-norm-lt?
  "Lean Level.lean normLtAux; constructor order differs from the kernel tags."
  [a b]
  (letfn [(lt [a ka b kb]
            (cond
              (lvl/succ? a) (recur (lvl/succ-pred a) (inc ka) b kb)
              (lvl/succ? b) (recur a ka (lvl/succ-pred b) (inc kb))
              (= a b) (< ka kb)
              (and (lvl/max? a) (lvl/max? b))
              (if (= (lvl/max-lhs a) (lvl/max-lhs b))
                (lt (lvl/max-rhs a) 0 (lvl/max-rhs b) 0)
                (lt (lvl/max-lhs a) 0 (lvl/max-lhs b) 0))
              (and (lvl/imax? a) (lvl/imax? b))
              (if (= (lvl/imax-lhs a) (lvl/imax-lhs b))
                (lt (lvl/imax-rhs a) 0 (lvl/imax-rhs b) 0)
                (lt (lvl/imax-lhs a) 0 (lvl/imax-lhs b) 0))
              (and (lvl/param? a) (lvl/param? b))
              (neg? (name-cmp (lvl/param-name a) (lvl/param-name b)))
              (and (lvl/mvar? a) (lvl/mvar? b)) (< (lvl/mvar-id a) (lvl/mvar-id b))
              :else (< ({:zero 0 :param 1 :mvar 2 :succ 3 :max 4 :imax 5} (lvl/tag a))
                       ({:zero 0 :param 1 :mvar 2 :succ 3 :max 4 :imax 5} (lvl/tag b)))))]
    (lt a 0 b 0)))

(defn- ac-lt?
  "Lean 4's acLt: a < b in AC-compatible LPO term ordering.
   env is used to look up parameter info for skipping instance args.
   Returns true if a is strictly smaller than b."
  ([a b] (ac-lt? nil a b))
  ([env a b]
   (letfn [(lt [a b]
             (with-inc-rec-depth 1 a
               (cond
               ;; Pointer/structural equality → not less
                 (identical? a b) false
                 (= a b) false
               ;; Strip mdata (Lean 4: ignore metadata)
                 (e/mdata? a) (lt (e/mdata-expr a) b)
                 (e/mdata? b) (lt a (e/mdata-expr b))
                 :else (lpo (if (and env (not (e/has-loose-bvars? a)))
                              (dt/reduce-dt env a false) a)
                            (if (and env (not (e/has-loose-bvars? b)))
                              (dt/reduce-dt env b false) b)))))

           (lt-pair [a1 a2 b1 b2]
             (with-inc-rec-depth 1 a1
               (cond
                 (lt a1 b1) true
                 (lt b1 a1) false
                 :else (lt a2 b2))))

           (get-param-infos [f nargs]
             ;; Lean 4: getFunInfoNArgs — get binder infos for f's params.
             ;; We use dt/get-param-infos for const heads.
             (when env (dt/get-param-infos env f)))

           (instance-arg? [infos i]
             (and infos (< i (count infos)) (= :inst-implicit (nth infos i))))

           (lt-app [a b]
             (with-inc-rec-depth 1 a
             ;; Lean 4: ACLt.ltApp — flatten apps, compare fn then args
             ;; skipping instance-implicit arguments.
               (let [a-fn (e/get-app-fn a) b-fn (e/get-app-fn b)]
                 (cond
                   (lt a-fn b-fn) true
                   (lt b-fn a-fn) false
                   :else
                   (let [a-args (e/get-app-args a) b-args (e/get-app-args b)
                         na (count a-args) nb (count b-args)]
                     (cond
                       (< na nb) true
                       (> na nb) false
                       :else
                       (let [infos (get-param-infos a-fn na)]
                       ;; Lexicographic comparison skipping instance args
                         (loop [i 0]
                           (if (>= i na)
                             false  ;; all equal
                             (if (instance-arg? infos i)
                               (recur (inc i))
                               (let [ai (nth a-args i) bi (nth b-args i)]
                                 (cond
                                   (lt ai bi) true
                                   (lt bi ai) false
                                   :else (recur (inc i))))))))))))))

           (lex-same-ctor [a b]
             (with-inc-rec-depth 1 a
             ;; Lean 4: ACLt.lexSameCtor — compare within same constructor
               (let [ta (e/tag a)]
                 (case ta
                   :mvar (< (e/mvar-id a) (e/mvar-id b))
                   :let (lt-pair (e/let-value a) (e/let-body a)
                                 (e/let-value b) (e/let-body b))
                   :bvar (< (e/bvar-idx a) (e/bvar-idx b))
                   :fvar (< (e/fvar-id a) (e/fvar-id b))
                   :lit-nat (or (e/lit-str? b) (< (e/lit-nat-val a) (e/lit-nat-val b)))
                   :lit-str (and (e/lit-str? b)
                                 (neg? (compare (str (e/lit-str-val a)) (str (e/lit-str-val b)))))
                   :const (neg? (name-cmp (e/const-name a) (e/const-name b)))
                   :sort (level-norm-lt? (e/sort-level a) (e/sort-level b))
                   :app (lt-app a b)
                   :proj (if (not= (e/proj-idx a) (e/proj-idx b))
                           (< (e/proj-idx a) (e/proj-idx b))
                           (lt (e/proj-struct a) (e/proj-struct b)))
                   :lam (lt-pair (e/lam-type a) (e/lam-body a)
                                 (e/lam-type b) (e/lam-body b))
                   :forall (lt-pair (e/forall-type a) (e/forall-body a)
                                    (e/forall-type b) (e/forall-body b))
                   false))))

           (all-children-lt [a b]
             (with-inc-rec-depth 1 a
             ;; Lean 4: ACLt.allChildrenLt — all children of a are < b
               (let [ta (e/tag a)]
                 (case ta
                   :app (let [a-fn (e/get-app-fn a)
                              a-args (e/get-app-args a)
                              infos (get-param-infos a-fn (count a-args))]
                          (loop [i 0]
                            (if (>= i (count a-args))
                              true
                              (if (instance-arg? infos i)
                                (recur (inc i))
                                (if (lt (nth a-args i) b)
                                  (recur (inc i))
                                  false)))))
                   :proj (lt (e/proj-struct a) b)
                   :let (and (lt (e/let-value a) b) (lt (e/let-body a) b))
                   :lam (and (lt (e/lam-type a) b) (lt (e/lam-body a) b))
                   :forall (and (lt (e/forall-type a) b) (lt (e/forall-body a) b))
                 ;; Atomic — no children → trivially true
                   true))))

           (lpo [a b]
             (with-inc-rec-depth 1 a
             ;; Lean 4: ACLt.lpo — the core LPO algorithm
             ;; Case 1: a < b if some child of b >= a
               (if (not (all-children-lt b a))
                 true
                 (let [wa (get ctor-weight (e/tag a) 12)
                       wb (get ctor-weight (e/tag b) 12)]
                   (cond
                     (> wa wb) false
                   ;; Case 2: a < b if ctorWeight(a) < ctorWeight(b) and all children of a < b
                     (not (all-children-lt a b)) false
                     (< wa wb) true
                   ;; Case 3: same ctor, lex comparison, all children of a < b
                     :else (lex-same-ctor a b))))))]
     (lt a b))))

;; ============================================================
;; OfNat literal folding — Lean 4's foldRawNatLit
;; ============================================================

;; ============================================================
;; Core simprocs — Lean 4's BuiltinSimprocs/Core.lean
;; ============================================================

(def ^:private ite-name (name/from-string "ite"))
(def ^:private dite-name (name/from-string "dite"))

(defn- head-beta
  "Lean Expr.headBeta."
  [expr]
  (loop [expr expr]
    (let [[f args] (e/get-app-fn-args expr)]
      (if (and (e/lam? f) (seq args))
        (recur (reduce e/app (e/instantiate1 (e/lam-body f) (first args)) (rest args)))
        expr))))

(defn- reduce-ite
  "Lean 4.36 BuiltinSimprocs/Core.lean:15-43 reduceIte/reduceDIte (`builtin_simproc ↓`): simp
   the condition `c`; when it becomes True/False, take the branch with the proof
   `ite_eq_left_of_eq_true α c inst a b h` / `ite_eq_right_of_eq_false …` (resp.
   `dite_eq_left_of_eq_true` with `t (of_eq_true h)`, `dite_eq_right_of_eq_false` with
   `e (of_eq_false h)`, head-beta reduced). Extra arguments of a function-valued conditional are
   reattached with congrFun, as a simproc matched with extra arguments (Step.addExtraArgs,
   Types.lean:928-933). The caller revisits the result (`.visit`)."
  [st env lemma-index expr config]
  (let [[head all-args] (e/get-app-fn-args expr)]
    (when (and (e/const? head) (#{ite-name dite-name} (e/const-name head)) (>= (count all-args) 5))
      (let [[alpha c inst tb eb] all-args
            extra (drop 5 all-args)
            r (simp-expr* st env lemma-index c (update config :max-depth dec))
            c' (:expr r)
            ;; Result.getProof: `mkEqRefl r.expr` when the step was definitional
            h (or (:proof? r) (e/app* (e/const' eq-refl-name [(lvl/succ lvl/zero)]) (e/sort' lvl/zero) c'))
            levels (e/const-levels head)
            ite? (= ite-name (e/const-name head))
            ;; Lean 4.36 uses `ite_eq_left_of_eq_true` &c.; 4.33.1 (Core.lean:18-21) used
            ;; `ite_cond_eq_true` &c., stated identically (4.36 Init/SimpLemmas.lean:253-262
            ;; defines them by the new ones). The bundled Init tier has only the latter — use
            ;; the 4.36 name when the environment has it.
            present (fn [n] (let [n (name/from-string n)] (when (env/lookup env n) n)))
            lemma-const (fn [lean-name alias-name] (or (present lean-name) (present alias-name)))
            with-extra (fn [base]
                         (reduce (fn [res a]
                                   (let [res' (mk-congr-fun st res a)]
                                     (assoc res' :expr (head-beta (:expr res')))))
                                 base extra))
            ;; An environment without a proof constant the step needs (a dependency closure may
            ;; omit the helper theorems, or congrFun for extra arguments): select the branch only
            ;; when the Decidable instance evaluates to a decided value, which makes the step
            ;; definitional (no proof); otherwise no rewrite. The value is the constructor
            ;; isTrue/isFalse (Lean ≤ 4.35), or v4.36's structure `Decidable.intro b r` with
            ;; `b` true/false and `r : b.Reflects c` (Prelude.lean:1146-1171, dite :1319-1320).
            decided (fn []
                      (let [[ih iargs] (e/get-app-fn-args (instances-whnf st inst))
                            ci (when (e/const? ih) (env/lookup env (e/const-name ih)))]
                        ;; only an actual constructor of Decidable decides definitionally (an
                        ;; opaque constant of that name is stuck)
                        (when (and ci (env/ctor? ci) (= decidable-name (.inductName ^ConstantInfo ci)))
                          (condp = (e/const-name ih)
                            decidable-istrue-name [true (last iargs)]
                            decidable-isfalse-name [false (last iargs)]
                            decidable-intro-name
                            (when (= 3 (count iargs))
                              (let [b (instances-whnf st (nth iargs 1))]
                                (when (e/const? b)
                                  (condp = (e/const-name b)
                                    bool-true-name [true (nth iargs 2)]
                                    bool-false-name [false (nth iargs 2)]
                                    nil))))
                            nil))))
            definitional (fn []
                           (when-let [[v pf] (decided)]
                             (let [taken (if v tb eb)]
                               (with-extra (mk-result (if ite? taken (head-beta (e/app taken pf))))))))
            branch (fn [[lean-name alias-name] taken of-name]
                     (let [lemma (lemma-const lean-name alias-name)
                           of-const (present of-name)]
                       (if (and lemma (or ite? of-const) (or (empty? extra) (present "congrFun")))
                         (with-extra
                           (mk-result (if ite?
                                        taken
                                        (head-beta (e/app taken (e/app* (e/const' of-const []) c h))))
                                      (e/app* (e/const' lemma levels) alpha c inst tb eb h)))
                         (definitional))))]
        (cond
          (true-const? c')
          (branch (if ite? ["ite_eq_left_of_eq_true" "ite_cond_eq_true"]
                      ["dite_eq_left_of_eq_true" "dite_cond_eq_true"]) tb "of_eq_true")
          (false-const? c')
          (branch (if ite? ["ite_eq_right_of_eq_false" "ite_cond_eq_false"]
                      ["dite_eq_right_of_eq_false" "dite_cond_eq_false"]) eb "of_eq_false"))))))

(declare reduce-bin-pred try-hpow-reduce try-reduce-ctor-eq try-nat-eq-diff)

(defn- named-simprocs
  "The ported builtin simprocs, each run when registered in the current *simproc-phase*."
  [st env lemma-index expr config]
  (or (some-> (or (reduce-bin-pred st expr config)
                  (try-nat-literal-reduce st expr config)
                  (try-int-literal-reduce st expr config)
                  (try-hpow-reduce st expr config)
                  (when (simproc-enabled? config "Nat.reduceEqDiff")
                    (try-nat-eq-diff st expr))
                  (when (simproc-enabled? config "reduceCtorEq")
                    (try-reduce-ctor-eq st expr)))
              ;; these Lean simprocs return `.done` (their result is a value or True/False)
              (assoc :done? true))
      ;; reduceIte/reduceDIte return `.visit`: the selected branch is simplified next
      (let [head (e/get-app-fn expr)
            proc (when (e/const? head)
                   (condp = (e/const-name head) ite-name "reduceIte" dite-name "reduceDIte" nil))]
        (when (and proc env (simproc-enabled? config proc))
          (reduce-ite st env lemma-index expr config)))))

(defn- pre-simprocs
  "Lean preDefault's userPreSimprocs (Rewrite.lean:536-540): the simprocs registered pre —
   reduceIte/reduceDIte by default, and any `simp [↓ p]` added."
  [st env lemma-index expr config]
  (binding [*simproc-phase* :pre]
    (named-simprocs st env lemma-index expr config)))

(def ^:private nat-name (name/from-string "Nat"))
(def ^:private nat-succ-name (name/from-string "Nat.succ"))
(def ^:private nat-zero-name (name/from-string "Nat.zero"))
(def ^:private nat-noconfusion-name (name/from-string "Nat.noConfusion"))

(defn- nat-value
  "Concrete Nat value of a term built from literals / Nat.succ / Nat.zero, else nil."
  [st e]
  (with-inc-rec-depth 1 e
    (let [w (#'tc/cached-whnf st e)]
      (cond
        (e/lit-nat? w) (e/lit-nat-val w)
        :else (let [[h a] (e/get-app-fn-args w)]
                (cond
                  (and (e/const? h) (= (e/const-name h) nat-zero-name)) 0
                  (and (e/const? h) (= (e/const-name h) nat-succ-name) (= 1 (count a)))
                  (some-> (nat-value st (first a)) inc)
                  :else nil))))))

(defn- nat-pred-term
  "Predecessor TERM of a Nat term: Nat.succ X → X; literal k>0 → lit (k-1)."
  [st e]
  (let [w (#'tc/cached-whnf st e)
        [h a] (e/get-app-fn-args w)]
    (cond
      (and (e/const? h) (= (e/const-name h) nat-succ-name) (= 1 (count a))) (first a)
      (and (e/lit-nat? w) (pos? (e/lit-nat-val w))) (e/lit-nat (dec (e/lit-nat-val w)))
      :else nil)))

(defn- nat-ctor-clash-neg
  "`fun h : a = b => Nat.noConfusion h : ¬(a = b)` for Nat terms whose outer constructors are
   zero and succ (literals included): the kernel reduces Nat.noConfusionType on them to False."
  [a b]
  (let [eqp (e/app* (e/const' eq-name [(lvl/succ lvl/zero)]) (e/const' nat-name []) a b)]
    (e/lam "h" eqp (e/app* (e/const' nat-noconfusion-name [lvl/zero]) (e/const' false-name []) a b (e/bvar 0))
           :default)))

(defn- nat-ne-neg
  "Term of type `¬(a = b)` for distinct concrete Nat terms a, b, via recursive
   Nat.noConfusion: distinct outer (zero vs succ) closes directly; same outer (succ
   vs succ) peels one level — `noConfusion h (¬(a-1 = b-1))` — and recurses on the
   predecessors. The kernel reduces Nat.noConfusionType on literals, so this needs no
   decide lemmas (works in a minimal Init env). Returns nil if a,b aren't concrete/distinct."
  [st a b]
  (with-inc-rec-depth 1 a
    (let [va (nat-value st a) vb (nat-value st b)
          natT (e/const' nat-name [])
          eqp (e/app* (e/const' eq-name [(lvl/succ lvl/zero)]) natT a b)
          noconf (fn [& xs] (apply e/app* (e/const' nat-noconfusion-name [lvl/zero])
                                   (e/const' false-name []) a b xs))]
      (cond
        (or (nil? va) (nil? vb) (= va vb)) nil
        (or (zero? va) (zero? vb))                 ;; distinct outer ctor → direct
        (nat-ctor-clash-neg a b)
        :else                                       ;; both succ → peel + recurse
        (when-let [inner (nat-ne-neg st (nat-pred-term st a) (nat-pred-term st b))]
          (e/lam "h" eqp (e/app (noconf (e/bvar 0)) inner) :default))))))

(defn- nat-lit-ne-false-proof
  "Result proving `(a = b) = False` for distinct concrete Nat terms (literals or
   succ/zero forms). Faithful intent of Lean's Nat.reduceEqDiff, but proof-carrying
   via noConfusion so it is sound in a decide-lemma-free env. nil if not applicable."
  [st expr a b]
  (when-let [neg (nat-ne-neg st a b)]
    {:expr (e/const' false-name [])
     :proof? (e/app* (e/const' eq-false-name []) expr neg)
     :cache true}))

(defn- nat-type?
  [st alpha]
  (let [w (#'tc/cached-whnf st alpha)]
    (and (e/const? w) (= (e/const-name w) nat-name))))

(defn- mk-ctor-ne-false-proof
  "Lean BuiltinSimprocs/Core.lean reduceCtorEq: mkEqFalse' of mkNoConfusion for distinct
   constructors of `ind`. A Nat clash (zero vs succ) is closed by Nat.noConfusion; any other
   inductive by AppBuilder.mkNoConfusion's `noConfusion_of_Nat` over `ind.ctorIdx`, used only when
   the environment declares what that proof references (a dependency closure may not). nil
   otherwise."
  [st expr alpha ind]
  (let [env (:env st)
        has? #(some? (env/lookup env (if (string? %) (name/from-string %) %)))
        [_ [_ lhs rhs]] (e/get-app-fn-args expr)
        eq-false (fn [neg] (mk-result (e/const' false-name [])
                                      (e/app* (e/const' eq-false-name []) expr neg)))]
    (when (has? eq-false-name)
      (cond
        (and (= nat-name ind) (has? nat-noconfusion-name))
        (eq-false (nat-ctor-clash-neg lhs rhs))

        (every? has? ["False.elim" "noConfusion_of_Nat" (name/mk-str ind "ctorIdx")])
        (let [ctx (atom st)
              h (construction/local-decl ctx "h" expr)]
          (eq-false (construction/mk-lambda-fvars
                     ctx [h] (app-builder/mk-no-confusion ctx (e/const' false-name []) alpha lhs rhs h))))))))

(defn- try-nat-eq-diff
  "Lean's `Nat.reduceEqDiff` (BuiltinSimprocs/Nat.lean) for distinct concrete Nat values
   (literals / succ / zero): `(a = b) = False` via recursive noConfusion. Lean's reduceCtorEq
   leaves `1 = 2` alone."
  [st expr]
  (let [[head args] (e/get-app-fn-args expr)]
    (when (and (e/const? head) (= (e/const-name head) eq-name) (= 3 (count args))
               (nat-type? st (nth args 0)))
      (nat-lit-ne-false-proof st expr (nth args 1) (nth args 2)))))

(def ^:private standard-numeral-instances
  "The instances Lean's elaborator writes for numerals: `instOfNatNat n`, `@instOfNat n` (Int) and
   `Int.instNegInt`."
  {"Nat" #(e/app (e/const' (name/from-string "instOfNatNat") []) %)
   "Int" #(e/app (e/const' (name/from-string "instOfNat") []) %)
   "Neg" (e/const' (name/from-string "Int.instNegInt") [])})

(defn- standard-instance?
  "`inst` is the standard instance `std` (syntactically, or by kernel definitional equality)."
  [st inst std]
  (or (= inst std)
      (try (tc/is-def-eq st inst std) (catch Exception _ false))))

(defn- of-nat-value
  "Lean LitValues.getOfNatValue?: `n` when `x` is `@OfNat.ofNat T n inst` with a raw literal `n`
   and `T` headed by `type-name` — here also with `inst` the standard numeral instance. Lean
   v4.36.0 ignores the instance and reduceCtorEq then builds a proof its kernel rejects for an
   instance such as `OfNat Nat 1 := ⟨0⟩` (test/lean-parity/simp/q4_nonstandard_numeral.lean)."
  [st x type-name]
  (let [[f args] (e/get-app-fn-args (loop [x x] (if (e/mdata? x) (recur (e/mdata-expr x)) x)))]
    (when (and (e/const? f) (= "OfNat.ofNat" (name/->string (e/const-name f))) (= 3 (count args)))
      (let [[t n inst] args
            th (e/get-app-fn t)
            n (loop [n n] (if (e/mdata? n) (recur (e/mdata-expr n)) n))]
        (when (and (e/const? th) (= type-name (name/->string (e/const-name th))) (e/lit-nat? n)
                   (standard-instance? st inst ((standard-numeral-instances type-name) n)))
          (e/lit-nat-val n))))))

(defn- lit-to-ctor
  "Lean LitValues.litToCtor (:250): a Nat literal (raw or OfNat) as Nat.zero / Nat.succ (n-1), an
   Int literal (OfNat, or Neg.neg of one) as Int.ofNat n / Int.negSucc (-(n+1)); else `x`. A
   numeral counts only with the standard instances (of-nat-value)."
  [st x]
  (let [x' (loop [x x] (if (e/mdata? x) (recur (e/mdata-expr x)) x))
        nat-v (if (e/lit-nat? x') (e/lit-nat-val x') (of-nat-value st x' "Nat"))
        int-v (or (of-nat-value st x' "Int")
                  (let [[f args] (e/get-app-fn-args x')]
                    (when (and (e/const? f) (= "Neg.neg" (name/->string (e/const-name f))) (= 3 (count args))
                               (standard-instance? st (nth args 1) (standard-numeral-instances "Neg")))
                      (some-> (of-nat-value st (nth args 2) "Int") -'))))]
    (cond
      nat-v (if (zero? nat-v) (e/const' nat-zero-name []) (e/app (e/const' nat-succ-name []) (e/lit-nat (dec nat-v))))
      int-v (if (neg? int-v)
              (e/app (e/const' int-negsucc-name []) (e/lit-nat (- (inc int-v))))
              (e/app (e/const' int-ofnat-name []) (e/lit-nat int-v)))
      :else x)))

(defn- constructor-app
  "Lean CtorRecognizer.constructorApp? (:85): the constructor of `x` (after litToCtor) when it is
   applied to all its parameters and fields, else nil."
  [st x]
  (let [env (:env st)
        [f args] (e/get-app-fn-args (lit-to-ctor st x))
        ci (when (e/const? f) (env/lookup env (e/const-name f)))]
    (when (and ci (env/ctor? ci)
               (= (+ (.numParams ^ConstantInfo ci) (.numFields ^ConstantInfo ci)) (count args)))
      ci)))

(defn- constructor-app'
  "Lean CtorRecognizer.constructorApp'? (:100) under withReducibleAndInstances (Core.lean:88): a
   Nat offset `s + k` (k > 0, Meta isOffset?) is Nat.succ, a literal its constructor, and only
   otherwise is `x` weak-head reduced at reducible-and-instances transparency — an ordinary
   definition such as `def one : Nat := 1` stays folded, a reducible alias unfolds."
  [st x]
  (let [env (:env st)]
    (if-let [[_ k] (meta/nat-offset meta/empty-context x)]
      (when (pos? k) (env/lookup env nat-succ-name))
      (or (constructor-app st x)
          (constructor-app st (try (meta/whnf-at meta/empty-context st x :instances)
                                   (catch clojure.lang.ExceptionInfo _ x)))))))

(defn- try-reduce-ctor-eq
  "Lean 4's reduceCtorEq (BuiltinSimprocs/Core.lean:86-97): `a = b` with distinct constructors
   (constructor-app') is False, proved by noConfusion and eq_false. `false = true → False` is
   PROPOSITIONAL, not definitional, so a nil/rfl proof would be unsound. A Nat literal is its outer
   constructor (0 = 1 clashes, 1 = 2 does not: that is Nat.reduceEqDiff's)."
  [st expr]
  (let [[head args] (e/get-app-fn-args expr)]
    (when (and (e/const? head) (= (e/const-name head) eq-name) (= 3 (count args)))
      (let [[alpha lhs rhs] args]
        (when-let [lci (constructor-app' st lhs)]
          (when-let [rci (constructor-app' st rhs)]
            (when (not= (.name ^ConstantInfo lci) (.name ^ConstantInfo rci))
              (mk-ctor-ne-false-proof st expr alpha (.inductName ^ConstantInfo lci)))))))))

;; ============================================================
;; Match/recursor reduction simproc
;; ============================================================

;; ============================================================
;; Ground evaluation — Lean 4's sevalGround (Rewrite.lean:426-455)
;; ============================================================
;; For fully concrete expressions (no free vars), unfold step by step
;; using equation theorems: f.eq_1, f.eq_2, ...

(defn- find-eqn-theorems [env decl-name]
  (eqns/get-eqns-for? env decl-name))

(defn- try-ground-eval
  "Try to evaluate a ground term using equation theorems.
   Lean 4: sevalGround from Rewrite.lean.
   Only applies to fully concrete expressions (no fvars, no loose bvars).
   Tries each equation theorem in order; first match wins."
  [st env expr]
  ;; Guard: must be ground (no free variables)
  (when (and (not (e/has-fvar-flag expr))
             (not (e/has-loose-bvars? expr)))
    (let [head (e/get-app-fn expr)]
      (when (e/const? head)
        (let [decl-name (e/const-name head)]
          ;; Find equation theorems for this function
          (when-let [eqn-names (find-eqn-theorems env decl-name)]
            ;; Try each equation theorem in order (first match wins)
            (some (fn [eqn-name]
                    (when-let [^ConstantInfo ci (env/lookup env eqn-name)]
                      (let [lemma (first (extract-simp-lemma env ci 500))]
                        (when lemma
                          (when-let [subst (match-lemma st (:lhs-pattern lemma) expr
                                                        (:num-params lemma))]
                            (when (= (count subst) (:num-params lemma))
                              (let [rhs (apply-subst (:rhs lemma) subst (:num-params lemma))
                                    param-vals (mapv #(get subst %) (range (:num-params lemma)))
                                    inst-levels (infer-level-params st lemma subst)
                                    proof (reduce e/app
                                                  (e/const' eqn-name inst-levels)
                                                  (reverse param-vals))]
                                (mk-result rhs proof))))))))
                  eqn-names)))))))

(def ^:private hpow-name (name/from-string "HPow.hPow"))
(def ^:private hdiv-name (name/from-string "HDiv.hDiv"))

(defn- try-hpow-reduce
  "Reduce HPow.hPow and HDiv.hDiv on ground Nat literals.
   HPow.hPow args: [α β γ inst a b] → a^b
   HDiv.hDiv args: [α β γ inst a b] → a/b"
  [st expr config]
  (let [[head args] (e/get-app-fn-args expr)]
    (when (and (e/const? head) (= 6 (count args)))
      (let [hname (e/const-name head)
            a (get-nat-value? st (nth args 4))
            b (get-nat-value? st (nth args 5))]
        (when (and a b (= (first args) (e/const' nat-name [])))
          (cond
            (and (= hname hpow-name) (simproc-enabled? config "Nat.reducePow"))
            (mk-result (e/lit-nat (.pow (biginteger a) (int b))))
            (and (= hname hdiv-name) (simproc-enabled? config "Nat.reduceDiv"))
            (when (pos? b) (mk-result (e/lit-nat (quot a b))))
            :else nil))))))

(defn- try-simp-using-decide
  "Lean 4's simpUsingDecide (Rewrite.lean:275-290).
   For a proposition P (without free/bound variables, not already True/False):
   1. Synthesize a Decidable P instance
   2. Build @Decidable.decide P inst and WHNF it
   3. If it reduces to Bool.true  → return {P = True, proof: eq_true_of_decide P inst (Eq.refl true)}
   4. If it reduces to Bool.false → return {P = False, proof: eq_false_of_decide P inst (Eq.refl false)}
   5. Otherwise return nil"
  [st expr config]
  (when (and (:decide? config false)
             ;; Guard: skip if expr has free variables or bound variables
             (not (e/has-fvar-flag expr))
             (not (e/has-loose-bvars? expr))
             ;; Guard: expr must be a Prop (Lean 4: simpUsingDecide only for Props)
             (is-prop-type? st expr)
             ;; Guard: skip if eq_true_of_decide not in env (e.g., Init-only env)
             (env/lookup (:env st) eq-true-of-decide-name))
    ;; Guard: skip if already True or False
    (let [[head _] (e/get-app-fn-args expr)]
      (when-not (and (e/const? head)
                     (or (= (e/const-name head) true-name)
                         (= (e/const-name head) false-name)))
        (let [env (:env st)
              inst-index (if-let [idx (:inst-index config)]
                           (if (instance? clojure.lang.Delay idx) @idx idx)
                           (inst/index-for env))
              ;; Expose the reducible Ne/GT/GE aliases to the instance index,
              ;; as mkDecide's elaboration does in Lean (Meta/AppBuilder.lean).
              [phead pargs] (e/get-app-fn-args expr)
              pname (when (e/const? phead) (str (e/const-name phead)))
              instance-prop
              (cond
                (and (= "Ne" pname) (= 3 (count pargs)))
                (e/app (e/const' (name/from-string "Not") [])
                       (reduce e/app (e/const' eq-name (e/const-levels phead)) pargs))
                (and (#{"GT.gt" "GE.ge"} pname) (= 4 (count pargs)))
                (e/app* (e/const' (name/from-string (if (= pname "GT.gt") "LT.lt" "LE.le"))
                                  (e/const-levels phead))
                        (nth pargs 0) (nth pargs 1) (nth pargs 3) (nth pargs 2))
                :else expr)
              decidable-goal (e/app (e/const' decidable-name []) instance-prop)
              inst (inst/synthesize* st env inst-index decidable-goal 0)]
          (when inst
            (let [decide-term (e/app* (e/const' decidable-decide-name []) expr inst)
                  ;; Use the checker reducer's string-literal/structure iota
                  ;; support (kernel/type_checker.cpp, inductive_reduce_rec).
                  result (if-let [^ansatz.kernel.TypeChecker checker (tc/java-tc st)]
                           (.whnf (.getReducer checker) decide-term)
                           (#'tc/cached-whnf st decide-term))
                  u1 (lvl/succ lvl/zero)
                  bool-type (e/const' bool-name [])
                  bool-true-val (e/const' bool-true-name [])
                  bool-false-val (e/const' bool-false-name [])]
              (cond
                  ;; reduces to Bool.true → P = True
                (and (e/const? result) (= (e/const-name result) bool-true-name))
                (let [eq-refl-proof (e/app* (e/const' eq-refl-name [u1]) bool-type bool-true-val)
                      proof (e/app* (e/const' eq-true-of-decide-name []) expr inst eq-refl-proof)]
                  (mk-result (e/const' true-name []) proof))

                  ;; reduces to Bool.false → P = False
                (and (e/const? result) (= (e/const-name result) bool-false-name))
                (let [eq-refl-proof (e/app* (e/const' eq-refl-name [u1]) bool-type bool-false-val)
                      proof (e/app* (e/const' eq-false-of-decide-name []) expr inst eq-refl-proof)]
                  (mk-result (e/const' false-name []) proof))

                :else nil))))))))

(defn- get-char-value? [st expr]
  ;; Meta/LitValues.lean getCharValue?: Char.ofNat of a literal scalar.
  (let [[head args] (e/get-app-fn-args expr)]
    (when (and (e/const? head) (= "Char.ofNat" (str (e/const-name head)))
               (= 1 (count args)))
      (get-nat-value? st (first args)))))

(defn- reduce-bin-pred
  "BuiltinSimprocs/{Nat,Int,Char,String}.lean reduceBinPred.
   Util.lean evalPropStep uses a decide certificate independently of Config.decide."
  [st expr config]
  (let [[head args] (e/get-app-fn-args expr)
        carrier (when (and (seq args) (e/const? (first args)))
                  (str (e/const-name (first args))))
        reader (case carrier
                 "Nat" get-nat-value? "Int" get-int-value? "Char" get-char-value?
                 "String" (fn [_ x] (when (e/lit-str? x) (e/lit-str-val x)))
                 nil)
        op (when (e/const? head)
             (get {"LE.le" "LE" "LT.lt" "LT" "GT.gt" "GT" "GE.ge" "GE"
                   "Eq" "Eq" "Ne" "Ne" "BEq.beq" "BEq" "bne" "BNe"} (str (e/const-name head))))
        proc-name (when op
                    (if (= carrier "Nat")
                      (get {"LE" "Nat.reduceLeDiff" "LT" "Nat.reduceLT" "GT" "Nat.reduceGT"
                            "BEq" "Nat.reduceBEq" "BNe" "Nat.reduceBNe"} op)
                      (str carrier ".reduce" op)))
        arity (if (#{"Eq" "Ne"} op) 3 4)]
    (when (and reader proc-name (= arity (count args))
               (simproc-enabled? config proc-name)
               (some? (reader st (nth args (- arity 2))))
               (some? (reader st (nth args (dec arity)))))
      (if (#{"BEq" "BNe"} op)
        (let [result (if-let [^ansatz.kernel.TypeChecker checker (tc/java-tc st)]
                       (.whnf (.getReducer checker) expr)
                       (#'tc/cached-whnf st expr))]
          (when (and (e/const? result) (#{bool-true-name bool-false-name} (e/const-name result)))
            (mk-result result)))
        (try-simp-using-decide st expr (assoc config :decide? true))))))

(declare try-fold-bool-and)

(defn- try-reduce-proj-fn
  "Reduce a projection FUNCTION applied to a constructor: `Prod.fst α β (Prod.mk
   α β a b)` → `a` (Lean 4: reduceProjFn?). Needed because simp matches at
   `reducible` transparency, whose whnf does not unfold a projection function — so
   without this, projections inside e.g. a match discriminant never reduce. A
   projection function's value is `fun params… => structParam.idx` (body is an
   e/proj on a bound param); we whnf the corresponding struct arg and, if it is a
   constructor application, return the projected field. Definitional ⇒ nil proof."
  [st expr]
  (let [env (:env st)
        [head args] (e/get-app-fn-args expr)]
    (when (and (e/const? head) (seq args))
      (when-let [ci (env/lookup env (e/const-name head))]
        ;; a reducible (abbrev) DEFINITION; a proof-field projection is a theorem (Lean's
        ;; unfoldDefinition? excludes theorems)
        (when-let [v (and (env/def? ci) (= 0 (.hints ^ConstantInfo ci)) (.getValue ^ConstantInfo ci))]
          (loop [body v np 0]
            (cond
              (e/lam? body) (recur (e/lam-body body) (inc np))
              (and (e/proj? body) (e/bvar? (e/proj-struct body)) (= (count args) np))
              (let [j (e/bvar-idx (e/proj-struct body))
                    struct-arg (nth args (- np 1 j))
                    ;; whnf the struct WITHOUT delta: we reduce projections of an
                    ;; EXPLICIT constructor (data, e.g. `Prod.mk x head`), but do NOT
                    ;; unfold a named typeclass instance (`instLTNat`, `instAddNat`)
                    ;; to reduce its method projection — that collapses `LT.lt→Nat.lt`,
                    ;; `Add.add→Nat.add`, `OfNat.ofNat→lit` etc., which strips the
                    ;; typeclass forms that downstream decision procedures (omega) match
                    ;; on and exposes a buggy `Nat.lt` equation lemma (malformed `1`).
                    sw (simp-whnf-core st struct-arg)
                    [sh sargs] (e/get-app-fn-args sw)]
                (when (e/const? sh)
                  (when-let [cci (env/lookup env (e/const-name sh))]
                    (when (.isCtor ^ConstantInfo cci)
                      ;; compare before adding, so a huge index cannot overflow (Reducer.projField)
                      (let [i (long (e/proj-idx body))
                            np (.numParams ^ConstantInfo cci)]
                        (when (and (<= 0 i) (< i (- (count sargs) np)))
                          (mk-result (nth sargs (+ np i)))))))))
              :else nil)))))))

(def ^:private match-unfold-whitelist
  "Lean 4.33.1 Meta/WHNF.lean:canUnfoldAtMatcher exceptions admitted after
   ordinary permission fails, including numeric fields marked irreducible."
  #{"OfNat.ofNat" "NatCast.natCast" "Zero.zero" "One.one"
    "decEq" "Nat.decEq" "Char.ofNat" "Char.ofNatAux" "String.decEq" "List.hasDecEq" "Fin.ofNat"
    "UInt8.ofNat" "UInt8.decEq" "UInt16.ofNat" "UInt16.decEq" "UInt32.ofNat" "UInt32.decEq"
    "UInt64.ofNat" "UInt64.decEq" "HMod.hMod" "Mod.mod"})

(defn- can-unfold-at-matcher?
  "Lean `canUnfoldAtMatcher` at instances transparency (Meta/WHNF.lean): reducible
   constants and instanceReducible definitions (Lean 4.33.1), and Lean's fixed list. Deviation: the
   @[match_pattern] attribute is not exported, so those definitions are not included."
  [env const-name]
  (let [ci (env/lookup env const-name)]
    (boolean
     (and ci
          (or (meta/can-unfold-default? env const-name :instances)
              ;; WHNF.lean:unfoldProjInst? unfolds a class field at default
              ;; transparency, then reduces its instance at instances transparency.
              ;; This matcher probe uses the reducer's raw projection path; its
              ;; nested instance still uses this predicate, and a stuck probe is discarded.
              (and (:from-class? (meta/projection-fn-info env const-name))
                   (meta/can-unfold-default? env const-name :default))
              (contains? match-unfold-whitelist (name/->string const-name)))))))

(defn- max-fvar-id
  "Largest free-variable id in the local context and in `expr` (0 if none)."
  [lctx expr]
  (loop [pending [expr] seen #{} m (reduce max 0 (filter number? (keys lctx)))]
    (if-let [x (peek pending)]
      (let [pending (pop pending)]
        (if (contains? seen x)
          (recur pending seen m)
          (let [seen (conj seen x)]
            (case (e/tag x)
              :fvar (recur pending seen (max m (long (e/fvar-id x))))
              :app (recur (conj pending (e/app-fn x) (e/app-arg x)) seen m)
              :lam (recur (conj pending (e/lam-type x) (e/lam-body x)) seen m)
              :forall (recur (conj pending (e/forall-type x) (e/forall-body x)) seen m)
              :let (recur (conj pending (e/let-type x) (e/let-value x) (e/let-body x)) seen m)
              :mdata (recur (conj pending (e/mdata-expr x)) seen m)
              :proj (recur (conj pending (e/proj-struct x)) seen m)
              (recur pending seen m)))))
      m)))

(defn- unfold-nested-dite
  "Lean 4.33.1 Meta/WHNF.lean unfoldNestedDIte: Core.transform replaces
   dite constants only in the matcher value, before caller arguments are inserted."
  [env value]
  (let [cache (java.util.IdentityHashMap.)
        dite (name/from-string "dite")]
    (letfn [(visit [x]
              (or (.get cache x)
                  (with-inc-rec-depth 1 x
                    (let [r (if (and (e/const? x) (= dite (e/const-name x)))
                              (let [^ConstantInfo ci (env/lookup! env dite)]
                                (e/instantiate-level-params (.value ci)
                                                            (zipmap (vec (.levelParams ci)) (e/const-levels x))))
                              (case (e/tag x)
                                :app (let [[h args] (e/get-app-fn-args x)]
                                       (apply e/app* (visit h) (map visit args)))
                                :lam (e/lam (e/lam-name x) (visit (e/lam-type x))
                                            (visit (e/lam-body x)) (e/lam-info x))
                                :forall (e/forall' (e/forall-name x) (visit (e/forall-type x))
                                                   (visit (e/forall-body x)) (e/forall-info x))
                                :let (e/update-let x (visit (e/let-type x))
                                                   (visit (e/let-value x)) (visit (e/let-body x)))
                                :mdata (e/mdata (e/mdata-data x) (visit (e/mdata-expr x)))
                                :proj (e/proj (e/proj-type-name x) (e/proj-idx x) (visit (e/proj-struct x)))
                                x))
                          r (if (= r x) x r)]
                      (.put cache x r)
                      r))))]
      (visit value))))

(defn- ctor-head
  "The constructor at the head of `x` (a Nat literal as Nat.zero/Nat.succ), or nil."
  [env x]
  (cond
    (e/lit-nat? x) (if (zero? (e/lit-nat-val x)) "Nat.zero" "Nat.succ")
    :else (let [h (e/get-app-fn x)
                ci (when (e/const? h) (env/lookup env (e/const-name h)))]
            (when (and ci (.isCtor ^ConstantInfo ci)) (name/->string (e/const-name h))))))

(defn- discr-cannot-match?
  "Whether the matcher-equation pattern `pat` certainly fails to unify with the discriminant
   `actual` at reducible transparency, as Lean's isDefEq decides it: `pat` is a constructor of a
   type without structure eta, and `actual`, reduced without delta, is a different constructor,
   a local, or an application of a constant that cannot unfold at reducible transparency (and is
   no matcher). A cheap filter in front of tryTheorem?; anything else goes to isDefEq."
  [st env pat actual]
  (when-let [pc (ctor-head env pat)]
    (let [ind (.inductName ^ConstantInfo (env/lookup! env (name/from-string pc)))
          ^ConstantInfo ici (env/lookup! env ind)
          structure-like? (and (= 1 (count (.ctors ici))) (zero? (.numIndices ici)))]
      (when-not structure-like?
        (let [w (red/whnf-no-delta env actual (:lctx st))
              ac (ctor-head env w)
              h (e/get-app-fn w)]
          (cond
            ac (not= ac pc)
            (e/fvar? h) (nil? (:value (red/lctx-lookup (:lctx st) (e/fvar-id h))))
            (e/const? h) (let [n (e/const-name h)]
                           (and (not (meta/can-unfold-default? env n :reducible))
                                (nil? (matcher-info/get-matcher-info-core? env (name/->string n)))
                                (not (.endsWith ^String (name/->string n) ".casesOn"))
                                (not (.endsWith ^String (name/->string n) ".rec"))))
            :else false))))))

(defn- try-match-eqn
  "Lean simpMatchCore's `tryTheorem?` with the matcher equation `eq-ci` (alternative `i`):
   `∀ params motive fields alts, guards → m params motive pats alts = rhs`. Lean's isDefEq of the
   equation's LHS with the application compares their arguments (one head constant): params,
   motive and alternatives are the application's own, the patterns are unified with the
   discriminants (fields become metavariables), and the overlap hypotheses are discharged
   (synthesizeArgs). Arguments beyond the alternatives are applied with congrFun
   (tryTheoremWithExtraArgs)."
  [st env lemma-index expr config ^ConstantInfo eq-ci info i]
  (let [[head args] (e/get-app-fn-args expr)
        args (vec args)
        np (:num-params info) nd (:num-discrs info) na (count (:alts info))
        arity (+ np 1 nd na)]
    (when (>= (count args) arity)
      (let [params (subvec args 0 np)
            discrs (subvec args (inc np) (+ np 1 nd))
            alts (subvec args (+ np 1 nd) arity)
            extra (subvec args arity)
            {:keys [num-fields unit-thunk]} (nth (:alts info) i)
            nf (if unit-thunk 0 num-fields)
            inst (fn [t xs] (reduce (fn [t x] (e/instantiate1 (e/forall-body t) x)) t xs))
            ty (e/instantiate-level-params (.type eq-ci) (zipmap (vec (.levelParams eq-ci)) (e/const-levels head)))
            ty (inst ty (conj params (nth args np)))
            mctx (atom (meta/inc-depth meta/empty-context))
            id-base (inc (reduce max 9000000 (meta/collect-expr-mvars expr)))
            [fields _] (forall-meta-telescope mctx (:lctx st) id-base ty nf)
            ty (inst (inst ty fields) alts)
            n-guards (loop [t ty n 0] (if (e/forall? t) (recur (e/forall-body t) (inc n)) n))
            [guards gbis] (forall-meta-telescope mctx (:lctx st) (+ id-base nf) ty n-guards)
            concl (inst ty guards)
            [_ [_ lhs rhs]] (e/get-app-fn-args concl)
            pats (subvec (vec (e/get-app-args lhs)) (inc np) (+ np 1 nd))]
        (when-not (some true? (map #(discr-cannot-match? st env %1 %2) pats discrs))
          (when-let [matched (reduce (fn [ctx [p d]]
                                       (when ctx (binding [meta/*transparency* :reducible]
                                                   (meta/is-def-eq ctx st p d))))
                                     @mctx (map vector pats discrs))]
            (reset! mctx matched)
            (when (synthesize-args mctx st env lemma-index config guards gbis)
              (let [proof (meta/zonk-expr @mctx (apply e/app* (e/const' (.name eq-ci) (e/const-levels head))
                                                       (concat params [(nth args np)] fields alts guards)))
                    rhs (meta/zonk-expr @mctx rhs)]
                (when-not (or (meta/has-assignable-mvar? @mctx proof) (meta/has-assignable-mvar? @mctx rhs))
                  (let [[rf ra] (e/get-app-fn-args rhs)
                        rhs (if (and (e/lam? rf) (seq ra)) (reduce (fn [f a] (if (e/lam? f) (e/instantiate1 (e/lam-body f) a) (e/app f a))) rf ra) rhs)]
                    (reduce (fn [r a] (mk-congr-fun st r a)) (mk-result rhs proof) extra)))))))))))

(defn- simp-match-core
  "Lean Simp/Rewrite.lean simpMatchCore: rewrite the matcher application `expr` with the first
   of its equations (Match.getEquationsFor's eqnNames, in order) that applies."
  [st env lemma-index expr config]
  (let [head (e/get-app-fn expr)]
    (when (and env (e/const? head))
      (when-let [{:keys [eqn-names info]} (get (env/get-extension env :match-eqns {})
                                               (name/->string (e/const-name head)))]
        (some (fn [[i eqn]]
                (when-let [ci (env/lookup env (name/from-string eqn))]
                  (try-match-eqn st env lemma-index expr config ci info i)))
              (map-indexed vector eqn-names))))))

(defn- try-reduce-matcher
  "Lean `Meta.reduceMatcher?` (Meta/WHNF.lean): reduce a matcher application whose
   discriminants select an alternative. The matcher is applied to its parameter, motive and
   discriminant prefix (sizes from MatcherInfo) and to fresh locals in place of the
   alternatives. Its instantiated value first passes through unfoldNestedDIte, then
   whnfMatcher limits delta steps to canUnfoldAtMatcher, so ordinary definitions inside
   discriminants stay folded. If the head is the local of alternative i, the result is that
   alternative applied to the local's arguments (the constructor fields, or `Unit.unit` for
   a thunk) and to any arguments beyond the alternatives. Definitional, so no proof."
  [st expr]
  (let [env (:env st)
        [head args] (e/get-app-fn-args expr)]
    (when (e/const? head)
      (when-let [info (matcher-info/get-matcher-info-core? env (name/->string (e/const-name head)))]
        (let [args (vec args)
              prefix (+ (:num-params info) 1 (:num-discrs info))
              nalts (matcher-info/num-alts info)]
          (when (and (pos? nalts) (>= (count args) (+ prefix nalts)))
            (let [base (inc (max-fvar-id (:lctx st) expr))
                  ^ConstantInfo ci (env/lookup! env (e/const-name head))
                  value (e/instantiate-level-params (.value ci)
                                                    (zipmap (vec (.levelParams ci)) (e/const-levels head)))
                  value (unfold-nested-dite env value)
                  probe (apply e/app* value (into (subvec args 0 prefix)
                                                  (map #(e/fvar (+ base %)) (range nalts))))
                  reduced (red/whnf env probe (:lctx st)
                                    {:can-unfold? #(can-unfold-at-matcher? env %)
                                     :infer-fn #(tc/infer-type st %)})
                  [rhead rargs] (when reduced (e/get-app-fn-args reduced))]
              (when (and rhead (e/fvar? rhead)
                         (<= base (e/fvar-id rhead) (+ base nalts -1)))
                (let [i (- (e/fvar-id rhead) base)
                      alt (nth args (+ prefix i))
                      result (reduce (fn [f a] (if (e/lam? f) (e/instantiate1 (e/lam-body f) a) (e/app f a)))
                                     alt
                                     (concat rargs (subvec args (+ prefix nalts))))]
                  (mk-result result))))))))))

(defn- try-simproc
  "Try built-in simplification procedures, then user-registered simprocs.
   Lean 4: postDefault pipeline order:
   1. rewritePost (handled separately)
   2. userPostSimprocs (via config/*simprocs*)
   3. simpGround — equation theorem unfolding for ground terms
   4. simpArith (we have omega externally)
   5. simpUsingDecide — decide on ground decidable propositions"
  [st expr config & {:keys [env lemma-index]}]
  (or (try-reduce-proj-fn st expr)
      (binding [*simproc-phase* :post]
        (named-simprocs st env lemma-index expr config))
      ;; Bool.rec → Bool.and folding inside (Eq Bool (Bool.rec ...) Bool.true).
      ;; Folds the inner Bool.rec to Bool.and so Bool.and_eq_true can match.
      ;; Only fires in this specific context — standalone Bool.rec is handled
      ;; by simpMatch for discriminant simplification.
      (let [[eq-head eq-args] (e/get-app-fn-args expr)]
        (when (and (e/const? eq-head) (= (e/const-name eq-head) eq-name) (= 3 (count eq-args))
                   (e/const? (nth eq-args 0)) (= (name/->string (e/const-name (nth eq-args 0))) "Bool")
                   (e/const? (nth eq-args 2)) (= (name/->string (e/const-name (nth eq-args 2))) "Bool.true"))
          (when-let [folded (try-fold-bool-and st (nth eq-args 1))]
            ;; Rebuild the Eq with the folded inner expression
            (mk-result (e/app* eq-head (nth eq-args 0) (:expr folded) (nth eq-args 2))))))
      ;; simpMatch (Lean 4: Simp/Rewrite.lean): Handle stuck Bool.rec
      (let [[head args] (e/get-app-fn-args expr)]
        (when (and (e/const? head)
                   (= (name/->string (e/const-name head)) "Bool.rec")
                   (= 4 (count args)))
          (let [motive (nth args 0) fc (nth args 1) tc (nth args 2) discr (nth args 3)
                bool-type (e/const' (name/from-string "Bool") [])
                bool-false (e/const' (name/from-string "Bool.false") [])
                bool-true (e/const' (name/from-string "Bool.true") [])
                constant-motive? (let [m (#'tc/cached-whnf st motive)]
                                   (and (e/lam? m) (not (e/has-loose-bvars? (e/lam-body m)))))]
            (or
             ;; Raw Bool.rec is our match encoding. Lean Simp/Rewrite.lean
             ;; simpMatchCore uses equation proofs; equal branches are not def-eq
             ;; to a stuck recursor. Prove this equation by Bool induction.
             (when (and constant-motive? (reducible-defeq? st fc tc))
               (let [alpha (tc/infer-type st fc)
                     u (get-sort-level st alpha)
                     rec-b (e/app* head (e/lift motive 1 0) (e/lift fc 1 0)
                                   (e/lift tc 1 0) (e/bvar 0))
                     eq-motive (e/lam "b" bool-type
                                      (e/app* (e/const' eq-name [u])
                                              (e/lift alpha 1 0) rec-b (e/lift fc 1 0)) :default)
                     refl (e/app* (e/const' eq-refl-name [u]) alpha fc)
                     h (e/app* (e/const' (name/from-string "Bool.rec") [lvl/zero])
                               eq-motive refl refl discr)]
                 (mk-result fc h)))
             ;; Strategy 2: simpMatch — simplify discriminant with full simp.
             ;; Lean Simp/Rewrite.lean simpMatchDiscrs? applies full simp to the
             ;; discriminant even though CongrArgKind marks it :fixed. If the
             ;; discriminant reduces to true/false, the Bool.rec reduces.
             (when (and constant-motive? env lemma-index)
               (let [d-result (simp-expr* st env lemma-index discr
                                          (assoc config
                                                 :max-depth (min 10 (:max-depth config))
                                                 :cache (atom {})
                                                 :max-steps (atom 0)))
                     dw (instances-whnf st (:expr d-result))
                     ;; Lean simpMatchDiscrs? uses congruence; discriminant
                     ;; rewriting may itself need a propositional equality proof.
                     r (when (not= discr (:expr d-result))
                         (mk-congr-arg st (e/app* head motive fc tc) d-result discr (:expr d-result)))]
                 (when r
                   (let [result (cond
                                  (= dw bool-true) tc
                                  (= dw bool-false) fc
                                  :else (:expr r))]
                     (assoc r :expr result)))))
             ;; Strategy 3: Bool.rec identity — Bool.rec (fun _ => Bool) false true b = b
             ;; Lean 4: simpMatch recognizes when the recursor is the identity.
             ;; Proof: Bool.rec (fun b => Eq Bool (Bool.rec ... b) b) rfl rfl discr
             (when (and (reducible-defeq? st fc bool-false)
                        (reducible-defeq? st tc bool-true))
               (let [rec-level (first (e/const-levels head))
                     ;; The motive for the proof:
                     ;; fun b => Eq Bool (Bool.rec (fun _ => Bool) false true b) b
                     eq-motive (e/lam "b" bool-type
                                      (e/app* (e/const' (name/from-string "Eq") [(lvl/succ lvl/zero)])
                                              bool-type
                                              (e/app* (e/const' (name/from-string "Bool.rec") [rec-level])
                                                      motive fc tc (e/bvar 0))
                                              (e/bvar 0))
                                      :default)
                     ;; rfl : false = false and rfl : true = true
                     rfl-false (e/app* (e/const' eq-refl-name [(lvl/succ lvl/zero)])
                                       bool-type bool-false)
                     rfl-true (e/app* (e/const' eq-refl-name [(lvl/succ lvl/zero)])
                                      bool-type bool-true)
                     ;; Bool.rec eq-motive rfl-false rfl-true discr
                     proof (e/app* (e/const' (name/from-string "Bool.rec") [lvl/zero])
                                   eq-motive rfl-false rfl-true discr)]
                 (mk-result discr proof)))))))
      ;; reduceRecMatcher? — matcher applied to a constructor discriminant reduces
      ;; to the selected branch (one controlled iota step, no branch over-reduction).
      (try-reduce-matcher st expr)
      ;; General matcher auxiliary (`*.match_N`): simplify its discriminant args so
      ;; projections / redexes inside a scrutinee reduce (Lean 4: simpMatchDiscrs?,
      ;; Simp/Rewrite.lean). e.g. `List.filter.match_1 (p (Prod.fst (Prod.mk x h))) …`
      ;; → `… (p x) …`. We commit only DEFINITIONAL changes (the sub-simp returned a
      ;; nil/rfl proof), so rebuilding the matcher with the reduced discriminant is
      ;; sound without an explicit congruence proof. Non-lambda args are the
      ;; discriminants; motive/alternatives are lambdas and are left to congruence.
      (when (and env lemma-index)
        (let [[head args] (e/get-app-fn-args expr)]
          (when (and (e/const? head) (>= (count args) 2)
                     (re-find #"\.match_\d+$" (name/->string (e/const-name head))))
            (let [dconf (assoc config :max-depth (min 8 (or (:max-depth config) 8))
                               :cache (atom {}) :max-steps (atom 0))
                  ;; Simp each non-lambda arg (the discriminants); motive/alternatives are lambdas → rfl.
                  ;; Keep the FULL result (it may carry a propositional proof, e.g. a `beq … = false`
                  ;; rewrite using a hypothesis), not just the def-eq cases.
                  results (mapv (fn [arg]
                                  (if (e/lam? arg)
                                    (mk-result arg)
                                    (or (simp-expr* st env lemma-index arg dconf)
                                        (mk-result arg))))
                                args)
                  changed? (some (fn [[a r]] (not (identical? (:expr r) a)))
                                 (map vector args results))]
              (when changed?
                ;; If every discriminant change is DEFINITIONAL (nil proof) we can rebuild the matcher
                ;; with no proof (cheap path, also lets reduceRecMatcher? reduce when a discriminant
                ;; became a constructor by reduction). If a change carries a PROOF, build the
                ;; app-congruence faithfully — Lean's generic congruence over the matcher application
                ;; simplifies the discriminants WITH a proof (our CongrArgKind marks them :fixed, so the
                ;; normal congruence skips them, hence we do it here), after which reduceRecMatcher? iota-
                ;; reduces on the next pass. Fold mk-congr over the args; verify the proof type-checks
                ;; (congrArg is ill-typed for a dependent motive), else fall back to the def-eq commit.
                ;; def-eq-only commit: keep the simplified expr ONLY for discriminants whose change was
                ;; definitional (nil proof); revert propositional changes to the original arg (committing
                ;; a propositional change with a nil/rfl proof would be unsound).
                (let [deq-only (mk-result (apply e/app* head
                                                 (mapv (fn [a r] (if (nil? (:proof? r)) (:expr r) a))
                                                       args results)))]
                  (if-not (some (fn [r] (some? (:proof? r))) results)
                    deq-only
                    (let [folded
                          (try
                            (first (reduce (fn [[facc orig-f] [orig-arg r]]
                                             [(mk-congr st facc r orig-f orig-arg)
                                              (e/app orig-f orig-arg)])
                                           [(mk-result head) head]
                                           (map vector args results)))
                            (catch clojure.lang.ExceptionInfo ex
                              (if (= :type-error (:kind (ex-data ex)))
                                nil
                                (throw ex))))
                          ok (and (:proof? folded)
                                  (try
                                    (let [pt (safe-infer st (:proof? folded))
                                          ptw (safe-whnf st pt)
                                          [h as] (e/get-app-fn-args ptw)]
                                      (and h (e/const? h) (= (e/const-name h) eq-name) (= 3 (count as))
                                           (tc/is-def-eq st (nth as 1) expr)))
                                    (catch clojure.lang.ExceptionInfo ex
                                      (if (= :type-error (:kind (ex-data ex)))
                                        false
                                        (throw ex)))))]
                      (if ok folded deq-only)))))))))
      ;; Lean Simp/Rewrite.lean simpMatchCore: try the matcher's equations `m.eq_i` in order
      ;; (withReducible tryTheorem?); an overlapping alternative's equation carries its overlap
      ;; hypotheses, which the discharger proves. Only equations already in the env (realized
      ;; with the definition or by `split`) are tried.
      (simp-match-core st env lemma-index expr config)
      (when (:ground? config) (try-ground-eval st (:env st) expr))
      (try-simp-using-decide st expr config)
      ;; User-registered simprocs: dynamic var + persistent registry
      (some (fn [sp]
              (try (sp st expr)
                   (catch clojure.lang.ExceptionInfo ex
                     (if (and (= :tactic-error (:kind (ex-data ex)))
                              (not (:limit (ex-data ex)))
                              (not (:proof-construction (ex-data ex)))) nil (throw ex)))))
            (when (get config :simprocs? true)
              (concat config/*simprocs*
                      (deref @(requiring-resolve 'ansatz.core/simproc-registry)))))))

;; ============================================================
;; Reduction
;; ============================================================

(defn- try-fold-bool-and
  "Fold Bool.rec false b a back to Bool.and a b.
   This is needed because equation theorems produce Bool.rec (WHNF-expanded)
   but simp lemmas like Bool.and_eq_true expect Bool.and (pre-WHNF).
   The fold is a def-eq (Bool.and unfolds to Bool.rec), so proof? = nil.
   Lean 4 handles this implicitly since disc tree uses whnfR on keys."
  [st expr]
  (let [[head args] (e/get-app-fn-args expr)]
    (when (and (e/const? head)
               (= (name/->string (e/const-name head)) "Bool.rec")
               (= 4 (count args)))
      (let [motive (nth args 0) fc (nth args 1) tc (nth args 2) discr (nth args 3)]
        ;; Check pattern: Bool.rec (fun _ => Bool) false b a → Bool.and a b
        (when (and (e/lam? motive)
                   (let [mt (e/lam-type motive) mb (e/lam-body motive)]
                     (and (e/const? mt) (= (name/->string (e/const-name mt)) "Bool")
                          (e/const? mb) (= (name/->string (e/const-name mb)) "Bool")))
                   (e/const? fc)
                   (= (name/->string (e/const-name fc)) "Bool.false"))
          ;; Fold: Bool.rec false tc discr → Bool.and discr tc
          (let [bool-and (e/const' (name/from-string "Bool.and") [])]
            (when (env/lookup (:env st) (name/from-string "Bool.and"))
              (mk-result (e/app* bool-and discr tc)))))))))

(defn- try-reduce-fvar [st expr]
  (when (e/fvar? expr)
    (let [id (e/fvar-id expr)
          decl (red/lctx-lookup (:lctx st) id)]
      (when decl (when-let [v (:value decl)] v)))))

(defn- smart-unfolding-reduce
  "Lean 4.33.1 Meta/WHNF.lean smartUnfoldingReduce?: reduce every `sunfoldMatch` matcher of a
   smart-unfolding body; an alternative marked `sunfoldMatchAlt` ends the walk. nil when a
   marked matcher is stuck. Binders are entered only around a marked matcher."
  [st x]
  (letfn [(enter [st nm type body k]
            (let [id (inc (max-fvar-id (:lctx st) body))
                  st' (update st :lctx red/lctx-add-local id (str nm) type)]
              (when-let [r (k st' (e/instantiate1 body (e/fvar id)))]
                (e/abstract1 r id))))
          (go [st x]
              (if-not (sunfold/contains-smart-unfolding-match? x)
                x
                (case (e/tag x)
                  :let (when-let [v (go st (e/let-value x))]
                         (when-let [b (enter st (e/let-name x) (e/let-type x) (e/let-body x) go)]
                           (e/update-let x (e/let-type x) v b)))
                  :lam (when-let [b (enter st (e/lam-name x) (e/lam-type x) (e/lam-body x) go)]
                         (e/lam (e/lam-name x) (e/lam-type x) b (e/lam-info x)))
                  :app (when-let [f (go st (e/app-fn x))]
                         (when-let [a (go st (e/app-arg x))]
                           (e/app f a)))
                  :proj (when-let [s (go st (e/proj-struct x))]
                          (e/proj (e/proj-type-name x) (e/proj-idx x) s))
                  :mdata (if-let [m (sunfold/smart-unfolding-match? x)]
                           (go-match st m)
                           (when-let [b (go st (e/mdata-expr x))]
                             (e/mdata (e/mdata-data x) b)))
                  x)))
          (go-match [st m]
            (when-let [{reduced :expr} (try-reduce-matcher st m)]
              (or (sunfold/smart-unfolding-match-alt? reduced)
                  (go st reduced))))]
    (go st x)))

(defn- smart-unfold
  "Lean 4.33.1 Meta/WHNF.lean unfoldDefinition? with smart unfolding: delta-beta `f args` to
   `f._sunfold`, reduce its marked matchers, then require the structural argument to reduce
   to a constructor (lean4#1081). nil when `f` has no annotated `_sunfold` here — exported
   declarations do not carry the body and its annotations."
  [st env expr]
  (let [[head args] (e/get-app-fn-args expr)
        ^ConstantInfo aux (env/lookup env (sunfold/smart-unfolding-name (e/const-name head)))
        value (when (and aux (.isDef aux)) (.value aux))]
    (when (and value (sunfold/contains-smart-unfolding-match? value)
               (= (count (.levelParams aux)) (count (e/const-levels head))))
      (let [value (if (seq (e/const-levels head))
                    (e/instantiate-level-params value (zipmap (vec (.levelParams aux)) (e/const-levels head)))
                    value)
            applied (reduce (fn [f a] (if (e/lam? f) (e/instantiate1 (e/lam-body f) a) (e/app f a)))
                            value args)]
        (when-let [r (smart-unfolding-reduce st applied)]
          (let [pos (sunfold/structural-rec-arg-pos env (e/const-name head))]
            (cond
              (nil? pos) r
              (>= pos (count args)) nil
              :else
              (let [w (red/whnf-no-delta env (nth args pos) (:lctx st))
                    h (e/get-app-fn w)
                    ci (when (e/const? h) (env/lookup env (e/const-name h)))]
                (when (or (e/lit-nat? w) (and ci (.isCtor ^ConstantInfo ci)))
                  r)))))))))

(defn- try-unfold
  "Unfold an explicit definition, or a matcher with a known constructor
   discriminant. The latter is Lean's matcher equation reduction path."
  [st env to-unfold expr]
  (let [head (e/get-app-fn expr)]
    (when (e/const? head)
      (let [hname (e/const-name head)
            ^String hstr (name/->string hname)
            info (matcher-info/get-matcher-info-core? env hstr)
            args (e/get-app-args expr)
            matcher-ready?
            (when (and info
                       (>= (count args) (+ (:num-params info) 1
                                           (:num-discrs info) (count (:alts info)))))
              (some (fn [discr]
                      (let [w (red/whnf-no-delta env discr (:lctx st))
                            h (e/get-app-fn w)
                            ci (when (e/const? h) (env/lookup env (e/const-name h)))]
                        (or (e/lit-nat? w) (and ci (.isCtor ^ConstantInfo ci)))))
                    (subvec (vec args) (inc (:num-params info))
                            (+ 1 (:num-params info) (:num-discrs info)))))]
        ;; WHNF.lean unfoldDefinition? uses the annotated smart-unfolding body,
        ;; never the raw recursive implementation. Definitions elaborated here carry
        ;; `f._sunfold` (Structural/SmartUnfolding.lean); the kernel export does not
        ;; retain that body/annotations yet, so for exported ones only their admitted
        ;; equations are usable.
        (if (and (rec-ext/is-recursive-definition env hname)
                 (rec-ext/has-smart-unfolding-decl env hname))
          (when (contains? to-unfold hstr)
            (smart-unfold st env expr))
          (when (or (contains? to-unfold hstr) matcher-ready?
                    (.endsWith hstr ".casesOn"))
            (when-let [^ConstantInfo ci (env/lookup env hname)]
              ;; definitions only: theorems are opaque to unfolding (lean4#12973 —
              ;; Meta.unfoldDefinition?/getUnfoldableConst? no longer look through them)
              (when (.isDef ci)
                (when-let [value (.value ci)]
                  (when (or matcher-ready? (.endsWith hstr ".casesOn")
                            (<= (loop [v value n 0]
                                  (if (e/lam? v) (recur (e/lam-body v) (inc n)) n))
                                (count args)))
                    (let [levels (e/const-levels head)
                          lparams (vec (.levelParams ci))
                          level-subst (into {} (map vector lparams
                                                    (concat levels (repeat lvl/zero))))
                          body (if (seq level-subst)
                                 (e/instantiate-level-params value level-subst)
                                 value)
                          args (e/get-app-args expr)]
                      (reduce e/app body args))))))))))))

(defn- reduce-step
  "Try reduction without delta unfolding.
   Following Lean 4's reduceStep which operates at 'reducible' transparency:
   beta, iota (recursor on constructor), projection, let expansion, fvar-let.
   `fun x => f x` is left as it is (the discrimination tree keys it modulo eta). Does NOT unfold named definitions — that's handled by try-unfold and lemmas.
   This prevents aggressive instance chain unfolding (e.g., HAdd → instHAdd → Nat.add → brecOn)."
  [st expr]
  ;; No eta here: Lean's reduceStep leaves function eta to the discrimination tree
  ;; (Main.lean:222 "TODO: eta reduction"); contracting `fun x => F x` early made rules
  ;; indexed under the lambda unreachable.
  (or (when-let [expanded (try-reduce-fvar st expr)] (mk-result expanded))
      (let [reduced (simp-whnf-core st expr)]
        (when-not (= reduced expr) (mk-result reduced)))))

;; ============================================================
;; dsimp — definitional simplification (Lean 4's dsimpImpl)
;; ============================================================
;; Lean 4: dsimp is a SEPARATE traversal from simp. It uses transformWithCache
;; with dpre/dpost hooks that only do:
;; 1. Structural reductions (beta, iota, proj, let, zeta, eta) via dsimpReduce
;; 2. rfl-theorem rewrites (theorems whose proof IS definitional equality)
;; NO rewrite lemmas, NO simprocs, NO discharge, NO CongrArgKind computation.
;; Propagates transitively: same restricted processing for ALL sub-expressions
;; including lambda bodies. This prevents type annotation corruption.
;;
;; Used for: :fixed args in CongrArgKind, lambda binder types (lambdaTelescopeDSimp).

(defn- dsimp-expr
  "Definitional simplification; the legacy fourth argument is ignored."
  [env lctx expr _max-depth]
  ;; Lean Simp/Main.lean dsimpImpl / Meta/Transform.lean transformWithCache:
  ;; cache hits precede guarded visits. Cache identity preserves DAG sharing;
  ;; it is local to this traversal's environment and local context.
  (let [cache (java.util.IdentityHashMap.)
        st (tc/attach-lctx (tc/mk-tc-state env) lctx)
        _ (swap! (:next-id st) max (max-fvar-id lctx expr))]
    (letfn [(visit-binder [st expr]
              ;; Lean Meta/Transform.lean visitLambda/visitForall: inference and
              ;; structure eta require opened binders in the local context.
              (let [lam? (e/lam? expr)
                    domain (if lam? (e/lam-type expr) (e/forall-type expr))
                    body (if lam? (e/lam-body expr) (e/forall-body expr))
                    nm (if lam? (e/lam-name expr) (e/forall-name expr))
                    info (if lam? (e/lam-info expr) (e/forall-info expr))
                    domain' (visit st domain)
                    id (swap! (:next-id st) inc)
                    st' (assoc st :lctx (red/lctx-add-local (:lctx st) id nm domain'))
                    body' (e/abstract1 (visit st' (e/instantiate1 body (e/fvar id))) id)]
                (if (and (= domain domain') (= body body')) expr
                    ((if lam? e/lam e/forall') nm domain' body' info))))
            (visit [st expr]
              (if-let [hit (.get cache expr)]
                hit
                (with-inc-rec-depth 1 expr
                  (if-not (instance? ansatz.kernel.Expr expr)
                    expr
                    (let [original expr
                          reduced (simp-whnf-core st expr)
                          expr (if (= reduced expr) expr reduced)
                          result
                          (case (e/tag expr)
                            :app (let [f (visit st (e/app-fn expr))
                                       a (visit st (e/app-arg expr))
                                       rebuilt (if (and (identical? f (e/app-fn expr))
                                                        (identical? a (e/app-arg expr)))
                                                 expr (e/app f a))
                                       reduced (simp-whnf-core st rebuilt)]
                                   ;; Lean's dsimpReduce also fires a matcher iota
                                   ;; step on a constructor discriminant. Keep the
                                   ;; selected branch opaque until selection, as simp's
                                   ;; reduceRecMatcher? does, then visit that branch.
                                   (if-let [step (try-reduce-matcher st reduced)]
                                     (visit st (:expr step))
                                     reduced))
                            (:lam :forall) (visit-binder st expr)
                            :let (visit st (e/instantiate1 (e/let-body expr) (e/let-value expr)))
                            :proj (let [v (visit st (e/proj-struct expr))]
                                    (if (identical? v (e/proj-struct expr)) expr
                                        (simp-whnf-core st
                                                        (e/proj (e/proj-type-name expr)
                                                                (e/proj-idx expr) v))))
                            :mdata (visit st (e/mdata-expr expr))
                            expr)]
                      (.put cache original result)
                      result)))))]
      (visit st expr))))

;; ============================================================
;; Simplification engine — Lean 4's simpLoop
;; ============================================================

(defn- is-proof-term?
  "Check if an expression is a proof (inhabits a Prop).
   Lean 4: isProof e checks that type(e) : Prop, i.e., type(type(e)) = Sort 0.
   NOT the same as 'is a proposition' — Eq Nat 1 0 is a Prop (type), not a proof."
  [st expr]
  (let [ty (tc/infer-type st expr)        ;; type of expr
        ty-sort (tc/infer-type st ty)      ;; type of type (should be Sort u)
        tw (#'tc/cached-whnf st ty-sort)]
      ;; expr is a proof iff its type's type is Prop (Sort 0)
      ;; i.e., type(expr) : Prop means expr IS a proof
    (and (e/sort? tw) (= (e/sort-level tw) lvl/zero))))

(defn- is-prop-type?
  "Check if a type lives in Prop."
  [st ty]
  (let [s (tc/infer-type st ty) sw (#'tc/cached-whnf st s)]
    (and (e/sort? sw) (= (e/sort-level sw) lvl/zero))))

;; ============================================================
;; @[congr] theorem support
;; ============================================================
;; Lean 4: trySimpCongrTheorem? in Types.lean
;; A congr theorem for function f has the form:
;;   ∀ (a₁ a₂ : α) ... (h₁ : a₁ = a₁') ..., f a₁ ... = f a₁' ...
;; The key insight: hypotheses h_i allow simplifying individual args
;; independently, even when they have dependencies between them.

(def ^:private known-congr-theorems
  "Known @[congr] theorems indexed by head function name.
   Lean 4 gets these from the @[congr] attribute."
  {"ite" "ite_congr"
   "dite" "dite_congr"
   "And" "and_congr"})

(defn- try-congr-theorem
  "Try to apply a @[congr] theorem to an application.
   Returns a SimpResult or nil.
   Following Lean 4's trySimpCongrTheorem? (Types.lean:585-634)."
  [st env lemma-index expr config]
  (let [[head args] (e/get-app-fn-args expr)]
    (when (e/const? head)
      (let [hname (name/->string (e/const-name head))
            congr-name (get known-congr-theorems hname)]
        (when congr-name
          ;; Look up the congr theorem
          (when-let [^ConstantInfo ci (env/lookup env (name/from-string congr-name))]
            ;; For now, try to use the congr theorem as a rewrite rule
            ;; The full implementation would:
            ;; 1. Match the theorem's LHS with expr
            ;; 2. For each hypothesis position, recursively simp the argument
            ;; 3. Discharge remaining obligations
            ;; For now, delegate to the rewrite engine which handles this
            ;; via the standard lemma matching pipeline
            (let [lemma (first (extract-simp-lemma env ci 5000))]
              (when lemma
                (let [candidates [lemma]
                      subst (match-lemma st (:lhs-pattern lemma) expr (:num-params lemma))]
                  (when (and subst (= (count subst) (:num-params lemma)))
                    (let [rhs (apply-subst (:rhs lemma) subst (:num-params lemma))
                          param-vals (mapv #(get subst %) (range (:num-params lemma)))
                          inst-levels (infer-level-params st lemma subst)
                          proof (cond
                                  (:proof-term lemma)
                                  (reduce e/app (:proof-term lemma) (reverse param-vals))
                                  (:hyp-fvar-id lemma)
                                  (reduce e/app (e/fvar (:hyp-fvar-id lemma)) (reverse param-vals))
                                  :else (reduce e/app
                                                (e/const' (:name lemma) inst-levels)
                                                (reverse param-vals)))]
                      (mk-result rhs proof))))))))))))

;; ============================================================
;; FunInfo + CongrArgKind — Lean 4's congruence argument classification
;; ============================================================
;; Determines which app arguments get full simp vs dsimp-only.
;; Lean 4: CongrTheorems.lean + FunInfo.lean

(defn- collect-bvar-deps
  "Collect de Bruijn indices of free bvars in expr that refer to params
   (bvars with index >= depth). Returns a set of param indices."
  [expr depth]
  (let [result (volatile! #{})]
    (letfn [(walk [e d]
              (with-inc-rec-depth 1 e
                (case (e/tag e)
                  :bvar (when (>= (e/bvar-idx e) d)
                          (vswap! result conj (- (e/bvar-idx e) d)))
                  :app (do (walk (e/app-fn e) d) (walk (e/app-arg e) d))
                  :lam (do (walk (e/lam-type e) d) (walk (e/lam-body e) (inc d)))
                  :forall (do (walk (e/forall-type e) d) (walk (e/forall-body e) (inc d)))
                  :let (do (walk (e/let-type e) d) (walk (e/let-value e) d) (walk (e/let-body e) (inc d)))
                  :proj (walk (e/proj-struct e) d)
                  :mdata (walk (e/mdata-expr e) d)
                  nil)))]
      (walk expr depth))
    @result))

;; Per-env cache to avoid stale entries across environments
(def ^:private fun-info-cache (atom {}))
(def ^:private fun-info-cache-env (atom nil))

(defn capture-caches
  "Capture the immutable function-information cache and its exact Env identity."
  []
  {:env @fun-info-cache-env :entries @fun-info-cache})

(defn validate-caches! [snapshot]
  (when-not (and (map? snapshot) (= #{:env :entries} (set (keys snapshot)))
                 (or (nil? (:env snapshot)) (instance? ansatz.kernel.Env (:env snapshot)))
                 (map? (:entries snapshot)))
    (throw (ex-info "Invalid simp function-information cache snapshot" {})))
  snapshot)

(defn restore-caches! [snapshot]
  (validate-caches! snapshot)
  (reset! fun-info-cache (:entries snapshot))
  (reset! fun-info-cache-env (:env snapshot))
  snapshot)

(defn- get-fun-info
  "Compute FunInfo for a function applied to nargs arguments.
   Returns {:param-infos [{:binder-info :back-deps :has-fwd-deps :is-prop :is-instance} ...]
            :result-deps #{...}}
   Lean 4: getFunInfoAux (FunInfo.lean)."
  [st env fn-expr nargs]
  (let [cache-key [(when (e/const? fn-expr) (e/const-name fn-expr)) nargs]]
    ;; Invalidate cache if env changed
    (when-not (identical? env @fun-info-cache-env)
      (reset! fun-info-cache {})
      (reset! fun-info-cache-env env))
    (or (get @fun-info-cache cache-key)
        (let [fn-type (safe-infer st fn-expr)]
          (when fn-type
            (let [;; Walk forall telescope up to nargs
                  info
                  (loop [ty fn-type i 0 params [] xs [] local-st st]
                    (if (or (>= i nargs) (not (e/forall? ty)))
                      ;; Done — compute result-deps from remaining type
                      ;; Convert raw bvar indices to param indices:
                      ;; at depth i (nargs stripped), bvar k → param (i-1-k)
                      (let [result-deps-raw (collect-bvar-deps ty 0)
                            result-deps (into #{} (keep (fn [bv]
                                                          (let [p (- i 1 bv)]
                                                            (when (>= p 0) p))))
                                              result-deps-raw)
                            ;; Update has-fwd-deps: param j has fwd-deps if any later
                            ;; param's back-deps contains j, or result-deps contains j
                            params (reduce
                                    (fn [ps j]
                                      (let [has-fwd (or (contains? result-deps j)
                                                        (some (fn [p]
                                                                (contains? (:back-deps p) j))
                                                              (subvec ps (inc j))))]
                                        (if has-fwd
                                          (assoc-in ps [j :has-fwd-deps] true)
                                          ps)))
                                    params
                                    (range (count params)))]
                        {:param-infos params :result-deps result-deps})
                      ;; Process param i
                      (let [param-type (e/forall-type ty)
                            binfo (e/forall-info ty)
                            ;; back-deps: which earlier params does this type reference?
                            ;; In the telescope at depth i, bvar k (k < i) refers to param (i-1-k)
                            raw-deps (collect-bvar-deps param-type 0)
                            back-deps (into #{} (keep (fn [bv] (let [p (- i 1 bv)]
                                                                 (when (>= p 0) p))))
                                            raw-deps)
                            ;; Lean Meta/FunInfo.lean getFunInfoAux opens the telescope.
                            opened-type (e/instantiate param-type xs)
                            xid (swap! (:next-id st) inc)
                            is-prop (let [s (tc/infer-type local-st opened-type)
                                          sw (#'tc/cached-whnf local-st s)]
                                      (and (e/sort? sw) (= (e/sort-level sw) lvl/zero)))
                            is-inst (= binfo :inst-implicit)]
                        (recur (e/forall-body ty) (inc i)
                               (conj params {:binder-info binfo
                                             :back-deps back-deps
                                             :has-fwd-deps false  ;; computed in post-pass
                                             :is-prop is-prop
                                             :is-instance is-inst})
                               (conj xs (e/fvar xid))
                               (update local-st :lctx assoc xid {:type opened-type})))))]
              (swap! fun-info-cache assoc cache-key info)
              info))))))

(defn- get-congr-simp-kinds
  "Compute CongrArgKind for each argument of a function application.
   Returns a vector of :eq, :fixed, or :cast.
   Lean 4: getCongrSimpKinds + fixKindsForDependencies (CongrTheorems.lean)."
  [fun-info]
  (let [{:keys [param-infos result-deps]} fun-info
        n (count param-infos)
        ;; Phase 1: initial classification
        kinds (mapv (fn [i]
                      (let [pi (nth param-infos i)]
                        (cond
                          (contains? result-deps i) :fixed  ;; result depends on this
                          (:is-prop pi)             :cast   ;; Prop → auto-transport
                          (:is-instance pi)         :fixed  ;; instance → fixed
                          :else                     :eq)))  ;; full simp
                    (range n))
        ;; Phase 2: fixKindsForDependencies
        ;; If param j (j > i) has back-dep on i AND kinds[j] is :eq or :fixed,
        ;; then i must be :fixed (can't rewrite something a later :eq depends on)
        kinds (reduce (fn [ks i]
                        (if (= (nth ks i) :fixed)
                          ks  ;; already fixed
                          (let [needs-fix (some (fn [j]
                                                  (and (contains? (:back-deps (nth param-infos j)) i)
                                                       (#{:eq :fixed} (nth ks j))))
                                                (range (inc i) n))]
                            (if needs-fix
                              (assoc ks i :fixed)
                              ks))))
                      kinds
                      (range n))]
    kinds))

(declare unfold-dsimp)

(defn- simp-proj
  "Lean Meta/Tactic/Simp/Main.lean simpProj, v4.33.1: transport a projection
   equality with Eq.ndrec; dependent fields permit only dsimp."
  [st env lemma-index expr config]
  (let [struct (e/proj-struct expr)
        struct-type (tc/infer-type st struct)
        fid (swap! (:next-id st) inc)
        fv (e/fvar fid)
        st' (update st :lctx red/lctx-add-local fid "s" struct-type)
        projected (e/proj (e/proj-type-name expr) (e/proj-idx expr) fv)
        field-type (tc/infer-type st' projected)]
    (if (not= field-type (e/abstract1 field-type fid))
      (mk-result (if (:unfold-theorem config)
                   (e/proj (e/proj-type-name expr) (e/proj-idx expr)
                           (unfold-dsimp st env lemma-index struct config))
                   (dsimp-expr env (:lctx st) expr (:max-depth config))))
      (let [v (get-sort-level st' field-type)
            motive (e/lam "s" struct-type
                          (e/abstract1 (e/app* (e/const' eq-name [v])
                                               field-type expr projected) fid) :default)
            _ (tc/infer-type st motive)
            r (simp-expr* st env lemma-index struct (update config :max-depth dec))
            result (e/proj (e/proj-type-name expr) (e/proj-idx expr) (:expr r))]
        (if-let [h (:proof? r)]
          (mk-result result
                     (e/app* (e/const' (name/from-string "Eq.ndrec")
                                       [lvl/zero (get-sort-level st struct-type)])
                             struct-type struct motive
                             (e/app* (e/const' eq-refl-name [v]) field-type expr)
                             (:expr r) h))
          (mk-result result))))))

(defn- simp-subterms
  "Simplify subterms (congruence step).
   Dispatches by expression type, builds proper congruence proofs."
  [st env lemma-index expr config]
  (let [max-depth (:max-depth config)]
    (case (e/tag expr)
        ;; Application — Lean 4: simpApp → congr → trySimpCongrTheorem? → congrDefault
      :app (let [;; First try @[congr] theorem (Lean 4: trySimpCongrTheorem?)
                 congr-result (try-congr-theorem st env lemma-index expr config)]
             (if congr-result
               congr-result
                 ;; Pre-descent simpMatch for Bool.rec: simplify discriminant with
                 ;; full simp BEFORE CongrArgKind marks it :fixed.
                 ;; Lean 4: simpMatch (SimpMatch.lean) handles recursors specially.
               (let [app-fn-full (e/get-app-fn expr)
                     app-args-full (e/get-app-args expr)]
                 (or
                     ;; Bool.rec with constant motive: override discriminant to :eq.
                     ;; When motive body doesn't reference its bound variable (e.g.,
                     ;; fun _ : Bool => Bool), the result type doesn't depend on the
                     ;; discriminant, so congrArg works and full simp is safe.
                     ;; Lean 4 handles this via auto-generated congr theorems; we
                     ;; detect the non-dependent case at runtime.
                  nil  ;; fall through to generic descent with override below

                 ;; Default: simplify fn and arg separately, build congruence proof.
                 ;; Lean 4: simpAppUsingCongr — use CongrArgKind to determine
                 ;; which args get full simp (:eq) vs dsimp-only (:fixed/:cast).
                  (let [orig-f (e/app-fn expr) orig-a (e/app-arg expr)
                        f-result (simp-expr* st env lemma-index orig-f (update config :max-depth dec))
                       ;; Determine if this arg position should be :fixed (dsimp only)
                       ;; Compute from the full application's head function + arg count
                        app-fn (e/get-app-fn expr)
                        app-args (e/get-app-args expr)
                        arg-idx (dec (count app-args))
                        fun-info (when (and (e/const? app-fn) (pos? (count app-args)))
                                   (get-fun-info st env app-fn (count app-args)))
                        kinds (when fun-info (get-congr-simp-kinds fun-info))
                        raw-kind (if (and kinds (< arg-idx (count kinds)))
                                   (nth kinds arg-idx)
                                  ;; No info available — use safe heuristic:
                                  ;; if arg's type is Sort u (u > 0), it's a type → :fixed
                                   (let [at (safe-infer st orig-a)
                                         atw (when at (safe-whnf st at))]
                                     (if (and atw (e/sort? atw)
                                              (not= (e/sort-level atw) lvl/zero))
                                       :fixed :eq)))
                        fn-type (safe-whnf st (safe-infer st orig-f))
                        dependent-arg? (and (e/forall? fn-type)
                                            (e/has-loose-bvars? (e/forall-body fn-type) 0))
                       ;; Override :fixed → :eq for recursor discriminants with constant motive.
                       ;; When the motive doesn't depend on its bound variable (e.g.,
                       ;; Bool.rec (fun _ => Bool) ...), the result type is non-dependent,
                       ;; so congrArg works and full simp on the discriminant is safe.
                       ;; Lean 4 handles this via auto-generated congr theorems.
                        arg-kind (cond
                                  ;; Lean's congruence analysis marks arguments fixed when
                                  ;; the result type depends on them. Ordinary congrArg
                                  ;; cannot transport the codomain across such a rewrite.
                                   dependent-arg? :fixed
                                  ;; Override 1: recursor discriminant with constant motive → :eq
                                   (and (= raw-kind :fixed)
                                        (e/const? app-fn)
                                        (let [n (name/->string (e/const-name app-fn))]
                                          (or (= n "Bool.rec") (= n "List.rec")
                                              (.endsWith ^String n ".rec")
                                              (.endsWith ^String n ".casesOn")))
                                        (= arg-idx (dec (count app-args)))
                                        (let [motive (first app-args)]
                                          (and (e/lam? motive)
                                               (not (e/has-loose-bvars? (e/lam-body motive) 0)))))
                                   :eq
                                  ;; Override 2: indexed family arg containing stuck Bool.rec → :eq
                                  ;; Without this, hypothesis lemmas can't reduce Bool.rec inside indices.
                                  ;; Lean 4 grind handles this via E-graph, not simp CongrArgKind.
                                   (and (= raw-kind :fixed)
                                        (let [found (atom false)
                                              seen (java.util.IdentityHashMap.)]
                                          (letfn [(scan [e]
                                                    (with-inc-rec-depth 1 e
                                                      (when-not (or @found (.containsKey seen e))
                                                        (.put seen e true)
                                                        (let [[h a] (e/get-app-fn-args e)]
                                                          (when (and (e/const? h)
                                                                     (= "Bool.rec" (name/->string (e/const-name h))))
                                                            (reset! found true)))
                                                        (when (e/app? e)
                                                          (scan (e/app-fn e))
                                                          (scan (e/app-arg e))))))]
                                            (scan orig-a))
                                          @found))
                                   :eq
                                   :else raw-kind)
                        a-result (if (= arg-kind :eq)
                                  ;; :eq — full simp (with rewrite lemmas + simprocs)
                                   (simp-expr* st env lemma-index orig-a (update config :max-depth dec))
                                  ;; :fixed/:cast — dsimp only (Lean 4's dsimpImpl).
                                  ;; Separate traversal: structural reductions only,
                                  ;; propagates transitively through all sub-expressions
                                  ;; including lambda bodies. No rewrite lemmas.
                                   (let [reduced (if (:unfold-theorem config)
                                                   (unfold-dsimp st env lemma-index orig-a config)
                                                   (dsimp-expr env (:lctx st) orig-a (:max-depth config)))]
                                     (if (= reduced orig-a)
                                       (mk-result orig-a)
                                       (mk-result reduced))))]
                    (if (and (identical? (:expr f-result) orig-f)
                             (identical? (:expr a-result) orig-a))
                      (mk-result expr)
                      ;; A propositional rewrite in a dependent argument can make
                      ;; ordinary congrArg/congrFun ill typed. Lean's congruence
                      ;; traversal keeps such arguments fixed; discard this
                      ;; speculative rewrite when our constructor cannot type it.
                      (try
                        (mk-congr st f-result a-result orig-f orig-a)
                        (catch clojure.lang.ExceptionInfo ex
                          (if (= :type-error (:kind (ex-data ex)))
                            (mk-result expr)
                            (throw ex))))))))))

        ;; Lambda — Lean 4: simpLambda (Main.lean:328) via lambdaTelescopeDSimp.
        ;; CRITICAL: open the binder with a FRESH FVAR before simplifying the body
        ;; (Lean: `withLocalDecl n c (← dsimp d) fun x => ... b.instantiate1 x`). Simp-ing
        ;; the CLOSED body (loose bvar 0, no lctx binding) corrupts de-Bruijn indices in
        ;; sub-congruence abstractions — e.g. a free type var inside the body gets
        ;; mis-abstracted, yielding ill-typed congrArg proofs. After simp, re-abstract:
        ;;   eNew = mkLambdaFVars [x] r.expr ;  proof = mkFunExt (mkLambdaFVars [x] h)
        ;; (Lean: Result.addLambdas, Types.lean:916).
      :lam (let [lam-type (e/lam-type expr)
                 lam-body (e/lam-body expr)
                 lam-nm (e/lam-name expr)
                 lam-bi (e/lam-info expr)
                   ;; dsimp the binder type (Lean: lambdaTelescopeDSimp dsimps `d`)
                 alpha (let [reduced (if (:unfold-theorem config)
                                       (unfold-dsimp st env lemma-index lam-type config)
                                       (dsimp-expr env (:lctx st) lam-type (:max-depth config)))]
                         (if (= reduced lam-type) lam-type reduced))
                   ;; OPEN the binder with a fresh fvar; simp the opened body in proper lctx
                 xid (swap! (:next-id st) inc)
                 xf (e/fvar xid)
                 st' (update st :lctx assoc xid {:name lam-nm :type alpha})
                 body-x (e/instantiate1 lam-body xf)
                 b-r (simp-expr* st' env lemma-index body-x (update config :max-depth dec))]
             (if (and (identical? alpha lam-type)
                      (identical? (:expr b-r) body-x))
               (mk-result expr)
                 ;; Re-abstract: new lambda over the fresh fvar (mkLambdaFVars [x] expr).
               (let [new-body (e/abstract1 (:expr b-r) xid)
                     new-lam (e/lam lam-nm alpha new-body lam-bi)]
                 (if (nil? (:proof? b-r))
                     ;; Body change is definitional — no proof needed
                   (mk-result new-lam)
                     ;; funext.{u,v} α β f g (λx. proof x) : f = g
                     ;; β : α → Sort v is the (possibly DEPENDENT) result family,
                     ;; f = old lambda, g = new lambda. h = mkLambdaFVars [x] (proof x).
                   (let [u (get-sort-level st alpha)
                         beta-body (safe-infer st' body-x)           ; type of (f x)
                         v (if beta-body (get-sort-level st' beta-body) lvl/zero)
                         beta (e/lam lam-nm alpha
                                     (e/abstract1 (or beta-body (e/sort' v)) xid) :default)
                             ;; h = λx:α. proof(x), proof abstracted over the fresh fvar
                         proof-lam (e/lam lam-nm alpha (e/abstract1 (:proof? b-r) xid) :default)]
                     {:expr new-lam
                      :proof? (e/app* (e/const' funext-name [u v])
                                      alpha beta expr new-lam proof-lam)
                      :cache true})))))

        ;; Forall/arrow — Lean 4's simpForall/simpArrow
        ;; Per-binder contextual: add h:P as a simp lemma when simplifying Q
      :forall
      (let [is-arrow (not (e/has-loose-bvars? (e/forall-body expr) 0))
            orig-p (e/forall-type expr)
            orig-q (e/forall-body expr)]
        (if is-arrow
            ;; Arrow: P → Q
          (let [p-result (simp-expr* st env lemma-index orig-p (update config :max-depth dec))
                contextual? (and (:contextual? config)
                                 (is-prop-type? st orig-p) (is-prop-type? st orig-q))
                ;; Lean Simp/Main.lean simpArrow: withLocalDeclD + withNewLemmas.
                ;; The premise has an actual proof variable, scoped over the
                ;; consequent's proof with implies_congr_ctx (never a fake lemma).
                xid (when contextual? (swap! (:next-id st) inc))
                decl (when contextual? {:tag :local :id xid :name (name/binder "h") :type (:expr p-result)})
                st' (if contextual? (update st :lctx assoc xid decl) st)
                q-index (if contextual?
                          (reduce (fn [idx lemma]
                                    (dt/trie-insert idx (dt/eager-keys st' env lemma) lemma))
                                  lemma-index (make-hyp-lemmas st' {xid decl}))
                          lemma-index)
                q-result (simp-expr* st' env q-index orig-q
                                     (cond-> (update config :max-depth dec)
                                       contextual? (assoc :cache (atom {}))))]
            (if (and contextual? (:proof? q-result))
              (let [p (:expr p-result)
                    q (:expr q-result)
                    hq (e/lam "h" p (e/abstract1 (:proof? q-result) xid) :default)
                    hp (or (:proof? p-result)
                           (e/app* (e/const' eq-refl-name [(lvl/succ lvl/zero)])
                                   (e/sort' lvl/zero) orig-p))
                    dependent? (not= q (e/abstract1 q xid))
                    q' (e/abstract1 q xid)]
                (if dependent?
                  (mk-result (e/forall' "h" p q' :default)
                             (e/app* (e/const' (name/from-string "implies_dep_congr_ctx") [])
                                     orig-p p orig-q hp (e/lam "h" p q' :default) hq))
                  (mk-result (e/arrow p q)
                             (e/app* (e/const' (name/from-string "implies_congr_ctx") [])
                                     orig-p p orig-q q hp hq))))
              ;; Lean 4.33.1 Simp/Main.lean simpArrow uses mkImpCongr for
              ;; function types as well as implications, at arbitrary universes.
              (mk-imp-congr st expr p-result q-result)))
            ;; Lean Simp/Main.lean simpForall: open the binder before
            ;; inferring/simplifying its body, then reabstract with forall_congr.
          (if-not (is-prop-type? st expr)
            ;; Lean simpForall: a dependent non-Prop Pi admits only dsimp.
            (if (:unfold-theorem config)
              (let [domain (unfold-dsimp st env lemma-index orig-p config)
                    xid (swap! (:next-id st) inc)
                    xf (e/fvar xid)
                    st' (update st :lctx assoc xid {:tag :local :id xid
                                                    :name (e/forall-name expr) :type domain})
                    body (e/instantiate1 orig-q xf)
                    body' (unfold-dsimp st' env lemma-index body (assoc config :cache (atom {})))]
                (mk-result (e/forall' (e/forall-name expr) domain (e/abstract1 body' xid)
                                      (e/forall-info expr))))
              (mk-result (dsimp-expr env (:lctx st) expr (:max-depth config))))
            (or
             ;; Lean simpForall: a Prop domain that simp rewrites goes through
             ;; forall_prop_domain_congr (Main.lean:369-402)
             (when (and (not (:unfold-theorem config)) (is-prop-type? st orig-p)
                        (env/lookup env forall-prop-domain-congr-name))
               (let [rd (simp-expr* st env lemma-index orig-p (update config :max-depth dec))]
                 (when-let [h1 (:proof? rd)]
                   (let [p1 orig-p
                         p2 (:expr rd)
                         nm (e/forall-name expr)
                         info (e/forall-info expr)
                         prop (e/sort' lvl/zero)
                         xid (swap! (:next-id st) inc)
                         st' (update st :lctx assoc xid {:tag :local :id xid :name nm :type p2})
                         a-substr (e/app* (e/const' (name/from-string "Eq.substr") [(lvl/succ lvl/zero)])
                                          prop (e/lam "x" prop (e/bvar 0) :default) p2 p1 h1 (e/fvar xid))
                         body (e/instantiate1 orig-q a-substr)
                         rb (simp-expr* st' env lemma-index body (assoc config :cache (atom {})))
                         hb (or (:proof? rb)
                                (e/app* (e/const' eq-refl-name [(lvl/succ lvl/zero)]) prop (:expr rb)))
                         q2-body (e/abstract1 (:expr rb) xid)]
                     (mk-result (e/forall' nm p2 q2-body info)
                                (e/app* (e/const' forall-prop-domain-congr-name [])
                                        p1 p2 (e/lam nm p1 orig-q info) (e/lam nm p2 q2-body info)
                                        h1 (e/lam nm p2 (e/abstract1 hb xid) info)))))))
             (let [domain (if (:unfold-theorem config)
                            (unfold-dsimp st env lemma-index orig-p config)
                            (dsimp-expr env (:lctx st) orig-p (:max-depth config)))
                   xid (swap! (:next-id st) inc)
                   xf (e/fvar xid)
                   st' (update st :lctx assoc xid {:tag :local :id xid
                                                   :name (e/forall-name expr) :type domain})
                   body (e/instantiate1 orig-q xf)
                   rb (simp-expr* st' env lemma-index body (assoc config :cache (atom {})))
                   new-body (e/abstract1 (:expr rb) xid)
                   result (e/forall' (e/forall-name expr) domain new-body (e/forall-info expr))]
               (if-let [h (:proof? rb)]
                 (let [u (get-sort-level st domain)
                       p (e/lam (e/forall-name expr) domain orig-q (e/forall-info expr))
                       q (e/lam (e/forall-name expr) domain new-body (e/forall-info expr))
                       h (e/lam (e/forall-name expr) domain (e/abstract1 h xid) (e/forall-info expr))]
                   (mk-result result
                              (e/app* (e/const' (name/from-string "forall_congr") [u]) domain p q h)))
                 (if (= result expr) (mk-result expr) (mk-result result))))))))

        ;; Let — zeta reduce
      :let (if (:unfold-theorem config)
             (let [f (e/lam (e/let-name expr) (e/let-type expr) (e/let-body expr) :default)
                   v (e/let-value expr)
                   rf (simp-expr* st env lemma-index f config)
                   rv (simp-expr* st env lemma-index v config)
                   r (mk-congr st rf rv f v)
                   f' (:expr rf)]
               (assoc r :expr (e/update-let expr (e/lam-type f')
                                            (:expr rv) (e/lam-body f'))))
             (let [expanded (e/instantiate1 (e/let-body expr) (e/let-value expr))]
               (simp-expr* st env lemma-index expanded config)))

      :proj (simp-proj st env lemma-index expr config)

        ;; Mdata — unwrap
      :mdata (simp-expr* st env lemma-index (e/mdata-expr expr) config)

        ;; Atoms
      (mk-result expr))))

(def ^:dynamic *simp-trace*
  "When bound to an atom, simp-expr* logs each theorem rewrite as
   {:phase :pre|:post :origin \"↓ ← name\" :before :after} (rewrite?), plus the
   Bool-corruption diagnostic entries {:depth :before :after :n-candidates :matching-lemmas}."
  nil)

(defn- cached-result [cache expr]
  (when-let [result (if (instance? ExprMap cache) (.get ^ExprMap cache expr)
                        (when cache (get @cache expr)))]
    ;; Lean's expression cache equates separately allocated equal nodes. Reuse
    ;; the caller's node when unchanged, preserving sharing through congruence.
    (if (and (not (identical? expr (:expr result)))
             (.equals (LeanExprKey. expr) (LeanExprKey. (:expr result))))
      (assoc result :expr expr) result)))

(defn- simp-expr-default*
  "Core simplification loop (Lean 4's simpLoop).
   config: {:max-depth :single-pass? :max-steps :cache :to-unfold :discharge-depth}"
  [st env lemma-index expr config]
  ;; Lean Simp/Main.lean simpLoop returns cached results before doing work.
  (if-let [cached (cached-result (:cache config) expr)]
    cached
    ;; The merged entry accounts for simpImpl and simpLoop's two frames.
    (with-inc-rec-depth 2 expr
      (if-let [on-step (:on-step config)]
        (on-step)
        (when-let [steps (:max-steps config)]
          (when (> @steps config/*max-simp-steps*)
            (tactic-error! "maximum number of steps exceeded" {:expr expr :limit :max-simp-steps}))
          (swap! steps inc)))

    ;; Lean simpLoop also bounds total rewrite work with maxSteps.
    ;; Check cache
      (let [cache (:cache config)
            cached (cached-result cache expr)]
        (if cached
          cached

          (let [result
                ;; Skip proof terms
                (if (and (not (e/has-fvar-flag expr))
                         (not (e/has-loose-bvars? expr))
                         (is-proof-term? st expr))
                  (mk-result expr)

                  ;; PRE-PHASE — Lean Simp/Main.lean:677-710 simpLoop. Only the post continuation
                  ;; (visitPostContinue) revisits; a pre `.visit` and a head reduction return
                  ;; their composed recursive result (`::final`), so a terminal `.done` reached
                  ;; inside is never reopened at this level.
                  (let [pre-step (or (rewrite-pre st env lemma-index expr config)
                                     (pre-simprocs st env lemma-index expr config))]
                    (cond
                      ;; .done (a terminal simproc result, Types.lean:316-337): cached as is
                      (:done? pre-step) pre-step
                      ;; .visit: recurse on result, then return (:686)
                      pre-step
                      (let [inner (simp-expr* st env lemma-index (:expr pre-step) (update config :max-depth dec))]
                        (assoc (mk-eq-trans st pre-step inner) ::final true))

                      :else

                      ;; .continue: reduce + descend (visitPreContinue, :690-698)
                      (let [whnf-r (reduce-step st expr)
                            unfold-r (when-not whnf-r
                                       (when-let [u (try-unfold st env (:to-unfold config) expr)]
                                         (mk-result u)))
                            reduced (or whnf-r unfold-r)]
                        (if reduced
                          ;; reduceStep changed the term: simpLoop on it, and return (:693-695)
                          (let [inner (simp-expr* st env lemma-index (:expr reduced) (update config :max-depth dec))]
                            (assoc (mk-eq-trans st reduced inner) ::final true))
                          (let [current (simp-subterms st env lemma-index expr config)
                                ;; POST-PHASE
                                ;; Lean 4: after congruence may have introduced reducible redexes
                                ;; (e.g. Bool.rec ... true after discriminant rewrite).
                                ;; Try WHNF reduction before post-rewrite.
                                post-reduced (when (not (identical? (:expr current) expr))
                                               (reduce-step st (:expr current)))
                                current (if post-reduced
                                          (mk-eq-trans st current post-reduced)
                                          current)
                                post-r (or (try-rewrite-step st env lemma-index (:expr current) config)
                                           (try-simproc st (:expr current) config
                                                        :env env :lemma-index lemma-index))]
                            (if post-r
                              (let [composed (mk-eq-trans st current post-r)]
                                (cond
                                  ;; post `.done` (Main.lean:703-707): no further visit
                                  (:done? post-r) (assoc composed ::final true)
                                  (or (:single-pass? config) (= expr (:expr composed)))
                                  (assoc composed ::final true)
                                  :else
                                  (let [again (simp-expr* st env lemma-index (:expr composed)
                                                          (update config :max-depth dec))]
                                    (assoc (mk-eq-trans st composed again) ::final true))))
                              ;; post `.continue none`: visitPostContinue below revisits a term the
                              ;; congruence step changed
                              current)))))))
                result (if (and (not (:single-pass? config))
                                (not (:done? result))
                                (not (::final result))
                                (not= expr (:expr result)))
                         (mk-eq-trans st result
                                      (simp-expr* st env lemma-index (:expr result)
                                                  (update config :max-depth dec)))
                         result)
                result (dissoc result :done? ::final)]
            ;; Trace: log when Bool→True corruption occurs
            (when (and *simp-trace*
                       (e/const? expr)
                       (= (name/->string (e/const-name expr)) "Bool")
                       (not (identical? (:expr result) expr)))
              ;; Find which lemma matched via disc tree
              (let [dt-cands (lookup-lemmas st env lemma-index expr config)
                    matching (filter (fn [l]
                                       (match-lemma st (:lhs-pattern l) expr (:num-params l)))
                                     dt-cands)]
                (swap! *simp-trace* conj
                       {:depth (:max-depth config)
                        :before "Bool"
                        :after (subs (str (:expr result)) 0 (min 80 (count (str (:expr result)))))
                        :n-candidates (count dt-cands)
                        :matching-lemmas (mapv (fn [l]
                                                 {:name (some-> (:name l) name/->string)
                                                  :hyp-id (:hyp-fvar-id l)
                                                  :kind (:kind l)
                                                  :priority (:priority l)
                                                  :lhs (subs (str (:lhs-pattern l)) 0 (min 40 (count (str (:lhs-pattern l)))))})
                                               matching)})))
            (when (and cache (:cache result))
              (if (instance? ExprMap cache) (.put ^ExprMap cache expr result)
                  (swap! cache assoc expr result)))
            result))))))

(defn- simp-expr*
  [st env lemma-index expr config]
  (if-not (:unfold-theorem config)
    (simp-expr-default* st env lemma-index expr config)
    ;; Lean 4.33.1 Meta/Tactic/Unfold.lean unfold.pre: a successful rewrite is
    ;; .done, followed only by reduceMatcher?. The neutral context does no other rewrites.
    (or (cached-result (:cache config) expr)
        (with-inc-rec-depth 1 expr
          (let [result (if-let [r (try-rewrite-step st env lemma-index expr config :pre)]
                         (if-let [m (try-reduce-matcher st (:expr r))]
                           (assoc r :expr (:expr m)) r)
                         (simp-subterms st env lemma-index expr config))]
            (swap! (:cache config) assoc expr result)
            result)))))

(defn- unfold-dsimp [st env lemma-index expr config]
  ;; Simp's fixed arguments allow only definitional theorem rewrites.
  (let [r (simp-expr* st env lemma-index expr config)]
    (if (:proof? r) expr (:expr r))))

(declare make-simp-lemmas)

(defn unfold-expr
  "Lean 4.33.1 Meta/Tactic/Unfold.lean unfold with an existing unfold theorem."
  [st env expr theorem]
  (let [lemmas (make-simp-lemmas env [theorem])
        index (build-lemma-index st env lemmas)]
    (simp-expr* st env index expr {:unfold-theorem theorem :cache (atom {})
                                   :max-depth 20 :to-unfold #{} :discharge-depth 0})))

;; Public wrapper
(defn simp-expr
  "Simplify an expression. Returns the simplified expression.
   The legacy max-depth argument is ignored; max-simp-steps bounds rewriting."
  ([st env lemma-index expr max-depth]
   (simp-expr st env lemma-index expr max-depth #{}))
  ([st env lemma-index expr max-depth to-unfold]
   (:expr (simp-expr* st env lemma-index expr
                      {:max-depth max-depth :single-pass? false
                       :max-steps (atom 0) :cache (atom {})
                       :to-unfold to-unfold :discharge-depth 0}))))

(defn simp-expr-result
  "Like `simp-expr` but returns the full SimpResult `{:expr Expr, :proof? (Option
   Expr)}` — `:proof?` is an equality proof `orig = result` (nil means rfl, i.e.
   no rewrite or definitional). Used by the verified optimizer to obtain both the
   rewritten term and its kernel-checkable proof."
  ([st env lemma-index expr] (simp-expr-result st env lemma-index expr 20))
  ([st env lemma-index expr max-depth]
   (simp-expr-result st env lemma-index expr max-depth {}))
  ([st env lemma-index expr max-depth state]
   ;; Grind/Simp.lean simpCore reuses Simp.State across calls. :on-step runs
   ;; only after the simpLoop cache miss, including recursive/discharger work.
   ;; A supplied :cache belongs to ONE simp context (Lean's Simp.State is per
   ;; Simp.Context): reusing it with another :pre-index, :erased or rule set
   ;; returns the earlier context's results.
   (simp-expr* st env lemma-index expr
               (merge {:max-depth max-depth :single-pass? false
                       :max-steps (atom 0) :cache (atom {})
                       :to-unfold #{} :discharge-depth 0} state))))

;; ============================================================
;; Public API
;; ============================================================

(def default-simp-priority
  "Lean's `eval_prio default`: the priority a @[simp] lemma has unless the attribute says
   otherwise. `build-lemma-index` and `rewriteUsingIndex?` both order candidates by
   descending priority, so this is the number everything else is relative to."
  1000)

(defn make-simp-lemmas
  "Create simp lemma entries from a list of constant names.
   Flattens vector returns from extract-simp-lemma (e.g. And splitting).

   Honours Lean's per-lemma @[simp] PRIORITY, inherited via the env's :simp-priorities
   extension (ansatz.attrs). This is not a nicety: `Bool.false_eq : (false = b) = (b = false)`
   and `Bool.true_eq : (true = b) = (b = true)` rewrite each other's output and are confluent
   only because Lean marks them `@[simp low]`, letting `Bool.false_eq_true`/`Bool.true_eq_false`
   (default priority, both collapsing to `False`) fire first. At a flat priority simp
   oscillates between the two orientations until it hits its step limit.

   An entry is a name (a forward post origin, Lean's default) or an origin descriptor
   `{:name n :post bool :inv bool :priority p}` (Lean `Origin.decl n post inv`, built by
   mkSimpTheoremFromConst); a descriptor without `:priority` takes the inherited one."
  [env lemma-names]
  (let [prios (env/get-extension env :simp-priorities {})]
    (vec (mapcat (fn [entry]
                   (let [descriptor (when (map? entry) entry)
                         n (if descriptor (:name descriptor) entry)
                         cname (if (instance? ansatz.kernel.Name n) n (name/from-string (str n)))
                         ci (env/lookup env cname)]
                     (when ci
                       (extract-simp-lemma env ci
                                           (or (:priority descriptor)
                                               (get prios (name/->string cname) default-simp-priority))
                                           (select-keys descriptor [:post :inv])))))
                 lemma-names))))

(def ^:private simp-only-builtins
  "Lean 4's `simpOnlyBuiltins` (Elab/Tactic/Simp.lean): the ONLY lemmas `simp only` starts
   with — the reflexive closers — before adding the user-given lemmas. No default @[simp] set,
   no simprocs. Lean core spells them `eq_self : (a = a) = True` and `iff_self : (p ↔ p) = True`
   (`eq_self_iff_true` is the MATHLIB name and resolves against nothing on the Init tier — it was
   spelled that way here, and `simp only` therefore started with an empty lemma set)."
  ["eq_self" "iff_self"])

(def ^:private default-simp-lemmas
  "Default simp lemma names (commonly used in Lean 4 Init)."
  [;; Init/Data/Nat/Basic.lean packing theorems (Lean 4.33.1).
   "Nat.add_eq" "Nat.sub_eq" "Nat.mul_eq"
   ;; Nat arithmetic
   "Nat.add_zero" "Nat.zero_add" "Nat.mul_one" "Nat.one_mul"
   "Nat.mul_zero" "Nat.zero_mul" "Nat.succ_eq_add_one"
   ;; Bool/decide (Lean 4: @[simp] in Init/SimpLemmas.lean)
   "Bool.true_and" "Bool.and_true" "Bool.false_and" "Bool.and_false"
   "Bool.true_or" "Bool.or_true" "Bool.false_or" "Bool.or_false"
   "Bool.not_true" "Bool.not_false"
   ;; Nat.ble → ≤ conversion (Lean 4: @[simp] ble_eq in Init/Data/Nat/Basic.lean)
   ;; Connects boolean Nat.ble to propositional ≤
   "Nat.ble_eq"
   ;; Eq  (Lean core's name; `eq_self_iff_true` is Mathlib's and resolved against nothing)
   "eq_self"
   ;; List
   "List.length_nil" "List.length_cons"
   ;; if/then/else
   "ite_true" "ite_false" "dite_true" "dite_false"
   ;; And/Or/Not
   "and_true" "true_and" "and_false" "false_and"
   "or_true" "true_or" "or_false" "false_or"
   "not_true" "not_false"
   ;; Bool ∧ Prop bridge (Lean 4: @[simp] in Init/SimpLemmas.lean)
   ;; Converts boolean && equality to propositional And
   "Bool.and_eq_true"
   ;; Prop
   "implies_true" "true_implies"
   ;; Function
   "Function.comp_id" "Function.id_comp"])

(defn ensure-ble-eq
  "Derive Nat.ble_eq if not already in env.
   Lean 4: @[simp] theorem ble_eq : (Nat.ble x y = true) = (x ≤ y)
   Proof: propext (Iff.intro Nat.le_of_ble_eq_true Nat.ble_eq_true_of_le)

   The bundled Init tier now SHIPS `Nat.ble_eq` (it is a root in scripts/init-store-roots.txt
   and pinned by ansatz.tactic.tactic-constants-test), so this is a no-op there. It stays for
   stores that predate that — a tier built without it would otherwise lose the Bool→Prop
   bridge for `≤` entirely, which is why it was written in the first place."
  [env]
  (let [ble-eq-name (name/from-string "Nat.ble_eq")]
    (when-not (env/lookup env ble-eq-name)
      (when (and (env/lookup env (name/from-string "Nat.le_of_ble_eq_true"))
                 (env/lookup env (name/from-string "Nat.ble_eq_true_of_le"))
                 (env/lookup env (name/from-string "propext"))
                 (env/lookup env (name/from-string "Iff.intro")))
        ;; Build: ∀ (x y : Nat), (Nat.ble x y = true) = (x ≤ y)
        ;; Proof: fun x y => propext (Iff.intro (Nat.le_of_ble_eq_true) (Nat.ble_eq_true_of_le))
        (let [nat (e/const' (name/from-string "Nat") [])
              lz lvl/zero l1 (lvl/succ lz)
              bool-type (e/const' (name/from-string "Bool") [])
              bool-true (e/const' (name/from-string "Bool.true") [])
              inst-le-nat (e/const' (name/from-string "instLENat") [])
                ;; LE.le Nat instLENat x y = x ≤ y
              mk-le (fn [a b] (e/app* (e/const' (name/from-string "LE.le") [lz])
                                      nat inst-le-nat a b))
                ;; Type: ∀ (x y : Nat), (Nat.ble x y = true) = (x ≤ y)
              ble-xy (e/app* (e/const' (name/from-string "Nat.ble") [])
                             (e/bvar 1) (e/bvar 0))
              ble-eq-true (e/app* (e/const' (name/from-string "Eq") [l1])
                                  bool-type ble-xy bool-true)
              le-xy (mk-le (e/bvar 1) (e/bvar 0))
              eq-body (e/app* (e/const' (name/from-string "Eq") [l1])
                              (e/sort' lz) ble-eq-true le-xy)
              full-type (e/forall' "y" nat
                                   (e/forall' "x" nat eq-body :default) :default)
                ;; Proof with fvars then abstract
              fv-x (e/fvar 9900000) fv-y (e/fvar 9900001)
              ble-fv (e/app* (e/const' (name/from-string "Nat.ble") []) fv-x fv-y)
              ble-eq-fv (e/app* (e/const' (name/from-string "Eq") [l1])
                                bool-type ble-fv bool-true)
              le-fv (mk-le fv-x fv-y)
                ;; Nat.le_of_ble_eq_true {n m} h → partial: takes h
              fwd (e/app* (e/const' (name/from-string "Nat.le_of_ble_eq_true") [])
                          fv-x fv-y)
              bwd (e/app* (e/const' (name/from-string "Nat.ble_eq_true_of_le") [])
                          fv-x fv-y)
              iff-proof (e/app* (e/const' (name/from-string "Iff.intro") [])
                                ble-eq-fv le-fv fwd bwd)
              proof-body (e/app* (e/const' (name/from-string "propext") [])
                                 ble-eq-fv le-fv iff-proof)
                ;; Abstract fvars and wrap in lambdas
              proof-abs (e/abstract-many proof-body [9900000 9900001])
              full-proof (e/lam "y" nat
                                (e/lam "x" nat proof-abs :default) :default)]
            ;; Verify and register
          (let [tc (ansatz.kernel.TypeChecker. env)]
            (.setFuel tc 20000000)
            (.inferType tc full-proof))
          (env/check-constant env (env/mk-thm ble-eq-name [] full-type full-proof)))))))

(defn ensure-nat-packing
  "Init/Data/Nat/Basic.lean add_eq/sub_eq/mul_eq/le_eq (Lean 55f80e10a3).
   Older Init exports omit these packing theorems. Derive their exact rfl
   statements so default simp and explicit `simp only` retain Lean's normal forms."
  [env lemma-names & [optional?]]
  (reduce
   (fn [env nm]
     (let [cn (name/from-string nm)]
       (if (or (env/lookup env cn) (not (some #(= nm (str %)) lemma-names)))
         env
         (let [nat (e/const' (name/from-string "Nat") [])
               x (e/bvar 1) y (e/bvar 0)
               [op cls method inst] (case nm
                                      "Nat.add_eq" ["Nat.add" "instHAdd" "HAdd.hAdd" "instAddNat"]
                                      "Nat.sub_eq" ["Nat.sub" "instHSub" "HSub.hSub" "instSubNat"]
                                      "Nat.mul_eq" ["Nat.mul" "instHMul" "HMul.hMul" "instMulNat"]
                                      "Nat.le_eq" ["Nat.le"])
               arithmetic? (some? cls)
               dependencies (concat ["Nat" "Eq" "Eq.refl" op]
                                    (if arithmetic? [cls method inst] ["LE.le" "instLENat"]))
               missing (remove #(env/lookup env (name/from-string %)) dependencies)]
             ;; Lean's simp set contains only available declarations. Optional packing
             ;; for trimmed exports must not make unrelated goals require arithmetic.
           (if (seq missing)
             (if optional? env
                 (tactic-error! "Packing lemma dependencies are unavailable"
                                {:lemma nm :missing (vec missing)}))
             (let [lhs (e/app* (e/const' (name/from-string op) []) x y)
                   rhs (if arithmetic?
                         (e/app* (e/const' (name/from-string method) [lvl/zero lvl/zero lvl/zero])
                                 nat nat nat
                                 (e/app* (e/const' (name/from-string cls) [lvl/zero])
                                         nat (e/const' (name/from-string inst) [])) x y)
                         (e/app* (e/const' (name/from-string "LE.le") [lvl/zero])
                                 nat (e/const' (name/from-string "instLENat") []) x y))
                   carrier (if arithmetic? nat (e/sort' lvl/zero))
                   u (lvl/succ lvl/zero)
                   type (e/app* (e/const' eq-name [u]) carrier lhs rhs)
                   value (e/app* (e/const' eq-refl-name [u]) carrier lhs)
                   bind (fn [ctor body] (ctor "x" nat (ctor "y" nat body :implicit) :implicit))]
               (env/check-constant env (env/mk-thm cn [] (bind e/forall' type) (bind e/lam value)))))))))
   env ["Nat.add_eq" "Nat.sub_eq" "Nat.mul_eq" "Nat.le_eq"]))

(defn ensure-derivable
  "`env` with the declaration named `n` when it is one Ansatz derives on demand for older Init
   exports (Nat.ble_eq, the Nat packing theorems), else `env`: the resolution simp arguments and
   simp set registrations share."
  [env n]
  (let [n (str n)]
    (cond (env/lookup env (name/from-string n)) env
          (= "Nat.ble_eq" n) (or (ensure-ble-eq env) env)
          :else (or (ensure-nat-packing env [n]) env))))

(defn- try-close-eq-rfl
  "If expr is Eq T a b where a and b are def-eq, return rfl proof. Else nil."
  [st expr]
  (let [w (or (safe-whnf st expr) expr)
        [h a] (e/get-app-fn-args w)]
    (when (and (e/const? h) (= (e/const-name h) eq-name) (= 3 (count a)))
      (let [lhs (nth a 1) rhs (nth a 2)
            ;; tc/is-def-eq already uses the Java checker with this lctx.
            deq (tc/is-def-eq st lhs rhs)]
        (when deq
          (e/app* (e/const' eq-refl-name (e/const-levels h)) (nth a 0) lhs))))))

(defn- close-goal-with-proof
  "Try to close the goal using a simp result.
   Following Lean 4's simpTargetCore (Main.lean:780-790):
   - If simplified to True: close with of_eq_true
   - If simplified is an Eq with def-eq sides: close with rfl
   - Otherwise: replace goal type with simplified (via Eq.mpr)"
  ([ps goal st result lemma-names]
   (close-goal-with-proof ps goal st result lemma-names false))
  ([ps goal st result lemma-names target-core?]
   (close-goal-with-proof ps goal st result lemma-names target-core? true))
  ([ps goal st result lemma-names target-core? may-close-goal?]
   (let [simplified (:expr result)
         simplified-whnf (#'tc/cached-whnf st simplified)
         raw-goal-type (:type goal)
        ;; A proof-free simp step must be definitional equality. Check both
        ;; endpoints before assigning a goal or constructing Eq.mpr transport.
         _ (if-let [h (:proof? result)]
             (let [[head args] (e/get-app-fn-args (#'tc/cached-whnf st (tc/infer-type st h)))]
               (when-not (and (e/const? head) (= eq-name (e/const-name head))
                              (= 3 (count args))
                              (tc/is-def-eq st raw-goal-type (nth args 1))
                              (tc/is-def-eq st simplified (nth args 2)))
                 (tactic-error! "simp: invalid equality proof" {:proof-construction true :goal raw-goal-type})))
             (when-not (tc/is-def-eq st raw-goal-type simplified)
               (tactic-error! "simp: uncertified simplification" {:proof-construction true :goal raw-goal-type})))
         ;; Lean 4.33.1 Simp/Main.lean applySimpResultToTarget uses r.expr.
         ;; Definitional steps after a rewrite need not change the proof's RHS;
         ;; recovering the target from that RHS would restore an unreduced matcher.
         goal-type raw-goal-type]
     (cond
       ;; Lean SplitIf.lean simpIfTarget uses simpTarget (mayCloseGoal := false).
       ;; Keep even True and reflexive targets available to the branch tactics.
       (not may-close-goal?)
       (if (= simplified raw-goal-type) ps
           (let [goal-sort (#'tc/cached-whnf st (tc/infer-type st goal-type))
                 [ps child] (proof/fresh-mvar-replacing ps simplified (:lctx goal) (:id goal))]
             (-> (proof/assign-mvar ps (:id goal)
                                    {:kind :simp-reduce :eq-proof (:proof? result)
                                     :child child :mpr-level (e/sort-level goal-sort)
                                     :goal-type goal-type :simplified simplified})
                 (proof/record-tactic :simp lemma-names (:id goal)))))

      ;; Simplified to True
      ;; Lean 4: if r.expr.isTrue → close with of_eq_true
      ;; of_eq_true : {p : Prop} → (p = True) → p
       (and (e/const? simplified-whnf) (= (e/const-name simplified-whnf) true-name))
       (if (:proof? result)
         (let [;; of_eq_true takes {p} (the original goal) and h : p = True
               proof-term (e/app* (e/const' of-eq-true-name [])
                                  goal-type (:proof? result))]
           (-> (proof/assign-mvar ps (:id goal) {:kind :exact :term proof-term})
               (proof/record-tactic :simp lemma-names (:id goal))))
         (-> (proof/assign-mvar ps (:id goal)
                                {:kind :exact :term (e/const' true-intro-name [])})
             (proof/record-tactic :simp lemma-names (:id goal))))

      ;; Simplified to False
       (and (not target-core?) (e/const? simplified-whnf) (= (e/const-name simplified-whnf) false-name))
       (tactic-error! "goal simplified to False" {:goal goal-type})

      ;; Try rfl on SIMPLIFIED or ORIGINAL expression
       :else
       (if-let [rfl-proof (if (:proof? result)
                           ;; Simp has a proof → try rfl on simplified, wrap with Eq.mpr
                            (try-close-eq-rfl st simplified)
                           ;; Simp changed expr but lost proof → try rfl on ORIGINAL goal
                           ;; (kernel may reduce n-n to 0 via def-eq)
                            (or (try-close-eq-rfl st goal-type)
                                (try-close-eq-rfl st simplified)))]
         (let [mpr-level (let [gs (safe-infer st goal-type)
                               gsw (when gs (safe-whnf st gs))]
                           (if (and gsw (e/sort? gsw)) (e/sort-level gsw) lvl/zero))
               final-proof (if (and (:proof? result) (not= simplified goal-type))
                             (e/app* (e/const' eq-mpr-name [mpr-level])
                                     goal-type simplified (:proof? result) rfl-proof)
                             rfl-proof)]
           (-> (proof/assign-mvar ps (:id goal) {:kind :exact :term final-proof})
               (proof/record-tactic :simp lemma-names (:id goal))))
         ;; Lean Main.lean applySimpResultToTarget: retain the simplified goal.
         (if (= simplified goal-type)
           ps
           (let [mpr-level (if (:proof? result)
                             (e/sort-level (tc/ensure-sort st (tc/infer-type st goal-type)))
                             lvl/zero)
                 [ps child] (proof/fresh-mvar-replacing ps simplified (:lctx goal) (:id goal))]
             (-> (proof/assign-mvar ps (:id goal)
                                    {:kind :simp-reduce :eq-proof (:proof? result)
                                     :child child :mpr-level mpr-level
                                     :goal-type goal-type :simplified simplified})
                 (proof/record-tactic :simp lemma-names (:id goal))))))))))

;; ── simp arguments: Lean Elab/Tactic/Simp.lean elabSimpArg / elabSimpArgs ─────────────────

(defn- simp-arg-entry-name
  "The declaration name (string) a decl simp-arg entry names: a name or an origin descriptor."
  [entry]
  (str (if (map? entry) (:name entry) entry)))

(defn- simp-arg-error! [msg data]
  (throw (ex-info (str "Elaboration error: simp: " msg) (merge {:kind :elab-error} data))))

(defn- prop-typed?
  "Lean `isProp info.type` (Elab/Tactic/Simp.lean:272): a theorem-like declaration."
  [env ^ConstantInfo ci]
  (meta/prop? (tc/mk-tc-state env) (.type ci)))

(defn name-arg-entry
  "Lean elabDeclToUnfoldOrTheorem (Elab/Tactic/Simp.lean:274-285) at the surface boundary: a
   theorem named in `simp [t]` is added by mkSimpTheoremFromConst at the explicit default priority
   (`eval_prio default`, SimpTheorems.lean:453), not at an inherited one, in its phase and
   direction. Any other name (a definition to unfold, a simproc) stays the name it is."
  [env n post inv]
  (let [ci (env/lookup env (if (instance? ansatz.kernel.Name n) n (name/from-string (str n))))]
    (cond
      (and ci (prop-typed? env ci))
      {:name (simp-theorems/name-str n) :post post :inv inv :priority default-simp-priority}
      (and post (not inv)) n
      :else {:name (str n) :post post :inv inv})))

(defn term-arg-entry
  "Lean addSimpTheorem/mkSimpTheoremFromExpr (Elab/Tactic/Simp.lean, SimpTheorems.lean:493-495)
   at the surface boundary: the elaborated term `t` of a `simp [(t)]` argument, with its phase
   and direction. A term that elaborates to a theorem constant goes through
   mkSimpTheoremFromConst, as a named theorem does (name-arg-entry): it is the declaration, with
   its origin (so erasure and converse erasure see it) at the explicit default priority. Anything
   else, `(t x)` included, stays a proof term. elab-simp-args keeps an Expr that a programmatic
   caller passes exactly as given (its universe levels and kernel Name included)."
  [env t post inv]
  (let [ci (when (e/const? t) (env/lookup env (e/const-name t)))]
    (cond
      (and ci (prop-typed? env ci)) (name-arg-entry env (e/const-name t) post inv)
      (and post (not inv)) t
      :else {:term t :post post :inv inv})))

(defn- replace-registrations
  "Lean DiscrTree insertVal (DiscrTree/Basic.lean:135-148; SimpTheorem BEq is proof equality,
   SimpTheorems.lean:276-277): registering a declaration again in the same phase and direction
   replaces the earlier entry in its slot — its priority wins — instead of adding a second copy.
   `simp [f.eq_1, f]` therefore leaves one `f.eq_1` at the priority `f` gives it."
  [entries]
  (let [[order by-key] (reduce (fn [[order by-key] x]
                                 (let [k (registration-key x)]
                                   [(if (contains? by-key k) order (conj order k)) (assoc by-key k x)]))
                               [[] {}] entries)]
    (mapv by-key order)))

(defn elab-simp-args
  "Lean Elab/Tactic/Simp.lean:322-470 elabSimpArg/elabSimpArgs over an Ansatz simp argument
   list, in order. An argument is
     a name (symbol/string/Name)            — `simp [thm]`
     an Expr                                 — `simp [term]` (incl. a hypothesis fvar)
     {:name n :post b :inv b ...}            — `simp [↓ ← thm]` (an origin descriptor)
     {:term t :post b :inv b :star b}        — `simp [↓ ← term]`; `:star` for a hypothesis `*` added
     {:erase n} / {:erase-fvar id}           — `simp [-thm]` / `simp_all [-h]`, `simp [*, -h]`
   `context` describes the simp set the arguments extend (default-simp-arg-context): its
   `:erased` origins and the registrations `:inherited?` / `:unfold?` / `:unfold-thms`.
   Each addition un-erases its origin and registers it (simp-theorems/unerase, add-theorem,
   which erases a registered converse in either direction); each erasure follows
   simp-theorems/erase, a simproc's its own erased set (Simproc.lean:112-113, 153-154).
   Returns {:decls :decl-names :terms :erased :erased-unfold :to-unfold :simproc-erased
   :erase-results}: a definition argument contributes its equation theorems to `:decls` and
   itself to `:to-unfold`; un-erasing an inherited origin reveals its `masked` entries, seeded
   before the explicit ones as the inherited entries they are."
  [env args {:keys [erased inherited? unfold? unfold-thms masked dsimp?]
             :or {erased #{} unfold? (constantly false) unfold-thms (constantly nil)
                  masked (constantly nil)}}]
  (let [result
        (reduce
         (fn [acc arg]
           (cond
             (instance? ansatz.kernel.Expr arg)
             (update acc :terms conj {:term arg :post true :inv false})

             (and (map? arg) (contains? arg :term))
             (update acc :terms conj (merge {:post true :inv false} arg))

             (and (map? arg) (contains? arg :erase))
             (let [n (str (:erase arg))]
               (if (builtin-simproc? n)
                 ;; Elab/Tactic/Simp.lean:340-341, 460-461: `.eraseSimproc`
                 (-> acc
                     (update :simproc-erased conj n)
                     ;; SimprocsArray.erase: from every simproc set present (Simproc.lean:281-282)
                     (update :simproc-sets (fn [ss] (mapv #(update % :erased conj n) ss))))
                 (let [{:keys [state erased-unfold warning]}
                       (simp-theorems/erase (:state acc) n
                                            ;; Lean eraseCore removes the name from toUnfold, so a
                                            ;; second erase finds no plain unfolding (toUnfoldThms
                                            ;; stays, SimpTheorems.lean:612-622)
                                            {:unfold? #(or ((:unfold acc) %)
                                                           (and (unfold? %) (not ((:erased-unfold acc) %))))
                                             :unfold-thms unfold-thms})]
                   (cond-> (assoc acc :state state)
                     erased-unfold (-> (update :erased-unfold conj erased-unfold)
                                       (update :unfold disj erased-unfold))
                     true (update :erase-results conj {:name n :warning (boolean warning)})))))

             (and (map? arg) (contains? arg :erase-fvar))
             (update acc :state simp-theorems/erase-core [:fvar (:erase-fvar arg)])

             ;; Elab/Tactic/Simp.lean:462-466: a simp set joins as its own SimpTheorems
             (and (map? arg) (contains? arg :simp-set))
             (let [set-name (str (:simp-set arg))
                   {:keys [entries simprocs]} (attrs/simp-set-entries env set-name)]
               ;; the set's simprocs join as their own Simprocs, each in the phase its registration
               ;; names (`attribute [s ↓] p`), with their own erased set (SimprocsArray.push,
               ;; Elab/Tactic/Simp.lean:462-466) — the main set's erasures stay; its theorem
               ;; names are prepared like explicit ones (ensure-nat-packing)
               (-> acc
                   (update :simp-sets conj set-name)
                   (update :decl-names into (map :name) entries)
                   (update :simproc-sets conj
                           {:set set-name
                            :phases (reduce (fn [m {pn :name pp :post}]
                                              (update m pn (fnil conj #{}) (if pp :post :pre)))
                                            {} simprocs)
                            :erased #{}})))

             :else
             (let [descriptor (when (map? arg) arg)
                   n (simp-arg-entry-name arg)
                   post (:post descriptor true)
                   inv (:inv descriptor false)
                   simproc? (builtin-simproc? n)
                   ci (env/lookup env (name/from-string n))
                   theorem? (and ci (prop-typed? env ci))]
               (when inv
                 ;; Elab/Tactic/Simp.lean:277-281 and :365-366: classify by the type
                 (cond
                   simproc?
                   (simp-arg-error! (str "Invalid `←` modifier: `" n "` is a simproc") {:name n})
                   (and ci (not theorem?))
                   (simp-arg-error! (str "Invalid `←` modifier: `" n "` is a declaration name to be unfolded")
                                    {:name n})))
               ;; dsimp only elaborates its arguments for their diagnostics here: a `↓`
               ;; simproc is a valid registration (Elab/Tactic/Simp.lean:367)
               (when (and simproc? (not post) (not dsimp?) (not (contains? ported-simprocs n)))
                 (simp-arg-error! (str "`↓` on the simproc `" n "` is not supported: its execution is not ported")
                                  {:name n}))
               (let [;; Lean uneraseSimpEntry + addSimpEntry for one theorem entry. Erasure leaves the
                     ;; inherited tree entries in place (SimpTheorems.lean:612-622), so un-erasing an
                     ;; inherited origin reveals its masked entries in their own phases, as the
                     ;; inherited entries they are: seeded once, before every explicit argument, so
                     ;; an explicit registration in the same phase replaces them whatever the
                     ;; argument order (DiscrTree.insertKeyValue).
                     add-entry
                     (fn [acc entry-name post inv entry]
                       (let [o (simp-theorems/origin entry-name post inv)
                             k [entry-name inv]
                             seed? (and (contains? (:erased (:state acc)) k)
                                        (not (contains? (:seeded acc) k)))]
                         (cond-> acc
                           seed? (-> (update :seeded conj k)
                                     (update :revealed into
                                             (for [{p :post i :inv prio :prio} (masked entry-name)
                                                   :when (= i inv)]
                                               {:name entry-name :post p :inv i :priority prio})))
                           true (-> (update :decls conj entry)
                                    (update :state #(simp-theorems/add-theorem
                                                     (simp-theorems/unerase % (simp-theorems/origin-key o)) o))))))]
                 (if (and ci (not theorem?))
                   ;; Elab/Tactic/Simp.lean:283-285 elabDeclToUnfoldOrTheorem: a definition's entries
                   ;; (mkSimpEntryOfDeclToUnfold, SimpTheorems.lean:559-591) — its equation theorems,
                   ;; each un-erased and registered in argument order like any theorem (so converse
                   ;; erasure applies to them), and the declaration itself to unfold. `↓` is ignored.
                   (reduce (fn [acc {:keys [kind name priority]}]
                             (if (= kind :thm)
                               (let [eq-name (simp-theorems/name-str name)]
                                 (add-entry acc eq-name true false {:name eq-name :priority priority}))
                               (-> acc (update :unfold conj n) (update :erased-unfold disj n))))
                           (update acc :decl-names conj n)
                           ;; dsimp registers the declaration to unfold only (`.toUnfold`); so
                           ;; does simp for a non-definition such as a constructor, which
                           ;; mkSimpEntryOfDeclToUnfold accepts as a plain unfold entry
                           ;; (SimpTheorems.lean:559-591)
                           (let [entries (when-not dsimp? (simp-theorems/mk-simp-entry-of-decl-to-unfold env n))]
                             (if (seq entries) entries [{:kind :to-unfold :name n}])))
                   (cond-> (-> (add-entry acc n post inv
                                          (cond descriptor (assoc descriptor :name n :post post :inv inv)
                                                (or (not post) inv) {:name n :post post :inv inv}
                                                :else arg))
                               (update :decl-names conj n))
                     simproc? (-> (update :simproc-erased disj n)
                                  (update-in [:simproc-phases n] (fnil conj #{}) (if post :post :pre)))))))))
         {:decls [] :decl-names [] :terms [] :simproc-erased #{} :simproc-sets [] :erased-unfold #{} :unfold #{}
          :erase-results [] :simp-sets [] :simproc-phases {} :revealed [] :seeded #{}
          :state {:inherited? inherited? :erased (set erased) :added #{} :removed #{}}}
         args)]
    ;; a set's `↓` simproc whose execution is not ported is refused when it is still live once
    ;; every argument is elaborated (a later `-p` erases it); dsimp only elaborates its arguments
    ;; for their diagnostics
    (when-not dsimp?
      (doseq [{:keys [set phases erased]} (:simproc-sets result)
              [p ps] phases
              :when (and (contains? ps :pre) (not (contains? erased p)) (not (contains? ported-simprocs p)))]
        (simp-arg-error! (str "`↓` simproc `" p "` in the simp set `" set "` is not supported: its execution is not ported")
                         {:name p :set set})))
    (-> result
        (assoc :erased (:erased (:state result)) :to-unfold (:unfold result)
               :decls (into (:revealed result) (:decls result)))
        (dissoc :state :unfold :revealed :seeded))))

(defn- default-core-lemmas
  "The hand-curated core, minus any name the inherited attributes register only in another
   phase or direction (or erased): an imported `@[simp ←] n` or `@[simp ↓] n` must not come
   back as a forward post rule through this fallback list."
  [env]
  (let [forward (env/get-extension env :simp-lemmas #{})
        other (into (set (keys (env/get-extension env :simp-origins {})))
                    (keys (env/get-extension env :simp-masked {})))]
    (remove #(and (not (contains? forward %)) (contains? other %)) default-simp-lemmas)))

(defn- term-arg-lemmas
  "Rules from proof-term simp arguments (Lean mkSimpTheoremFromExpr). A hypothesis that `*`
   contributed keeps its `.fvar` origin, so `[*, -h]` / `simp_all [-h]` erase it; an explicitly
   given proof has no erasable origin (Lean `.stx`)."
  [st env term-args]
  (vec (mapcat (fn [{:keys [term star] :as arg}]
                 (cond->> (extract-simp-lemma-term env (tc/infer-type st term) (or (:priority arg) default-simp-priority) term
                                                   (assoc (select-keys arg [:post :inv]) :st st))
                   star (map #(assoc % :hyp-fvar-id (e/fvar-id term)))))
               term-args)))

(defn- simp-set-theorems
  "Lean's SimpTheorems of a custom simp set (register_simp_attr) for `simp [s]`: the live
   theorems attrs/simp-set-entries replays — a definition member already expanded into its
   equation theorems in the member's phase (Attr.lean:16-31) — at the set's own priorities, with
   the set's own erased origins and declarations to unfold. {:pre :post :erased :to-unfold}."
  [st env set-name]
  (let [{:keys [entries erased to-unfold]} (attrs/simp-set-entries env set-name)
        rules (make-simp-lemmas env (mapv (fn [{:keys [name post inv prio]}]
                                            {:name name :post post :inv inv :priority prio})
                                          entries))
        [post pre] (build-simp-indexes st env rules)]
    {:pre pre :post post :erased (or erased #{}) :to-unfold (set to-unfold)}))

(defn- default-simp-arg-context
  "The simp set elab-simp-args extends (Lean mkSimpContext, Elab/Tactic/Simp.lean:567-572):
   `simp only` starts from `simpOnlyBuiltins` alone, otherwise from the default @[simp] set —
   the hand-curated core plus the inherited :simp-lemmas, the declarations it unfolds
   (:simp-unfold, :simp-unfold-thms) and its erased origins."
  [env opts]
  (cond->
   (if (:only? opts)
     (let [builtins (set (when (get opts :simp-only-builtins? true) simp-only-builtins))]
       {:erased (or (:erased opts) #{})
        :inherited? (fn [[n inv]] (and (false? inv) (contains? builtins n)))})
     (let [forward (env/get-extension env :simp-lemmas #{})
           origins (env/get-extension env :simp-origins {})
           masked (env/get-extension env :simp-masked {})
           erased-registered (env/get-extension env :simp-erased-registered #{})
           unfold (env/get-extension env :simp-unfold #{})
           unfold-thms (env/get-extension env :simp-unfold-thms {})
           core (set (default-core-lemmas env))]
       {:erased (into (or (:erased opts) #{}) (env/get-extension env :simp-erased #{}))
        :inherited? (fn [[n inv :as k]]
                      (or (contains? erased-registered k)
                          (boolean (some #(= inv (:inv %)) (get origins n)))
                          (and (false? inv) (or (contains? forward n) (contains? core n)))))
        :masked #(get masked %)
        :unfold? #(or (contains? unfold %) (contains? unfold-thms %))
        :unfold-thms #(get unfold-thms %)}))
    ;; Lean SimpKind.dsimp (Elab/Tactic/Simp.lean:283-285): a definition is only unfolded
    (:dsimp? opts) (assoc :dsimp? true)))

(defn simp-arg-warnings
  "Lean SimpTheorems.erase's warning (SimpTheorems.lean:689) for each `-thm` argument that,
   at its position in the argument list, names neither a registered origin nor a declaration
   to unfold."
  [env args opts]
  (into [] (comp (filter :warning) (map #(str "`" (:name %) "` does not have the `[simp]` attribute")))
        (:erase-results (elab-simp-args env args (default-simp-arg-context env opts)))))

(defn report-simp-arg-warnings!
  "Print simp-arg-warnings like the other elaboration warnings (core warn-if-uses-sorry!).
   Tactic entry points call it once per invocation (Lean logs while elaborating the arguments)."
  [env args opts]
  (when-let [ws (seq (if (:dsimp? opts)
                       ;; dsimp does not elaborate its arguments into rules yet: a simp-specific
                       ;; elaboration error must not make the diagnostic pass fail the tactic
                       (try (simp-arg-warnings env args opts)
                            (catch clojure.lang.ExceptionInfo _ nil))
                       (simp-arg-warnings env args opts)))]
    (binding [*out* *err*]
      (doseq [w ws] (println (str "warning: simp: " w))))))

(defn- realize-arg-equations
  "Lean elabSimpArgs → mkSimpEntryOfDeclToUnfold → getEqnsFor?: the equations of the lazily
   realized definitions named in the simp arguments, realized into the proof's env."
  [ps lemma-names]
  (elab-eqns/realize-requested
   ps (keep (fn [a] (cond (string? a) a
                          (symbol? a) (str a)
                          (map? a) (some-> (:name a) str)))
            lemma-names)))

(defn- simp-setup
  "The simp context for `goal`: [ps st env lemma-index config]. `:exclude-hyp` drops that local
   from the contextual / term lemmas (Lean erases the simplified hypothesis itself in `simp at h`)."
  [ps goal lemma-names opts]
  (let [ps (realize-arg-equations ps lemma-names)
        {:keys [decls decl-names terms erased erased-unfold simproc-erased simproc-sets simp-sets simproc-phases] arg-unfold :to-unfold}
        (elab-simp-args (:env ps) lemma-names (default-simp-arg-context (:env ps) opts))
        env (ensure-nat-packing
             (if (:only? opts)
               (or (ensure-ble-eq (:env ps)) (:env ps))
               (ensure-nat-packing (or (ensure-ble-eq (:env ps)) (:env ps)) default-simp-lemmas true))
             decl-names)
         ;; Update proof state with enriched env (e.g., derived Nat.ble_eq)
        ps (if (not (identical? env (:env ps))) (assoc ps :env env) ps)
         ;; attach-lctx (NOT plain assoc): bumps :next-id above the goal's max fvar id so
         ;; fresh binder fvars during inference don't collide with context fvars (which
         ;; corrupts abstraction — e.g. a fold step λacc x:K losing its K). See tc/attach-lctx.
        st (tc/attach-lctx (tc/mk-tc-state env) (:lctx goal))
         ;; Lean 4: user lemma names are ADDED to the default @[simp] set. The default set is the
         ;; hand-curated core PLUS any @[simp] lemmas inherited from Lean into the env's :simp-lemmas
         ;; extension (ansatz.attrs) — empty unless attributes were imported, so this is a no-op for
         ;; ansatz-alone and lets `(simp)` use Lean's real @[simp] corpus once inherited.
         ;; Lean's `simp [h]` accepts any proof TERM, not just a lemma name. Split the user list:
         ;; Expr entries are proof terms (e.g. a projected typeclass axiom `WSemiring.mul_zero S inst`,
         ;; or a hypothesis fvar); everything else is a name to resolve against the env.
        term-args terms
        name-args decls
         ;; Lean 4 `simp only`: start from `simpOnlyBuiltins` (reflexive closers) + the user
         ;; lemmas ONLY — the default @[simp] corpus and @[simp]-extension are excluded.
         ;; Otherwise the inherited @[simp] extension is part of the default set. When the store
         ;; has a persistent simp index (ansatz.simp-index, loaded on first use) that extension is
         ;; served LAZILY from `lookup-lemmas` and is NOT put through the eager per-call work below
         ;; (resolve+extract+key, equation-theorem probe, unfold probe — ~91k hydrations per call
         ;; on Mathlib). Without one (the bundled Init tiers) it stays eager.
        ext-trie (when-not (:only? opts) (si/ensure-simp-trie! env))
        all-names (->> (if (:only? opts)
                         (concat (when (get opts :simp-only-builtins? true)
                                   simp-only-builtins) name-args)
                         (concat (default-core-lemmas env)
                                 (si/eager-lemma-names env ext-trie)
                                 (si/eager-origins env)
                                 name-args))
                       replace-registrations)
        lemmas (make-simp-lemmas env all-names)
         ;; Proof-term lemmas: infer each term's type and extract its rewrite rule.
        term-lemmas (term-arg-lemmas st env term-args)
         ;; Contextual: add hypotheses as lemmas
         ;; Lean 4: SimpTheorems.lean preprocess — handles Eq, Iff, And (split),
         ;; implications (conditional rewrites), and general props (→ True).
         ;; Safe now: hasFwdDeps guard in simp-subterms prevents type annotation corruption.
        hyp-lemmas (when (:contextual? opts)
                     (make-hyp-lemmas st (:lctx goal)))
         ;; For user definitions with equation theorems, add those as rewrite lemmas
        entries (mapcat #(simp-theorems/mk-simp-entry-of-decl-to-unfold env %)
                        (remove (set (map (comp str :name) lemmas)) (distinct (map simp-arg-entry-name all-names))))
        eqn-lemmas (mapcat (fn [{:keys [kind name priority]}]
                             (when (= kind :thm)
                               (extract-simp-lemma env (env/lookup! env name) priority))) entries)
        all-lemmas (concat lemmas term-lemmas hyp-lemmas eqn-lemmas)
        [lemma-index pre-index] (build-simp-indexes st env all-lemmas)
        ext-sets (mapv #(simp-set-theorems st env %) simp-sets)
        ;; Lean eraseCore drops an erased declaration from toUnfold (SimpTheorems.lean:615);
        ;; isDeclToUnfold asks every SimpTheorems of the array (:791-792); the inherited
        ;; `@[simp]` definitions to unfold (Lean toUnfold) count outside `simp only`
        to-unfold (into (-> (set arg-unfold)
                            (into (mapcat :to-unfold) ext-sets)
                            (into (when-not (:only? opts)
                                    (remove erased-unfold (env/get-extension env :simp-unfold #{})))))
                        (comp (keep #(when (= :to-unfold (:kind %)) (str (:name %))))
                              (remove erased-unfold))
                        entries)
        config {:max-depth (or (:max-depth opts) 20)
                :ext-sets ext-sets
                :single-pass? (:single-pass? opts)
                :contextual? (:contextual? opts)
                ;; Init/MetaTypes.lean Config; Elab/Tactic/Simp.lean mkSimpContext.
                :decide? (get opts :decide? false)
                :ground? (get opts :ground? false)
                :simprocs? (get opts :simprocs? (not (:only? opts)))
                :simproc-erased simproc-erased
                :simproc-sets simproc-sets
                :simproc-phases simproc-phases
                :max-steps (atom 0)
                :cache (atom {})
                :to-unfold to-unfold
                :discharge-depth 0
                :ext-trie ext-trie
                ;; Lean SimpTheorems.pre / .erased (SimpTheorems.lean:599-610)
                :pre-index pre-index
                :erased erased
                :eager-origins (into #{} (keep #(when (:name %) (registration-key %))) all-lemmas)
                 ;; Lazy instance index for TC synthesis in discharge
                :inst-index (delay (inst/index-for env))}]
    [ps st env lemma-index config]))

(defn simp
  "Simplify the current goal using rewrite lemmas.
   Options: :contextual? :single-pass? :decide? (default false)"
  ([ps] (simp ps []))
  ([ps lemma-names] (simp ps lemma-names {}))
  ([ps lemma-names opts]
   (let [goal (proof/current-goal ps)
         _ (when-not goal (tactic-error! "No goals" {}))
         [ps st env lemma-index config] (simp-setup ps goal lemma-names opts)
         result (simp-expr* st env lemma-index (:type goal) config)]
     (close-goal-with-proof ps goal st result lemma-names false))))

(defn simp-target
  "Lean Meta/Tactic/Simp/Main.lean simpTargetCore, used by Mathlib reduceIfsAt:
   replace the target even when it becomes False; unchanged targets are allowed.
   `:may-close-goal? false` preserves reduced goals for Lean's simpIfTarget;
   `:simp-only-builtins? false` uses its conditional-only theorem set."
  [ps lemma-names opts]
  (let [goal (proof/current-goal ps)
        _ (when-not goal (tactic-error! "No goals" {}))
        [ps st env lemma-index config] (simp-setup ps goal lemma-names opts)
        result (simp-expr* st env lemma-index (:type goal) config)]
    (close-goal-with-proof ps goal st result lemma-names true
                           (get opts :may-close-goal? true))))

(defn apply-simp-result-to-local-decl
  ;; Lean Meta/Tactic/Simp/Main.lean applySimpResultToLocalDeclCore.
  [ps hyp-id result opts lemma-names]
  (let [goal (proof/current-goal ps)
        decl (red/lctx-lookup (:lctx goal) hyp-id)
        st (tc/attach-lctx (tc/mk-tc-state (:env ps)) (:lctx goal))
        old-type (:type decl)
        new-type (:expr result)
        [proof-old proof-new]
        (if-let [pf (:proof? result)]
          (let [pw (#'tc/cached-whnf st (tc/infer-type st pf))
                [h a] (e/get-app-fn-args pw)]
            (if (and (e/const? h) (= (e/const-name h) eq-name) (= 3 (count a)))
              [(nth a 1) (nth a 2)]
              [old-type new-type]))
          [old-type new-type])
        [ps new-id] (proof/alloc-id ps)
        rep {:old-fvar-id hyp-id :new-fvar-id new-id :name (:name decl)
             :old-type old-type :new-type new-type
             :proof-old-type proof-old :proof-new-type proof-new
             :eq-proof (:proof? result)}
         ;; Lean Main.lean applySimpResultToLocalDeclCore: assert, tryClear,
         ;; then introduce the named replacement. The original remains in scope
         ;; when used by the target or later local types/values.
        child-lctx (assoc (:lctx goal) new-id
                          (red/preserve-user-name {:tag :local :id new-id :type new-type} decl))
        [ps child-id] (proof/fresh-mvar ps (:type goal) child-lctx)
        ps (-> (update ps :goals #(into [child-id] (remove #{child-id} %)))
               (proof/assign-mvar (:id goal) {:kind :simp-all-hyps :replacements [rep] :child child-id})
               (proof/record-tactic :simp-at (vec lemma-names) (:id goal)))
        ps (if (:defer-clear? opts) ps
               ((requiring-resolve 'ansatz.tactic.basic/try-clear) ps hyp-id))]
    (if (and (not= false (:may-close-goal? opts)) (false-const? new-type))
      (let [goal (proof/current-goal ps)
            st' (tc/attach-lctx (tc/mk-tc-state (:env ps)) (:lctx goal))
            s (#'tc/cached-whnf st' (tc/infer-type st' (:type goal)))
            u (if (and s (e/sort? s)) (e/sort-level s) lvl/zero)]
        (proof/assign-mvar ps (:id goal)
                           {:kind :exact
                            :term (e/app* (e/const' (name/from-string "False.elim") [u])
                                          (:type goal) (e/fvar new-id))}))
      ps)))

(defn- without-own-hypothesis
  "Lean simpGoal erases the simplified hypothesis' own `.fvar` origin (Main.lean simpGoal,
   `eraseTheorem (.fvar fvarId)`): drop it from the hypotheses `*` contributed, and — as Ansatz
   always did — a bare fvar argument naming it."
  [hyp-id lemma-names]
  (remove #(or (and (instance? ansatz.kernel.Expr %) (e/fvar? %) (= hyp-id (e/fvar-id %)))
               (and (map? %) (:star %) (e/fvar? (:term %)) (= hyp-id (e/fvar-id (:term %)))))
          lemma-names))

(defn simp-at
  "Lean's `simp [lemmas] at h` (Meta/Tactic/Simp/Main.lean `simpLocalDecl`/`applySimpResultToLocalDecl`):
   simplify the TYPE of hypothesis `hyp-id` with the simp set (not containing `h` itself).
   `False` closes the goal unless disabled. Assert the transported replacement (including
   `True`), then try to clear the original local, preserving dependencies as Lean does.
   No progress is an error."
  ([ps hyp-id lemma-names] (simp-at ps hyp-id lemma-names {}))
  ([ps hyp-id lemma-names opts]
   (let [goal (proof/current-goal ps)
         _ (when-not goal (tactic-error! "No goals" {}))
         decl (red/lctx-lookup (:lctx goal) hyp-id)
         _ (when-not decl (tactic-error! "simp at: hypothesis not in context" {:id hyp-id}))
         lemma-names (without-own-hypothesis hyp-id lemma-names)
         [ps st env lemma-index config] (simp-setup ps goal lemma-names opts)
         old-type (:type decl)
         result (simp-expr* st env lemma-index old-type config)
         new-type (:expr result)
         _ (when (or (identical? new-type old-type) (= new-type old-type))
             (tactic-error! "simp at: made no progress" {:hyp (:name decl)}))]
     (apply-simp-result-to-local-decl ps hyp-id result opts lemma-names))))

(defn get-nondep-prop-hyps
  "Lean Meta/Tactic/Util.lean getNondepPropHyps, in local context order."
  [ps]
  (let [goal (proof/current-goal ps)
        st (tc/attach-lctx (tc/mk-tc-state (:env ps)) (:lctx goal))
        depends? (fn [expr id] (and expr (not= expr (e/abstract1 expr id))))]
    (into [] (keep (fn [[id d]]
                     (when (and (= :local (:tag d)) (not (:value d))
                                (not (:implementation-detail d))
                                (is-prop-type? st (:type d))
                                (not (depends? (:type goal) id))
                                (not (some (fn [[other-id other]]
                                             (and (not (:implementation-detail other))
                                                  (not= id other-id)
                                                  (or (depends? (:type other) id)
                                                      (depends? (:value other) id))))
                                           (:lctx goal))))
                       id)))
          (sort-by key (:lctx goal)))))

(defn- replace-local-decl-def-eq
  ;; Lean Meta/Tactic/Replace.lean replaceLocalDeclDefEq preserves the fvar id.
  [ps id type]
  (let [g (proof/current-goal ps)
        old-type (get-in g [:lctx id :type])
        st (tc/attach-lctx (tc/mk-tc-state (:env ps)) (:lctx g))]
    (when-not (tc/is-def-eq st old-type type)
      (tactic-error! "simp: uncertified hypothesis simplification" {:id id}))
    (let [lctx (assoc-in (:lctx g) [id :type] type)
          [ps child] (proof/fresh-mvar-replacing ps (:type g) lctx (:id g))]
      (proof/assign-mvar ps (:id g) {:kind :change-local :child child}))))

(declare dsimp)

(defn simp-goal
  "Lean Meta/Tactic/Simp/Main.lean simpGoal: hypotheses, target, then assertions.
   Check progress across the entire location list and stop at a closed focused goal."
  [ps lemma-names opts hyp-ids simplify-target?]
  (let [goal (proof/current-goal ps)
        original-id (:id goal)
        goal-count (count (:goals ps))]
    (when-not goal (tactic-error! "No goals" {}))
    (loop [ps ps ids (seq hyp-ids) to-assert []]
      (if-let [id (first ids)]
        (let [g (proof/current-goal ps)
              decl (red/lctx-lookup (:lctx g) id)
              names (without-own-hypothesis id lemma-names)
              [ps st env index config] (simp-setup ps g names opts)
              result (simp-expr* st env index (:type decl) config)]
          (cond
            (false-const? (:expr result))
            (apply-simp-result-to-local-decl ps id result opts names)

            (and (nil? (:proof? result)) (= (:type decl) (:expr result)))
            (recur ps (next ids) to-assert)

            ;; Definitional changes are visible to subsequent locations in Lean.
            (nil? (:proof? result))
            (recur (replace-local-decl-def-eq ps id (:expr result)) (next ids) to-assert)

            :else (recur ps (next ids) (conj to-assert [id result]))))
        (let [ps (if simplify-target?
                   (simp-target ps lemma-names opts) ps)]
          (if (< (count (:goals ps)) goal-count)
            ps
            (let [ps (reduce (fn [ps [id result]]
                               (apply-simp-result-to-local-decl ps id result
                                                                (assoc opts :defer-clear? true) lemma-names)) ps to-assert)
                  ps (reduce (fn [ps [id _]]
                               ((requiring-resolve 'ansatz.tactic.basic/try-clear) ps id))
                             ps (reverse to-assert))]
              (when (and (get opts :fail-if-unchanged? true)
                         (= original-id (:id (proof/current-goal ps))))
                (tactic-error! "simp made no progress" {}))
              ps)))))))

(defn dsimp-goal
  "Lean Meta/Tactic/Simp/Main.lean dsimpGoal: replace definitionally equal locals
   immediately, then simplify the target, and check progress once."
  [ps hyp-ids simplify-target?]
  (let [goal (proof/current-goal ps)
        original-id (:id goal)
        goal-count (count (:goals ps))]
    (when-not goal (tactic-error! "No goals" {}))
    (loop [ps ps ids (seq hyp-ids)]
      (if-let [id (first ids)]
        (let [g (proof/current-goal ps)
              type (get-in g [:lctx id :type])
              type-new (dsimp-expr (:env ps) (:lctx g) type 100)]
          (cond
            (false-const? type-new)
            (apply-simp-result-to-local-decl ps id {:expr type-new} {} [])

            (= type type-new) (recur ps (next ids))

            :else (recur (replace-local-decl-def-eq ps id type-new) (next ids))))
        (let [ps (if simplify-target? (dsimp ps {:fail-if-unchanged? false}) ps)]
          (when (and (= goal-count (count (:goals ps)))
                     (= original-id (:id (proof/current-goal ps))))
            (tactic-error! "dsimp made no progress" {}))
          ps)))))

(defn- make-hyp-lemmas
  "Contextual rewrite rules from the Prop hypotheses in lctx, each preprocessed like a proof
   term (Lean `mkSimpTheoremFromExpr` → `preprocessProof`, SimpTheorems.lean:486-502, as
   SimpAll.lean initEntries and `simp [*]` do): binders become parameters, conjunctions split
   into one rule per conjunct with the projection applied before the conjunct's own parameters,
   and Eq/Iff/Ne/Not/`P = True` rules come from each leaf. Every rule keeps the origin `.fvar h`.
   Optionally excludes a specific hypothesis (by fvar id) to prevent self-rewrite."
  [st lctx & {:keys [exclude-id]}]
  (let [env (:env st)]
    (vec (mapcat (fn [[id decl]]
                   (when (and (= :local (:tag decl))
                              (not= id exclude-id)
                              (is-prop-type? st (:type decl)))
                     (mapv #(assoc % :hyp-fvar-id id)
                           (extract-simp-lemma-term env (:type decl) 2000 (e/fvar id) {:st st}))))
                 lctx))))

(def ^:private ^:dynamic *simp-all-superseded*
  "Within one `simp-all` call: an atom of the hypothesis fvar ids an earlier round replaced."
  nil)

(defn- simp-all-pass
  "ONE round of Lean 4's SimpAll `loop` (Meta/Tactic/Simp/SimpAll.lean):
   Phase 1: simplify every hypothesis entry against the others.
   Phase 2: assert the simplified entries (`simp-all-hyps` wrapper) as `h'` NEXT TO the
            originals — unlike Lean, which clears them: code compiles `(<= x y)` to `Nat.ble x y`,
            and only the original form still rewrites it once the entry is in normal form `x ≤ y`.
            Later rounds do not re-simplify a replaced original (`*simp-all-superseded*`). An entry
            simplified to `True` is not asserted; one simplified to `False` closes the goal.
   Phase 3: simp the goal in the updated lctx (eq-proof consistent).
   This order ensures the goal's Eq.mpr is built in the correct lctx."
  [ps lemma-names opts]
  (let [ps (realize-arg-equations ps lemma-names)
        goal (proof/current-goal ps)
        _ (when-not goal (tactic-error! "No goals" {}))
        ;; Lean elabSimpArgs (Elab/Tactic/Simp.lean:415-470); the goal step below re-elaborates
        ;; the same arguments through simp-setup.
        {:keys [decls decl-names terms erased erased-unfold simproc-erased simproc-sets simp-sets simproc-phases] arg-unfold :to-unfold}
        (elab-simp-args (:env ps) lemma-names (default-simp-arg-context (:env ps) opts))
        env (ensure-nat-packing
             (if (:only? opts)
               (or (ensure-ble-eq (:env ps)) (:env ps))
               (ensure-nat-packing (or (ensure-ble-eq (:env ps)) (:env ps)) default-simp-lemmas true))
             decl-names)
        ps (if (not (identical? env (:env ps))) (assoc ps :env env) ps)
         ;; the inherited @[simp] extension: lazy via the persistent index when present (see simp)
        ext-trie (when-not (:only? opts) (si/ensure-simp-trie! env))
        all-names (->> (if (:only? opts)
                         (concat simp-only-builtins decls)
                         (concat (default-core-lemmas env)
                                 (si/eager-lemma-names env ext-trie)
                                 (si/eager-origins env)
                                 decls))
                       replace-registrations)]
    ;; Phase 1: hypothesis simplification (Lean SimpAll.loop).
    (let [goal' goal
          lctx (:lctx goal')
          st (tc/attach-lctx (tc/mk-tc-state env) lctx)
          base-lemmas (make-simp-lemmas env all-names)
          entries (mapcat #(simp-theorems/mk-simp-entry-of-decl-to-unfold env %)
                          (remove (set (map (comp str :name) base-lemmas)) (distinct (map simp-arg-entry-name all-names))))
          eqn-lemmas (mapcat (fn [{:keys [kind name priority]}]
                               (when (= kind :thm)
                                 (extract-simp-lemma env (env/lookup! env name) priority))) entries)
          ext-sets (mapv #(simp-set-theorems st env %) simp-sets)
          to-unfold (into (-> (set arg-unfold)
                              (into (mapcat :to-unfold) ext-sets)
                              (into (when-not (:only? opts)
                                      (remove erased-unfold (env/get-extension env :simp-unfold #{})))))
                          (comp (keep #(when (= :to-unfold (:kind %)) (str (:name %))))
                                (remove erased-unfold))
                          entries)
          ;; explicit proof terms rewrite hypotheses too (one Simp.Context, SimpAll.lean)
          term-lemmas (term-arg-lemmas st env terms)
          inst-index (delay (inst/index-for env))
           ;; an entry a previous round already simplified stays in the context (its original
           ;; form keeps rewriting the goal: `(<= x y)` in code is `Nat.ble x y`, which the
           ;; normal form `x ≤ y` no longer matches) but is not simplified again — Lean erases the
           ;; replaced entry; re-simplifying it would re-add the same entry every round.
          superseded (if *simp-all-superseded* @*simp-all-superseded* #{})
          ;; SimpAll.lean:39-53 initEntries: an erased hypothesis (`simp_all [-h]`) is neither
          ;; simplified nor used
          hyps (vec (filter (fn [[id d]] (and (= :local (:tag d)) (not (superseded id))
                                              (not (contains? erased [:fvar id]))))
                            lctx))
             ;; Compute simplified hypothesis types
          replacements
          (reduce
           (fn [acc [id decl]]
             ;; Lean Simp/SimpAll.lean initEntries: simplify nondependent Prop
             ;; hypotheses, including arrows and foralls. Keep superseded entries above.
             (if (or (not (is-prop-type? st (:type decl)))
                     (not= (:type goal') (e/abstract1 (:type goal') id))
                     (some (fn [[other-id d]]
                             (and (not= id other-id)
                                  (or (not= (:type d) (e/abstract1 (:type d) id))
                                      (when-let [v (:value d)]
                                        (not= v (e/abstract1 v id)))))) lctx))
               acc
               (let [;; SimpAll.loop erases previous theorem versions. Originals
                     ;; remain available to the goal for our Bool encoding, but
                     ;; must not simplify their own replacements back to True.
                     hyp-lemmas (make-hyp-lemmas st (apply dissoc lctx superseded) :exclude-id id)
                     all-lemmas (concat base-lemmas term-lemmas eqn-lemmas hyp-lemmas)
                     [lemma-index pre-index] (build-simp-indexes st env all-lemmas)
                     config {:max-depth 20 :single-pass? false :decide? (get opts :decide? false)
                             :ground? (get opts :ground? false)
                             :simprocs? (get opts :simprocs? (not (:only? opts)))
                             :simproc-erased simproc-erased :simproc-phases simproc-phases :simproc-sets simproc-sets
                             :max-steps (atom 0) :cache (atom {})
                             :to-unfold to-unfold :discharge-depth 0
                             :ext-trie ext-trie :inst-index inst-index
                             :pre-index pre-index :erased erased :ext-sets ext-sets
                             :eager-origins (into #{} (keep #(when (:name %) (registration-key %))) all-lemmas)}
                     result (simp-expr* st env lemma-index (:type decl) config)]
                 (if (or (identical? (:expr result) (:type decl))
                         (= (:expr result) (:type decl)))
                   acc
                      ;; Accept the simplification. Root cause of Bool→True corruption
                      ;; is fixed (Prop guards in extract-from-conclusion +
                      ;; try-simp-using-decide). Lean 4 doesn't TC-verify
                      ;; intermediate proofs during simp_all — final extract/verify
                      ;; catches any remaining issues.
                      ;; Extract actual proof types for Eq.mp consistency at extraction time.
                      ;; simp-expr* may WHNF before rewriting, so eq-proof endpoints
                      ;; might differ from the raw hypothesis type / simp result.
                   (let [[proof-old proof-new]
                         (if-let [proof (:proof? result)]
                           (let [pt (tc/infer-type st proof)
                                 pw (when pt (#'tc/cached-whnf st pt))
                                 [h a] (when pw (e/get-app-fn-args pw))]
                             (if (and h (e/const? h)
                                      (= (e/const-name h) (name/from-string "Eq"))
                                      (= 3 (count a)))
                               [(nth a 1) (nth a 2)]
                               [nil nil]))
                           [nil nil])]
                     (conj acc {:old-fvar-id id :name (:name decl) :inaccessible (:inaccessible decl)
                                :user-name-scope (second (red/user-name-key decl))
                                :old-type (:type decl) :new-type (:expr result)
                                   ;; proof-consistent types for extraction
                                :proof-old-type (or proof-old (:type decl))
                                :proof-new-type (or proof-new (:expr result))
                                :eq-proof (:proof? result)}))))))
           []
           hyps)]
      (if (empty? replacements)
           ;; No hypothesis changes — just simp the goal directly
        (try (simp ps lemma-names (assoc opts :contextual? true))
             (catch clojure.lang.ExceptionInfo ex
               (if (and (= :tactic-error (:kind (ex-data ex)))
                        (not (:limit (ex-data ex)))
                        (not (:proof-construction (ex-data ex)))) ps (throw ex))))
           ;; Add simplified hypotheses alongside originals
        (let [;; Allocate new fvar ids, decomposing And types recursively.
                 ;; Lean 4: SimpTheorems.preprocess splits And into left/right
                 ;; via mkProj. We do the same here so each conjunct becomes
                 ;; a separate hypothesis visible to omega and other tactics.
              [ps' replacements']
              (reduce (fn [[ps reps] rep]
                        (letfn [(expand [ps ty name-base proj]
                                  (with-inc-rec-depth 1 ty
                                    (let [[head args] (e/get-app-fn-args ty)]
                                      (if (and (e/const? head)
                                               (= (e/const-name head) and-name)
                                               (= 2 (count args)))
                                         ;; And P Q → expand left and right; each conjunct is reached
                                         ;; from the transported whole by its And.left/And.right chain
                                        (let [[ps' left-reps] (expand ps (nth args 0) (name/append-after name-base "\u2081")
                                                                      (conj proj [:left (nth args 0) (nth args 1)]))
                                              [ps' right-reps] (expand ps' (nth args 1) (name/append-after name-base "\u2082")
                                                                       (conj proj [:right (nth args 0) (nth args 1)]))]
                                          [ps' (into left-reps right-reps)])
                                         ;; Leaf — allocate one fvar
                                        (let [[ps' new-id] (proof/alloc-id ps)]
                                          [ps' [(assoc rep :new-fvar-id new-id
                                                       :new-type ty :name name-base
                                                       :and-proj proj)]])))))]
                          (let [[ps' new-entries] (expand ps (:new-type rep) (:name rep) [])]
                            [ps' (into reps new-entries)])))
                      [ps []]
                      replacements)
                 ;; Build new lctx: keep originals, add simplified versions
                 ;; Use distinct names (append ') to avoid name collision with
                 ;; originals — otherwise sexp->ansatz name lookup picks the wrong one
              new-lctx (reduce (fn [lctx {:keys [new-fvar-id name new-type inaccessible user-name-scope]}]
                                 (if (true-const? new-type)
                                   lctx
                                   (assoc lctx new-fvar-id
                                          {:tag :local :id new-fvar-id
                                           :name (name/append-after name "'") :type new-type :inaccessible inaccessible
                                           :user-name-scope user-name-scope})))
                               lctx
                               replacements')
              _ (when *simp-all-superseded*
                  (swap! *simp-all-superseded* into (map :old-fvar-id replacements')))
                 ;; Create body sub-goal (insert at front for priority)
              [ps'' body-goal-id]
              (let [[ps''' id] (proof/fresh-mvar ps' (:type goal') new-lctx)]
                [(update ps''' :goals #(into [id] (remove #{id} %)))
                 id])
                 ;; Assign current goal with simp-all-hyps wrapper
              ps'' (-> (proof/assign-mvar ps'' (:id goal')
                                          {:kind :simp-all-hyps
                                           :replacements replacements'
                                           :child body-goal-id})
                       (proof/record-tactic :simp-all (vec lemma-names) (:id goal')))]
             ;; An entry simplified to `False` closes the goal (SimpAll `simpStep` → none).
          (if-let [false-rep (first (filter #(false-const? (:new-type %)) replacements'))]
            (let [goal-sort (let [st' (tc/attach-lctx (tc/mk-tc-state (:env ps'')) new-lctx)
                                  s (#'tc/cached-whnf st' (tc/infer-type st' (:type goal')))]
                              (if (e/sort? s) (e/sort-level s) lvl/zero))]
              (proof/assign-mvar ps'' body-goal-id
                                 {:kind :exact
                                  :term (e/app* (e/const' (name/from-string "False.elim") [goal-sort])
                                                (:type goal') (e/fvar (:new-fvar-id false-rep)))}))
             ;; Phase 3 (Lean 4 order): simp the goal AFTER hypothesis expansion.
             ;; The goal's eq-proof is now built in the expanded lctx — consistent!
            (try (simp ps'' lemma-names (assoc opts :contextual? true))
                 (catch clojure.lang.ExceptionInfo ex
                   (if (and (= :tactic-error (:kind (ex-data ex)))
                            (not (:limit (ex-data ex)))
                            (not (:proof-construction (ex-data ex)))) ps'' (throw ex))))))))))

(def ^:private simp-all-max-rounds
  "Bound on SimpAll rounds (Lean bounds the loop by `maxSteps` through the shared stats)."
  32)

(defn simp-all
  "Simplify goal + all hypotheses (Lean 4's SimpAll): repeat `simp-all-pass` while it changes
   the focused goal — each round simplifies the hypotheses against the ones the previous round
   produced — until a fixpoint, the goal is closed, or `simp-all-max-rounds`."
  ([ps] (simp-all ps []))
  ([ps lemma-names] (simp-all ps lemma-names {}))
  ([ps lemma-names opts]
   (binding [*simp-all-superseded* (atom #{})]
     (loop [ps ps round 0]
       (let [g (proof/current-goal ps)
             n (count (:goals ps))
             ps' (simp-all-pass ps lemma-names opts)
             g' (proof/current-goal ps')]
         (if (or (< (count (:goals ps')) n)            ; focused goal closed
                 (nil? g')
                 (= (:id g) (:id g'))                   ; no change this round
                 (>= (inc round) simp-all-max-rounds))
           ps'
           (recur ps' (inc round))))))))

;; ============================================================
;; Nat offset decomposition — Lean 4's NatOffset (Simprocs/Nat.lean)
;; ============================================================

(defn nat-offset-parse
  "Decompose a Nat expression into {:base expr :offset n}.
   e.g., x + 3 → {:base x :offset 3}, Nat.succ x → {:base x :offset 1},
   pure literal 5 → {:base nil :offset 5}."
  [st expr]
  (with-inc-rec-depth 1 expr
    (let [w (#'tc/cached-whnf st expr)
          [head args] (e/get-app-fn-args w)]
      (cond
      ;; Pure literal
        (e/lit-nat? w)
        {:base nil :offset (e/lit-nat-val w)}

      ;; Nat.succ a
        (and (e/const? head) (= (e/const-name head) nat-succ-name) (= 1 (count args)))
        (let [inner (nat-offset-parse st (nth args 0))]
          (update inner :offset inc))

      ;; Nat.add a b
        (and (e/const? head) (= (e/const-name head) nat-add-name) (= 2 (count args)))
        (let [b-val (get-nat-value? st (nth args 1))]
          (if b-val
            (let [inner (nat-offset-parse st (nth args 0))]
              (update inner :offset + b-val))
            (let [a-val (get-nat-value? st (nth args 0))]
              (if a-val
                (let [inner (nat-offset-parse st (nth args 1))]
                  (update inner :offset + a-val))
                {:base w :offset 0}))))

      ;; HAdd.hAdd Nat Nat Nat inst a b (6 args)
        (and (e/const? head)
             (= (name/->string (e/const-name head)) "HAdd.hAdd")
             (= 6 (count args)))
        (let [b-val (get-nat-value? st (nth args 5))]
          (if b-val
            (let [inner (nat-offset-parse st (nth args 4))]
              (update inner :offset + b-val))
            (let [a-val (get-nat-value? st (nth args 4))]
              (if a-val
                (let [inner (nat-offset-parse st (nth args 5))]
                  (update inner :offset + a-val))
                {:base w :offset 0}))))

        :else {:base w :offset 0}))))

(defn dsimp
  "Definitional simplification — faithful port of Lean 4's `dsimpGoal`
   (Lean/Meta/Tactic/Simp/Main.lean:928), TARGET form (bare `dsimp`).

   Reduces the goal by STRUCTURAL/definitional reductions only — beta, eta, iota
   (incl. matcher/recursor on a constructor scrutinee), proj, let-zeta — via the
   recursive `dsimp-expr` traversal (= Lean's `dsimpReduce`, whnf-no-delta). NO
   propositional rewrite lemmas, NO simprocs (that is `dsimp [...]`, not yet wired).

   Then mirrors `dsimpGoal`'s target handling:
   - `targetNew.isTrue`               → close with `True.intro`
   - `targetNew = (a = b)`, isDefEq   → close with `Eq.refl a`
   - failIfUnchanged (target == new)  → error \"dsimp made no progress\"
   - otherwise `replaceTargetDefEq`   → swap the goal to the def-eq reduced form and
     leave it OPEN (the new goal carries the reduced type; soundness is the def-eq
     of `dsimp-expr`, so no proof term is needed — `:simp-reduce` with `:eq-proof nil`,
     the same mechanism `simp` uses for all-rfl steps).

   Unlike the previous closing-only stub (single head whnf, errored when it couldn't
   close), this is the transforming tactic: after simp rewrites a match scrutinee to a
   literal, `dsimp` fires the iota step the rewrite pass leaves pending."
  ([ps] (dsimp ps {}))
  ([ps opts]
   (let [goal (proof/current-goal ps)
         _ (when-not goal (tactic-error! "No goals" {}))
         env (:env ps)
        ;; attach-lctx bumps :next-id above the goal's fvars (see note at simp entry).
         st (tc/attach-lctx (tc/mk-tc-state env) (:lctx goal))
         goal-type (:type goal)
        ;; dsimpReduce: recursive structural reduction of the whole target.
         simplified (dsimp-expr env (:lctx goal) goal-type 100)
         simplified-whnf (#'tc/cached-whnf st simplified)
         [head args] (e/get-app-fn-args simplified-whnf)]
     (cond
      ;; targetNew.isTrue → True.intro
       (and (e/const? head) (= (e/const-name head) true-name))
       (-> (proof/assign-mvar ps (:id goal) {:kind :exact :term (e/const' true-intro-name [])})
           (proof/record-tactic :dsimp [] (:id goal)))

      ;; targetNew is `Eq α a b` with isDefEq a b → Eq.refl
       (and (e/const? head) (= (e/const-name head) eq-name) (= 3 (count args))
            (tc/is-def-eq st (nth args 1) (nth args 2)))
       (let [proof (e/app* (e/const' eq-refl-name (e/const-levels head)) (nth args 0) (nth args 1))]
         (-> (proof/assign-mvar ps (:id goal) {:kind :exact :term proof})
             (proof/record-tactic :dsimp [] (:id goal))))

      ;; failIfUnchanged (config default)
       (= simplified goal-type)
       (if (get opts :fail-if-unchanged? true)
         (tactic-error! "dsimp made no progress" {:goal goal-type}) ps)

      ;; replaceTargetDefEq — leave the reduced goal open (def-eq, no proof term)
       :else
       (let [[ps' new-id] (proof/fresh-mvar-replacing ps simplified (:lctx goal) (:id goal))]
         (-> (proof/assign-mvar ps' (:id goal)
                                {:kind :simp-reduce :eq-proof nil :child new-id
                                 :mpr-level lvl/zero :goal-type goal-type :simplified simplified})
             (proof/record-tactic :dsimp [] (:id goal))))))))
