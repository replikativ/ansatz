;; Extensible deriving framework for auto-generating typeclass instances.
;;
;; Lean 4's `deriving` mechanism auto-generates instances (DecidableEq, BEq,
;; Repr, Inhabited, etc.) for inductive types. This module provides the same
;; capability for Ansatz.
;;
;; Architecture:
;;   - A registry maps class names (symbols) to handler functions
;;   - Each handler: (env, type-name-str, ctor-specs) → env'
;;   - `a/inductive` calls `run-deriving!` after defining the type
;;   - New handlers can be registered via `register-handler!`

(ns ansatz.deriving
  "Extensible deriving framework. Register handlers for typeclass auto-derivation.

   Built-in handlers:
   - DecidableEq: decidable equality for enums and for constructors with fields
     (see derive-decidable-eq!)

   Usage:
     (a/inductive Color [] (red) (green) (blue) :deriving [DecidableEq])

   Extension:
     (deriving/register-handler! 'MyClass my-handler-fn)"
  (:require [ansatz.kernel.expr :as e]
            [ansatz.kernel.reduce :as red]
            [ansatz.kernel.env :as env]
            [ansatz.kernel.name :as name]
            [ansatz.kernel.level :as lvl]
            [ansatz.tactic.instance :as instance]
            [ansatz.tactic.proof :as proof]
            [ansatz.tactic.basic :as basic]
            [ansatz.tactic.extract :as extract]
            [ansatz.kernel.tc :as tc]
            [ansatz.meta.app-builder :as app-builder]
            [ansatz.meta.constructions.util :as u]
            [ansatz.meta.constructions.ctor-elim :as ctor-elim]))

;; ============================================================
;; Handler registry
;; ============================================================

(defonce ^:private handler-registry (atom {}))

(defn register-handler!
  "Register a deriving handler for a typeclass.
   handler-fn: (fn [env type-name-str ctor-specs] env')
   where ctor-specs is the same format passed to define-inductive:
   [[\"ctor1\" []] [\"ctor2\" []] ...] for enums."
  [class-sym handler-fn]
  (swap! handler-registry assoc class-sym handler-fn)
  nil)

(defn run-deriving!
  "Run all requested deriving handlers for a type.
   classes: sequence of symbols, e.g. [DecidableEq BEq]
   Returns the updated env."
  [env type-name-str ctor-specs classes]
  (reduce (fn [env class-sym]
            (if-let [handler (get @handler-registry class-sym)]
              (handler env type-name-str ctor-specs)
              (throw (ex-info (str "No deriving handler registered for: " class-sym)
                              {:class class-sym
                               :available (keys @handler-registry)}))))
          env
          classes))

;; ============================================================
;; DecidableEq handler — for simple enums (zero-field constructors)
;; ============================================================
;;
;; For (a/inductive Color [] (red) (green) (blue)):
;;
;; Generates instDecidableEqColor : DecidableEq Color
;; which is ∀ (a b : Color), Decidable (Eq Color a b)
;;
;; Proof strategy:
;;   1. intro a, intro b
;;   2. cases a → n goals (one per constructor)
;;   3. for each goal: cases b → n sub-goals
;;   4. diagonal (same ctor): apply Decidable.isTrue, then rfl
;;   5. off-diagonal (different ctor): apply Decidable.isFalse, intro h,
;;      then apply Type.noConfusion to h
;;
;; The result is registered as a definition with :hints :abbrev so
;; the decide tactic can evaluate it.

(def ^:private decidable-eq-name (name/from-string "DecidableEq"))
(def ^:private decidable-name (name/from-string "Decidable"))
(def ^:private eq-name (name/from-string "Eq"))
(def ^:private decidable-isTrue-name (name/from-string "Decidable.isTrue"))
(def ^:private decidable-isFalse-name (name/from-string "Decidable.isFalse"))

(defn- find-fvar-by-name
  "Find the most recently allocated fvar with the given name in goal's lctx."
  [goal fvar-name]
  (:id (red/find-from-user-name? (:lctx goal) fvar-name)))

(defn- close-diagonal-goal
  "Close a goal of form Decidable (Eq T ctor ctor) with isTrue + rfl."
  [ps]
  (let [;; apply Decidable.isTrue — no level params
        ps (basic/apply-tac ps (e/const' decidable-isTrue-name []))
        ;; rfl closes the Eq goal
        ps (basic/rfl ps)]
    ps))

(def ^:private false-name (name/from-string "False"))

(defn- close-off-diagonal-goal
  "Close a goal of form Decidable (Eq T ctor_i ctor_j) where i≠j with isFalse, intro h and
   AppBuilder.mkNoConfusion (ansatz.meta.app-builder), which handles parameters."
  [ps]
  (let [ps (basic/apply-tac ps (e/const' decidable-isFalse-name []))
        ps (basic/intro ps "h")
        goal (proof/current-goal ps)
        h-fvar-id (find-fvar-by-name goal "h")
        h-decl (get (:lctx goal) h-fvar-id)
        [_ [t ci cj]] (e/get-app-fn-args (:type h-decl))
        ctx (atom (tc/attach-lctx (tc/mk-tc-state (:env ps)) (:lctx goal)))
        _ (swap! (:next-id @ctx) max (:next-id ps 1))
        [th targs] (e/get-app-fn-args t)
        tn (e/const-name th)
        has? #(some? (env/lookup (:env ps) %))
        term (if (and (empty? targs) (not (and (has? (name/from-string "noConfusion_of_Nat")) (has? (name/mk-str tn "ctorIdx"))
                                               (has? (name/from-string "False.elim"))))
                      (has? (name/mk-str tn "noConfusion")))
               ;; a reduced environment without the tag: the type's own noConfusion, as before
               (e/app* (e/const' (name/mk-str tn "noConfusion") (into [lvl/zero] (e/const-levels th)))
                       (e/const' false-name []) ci cj (e/fvar h-fvar-id))
               (app-builder/mk-no-confusion ctx (e/const' false-name []) t ci cj (e/fvar h-fvar-id)))]
    (basic/exact (assoc ps :env (:env @ctx)) term)))

(defn- try-close-goal
  "Try to close the current goal — first as diagonal (isTrue+rfl),
   falling back to off-diagonal (isFalse+noConfusion)."
  [ps]
  (basic/first-tac
   ps
   (fn [ps'] (close-diagonal-goal ps'))
   (fn [ps'] (close-off-diagonal-goal ps'))))

(defn- instance-name
  "Lean's instance naming (Elab/DeclNameGen mkBaseNameWithSuffix, Util mkUnusedBaseName): in the
   type's namespace, `inst` + class + the type's last component with its first letter
   capitalized (`N.color` → `N.instDecidableEqColor`); an occupied name gets `_1`, `_2`, …"
  [env type-name-str cls]
  (let [n (name/from-string type-name-str)
        last-s (.str ^ansatz.kernel.Name n)
        ;; String.capitalize: only an ASCII a–z initial is uppercased
        c0 (.charAt ^String last-s 0)
        base (str "inst" cls (if (<= (int \a) (int c0) (int \z)) (Character/toUpperCase c0) c0) (subs last-s 1))
        cand #(name/mk-str (.prefix ^ansatz.kernel.Name n) (if (zero? %) base (str base "_" %)))]
    (first (remove #(env/lookup env %) (map cand (range))))))

(defn- mk-enum-of-nat
  "DecEq.lean mkEnumOfNat / mkEnumOfNatThm for an enumeration type: `T.ofNat : Nat → T`
   (a balanced `bif n.ble i` lookup tree, Meta/NatTable.lean) and
   `T.ofNat_ctorIdx : ∀ x, T.ofNat x.ctorIdx = x` (by cases)."
  [env type-name-str]
  (let [tn (name/from-string type-name-str)
        ^ansatz.kernel.ConstantInfo info (env/lookup! env tn)
        lps (vec (.levelParams info)) us (mapv lvl/param lps)
        t (e/const' tn us)
        ctx (u/context env)
        level (u/get-level ctx t)
        nat (e/const' (name/from-string "Nat") [])
        ctors (mapv #(e/const' % us) (.ctors info))
        n (u/local-decl ctx "n" nat)
        ;; Meta/NatTable.lean mkNatLookupTable: a balanced `bif n.ble mid` tree
        body (ctor-elim/mk-nat-lookup-table ctx n t ctors)
        of-nat (name/mk-str tn "ofNat")
        env (env/check-constant env (env/mk-def of-nat lps (e/arrow nat t) (u/mk-lambda-fvars ctx [n] body)
                                                :hints :abbrev))
        x-ty t
        thm-type (e/forall' "x" x-ty
                            (e/app* (e/const' eq-name [level]) t
                                    (e/app (e/const' of-nat us)
                                           (e/app (e/const' (name/mk-str tn "ctorIdx") us) (e/bvar 0)))
                                    (e/bvar 0))
                            :default)
        [ps _] (proof/start-proof env thm-type)
        ps (basic/intros ps ["x"])
        ps (basic/cases ps (find-fvar-by-name (proof/current-goal ps) "x"))
        ps (basic/all-goals ps basic/rfl)]
    (env/check-constant env (env/mk-thm (name/mk-str tn "ofNat_ctorIdx") lps thm-type (extract/verify ps)))))

(defn- instance-fvar-ids [x]
  (let [ids (volatile! #{})]
    ((requiring-resolve 'ansatz.meta.fvar-subst/map-expr-fvars) (fn [id] (vswap! ids conj id) (e/fvar id)) x)
    @ids))

(defn- synth-decidable-eq [ctx t]
  (let [goal (e/app (e/const' decidable-eq-name [(u/get-level ctx t)]) t)
        env (:env @ctx)]
    (or (instance/synthesize* @ctx env (instance/index-for env) goal 0)
        (throw (ex-info (str "derive DecidableEq: failed to synthesize " (e/->string goal))
                        {:kind :deriving :goal goal})))))

(defn- derive-decidable-eq-fields
  "DecEq.lean mkDecEq for a type whose constructors have fields: `<inst>.decEq : ∀ {params}
   [DecidableEq α]… (x x_1 : T params), Decidable (x = x_1)` by recursion on `x` (motive
   `fun x => ∀ y, Decidable (x = y)`, so a recursive field is decided by its induction
   hypothesis) and cases on `y`: different constructors are distinct (noConfusion); equal ones
   compare the fields left to right with `dite` (a field's own `DecidableEq`), `isTrue` by
   congruence, `isFalse` through the constructor's injectivity theorem. Then the instance
   `<inst> := <inst>.decEq`. Supported: no indices, fields whose types do not depend on earlier
   fields, recursion only at the type itself (no nested or reflexive occurrences)."
  [env type-name-str]
  (let [tn (name/from-string type-name-str)
        ^ansatz.kernel.ConstantInfo info (env/lookup! env tn)
        _ (when (pos? (.numIndices info))
            (throw (ex-info (str "derive DecidableEq: " type-name-str " is an indexed family — not supported")
                            {:type type-name-str})))
        _ (when (or (> (count (.all info)) 1) (pos? (.numNested info)))
            (throw (ex-info (str "derive DecidableEq: " type-name-str " is mutual or nested — not supported")
                            {:type type-name-str})))
        lps (vec (.levelParams info)) us (mapv lvl/param lps)
        ctx (u/context env)
        [params _] (u/forall-telescope ctx (.type info) (.numParams info))
        _ (u/implicit! ctx params)
        insts (vec (keep (fn [p]
                           (when (e/sort? (u/whnf ctx (u/infer-type ctx p)))
                             (u/local-decl ctx "inst"
                                           (e/app (e/const' decidable-eq-name [(u/get-level ctx p)]) p)
                                           :inst-implicit)))
                         params))
        tp (u/app (e/const' tn us) params)
        tl (u/get-level ctx tp)
        prop-type? (lvl/level-zero? tl)
        ;; Lean's telescopes are scoped: a branch's fields are never local instances of another
        scoped (fn [f] (let [saved (:lctx @ctx)] (try (f) (finally (swap! ctx assoc :lctx saved)))))
        single? (= 1 (count (.ctors info)))
        eq (fn [a b] (e/app* (e/const' eq-name [tl]) tp a b))
        decidable (fn [prop] (e/app (e/const' decidable-name []) prop))
        is-true (fn [prop h] (e/app* (e/const' decidable-isTrue-name []) prop h))
        is-false (fn [prop h] (e/app* (e/const' decidable-isFalse-name []) prop h))
        false-c (e/const' false-name [])
        x (u/local-decl ctx "x" tp)
        motive-body (fn [x] (let [y (u/local-decl ctx "y" tp)] (u/mk-forall-fvars ctx [y] (decidable (eq x y)))))
        motive (u/mk-lambda-fvars ctx [x] (motive-body x))
        mlevel (u/get-level ctx (motive-body x))
        rec-head (when-not prop-type? (u/app (e/const' (name/mk-str tn "rec") (into [mlevel] us)) (concat params [motive])))
        [minors _] (if prop-type? [[] nil] (u/forall-telescope ctx (u/infer-type ctx rec-head) (count (.ctors info))))
        ctors (vec (.ctors info))
        ;; the fields of a constructor application's minor, opened
        open-minor (fn [m n] (first (u/forall-telescope ctx (u/infer-type ctx m) n)))
        minor-vals
        (if prop-type? []
            (mapv
             (fn [ci m]
               (scoped (fn []
                         (let [c (env/lookup! env ci)
                               nf (.numFields c)
                 ;; the fields, then one IH per recursive field (the motive's own binder `y`
                 ;; must stay closed)
                               ;; (counted in its own scope: binders opened here are no local
                               ;; instances for the synthesis below)
                               k (scoped (fn []
                                           (count (filter #(let [t (u/infer-type ctx %)]
                                                             (or (tc/is-def-eq @ctx t tp)
                                                                 (and (e/forall? (u/whnf ctx t))
                                                                      (let [[_ b] (u/forall-telescope ctx t)] (tc/is-def-eq @ctx b tp)))))
                                                          (first (u/forall-telescope ctx (u/instantiate-forall ctx (.type c) params) nf))))))
                               ys (open-minor m (+ nf k))
                               as (subvec ys 0 nf) ihs (subvec ys nf)
                               _ (doseq [[i a] (map-indexed vector as)]
                                   (let [t (u/infer-type ctx a)
                           ;; `optParam T d`: only T is the field's type
                                         [th targs] (e/get-app-fn-args t)
                                         t (if (and (e/const? th) (= "optParam" (str (e/const-name th))) (= 2 (count targs))) (first targs) t)]
                                     (when (some (set (map e/fvar-id (subvec as 0 i))) (instance-fvar-ids t))
                                       (throw (ex-info (str "derive DecidableEq: " ci " has a field whose type depends on an earlier field — not supported")
                                                       {:constructor (str ci)})))))
                 ;; recursive fields (type `T params`) in order, paired with their IHs
                               rec-fields (filterv #(tc/is-def-eq @ctx (u/infer-type ctx %) tp) as)
                               _ (when-not (= (count rec-fields) (count ihs))
                                   (throw (ex-info (str "derive DecidableEq: " ci " has a reflexive or nested recursive field — not supported")
                                                   {:constructor (str ci)})))
                               ih-of (zipmap rec-fields ihs)
                               c-as (u/app (e/const' ci us) (concat params as))
                               y (u/local-decl ctx "x_1" tp)
                               y-motive (let [z (u/local-decl ctx "y" tp)] (u/mk-lambda-fvars ctx [z] (decidable (eq c-as z))))
                               cases-head (u/app (e/const' (name/mk-str tn "casesOn") (into [(lvl/succ lvl/zero)] us))
                                                 (concat params [y-motive y]))
                               [y-minors _] (u/forall-telescope ctx (u/infer-type ctx cases-head) (count ctors))
                               y-vals
                               (mapv
                                (fn [dj ym]
                                  (scoped (fn []
                                            (let [bs (open-minor ym (.numFields ^ansatz.kernel.ConstantInfo (env/lookup! env dj)))
                                                  d-bs (u/app (e/const' dj us) (concat params bs))
                                                  goal (eq c-as d-bs)]
                                              (u/mk-lambda-fvars
                                               ctx bs
                                               (if (not= dj ci)
                                                 (let [h (u/local-decl ctx "h" goal)]
                                                   (is-false goal (u/mk-lambda-fvars ctx [h] (app-builder/mk-no-confusion ctx false-c tp c-as d-bs h))))
                         ;; compare the fields left to right
                                                 (let [decided (filterv #(not (lvl/level-zero? (u/get-level ctx (u/infer-type ctx %)))) as)
                                                       n-eqs (count decided)
                               ;; the i-th field equality from `h : C as = C bs`: for a structure the
                               ;; projection's congruence (classes have no C.inj), otherwise the k-th
                               ;; conjunct of C.inj's `a₁ = b₁ ∧ …`
                                                       field-eq
                                                       (fn [h i]
                                                         (if single?
                                                           (let [a (nth decided i)
                                                                 at (u/infer-type ctx a)
                                                                 z (u/local-decl ctx "z" tp)
                                                                 f (u/mk-lambda-fvars ctx [z] (e/proj tn (.indexOf ^java.util.List as a) z))]
                                                             (u/app (u/const' "congrArg" [tl (u/get-level ctx at)]) [tp at c-as d-bs f h]))
                                                           (let [p (u/app (e/const' (name/mk-str ci "inj") us) (concat params as bs [h]))
                                                                 p (reduce (fn [p _] (e/proj (name/from-string "And") 1 p)) p (range i))]
                                                             (if (= i (dec n-eqs)) p (e/proj (name/from-string "And") 0 p)))))
                                                       b-of (zipmap as bs)
                                                       congr-proof
                                                       (fn [hs]
                                                         (let [f0 (u/app (e/const' ci us) params)]
                                                           (first
                                                            (reduce (fn [[pf f g] a]
                                                                      (let [b (b-of a)
                                                                            h (or (hs a) (u/mk-eq-refl ctx a))
                                                                            at (u/infer-type ctx a)
                                                                            bt (u/infer-type ctx (u/app f [a]))
                                                                            pf' (u/app (u/const' "congr" [(u/get-level ctx at) (u/get-level ctx bt)])
                                                                                       [at bt f g a b pf h])]
                                                                        [pf' (u/app f [a]) (u/app g [b])]))
                                                                    [(u/mk-eq-refl ctx f0) f0 f0] as))))
                                                       step (fn step [i hs]
                                                              (if (= i n-eqs)
                                                                (is-true goal (congr-proof hs))
                                                                (let [a (nth decided i) b (b-of a)
                                                                      at (u/infer-type ctx a)
                                                                      ea (e/app* (e/const' eq-name [(u/get-level ctx at)]) at a b)
                                                                      d (if-let [ih (ih-of a)] (u/app ih [b]) (u/app (synth-decidable-eq ctx at) [a b]))
                                                                      hy (u/local-decl ctx (str "h_" (inc i)) ea)
                                                                      yes (u/mk-lambda-fvars ctx [hy] (step (inc i) (assoc hs a hy)))
                                                                      hn (u/local-decl ctx (str "n_" (inc i)) (e/arrow ea false-c))
                                                                      h (u/local-decl ctx "h" goal)
                                                                      no (u/mk-lambda-fvars ctx [hn] (is-false goal (u/mk-lambda-fvars ctx [h] (u/app hn [(field-eq h i)]))))]
                                                                  (u/app (u/const' "dite" [(lvl/succ lvl/zero)]) [(decidable goal) ea d yes no]))))]
                                                   (step 0 {}))))))))
                                ctors y-minors)]
                           (u/mk-lambda-fvars ctx (into as ihs) (u/mk-lambda-fvars ctx [y] (u/app cases-head y-vals)))))))
             ctors minors))
        x0 (u/local-decl ctx "x" tp)
        x1 (u/local-decl ctx "x_1" tp)
        inst-name (instance-name env type-name-str "DecidableEq")
        dec-eq-name (name/mk-str inst-name "decEq")
        binders (vec (concat params insts))
        dec-eq-type (u/mk-forall-fvars ctx (into binders [x0 x1]) (decidable (eq x0 x1)))
        ;; a proposition: any two proofs are equal (proof irrelevance), with no recursor to
        ;; get stuck on an opaque proof
        dec-eq-val (u/mk-lambda-fvars ctx (into binders [x0 x1])
                                      (if prop-type?
                                        (is-true (eq x0 x1) (u/app (e/const' (name/from-string "Eq.refl") [tl]) [tp x0]))
                                        (u/app rec-head (concat minor-vals [x0 x1]))))
        env (env/check-constant env (env/mk-def dec-eq-name lps dec-eq-type dec-eq-val :hints :abbrev))
        inst-type (u/mk-forall-fvars ctx binders (e/app (e/const' decidable-eq-name [tl]) tp))
        inst-val (u/mk-lambda-fvars ctx binders (u/app (e/const' dec-eq-name us) binders))
        env (-> (env/check-constant env (env/mk-def inst-name lps inst-type inst-val :hints :abbrev))
                (instance/register-instance inst-name))]
    (println "✓ deriving DecidableEq" type-name-str)
    env))

(defn derive-decidable-eq!
  "Derive a DecidableEq instance (Lean Elab/Deriving/DecEq.lean). A type whose constructors have
   fields gets `<inst>.decEq` and `<inst> := <inst>.decEq` (derive-decidable-eq-fields: no
   indices, no mutual/nested/reflexive recursion, fields not depending on earlier ones; the
   distinct-constructor cases are quadratic in the constructor count — Lean switches to a tag
   comparison from 10 constructors). For a fieldless inductive type:
   `<ns>.instDecidableEq<T> : ∀ {params} [DecidableEq α]…, DecidableEq (T params)`, a type
   parameter getting a `[DecidableEq α]` binder as in Lean, at the type's universe parameters;
   for an enumeration also `T.ofNat` and `T.ofNat_ctorIdx`. Registered as an instance.

   Args:
     env           - kernel environment (must already contain the inductive)
     type-name-str - e.g. \"N.Color\"
     ctor-specs    - e.g. [[\"red\" []] [\"green\" []] [\"blue\" []]]

   Returns: updated env with the instance added."
  [env type-name-str ctor-specs]
  ;; a constructor with fields (a promoted index is a parameter, not a field): DecEq.lean mkDecEq
  (if (some #(pos? (.numFields ^ansatz.kernel.ConstantInfo (env/lookup! env %)))
            (.ctors ^ansatz.kernel.ConstantInfo (env/lookup! env (name/from-string type-name-str))))
    (derive-decidable-eq-fields env type-name-str)
    (let [type-nm (name/from-string type-name-str)
          ^ansatz.kernel.ConstantInfo ind-ci (env/lookup! env type-nm)
          _ (when (pos? (.numIndices ind-ci))
              (throw (ex-info (str "derive DecidableEq: " type-name-str " is an indexed family — not supported")
                              {:type type-name-str})))
          ind-levels (vec (.levelParams ind-ci))
          ctx (u/context env)
          [params _] (u/forall-telescope ctx (.type ind-ci) (.numParams ind-ci))
          _ (u/implicit! ctx params)
        ;; Lean mkInstImplicitBinders: `[DecidableEq α]` for each type parameter
          insts (vec (keep (fn [p]
                             (when (e/sort? (u/whnf ctx (u/infer-type ctx p)))
                               (u/local-decl ctx "inst"
                                             (e/app (e/const' decidable-eq-name [(u/get-level ctx p)]) p)
                                             :inst-implicit)))
                           params))
          type-const (u/app (e/const' type-nm (mapv lvl/param ind-levels)) params)
          eq-level (u/get-level ctx type-const)
          a (u/local-decl ctx "a" type-const)
          b (u/local-decl ctx "b" type-const)
          goal-type (u/mk-forall-fvars
                     ctx (into params (concat insts [a b]))
                     (e/app (e/const' decidable-name [])
                            (e/app* (e/const' eq-name [eq-level]) type-const a b)))
          [ps _root-id] (proof/start-proof env goal-type)
          ps (basic/intros ps (into (mapv #(str (:name (u/decl ctx %))) (concat params insts)) ["a" "b"]))
          goal (proof/current-goal ps)
          ps (basic/cases ps (find-fvar-by-name goal "a"))
          ps (basic/all-goals ps (fn [ps']
                                   (basic/cases ps' (find-fvar-by-name (proof/current-goal ps') "b"))))
          ps (basic/all-goals ps try-close-goal)]
      (when-not (proof/solved? ps)
        (throw (ex-info (str "derive DecidableEq: proof incomplete for " type-name-str
                             "\n" (proof/format-goals ps))
                        {:type type-name-str})))
      (let [term (extract/verify ps)
            inst-name (instance-name (:env ps) type-name-str "DecidableEq")
          ;; Elab/Deriving/DecEq.lean:mkDecEqInstance uses the class application,
          ;; so the registry indexes this dictionary under DecidableEq.
            inst-type (u/mk-forall-fvars ctx (into params insts)
                                         (e/app (e/const' decidable-eq-name [eq-level]) type-const))
            ci (env/mk-def inst-name ind-levels inst-type term :hints :abbrev)
            env (-> (env/check-constant (:env ps) ci)
                    (instance/register-instance inst-name))]
        (println "✓ deriving DecidableEq" type-name-str)
      ;; Lean isEnumType (an empty type is not one); a singleton's ofNat needs no lookup table
        (if (and (u/is-enum-type? env ind-ci)
                 (env/lookup env (name/mk-str type-nm "ctorIdx"))
                 (or (= 1 (count (.ctors ind-ci)))
                     (and (env/lookup env (name/from-string "cond")) (env/lookup env (name/from-string "Nat.ble")))))
          (mk-enum-of-nat env type-name-str)
          env)))))

;; ============================================================
;; Register built-in handlers
;; ============================================================

(register-handler! 'DecidableEq derive-decidable-eq!)
