(ns ansatz.meta-transparency-test
  "Closed comparisons at a restricted transparency (Lean's isDefEq under withReducible) never
   unfold a semireducible definition, and simp's own comparisons and reductions run at that
   transparency. Before, a metavariable-free comparison always went to the kernel's unrestricted
   defeq, so simp's matching unfolded any definition: comparing the two branches of an `if` for
   the equal-branches check of an `if` reduced `↑k ≤ 9223372036854775807` down to `Nat.sub` on
   the literal, one step per unit, and overflowed the stack (found on the recursive models of
   ansatz.clj-model, whose overflow checks are such bounds)."
  (:require [clojure.test :refer [deftest is testing use-fixtures]]
            [ansatz.core :as a]
            [ansatz.fixtures :as fixtures]
            [ansatz.kernel.env :as env]
            [ansatz.kernel.expr :as e]
            [ansatz.kernel.level :as lvl]
            [ansatz.kernel.name :as name]
            [ansatz.kernel.tc :as tc]
            [ansatz.meta :as meta]))

(declare uh-setup!)

(defn- setup [f]
  (binding [a/*verbose* false]
    (a/load-init!)
    (a/defn mt-in-range [i :- Int] Bool (<= i 9223372036854775807))
    (a/defn mt-succ [n :- Nat] Nat (+ n 1))
    (a/theorem mt_Int_lt [x :- Int, y :- Int] (= Prop (Int.lt x y) (< x y)) (rfl))
    (uh-setup!)
    (f)))

(use-fixtures :once fixtures/isolated-session setup)

(defn- c [s] (e/const' (name/from-string s) []))
(defn- nat [n] (e/app* (e/const' (name/from-string "OfNat.ofNat") [ansatz.kernel.level/zero]) (c "Nat") (e/lit-nat n)
                       (e/app (c "instOfNatNat") (e/lit-nat n))))

(defn- defeq-at
  ([mode x y] (defeq-at (a/env) mode x y))
  ([environment mode x y]
   (some? (binding [meta/*transparency* mode]
            (meta/is-def-eq meta/empty-context (tc/mk-tc-state environment) x y)))))

(deftest closed-comparison-respects-transparency
  (let [lhs (e/app (c "mt-succ") (nat 1))]
    (testing "default transparency unfolds a definition"
      (is (defeq-at :default lhs (nat 2))))
    (testing "reducible transparency does not unfold a semireducible definition"
      (is (not (defeq-at :reducible lhs (nat 2))))
      (is (not (defeq-at :instances lhs (nat 2)))))
    (testing "literal arithmetic needs no unfolding (Lean's reduceNat? and isDefEqOffsetNat)"
      ;; @HAdd.hAdd Nat Nat Nat (instHAdd Nat instAddNat) 1 1  =?=  Nat.add 1 1
      ;; Lean v4.36.0: `example : (1 + 1 : Nat) = Nat.add 1 1 := by with_reducible rfl`
      (let [hadd (e/app* (e/const' (name/from-string "HAdd.hAdd") [ansatz.kernel.level/zero ansatz.kernel.level/zero ansatz.kernel.level/zero])
                         (c "Nat") (c "Nat") (c "Nat")
                         (e/app* (e/const' (name/from-string "instHAdd") [ansatz.kernel.level/zero]) (c "Nat") (c "instAddNat"))
                         (nat 1) (nat 1))]
        (is (defeq-at :reducible hadd (e/app* (c "Nat.add") (nat 1) (nat 1))))))
    (testing "Nat offsets need no unfolding (Lean's isDefEqOffsetNat)"
      (is (defeq-at :reducible (e/app (c "Nat.succ") (nat 4)) (nat 5))))))

(deftest an-env-without-statuses-is-not-unrestricted
  ;; Lean has no environment without a reducibility table; an empty one reads every definition as
  ;; semireducible (getReducibilityStatusCore), so a restricted comparison stays restricted
  (let [lhs (e/app (c "mt-succ") (nat 1))
        bare (env/with-extension (a/env) :reducibility-status {})]
    (is (not (defeq-at bare :reducible lhs (nat 2))))
    (is (defeq-at bare :default lhs (nat 2)))
    (testing "a legacy store (no statuses exported) keeps the kernel's unrestricted comparison"
      (is (defeq-at (env/with-extension bare :reducibility-legacy true) :reducible lhs (nat 2))))))

(defn- run-simp
  "Prove `prop` over `params` with `tactics` on a 4 MB stack; :proved, or the exception's class."
  [params prop tactics]
  (let [p (promise)
        t (Thread. nil (bound-fn []
                         (deliver p (try (binding [a/*verbose* false]
                                           (a/prove-theorem (gensym "mt-fact") params prop tactics))
                                         :proved
                                         (catch Throwable x (class x)))))
                   "mt-simp" (long (* 4 1024 1024)))]
    (.start t)
    (deref p 120000 :timeout)))

(deftest simp-does-not-unfold-when-comparing
  (testing "simp's equal-branches check on `if k = 0 then mt-in-range ↑(k + 1) else mt-in-range ↑k`"
    ;; with the kernel's unrestricted defeq this overflowed a 4 MB stack; it now fails at once,
    ;; and simp ends with the goal open (a proof-incomplete error, not a StackOverflowError)
    (is (= clojure.lang.ExceptionInfo
           (run-simp '[k :- Nat]
                     '(= Bool (if (= k 0) (mt-in-range (Int.ofNat (+ k 1))) (mt-in-range (Int.ofNat k))) true)
                     '[(simp)])))))

;; ── Each restricted mode unfolds what Lean's mode unfolds (test/lean/transparency_modes.lean) ──

(def ^:private n-id 9201)

(defn- defeq-with-n
  "`x =?= y` at `mode` in a context with `n : Nat` (fvar `n-id`)."
  [mode x y]
  (let [st (tc/attach-lctx (tc/mk-tc-state (a/env)) {n-id {:tag :local :id n-id :name "n" :type (c "Nat")}})]
    (some? (binding [meta/*transparency* mode]
             (meta/is-def-eq meta/empty-context st x y)))))

(def ^:private l0 ansatz.kernel.level/zero)
(defn- nat-binop [cls inst x y]
  (e/app* (e/const' (name/from-string cls) [l0 l0 l0]) (c "Nat") (c "Nat") (c "Nat")
          (e/app* (e/const' (name/from-string inst) [l0]) (c "Nat") (c (case cls "HSub.hSub" "instSubNat" "HAdd.hAdd" "instAddNat")))
          x y))
(defn- sub [x y] (nat-binop "HSub.hSub" "instHSub" x y))
(defn- add [x y] (nat-binop "HAdd.hAdd" "instHAdd" x y))
(defn- id-of
  "`@id.{u} ty x`, u = 1 (x : Type) unless given."
  ([ty x] (id-of (ansatz.kernel.level/succ l0) ty x))
  ([u ty x] (e/app* (e/const' (name/from-string "id") [u]) ty x)))

(deftest each-mode-unfolds-what-lean-unfolds
  (let [n (e/fvar n-id)]
    (testing "`n - 3 =?= Nat.sub n 3`: Nat.sub and instHSub are instance-reducible"
      (is (not (defeq-with-n :reducible (sub n (nat 3)) (e/app* (c "Nat.sub") n (nat 3)))))
      (is (defeq-with-n :instances (sub n (nat 3)) (e/app* (c "Nat.sub") n (nat 3))))
      (is (defeq-with-n :default (sub n (nat 3)) (e/app* (c "Nat.sub") n (nat 3)))))
    (testing "`id 0 =?= 0`: id is implicit-reducible"
      (is (not (defeq-at :reducible (id-of (c "Nat") (nat 0)) (nat 0))))
      (is (not (defeq-at :instances (id-of (c "Nat") (nat 0)) (nat 0))))
      (is (defeq-at :implicit (id-of (c "Nat") (nat 0)) (nat 0))))
    (testing "`n - 65536 + 65536 =?= n` fails at once at reducible and instances transparency"
      (is (not (defeq-with-n :reducible (add (sub n (nat 65536)) (nat 65536)) n)))
      (is (not (defeq-with-n :instances (add (sub n (nat 65536)) (nat 65536)) n))))))

(deftest implicit-arguments-are-compared-at-implicit-transparency
  ;; Lean v4.36.0 ExprDefEq.lean isDefEqArgs (respectTransparency, implicitBump): an implicit
  ;; argument is compared at `.implicit`, an explicit one at the caller's transparency
  (let [list-nil (fn [ty] (e/app (e/const' (name/from-string "List.nil") [l0]) ty))
        pair (fn [x y] (e/app* (e/const' (name/from-string "Prod.mk") [l0 l0]) (c "Nat") (c "Nat") x y))]
    (testing "`@List.nil (id Nat) =?= @List.nil Nat`: the type is an implicit argument"
      (is (defeq-at :reducible (list-nil (id-of (ansatz.kernel.level/succ (ansatz.kernel.level/succ l0))
                                                (e/sort' (ansatz.kernel.level/succ l0)) (c "Nat")))
            (list-nil (c "Nat")))))
    (testing "`(id 0, 1) =?= (0, 1)`: the component is an explicit argument"
      (is (not (defeq-at :reducible (pair (id-of (c "Nat") (nat 0)) (nat 1)) (pair (nat 0) (nat 1))))))))

(deftest numerals-are-compared-by-value-at-every-subterm
  ;; Lean v4.36.0 ExprDefEq.lean isExprDefEqExpensive: isDefEqOffset (Meta/Offset.lean evalNat)
  ;; at each comparison, not only at the top
  (let [n (e/fvar n-id)
        one-list (fn [x] (e/app* (e/const' (name/from-string "List.cons") [l0]) (c "Nat") x
                                 (e/app (e/const' (name/from-string "List.nil") [l0]) (c "Nat"))))]
    (testing "`[OfNat.ofNat Nat 5 _] =?= [5]`"
      (is (defeq-at :reducible (one-list (nat 5)) (one-list (e/lit-nat 5)))))
    (testing "`[n + 2] =?= [Nat.succ (n + 1)]`"
      (is (defeq-with-n :reducible (one-list (add n (nat 2))) (one-list (e/app (c "Nat.succ") (add n (nat 1)))))))
    (testing "`[n + 2] =?= [n + 3]` is refused"
      (is (not (defeq-with-n :reducible (one-list (add n (nat 2))) (one-list (add n (nat 3)))))))))

(deftest an-assignment-compares-types-at-instances-for-an-instance
  ;; Lean v4.36.0 ExprDefEq.lean checkTypesAndAssign: `decide_eq_true_eq`'s `[Decidable p]`, with
  ;; `p := Int.lt x 100`, takes `Int.decLt x 100 : Decidable (x < 100)`; LT.lt unfolds through
  ;; its instance at `.instances` (test/lean/transparency_modes.lean)
  (is (= :proved
         (run-simp '[x :- Int, h :- (= Bool (Decidable.decide (Int.lt x 100) (Int.decLt x 100)) true)]
                   '(< x 100) '[(simp [mt_Int_lt] at h) (exact h)]))))

(deftest not-unifies-with-its-arrow-through-inits-hint
  ;; Lean v4.36.0: `Not` is only @[implicit_reducible] (Prelude), so `.reducible` and `.instances`
  ;; do not unfold it; Init/Hints.lean's `unif_hint (p : Prop) where ⊢ Not p =?= p → False`
  ;; makes `¬p =?= (p → False)` succeed there anyway (ExprDefEq.lean isDefEqOnFailure →
  ;; tryUnificationHints, either side). test/lean/transparency_modes.lean
  (let [n (e/fvar n-id)
        eq0 (e/app* (e/const' (name/from-string "Eq") [(ansatz.kernel.level/succ l0)]) (c "Nat") n (nat 0))
        arrow (fn [p] (e/forall' "h" p (c "False") :default))
        neg (fn [p] (e/app (c "Not") p))
        ne0 (e/app* (e/const' (name/from-string "Ne") [(ansatz.kernel.level/succ l0)]) (c "Nat") n (nat 0))
        and-true (fn [p] (e/app* (c "And") p (c "True")))]
    (doseq [mode [:reducible :instances]]
      (testing (str mode " `¬(n = 0) =?= (n = 0 → False)`, both ways")
        (is (defeq-with-n mode (neg eq0) (arrow eq0)))
        (is (defeq-with-n mode (arrow eq0) (neg eq0))))
      (testing (str mode " `n ≠ 0 =?= (n = 0 → False)`: `Ne` is reducible, then the hint")
        (is (defeq-with-n mode ne0 (arrow eq0))))
      (testing (str mode " below a head: `(¬(n = 0) ∧ True) =?= ((n = 0 → False) ∧ True)`")
        (is (defeq-with-n mode (and-true (neg eq0)) (and-true (arrow eq0)))))
      (testing (str mode " the hint does not equate `¬(n = 0)` with `n = 0 → True`")
        (is (not (defeq-with-n mode (neg eq0) (e/forall' "h" eq0 (c "True") :default))))))
    (testing "with a metavariable: `?p → False =?= ¬(n = 0)` assigns `?p := n = 0`"
      (let [st (tc/attach-lctx (tc/mk-tc-state (a/env)) {n-id {:tag :local :id n-id :name "n" :type (c "Nat")}})
            mid 9301
            mctx (meta/add-expr-mvar-decl meta/empty-context mid (e/sort' l0) (:lctx st))
            mctx' (binding [meta/*transparency* :reducible]
                    (meta/is-def-eq mctx st (arrow (e/mvar mid)) (neg eq0)))]
        (is (some? mctx'))
        (is (= eq0 (meta/zonk-expr mctx' (e/mvar mid))))))))

;; ── Unification hints as Lean v4.36.0 has them (Meta/UnificationHint.lean) ─────────────────────
;; Init's hint comes from the environment (its declaration and `@[unification_hint]` row are in the
;; bundled Init tier), the hints are a discrimination tree keyed by each pattern's left-hand side,
;; a query is keyed after reduceDT, and `a/unif-hint` is Lean's `unif_hint` command (validated
;; when declared). test/lean/unification_hints.lean is the Lean pair.

(defn- eq-nat [x y] (e/app* (e/const' (name/from-string "Eq") [(lvl/succ lvl/zero)]) (c "Nat") x y))
(defn- arrow [p q] (e/forall' "h" p q :default))
(defn- pair [x y] (e/app* (e/const' (name/from-string "Prod.mk") [lvl/zero lvl/zero])
                          (c "Nat") (c "Nat") x y))

(def ^:private init-hint "hint._@.Init.Hints.1215944719._hygCtx._hyg.3")

(defn- add-def [environment n type value hints]
  (env/check-constant environment (env/mk-def (name/from-string n) [] type value :hints hints)))

(defn- uh-setup! []
  ;; the definitions of test/lean/unification_hints.lean: def uhNot (p : Prop) : Prop := p → False
  ;; (semireducible), abbrev uhNot' (p : Prop) : Prop := uhNot p, def uhFst (p : Nat × Nat) : Nat := p.1
    (let [prop (e/sort' lvl/zero)
          nat2 (e/app* (e/const' (name/from-string "Prod") [lvl/zero lvl/zero]) (c "Nat") (c "Nat"))]
      (swap! ansatz.state/ansatz-env
             (fn [environment]
               (-> environment
                   (add-def "uhNot" (arrow prop prop) (e/lam "p" prop (arrow (e/bvar 0) (c "False")) :default) {:regular 1})
                   (add-def "uhNot'" (arrow prop prop) (e/lam "p" prop (e/app (c "uhNot") (e/bvar 0)) :default) :abbrev)
                   (meta/set-reducible (name/from-string "uhNot'"))
                   (add-def "uhFst" (arrow nat2 (c "Nat"))
                            (e/lam "p" nat2 (e/app* (e/const' (name/from-string "Prod.fst") [lvl/zero lvl/zero])
                                                    (c "Nat") (c "Nat") (e/bvar 0)) :default)
                            {:regular 1}))))))

(defn- hint-names [environment]
  (letfn [(values [node] (concat (:values node) (mapcat values (vals (:children node)))))]
    (mapv (comp str :name) (values (:tree (env/get-extension environment :unification-hints))))))

(deftest inits-hint-comes-from-the-environment
  ;; Lean: Init/Hints.lean's declaration and its unificationHintExtension entry are imported with
  ;; Init; the bundled tier carries both (export + `unification-hint` attribute row)
  (let [environment (a/env)]
    (is (some? (env/lookup environment (name/from-string init-hint))))
    (is (some #{init-hint} (hint-names environment)))
    (is (nil? (env/get-extension environment :unification-hints-legacy)))
    (testing "`¬(1 = 1) =?= (1 = 1 → False)` at reducible, both ways"
      (let [p (eq-nat (nat 1) (nat 1))]
        (is (defeq-at :reducible (e/app (c "Not") p) (arrow p (c "False"))))
        (is (defeq-at :reducible (arrow p (c "False")) (e/app (c "Not") p)))))))

(deftest a-legacy-corpus-gets-inits-hint-from-code
  ;; LEGACY: an attribute corpus without `unification-hint` rows (a store imported before them)
  (let [tuples (vec (remove #(= "unification-hint" (first %)) ((requiring-resolve 'ansatz.attrs/bundled-attrs))))
        [base _] ((requiring-resolve 'ansatz.attrs/import-attr-tuples)
                  (env/with-extension (a/env) :unification-hints nil) tuples {})
        legacy (meta/with-legacy-init-hint base)]
    (is (empty? (hint-names base)))
    (is (true? (env/get-extension legacy :unification-hints-legacy)))
    (is (= [init-hint] (hint-names legacy)))
    (let [p (eq-nat (nat 1) (nat 1))]
      (is (some? (binding [meta/*transparency* :reducible]
                   (meta/is-def-eq meta/empty-context (tc/mk-tc-state legacy) (e/app (c "Not") p) (arrow p (c "False")))))))))

(deftest unif-hint-command
  (binding [a/*verbose* false]
    (let [p (eq-nat (nat 1) (nat 1))]
      (testing "without the hint `.reducible` does not unfold `uhNot`"
        (is (not (defeq-at :reducible (e/app (c "uhNot") p) (arrow p (c "False"))))))
      (a/unif-hint uhNotHint [p :- Prop] (=?= (uhNot p) (=> p False)))
      (is (some #{"uhNotHint"} (hint-names (a/env))))
      (testing "the hint, either side"
        (is (defeq-at :reducible (e/app (c "uhNot") p) (arrow p (c "False"))))
        (is (defeq-at :reducible (arrow p (c "False")) (e/app (c "uhNot") p))))
      (testing "through the reducible `uhNot'`"
        (is (defeq-at :reducible (e/app (c "uhNot'") p) (arrow p (c "False")))))
      (testing "getMatch keys the query after reduceDT: `uhNot' p` is keyed as `uhNot p`"
        (is (= ["uhNotHint"] (mapv (comp str :name) (meta/hint-candidates (a/env) (e/app (c "uhNot'") p)))))
        (is (empty? (meta/hint-candidates (a/env) (c "True")))))
      (testing "the pattern decides: not `p → True`"
        (is (not (defeq-at :reducible (e/app (c "uhNot") p) (arrow p (c "True"))))))
      (testing "with a metavariable (the Meta unifier): `?q → False =?= uhNot (1 = 1)`"
        (let [mid 9401
              mctx (meta/add-expr-mvar-decl meta/empty-context mid (e/sort' lvl/zero) {})
              mctx' (binding [meta/*transparency* :reducible]
                      (meta/is-def-eq mctx (tc/mk-tc-state (a/env)) (arrow (e/mvar mid) (c "False")) (e/app (c "uhNot'") p)))]
          (is (some? mctx'))
          (is (= p (meta/zonk-expr mctx' (e/mvar mid))))))))
  (testing "constraints are unified after the pattern"
    (a/unif-hint uhFstHint [p :- (Prod Nat Nat), x :- Nat, y :- Nat]
                 (=?= p (Prod.mk x y))
                 (=?= (uhFst p) x))
    (is (defeq-at :reducible (e/app (c "uhFst") (pair (nat 3) (nat 4))) (nat 3)))
    (is (not (defeq-at :reducible (e/app (c "uhFst") (pair (nat 3) (nat 4))) (nat 4)))))
  (testing "a hint is validated when it is declared (Lean validateHint)"
    (let [before (a/env)]
      (is (thrown-with-msg? clojure.lang.ExceptionInfo #"invalid unification hint, failed to unify pattern"
                            (a/unif-hint uhBadHint [p :- Prop] (=?= (uhNot p) (=> p True)))))
      (is (identical? before (a/env))))))
