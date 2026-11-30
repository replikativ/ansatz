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
            [ansatz.kernel.name :as name]
            [ansatz.kernel.tc :as tc]
            [ansatz.meta :as meta]))

(defn- setup [f]
  (binding [a/*verbose* false]
    (a/load-init!)
    (a/defn mt-in-range [i :- Int] Bool (<= i 9223372036854775807))
    (a/defn mt-succ [n :- Nat] Nat (+ n 1))
    (a/theorem mt_Int_lt [x :- Int, y :- Int] (= Prop (Int.lt x y) (< x y)) (rfl))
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
