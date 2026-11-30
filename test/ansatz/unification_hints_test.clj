(ns ansatz.unification-hints-test
  "Unification hints as Lean v4.36.0 has them (Meta/UnificationHint.lean): Init's hint comes from
   the environment (its declaration and `@[unification_hint]` row are in the bundled Init tier),
   the hints are a discrimination tree keyed by each pattern's left-hand side, a query is keyed
   after reduceDT, and `a/unif-hint` is Lean's `unif_hint` command (validated when declared).
   test/lean/unification_hints.lean is the Lean pair."
  (:require [clojure.test :refer [deftest is testing use-fixtures]]
            [ansatz.core :as a]
            [ansatz.fixtures :as fixtures]
            [ansatz.kernel.env :as env]
            [ansatz.kernel.expr :as e]
            [ansatz.kernel.level :as lvl]
            [ansatz.kernel.name :as name]
            [ansatz.kernel.tc :as tc]
            [ansatz.meta :as meta]))

(defn- c [s] (e/const' (name/from-string s) []))
(defn- nat [n] (e/app* (e/const' (name/from-string "OfNat.ofNat") [lvl/zero]) (c "Nat") (e/lit-nat n)
                       (e/app (c "instOfNatNat") (e/lit-nat n))))
(defn- eq-nat [x y] (e/app* (e/const' (name/from-string "Eq") [(lvl/succ lvl/zero)]) (c "Nat") x y))
(defn- arrow [p q] (e/forall' "h" p q :default))
(defn- pair [x y] (e/app* (e/const' (name/from-string "Prod.mk") [lvl/zero lvl/zero])
                          (c "Nat") (c "Nat") x y))

(def ^:private init-hint "hint._@.Init.Hints.1215944719._hygCtx._hyg.3")

(defn- add-def [environment n type value hints]
  (env/check-constant environment (env/mk-def (name/from-string n) [] type value :hints hints)))

(defn- setup [f]
  (binding [a/*verbose* false]
    (a/load-init!)
    ;; def myNot (p : Prop) : Prop := p → False      (semireducible)
    ;; abbrev myNot' (p : Prop) : Prop := myNot p      (reducible)
    ;; def myFst (p : Nat × Nat) : Nat := p.1          (semireducible)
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
                            {:regular 1})))))
    (f)))

(use-fixtures :once fixtures/isolated-session setup)

(defn- defeq-at [mode x y]
  (some? (binding [meta/*transparency* mode]
           (meta/is-def-eq meta/empty-context (tc/mk-tc-state (a/env)) x y))))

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
