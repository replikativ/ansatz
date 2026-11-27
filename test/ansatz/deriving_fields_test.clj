(ns ansatz.deriving-fields-test
  "`deriving DecidableEq` for constructors with fields and for structures (Lean
   Elab/Deriving/DecEq.lean mkDecEq). Lean parity: test/lean-parity/dsl/deriving_fields.lean."
  (:require [clojure.test :refer [deftest testing is use-fixtures]]
            [ansatz.test-env :as test-env]
            [ansatz.fixtures :as fixtures]
            [ansatz.core :as a]
            [ansatz.kernel.env :as env]
            [ansatz.kernel.expr :as e]
            [ansatz.kernel.name :as name]))

(defn- run [form] (binding [a/*verbose* false *ns* (the-ns 'ansatz.deriving-fields-test)] (eval form)))

(defn- with-env [f]
  (reset! a/ansatz-env @test-env/bundled-init-env)
  (run '(ansatz.core/inductive DfShape [] (circle [r Nat]) (rect [w Nat h Nat]) (dot) :deriving [DecidableEq]))
  (run '(ansatz.core/inductive DfT [α Type] (leaf) (node [a α l (DfT α) r (DfT α)]) :deriving [DecidableEq]))
  (run '(ansatz.core/structure DfP [] (x Nat) (y Bool) :deriving [DecidableEq]))
  (f))

(use-fixtures :once fixtures/isolated-session with-env)

(defn- ci [n] (env/lookup (a/env) (name/from-string n)))
(defn- binders [t] (loop [t t acc []] (if (e/forall? t) (recur (e/forall-body t) (conj acc (e/forall-info t))) acc)))

(defn- decides [n prop expected]
  (run (list 'ansatz.core/theorem (symbol n) []
             (list '= 'Bool (list 'Decidable.decide prop) expected) '(rfl)))
  (some? (ci n)))

(deftest declarations
  (testing "Lean's names: instDecidableEqT and its instDecidableEqT.decEq"
    (doseq [n ["instDecidableEqDfShape" "instDecidableEqDfShape.decEq" "instDecidableEqDfT"
               "instDecidableEqDfT.decEq" "instDecidableEqDfP"]]
      (is (some? (ci n)) n)))
  (testing "{α} [DecidableEq α] (x x_1 : T α)"
    (is (= [:implicit :inst-implicit :default :default] (binders (.type (ci "instDecidableEqDfT.decEq")))))
    (is (= [:implicit :inst-implicit] (binders (.type (ci "instDecidableEqDfT")))))))

(deftest the-kernel-decides
  (testing "fields compared left to right; different constructors are distinct"
    (is (decides "df-1" '(= DfShape (DfShape.rect 1 2) (DfShape.rect 1 2)) 'Bool.true))
    (is (decides "df-2" '(= DfShape (DfShape.rect 1 2) (DfShape.rect 1 3)) 'Bool.false))
    (is (decides "df-3" '(= DfShape (DfShape.circle 1) DfShape.dot) 'Bool.false)))
  (testing "recursive fields by the function itself, the parameter by its instance"
    (is (decides "df-4" '(= (DfT Nat) (DfT.node 1 DfT.leaf DfT.leaf) (DfT.node 1 DfT.leaf DfT.leaf)) 'Bool.true))
    (is (decides "df-5" '(= (DfT Nat) (DfT.node 1 DfT.leaf DfT.leaf)
                            (DfT.node 1 DfT.leaf (DfT.node 2 DfT.leaf DfT.leaf))) 'Bool.false)))
  (testing "a structure"
    (is (decides "df-6" '(= DfP (DfP.mk 1 Bool.true) (DfP.mk 1 Bool.false)) 'Bool.false))))

(deftest unsupported-shapes-are-reported
  (is (thrown-with-msg? Exception #"depends on an earlier field|not supported"
                        (run '(ansatz.core/inductive DfDep [] (mk [n Nat v (Fin n)]) :deriving [DecidableEq])))))
