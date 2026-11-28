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

(defn- root-msg [f] (try (f) nil (catch Throwable ex (ex-message (last (take-while some? (iterate ex-cause ex)))))))

(deftest unsupported-shapes-are-reported
  (is (re-find #"DfDep.mk has a field whose type depends on an earlier field"
               (str (root-msg #(run '(ansatz.core/inductive DfDep [] (mk [n Nat v (Fin n)]) :deriving [DecidableEq]))))))
  (is (re-find #"indexed family"
               (str (root-msg #(run '(ansatz.core/inductive DfIx [] :indices [k Nat] :promote-indices? false
                                                            (mk [n Nat] :where [n]) :deriving [DecidableEq])))))))

(deftest review-cases
  (testing "a class structure (no C.inj): the field equality by the projection"
    (run '(ansatz.core/structure DfC [] :class true (n Nat) :deriving [DecidableEq]))
    (is (decides "df-c" '(= DfC (DfC.mk 1) (DfC.mk 2)) 'Bool.false)))
  (testing "a proof-only structure decides by proof irrelevance, also on variables"
    (run '(ansatz.core/structure DfPr [] :in Prop (h True) :deriving [DecidableEq]))
    (run '(ansatz.core/theorem df-pr [x :- DfPr y :- DfPr] (= Bool (Decidable.decide (= DfPr x y)) Bool.true) (rfl)))
    (is (some? (ci "df-pr"))))
  (testing "a leading :deriving on a structure; handlers get the structure's constructor spec"
    (let [seen (atom nil)
          registry @(requiring-resolve 'ansatz.deriving/handler-registry)
          saved @registry]
      (try
        ((requiring-resolve 'ansatz.deriving/register-handler!) 'DfProbe (fn [env t specs] (reset! seen specs) env))
        (run '(ansatz.core/structure DfQ [] :deriving [DfProbe] (x Nat)))
        (is (= '[[mk [x Nat]]] @seen))
        (testing "under :extends: the spec define-inductive got (inherited names rewritten)"
          (run '(ansatz.core/structure DfPar [] (n Nat)))
          (run '(ansatz.core/structure DfCh [] :extends (DfPar) :deriving [DfProbe] (v (Fin n))))
          (let [[[_ fields]] @seen]
            (is (= 'toDfPar (first fields)))
            (is (not= '(Fin n) (nth fields 3)) "the field type refers to the subobject, not a free n")))
        (finally (reset! registry saved)))))
  (testing "a mixed proof/data constructor compares the data only"
    (run '(ansatz.core/inductive DfMix [] (mk [n Nat h True]) :deriving [DecidableEq]))
    (is (decides "df-mix" '(= DfMix (DfMix.mk 1 True.intro) (DfMix.mk 2 True.intro)) 'Bool.false))))
