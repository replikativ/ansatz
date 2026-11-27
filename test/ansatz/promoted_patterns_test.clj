(ns ansatz.promoted-patterns-test
  "Constructor patterns after index promotion follow Lean: a constructor pattern spells every
   explicit argument, a promoted parameter included, and a parameter position is an
   inaccessible term (`_`, or a term equal to the scrutinee's parameter), never a binder.
   Lean parity: test/lean-parity/dsl/promoted_patterns.lean."
  (:require [clojure.test :refer [deftest testing is use-fixtures]]
            [ansatz.test-env :as test-env]
            [ansatz.fixtures :as fixtures]
            [ansatz.core :as a]
            [ansatz.kernel.env :as env]
            [ansatz.kernel.expr :as e]
            [ansatz.kernel.name :as name]))

(defn- with-env [f]
  (reset! a/ansatz-env @test-env/bundled-init-env)
  (binding [a/*verbose* false *ns* (the-ns 'ansatz.promoted-patterns-test)]
    (eval '(ansatz.core/inductive PpTag [] :indices [k Nat] (mk [n Nat payload Nat] :where [n])))
    (eval '(ansatz.core/inductive PpBox [α Type] (mk [a α])))
    (f)))

(use-fixtures :once fixtures/isolated-session with-env)

(defn- ci [n] (env/lookup (a/env) (name/from-string n)))

(defn- defines [sig body]
  (let [n (gensym "pp-f")]
    (try (binding [a/*verbose* false *ns* (the-ns 'ansatz.promoted-patterns-test)]
           (eval (list 'ansatz.core/defn n sig 'Nat body)))
         (some? (ci (str n)))
         (catch Throwable ex
           (ex-message (last (take-while some? (iterate ex-cause ex))))))))

(deftest the-promoted-parameter-keeps-its-explicit-binder
  (is (= 1 (.numParams (ci "PpTag"))))
  (is (= :default (e/forall-info (.type (ci "PpTag.mk")))) "Tag.mk : (n : Nat) → Nat → Tag n"))

(deftest constructor-patterns-spell-the-promoted-parameter
  (testing "`_` in the parameter position"
    (is (true? (defines '[k :- Nat t :- (PpTag k)] '(match t (PpTag.mk _ payload) payload))))
    (is (true? (defines '[k :- Nat t :- (PpTag k)] '(match t (mk _ payload) payload)))))
  (testing "a term equal to the scrutinee's parameter"
    (is (true? (defines '[t :- (PpTag 3)] '(match t (PpTag.mk 3 p) p))))
    (is (true? (defines '[k :- Nat t :- (PpTag k)] '(match t (PpTag.mk k p) (+ k p))))
        "a variable in scope, not a new binder"))
  (testing "a term that differs is rejected"
    (is (string? (defines '[t :- (PpTag 3)] '(match t (PpTag.mk 4 p) p)))))
  (testing "the parameter position binds nothing"
    (is (string? (defines '[k :- Nat t :- (PpTag k)] '(match t (PpTag.mk n payload) (+ n payload))))))
  (testing "the explicit parameter cannot be left out (Lean: not enough arguments)"
    (is (string? (defines '[k :- Nat t :- (PpTag k)] '(match t (PpTag.mk p) p))))))

(deftest an-implicit-parameter-is-not-spelled
  (is (true? (defines '[b :- (PpBox Nat)] '(match b (PpBox.mk a) a))))
  (is (string? (defines '[b :- (PpBox Nat)] '(match b (PpBox.mk _ a) a)))))
