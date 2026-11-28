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
    (eval '(ansatz.core/inductive PpLR [] :indices [k Nat]
                                  (left [n Nat p Nat] :where [n]) (right [n Nat p Nat] :where [n])))
    (eval '(ansatz.core/inductive PpPart [] :indices [a Nat b Nat] (mk [n Nat p Nat] :where [n 0])))
    (eval '(ansatz.core/inductive PpL [] :indices [k Nat]
                                  (base [n Nat] :where [n]) (step [n Nat tail (PpL n)] :where [n])))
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
    (is (re-find #"does not match the scrutinee" (str (defines '[t :- (PpTag 3)] '(match t (PpTag.mk 4 p) p))))))
  (testing "the parameter position binds nothing"
    (is (re-find #"unknown identifier `n`" (str (defines '[k :- Nat t :- (PpTag k)] '(match t (PpTag.mk n payload) payload))))))
  (testing "the explicit parameter cannot be left out (Lean: not enough arguments)"
    (is (re-find #"not enough arguments" (str (defines '[k :- Nat t :- (PpTag k)] '(match t (PpTag.mk p) p)))))))

(deftest an-implicit-parameter-is-not-spelled
  (is (true? (defines '[b :- (PpBox Nat)] '(match b (PpBox.mk a) a))))
  (is (re-find #"too many constructor fields" (str (defines '[b :- (PpBox Nat)] '(match b (PpBox.mk _ a) a))))))

(deftest review-cases
  (testing "a parameter position sees the function's scope, not another alternative's fields"
    (is (true? (defines '[k :- Nat t :- (PpLR k)] '(match t (PpLR.left _ k) k (PpLR.right k p) p))))
    (is (true? (defines '[k :- Nat t :- (PpLR k)] '(match t (PpLR.right k p) p (PpLR.left _ k) k)))))
  (testing "two in-scope Nat locals: the parameter must be the scrutinee's"
    (is (re-find #"does not match the scrutinee"
                 (str (defines '[k :- Nat j :- Nat t :- (PpTag k)] '(match t (PpTag.mk j p) p))))))
  (testing "a numeral parameter pattern at a non-Nat parameter is reported"
    (binding [a/*verbose* false *ns* (the-ns 'ansatz.promoted-patterns-test)]
      (eval '(ansatz.core/inductive PpI [] :indices [k Int] (mk [n Int p Nat] :where [n]))))
    (is (re-find #"supported at Nat only" (str (defines '[t :- (PpI 3)] '(match t (PpI.mk 3 p) p))))))
  (testing "match-as: ih_<field> names the field, not the written parameter position"
    (is (true? (defines '[k :- Nat t :- (PpL k)]
                 '(match-as t (PpL k) Nat (base [_] 0) (step [_ tl] (+ ih_tail 1)))))))
  (testing "well-founded recursion: the guard of a promoted arm spells the parameter once"
    ;; (WF over an argument whose type depends on another argument is a separate, pre-existing
    ;; limitation: `declaration has free variables` with or without a match)
    (let [[call] (#'ansatz.wf/collect-rec-calls-with-guards
                  '(match t (PpTag.mk _ p) (pp-wf k t fuel)) 'pp-wf 3
                  '[[k Nat] [t (PpTag k)] [fuel Nat]])]
      (is (= '[(= (PpTag k) t (PpTag.mk k p))] (:guards call)))
      (is (= '[[p Nat]] (:field-binders call)))))
  (testing "a parameter position may name a variable bound by an earlier pattern of the alternative"
    (is (true? (defines '[k :- Nat t :- (PpTag k)] '(match [k t] [j (PpTag.mk j p)] p)))))
  (testing "match-as with a qualified constructor: ih_tail still names the tail"
    (binding [a/*verbose* false *ns* (the-ns 'ansatz.promoted-patterns-test)]
      (eval '(ansatz.core/defn pp-len [k :- Nat t :- (PpL k)] Nat
               (match-as t (PpL k) Nat (PpL.base [_] 0) (PpL.step [_ tl] (+ ih_tail 1)))))
      (eval '(ansatz.core/theorem pp-len-1 [] (= Nat (pp-len 2 (PpL.step 2 (PpL.base 2))) 1) (rfl))))
    (is (some? (ci "pp-len-1"))))
  (testing "after partial promotion the guard applies the constructor to its parameters only"
    (let [[call] (#'ansatz.wf/collect-rec-calls-with-guards
                  '(match t (PpPart.mk _ p) (f t fuel)) 'f 2 '[[t (PpPart 3 0)] [fuel Nat]])]
      (is (= '[(= (PpPart 3 0) t (PpPart.mk 3 p))] (:guards call)))))
  (testing "a computed discriminant: the written parameter is not a field binder"
    (let [[call] (#'ansatz.wf/collect-rec-calls-with-guards
                  '(match (PpTag.mk k 7) (PpTag.mk k p) (f k fuel)) 'f 2 '[[k Nat] [fuel Nat]])]
      (is (= '[[p Nat]] (:field-binders call))))))
