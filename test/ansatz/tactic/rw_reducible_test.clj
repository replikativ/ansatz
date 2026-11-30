(ns ansatz.tactic.rw-reducible-test
  "rw matches at reducible transparency and closes with `try (with_reducible rfl)`; Lean
   reference: test/lean/rw_reducible.lean."
  (:require [clojure.test :refer [deftest is testing use-fixtures]]
            [ansatz.core :as a]
            [ansatz.fixtures :as fixtures]))

(use-fixtures :once fixtures/isolated-session
  (fn [f] (binding [a/*verbose* false]
            (a/load-init!)
            (a/defn rr-id [n :- Nat] Nat n)
            (f))))

(defn- proves [params goal tactics]
  (a/prove-theorem (gensym "rw_reducible_") params goal tactics)
  true)

(deftest rw-does-not-unfold-instances
  (is (proves '[a :- Nat, b :- Nat,
                h :- (< (Nat.cast Int instNatCastInt a) (Nat.cast Int instNatCastInt b))]
              '(< a b) '[(rw [Int.ofNat_lt] at h) (exact h)])
      "the coercion ↑a is the lemma's spelling")
  (is (thrown-with-msg? clojure.lang.ExceptionInfo #"Did not find an occurrence"
                        (proves '[a :- Nat, b :- Nat, h :- (< (Int.ofNat a) (Int.ofNat b))]
                                '(< a b) '[(rw [Int.ofNat_lt] at h) (exact h)]))
      "Int.ofNat a is ↑a only after unfolding the instance-reducible instNatCastInt"))

(defn- unsolved [params goal tactics]
  (try (proves params goal tactics) nil
       (catch clojure.lang.ExceptionInfo ex (ex-message ex))))

(deftest rw-closes-with-reducible-rfl
  ;; Init/Tactics.lean rwSeq: `rewrite …; try (with_reducible rfl)`
  (testing "the goal `n - 65536 + 65536 = n` stays open (instance-reducible instHSub, Nat.sub)"
    (is (proves '[n :- Nat, h :- (<= 65536 n)] '(= (+ 65536 (- n 65536)) n)
                '[(rw [Nat.add_comm]) (omega)]))
    (let [msg (unsolved '[n :- Nat, h :- (<= 65536 n)] '(= (+ 65536 (- n 65536)) n)
                        '[(rw [Nat.add_comm])])]
      (is (some? msg))
      (is (not (re-find #"maximum recursion depth" (str msg))))))
  (testing "a semireducible definition is not unfolded"
    (is (some? (unsolved '[a :- Nat, b :- Nat, h :- (= a b)] '(= (rr-id b) a) '[(rw [h])])))
    (is (proves '[a :- Nat, b :- Nat, h :- (= a b)] '(= (rr-id b) a) '[(rw [h]) (rfl)])))
  (testing "a reducible one is, and literal arithmetic needs no unfolding"
    (is (proves '[a :- Nat, b :- Nat, h :- (= a b)] '(= Prop (> a 0) (< 0 b)) '[(rw [h])]))
    (is (proves '[a :- Nat, h :- (= a 2)] '(= (+ a 3) 5) '[(rw [h])])))
  (testing "with_reducible runs rfl at reducible transparency"
    (is (some? (unsolved '[a :- Nat] '(= (rr-id a) a) '[(with_reducible (rfl))])))
    (is (proves '[a :- Nat] '(= (rr-id a) a) '[(rfl)]))))
