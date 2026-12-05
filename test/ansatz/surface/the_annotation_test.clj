(ns ansatz.surface.the-annotation-test
  "(the T e), Lean's (e : T), and an if-some whose then branch's type mentions the bound value
   until it is beta-reduced."
  (:require [clojure.test :refer [deftest is]]
            [ansatz.core :as a]))

(defonce ^:private booted (delay (binding [a/*verbose* false] (a/load-init!))))

(def ^:private this-ns 'ansatz.surface.the-annotation-test)

(deftest test-the-annotation
  @booted
  (binding [a/*verbose* false *ns* (the-ns this-ns)]
    (eval '(ansatz.core/defn ta-the-some [x :- Nat] (Option Nat)
             (the (Option Nat) (Nat.succ x)))))
  (is (= 4 ((ns-resolve this-ns 'ta-the-some) 3)) "an expected Option type admits a plain value"))

(deftest test-if-some-over-a-list
  @booted
  (binding [a/*verbose* false *ns* (the-ns this-ns)]
    (eval '(ansatz.core/defn ta-if-some-list [o :- (Option (List Nat))] (Option (List Nat))
             (if-some [z o] (if (List.isEmpty z) (Option.none (List Nat)) (Option.some (List Nat) z))
                      (Option.none (List Nat))))))
  (let [f (ns-resolve this-ns 'ta-if-some-list)]
    (is (= [1] (vec (f [1]))))
    (is (nil? (f [])))
    (is (nil? (f nil)))))
