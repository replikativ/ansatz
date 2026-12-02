;   Copyright (c) 2026 Christian Weilbach. All rights reserved.
;   The use and distribution terms for this software are covered by the
;   Eclipse Public License 1.0 (http://opensource.org/licenses/eclipse-1.0.php)
;   which can be found in the file epl-v10.html at the root of this distribution.
;   By using this software in any fashion, you are agreeing to be bound by
;   the terms of this license.
;   You must not remove this notice, or any other, from this software.

(ns ansatz.clj-core-api-test
  "ansatz.clj-core.api, the user-facing entry point: the answers the documentation
   (doc/getting-started.md) shows."
  (:require [clojure.test :refer [deftest is testing use-fixtures]]
            [ansatz.core :as a]
            [ansatz.fixtures :as fixtures]
            [ansatz.clj-core.api :as cc]))

(use-fixtures :once fixtures/isolated-session
  (fn [f] (binding [a/*verbose* false] (a/load-init!) (f))))

(deftest returns-and-throws
  (is (= {:returns 55 :host :jvm112} (cc/run '(reduce + (map inc (range 10))))))
  (is (= {:returns 49 :host :jvm112} (cc/run '(square 7) :setup ['(defn square [x] (* x x))])))
  (testing "definitions do not leak from one call into the next"
    (is (re-find #"Unable to resolve symbol: square" (:compile-error (cc/run '(square 7)))) "square is unknown again"))
  (is (= {:message "boom" :data {:x 1}} (:throws (cc/run '(throw (ex-info "boom" {:x 1}))))))
  (is (= :index (get-in (cc/run '(nth [1 2] 5)) [:throws :error]))))

(deftest hosts-differ
  (is (= [false false false true true] (map :returns (vals (cc/on-all-hosts '(list? (cons 1 '(2))))))))
  (is (= [5 5 5 1 1]
         (map :returns (vals (cc/on-all-hosts '(let [calls (atom 0)]
                                                 (first (map (fn [x] (swap! calls inc) x) [1 2 3 4 5]))
                                                 @calls))))))
  (is (true? (cc/same-everywhere? '(reduce + (range 10)))))
  (is (false? (cc/same-everywhere? '(list? (cons 1 '(2)))))))

(deftest no-claim-and-outside
  (testing "an answer that depends on hash order is never claimed"
    (let [a (cc/run '(seq #{1 3 2}))]
      (is (= :hash/order (:no-claim a)))
      (is (contains? (:one-possible-answer a) :returns))))
  (testing "a set literal whose order is not observed is answered"
    (is (= {:returns true :host :jvm112} (cc/run '(contains? #{1 2} 1)))))
  (is (= :hash/value (:no-claim (cc/run '(hash "a")))))
  (is (= :outside/interop (:outside (cc/run '(.toUpperCase "a")))))
  (is (= "the model does not cover `contains?` on these arguments" (:why (cc/run '(contains? '(1) 0)))))
  (is (thrown? clojure.lang.ExceptionInfo (cc/run '(+ 1 2) :host :python))))
