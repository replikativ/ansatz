(ns ansatz.malli-result-coercion-test
  "An a/defn result converted to the shape its malli signature validates: vectors restored from
   the sequences the kernel model returns, with the signature given by m/=> or on the name."
  (:require [clojure.test :refer [deftest testing is]]
            [malli.core :as m]
            [ansatz.core :as a]
            [ansatz.malli :as am]))

(defonce ^:private booted (delay (binding [a/*verbose* false] (a/load-init!))))

(def ^:private this-ns 'ansatz.malli-result-coercion-test)

(deftest test-coerce-ret
  (testing "vectors inside a result are restored from the sequences the kernel model returns"
    (m/-register-function-schema! this-ns 'rc-coerced
                                  (m/schema [:=> [:cat] [:map [:a [:vector :int]] [:b [:vector [:vector :int]]]]])
                                  nil)
    (let [f (am/coerce-ret (fn [] {:a (list 1 2) :b (list (list 3))}) this-ns 'rc-coerced)
          r (f)]
      (is (= {:a [1 2] :b [[3]]} r))
      (is (vector? (:a r)))
      (is (vector? (first (:b r))))))
  (testing "a schema that needs no coercion leaves the function as it is"
    (m/-register-function-schema! this-ns 'rc-uncoerced (m/schema [:=> [:cat] :string]) nil)
    (let [g (fn [] "x")]
      (is (identical? g (am/coerce-ret g this-ns 'rc-uncoerced))))))

(deftest test-malli-schema-metadata
  @booted
  (testing "a signature on the name: a vector result is coerced"
    (binding [a/*verbose* false *ns* (the-ns this-ns)]
      (eval '(ansatz.core/defn ^{:malli/schema [:=> [:cat :int] [:vector :int]]} rc-meta-vec [x] [x x])))
    (let [r ((ns-resolve this-ns 'rc-meta-vec) 2)]
      (is (= [2 2] r))
      (is (vector? r))))
  (testing "a signature on the name using a registry type still defines"
    (binding [a/*verbose* false *ns* (the-ns this-ns)]
      (eval '(ansatz.core/defn ^{:malli/schema [:=> [:cat [:map [:v :decimal]]] [:map [:v :decimal]]]}
               rc-meta-dec [o] {:v (:v o)})))
    (is (= {:v 1.5M} ((ns-resolve this-ns 'rc-meta-dec) {:v 1.5M})))))
