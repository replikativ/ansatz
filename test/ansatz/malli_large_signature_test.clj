(ns ansatz.malli-large-signature-test
  "An a/defn whose malli signature is too large to embed as a quoted constant in one class
   initializer (the JVM's 64 KB method limit)."
  (:require [clojure.test :refer [deftest testing is]]
            [malli.core :as m]
            [ansatz.core :as a]))

(defonce ^:private booted (delay (binding [a/*verbose* false] (a/load-init!))))

(def ^:private this-ns 'ansatz.malli-large-signature-test)

(def ^:private big-enum
  "A string enum with enough members that its form exceeds the method size limit."
  (into [:enum] (map #(str "member-" %) (range 20000))))

(deftest test-large-signature
  @booted
  (testing "a parameter schema larger than one method can hold still defines"
    (m/-register-function-schema! this-ns 'ls-pick (m/schema [:=> [:cat big-enum] :string]) nil)
    (binding [a/*verbose* false *ns* (the-ns this-ns)]
      (eval '(ansatz.core/defn ls-pick [x] x)))
    (is (= "member-42" ((ns-resolve this-ns 'ls-pick) "member-42")))))
