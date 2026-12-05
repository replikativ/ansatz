(ns ansatz.malli-maybe-return-test
  "An a/defn whose malli return is [:maybe T] reads its body as an optional value."
  (:require [clojure.test :refer [deftest testing is]]
            [malli.core :as m]
            [ansatz.core :as a]))

(defonce ^:private booted (delay (binding [a/*verbose* false] (a/load-init!))))

(def ^:private this-ns 'ansatz.malli-maybe-return-test)

(def ^:private Person
  [:map [:name :string] [:nick {:optional true} :string]])

(deftest test-maybe-return
  @booted
  (testing "nil is none and a plain value is some, so when-some needs no Option constructors"
    (m/-register-function-schema! this-ns 'mr-shout (m/schema [:=> [:cat Person] [:maybe :string]]) nil)
    (binding [a/*verbose* false *ns* (the-ns this-ns)]
      (eval '(ansatz.core/defn mr-shout [p] (when-some [n (:nick p)] (String.append n "!")))))
    (let [f (ns-resolve this-ns 'mr-shout)]
      (is (= "A!" (f {:name "Ada" :nick "A"})))
      (is (nil? (f {:name "Ada"}))))))
