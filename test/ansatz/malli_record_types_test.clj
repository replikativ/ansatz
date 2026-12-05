(ns ansatz.malli-record-types-test
  "Malli shapes beyond plain maps of scalars:
   optional keys, namespaced keys, scalars written with properties, JVM date/decimal values,
   local registries, recursive references and primitive-tagged unions."
  (:require [clojure.test :refer [deftest testing is]]
            [malli.core :as m]
            [malli.registry :as mr]
            [malli.experimental.time :as met]
            [ansatz.core :as a]
            [ansatz.malli :as am]
            [ansatz.kernel.env :as env]
            [ansatz.kernel.expr :as e]
            [ansatz.kernel.name :as name])
  (:import [java.time LocalDate OffsetDateTime ZoneOffset]))

(defonce ^:private booted (delay (binding [a/*verbose* false] (a/load-init!))))

(def ^:private time-registry
  "The default schemas plus the java.time schemas and a :decimal (as the malli-decimal
   library registers it), a registry of the kind real schemas are built with."
  (mr/composite-registry (m/default-schemas) (met/schemas)
                         {:decimal (m/-simple-schema {:type :decimal :pred decimal?})}))

(defn- ->s [s] (e/->string (am/schema->type-expr s)))

(defn- head [s]
  (let [[h _] (e/get-app-fn-args (am/schema->type-expr s))]
    (when (e/const? h) (name/->string (e/const-name h)))))

(defn- define! [sym form]
  (binding [a/*verbose* false
            *ns* (find-ns 'ansatz.malli-record-types-test)]
    (when-not (env/lookup (a/env) (name/from-string (str sym)))
      (eval form)))
  @(ns-resolve 'ansatz.malli-record-types-test sym))

(defn- field-types
  "The kernel types of a synthesized record's fields, in declared order."
  [record-schema]
  (let [t (am/schema->type-expr record-schema)
        mk (env/lookup (a/env) (name/from-string (str (e/->string t) ".mk")))]
    (loop [ty (.type mk) acc []]
      (if (e/forall? ty)
        (recur (e/forall-body ty) (conj acc (e/->string (e/forall-type ty))))
        acc))))

(deftest test-scalars-with-properties
  @booted
  (testing "a scalar written with properties translates like the bare tag"
    (is (= "Unit" (->s [:nil {:doc/kind "null"}])))
    (is (= "Opaque" (->s [:any {:doc/kind "any"}])))
    (is (= "Bool" (->s [:boolean {:x 1}])))
    (is (= "Opaque" (->s [:keyword {:x 1}])))))
