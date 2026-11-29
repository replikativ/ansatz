(ns ansatz.clojure-model-doc-test
  "The worked example of doc/clojure-semantics.md runs: examples/clojure_model.clj asserts every
   step the doc shows (definition, check-model!, a/conforms, a/port, trust report, the :tested
   gap, a/defmodel over Value, a recursive proof, a refusal)."
  (:require [clojure.test :refer [deftest is use-fixtures]]
            [ansatz.fixtures :as fixtures]))

(use-fixtures :once fixtures/isolated-session)

(deftest the-worked-example-runs
  (binding [*ns* *ns*]
    (load-file "examples/clojure_model.clj"))
  (is (= :ported ((requiring-resolve 'ansatz.clj-model.boundary/status) 'clamp))))
