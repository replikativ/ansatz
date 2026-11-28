(ns ansatz.projection-binders-test
  "Structure projections keep the parameters' binder kinds and project proof fields by
   theorems (Lean Meta/Structure.lean mkProjections). Lean parity:
   test/lean-parity/dsl/projection_binders.lean."
  (:require [clojure.test :refer [deftest testing is use-fixtures]]
            [ansatz.test-env :as test-env]
            [ansatz.fixtures :as fixtures]
            [ansatz.core :as a]
            [ansatz.kernel.env :as env]
            [ansatz.kernel.expr :as e]
            [ansatz.kernel.name :as name]))

(defn- run [form] (binding [a/*verbose* false *ns* (the-ns 'ansatz.projection-binders-test)] (eval form)))

(defn- with-env [f]
  (reset! a/ansatz-env @test-env/bundled-init-env)
  (run '(ansatz.core/structure PbS [α Type ^:inst inst (Inhabited α)] (x α)))
  (run '(ansatz.core/structure PbP [] (n Nat) (h (< 0 n))))
  (run '(ansatz.core/structure PbQ [α Type ^:inst inst (Inhabited α)] :extends (PbS α inst) (y α)))
  (run '(ansatz.core/structure PbK [α Type ^:inst inst (Inhabited α)] :class true (k α) (ok True)))
  (run '(ansatz.core/structure PbStr [^:strict α Type] (x α)))
  (run '(ansatz.core/structure PbB [] (p Prop) (h p)))
  (f))

(use-fixtures :once fixtures/isolated-session with-env)

(defn- ci [n] (env/lookup (a/env) (name/from-string n)))
(defn- infos [t] (loop [t t acc []] (if (e/forall? t) (recur (e/forall-body t) (conj acc (e/forall-info t))) acc)))

(deftest instance-parameters-stay-instance-implicit
  (is (= [:implicit :inst-implicit :default] (infos (.type (ci "PbS.x")))) "S.x : {α} [inst] (self) → α")
  (testing "an inherited accessor too"
    (is (= [:implicit :inst-implicit :default] (infos (.type (ci "PbQ.x")))))))

(deftest proof-fields-are-theorems
  (is (.isThm (ci "PbP.h")))
  (is (.isDef (ci "PbP.n"))))

(deftest review-cases
  (testing "a class projection keeps its outer parameters implicit and stays a definition (also a proof field)"
    (is (= [:implicit :implicit :default] (infos (.type (ci "PbK.k")))))
    (is (.isDef (ci "PbK.ok"))))
  (testing "a strict parameter is reset to implicit (Lean infers it again from the receiver)"
    (is (= [:implicit :default] (infos (.type (ci "PbStr.x"))))))
  (testing "boundary: a Prop-valued data field is a definition, its proof field a theorem"
    (is (.isDef (ci "PbB.p")))
    (is (.isThm (ci "PbB.h")))))
