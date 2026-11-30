(ns ansatz.tactic.default-instance-test
  "Lean default instances; Lean reference: test/lean/default_instances.lean."
  (:require [clojure.test :refer [deftest is testing use-fixtures]]
            [clojure.string :as str]
            [ansatz.core :as a]
            [ansatz.attrs :as attrs]
            [ansatz.fixtures :as fixtures]
            [ansatz.kernel.env :as env]
            [ansatz.kernel.name :as name]
            [ansatz.tactic.default-instance :as di]))

(use-fixtures :once fixtures/isolated-session
  (fn [f] (binding [a/*verbose* false] (a/load-init!) (f))))

(defn- proves [params goal tactics]
  (a/prove-theorem (gensym "default_instance_") params goal tactics)
  true)

(defn- lean-table
  "class → [[instance priority] …] in Lean's order, from test/lean/default_instances.lean."
  []
  (let [src (slurp "test/lean/default_instances.lean")
        block (second (re-find #"(?s)info: (.*?)\n-/" src))]
    (reduce (fn [m line]
              (let [[c i p] (str/split line #" ")]
                (update m c (fnil conj []) [i (parse-long p)])))
            {} (str/split-lines block))))

(deftest the-table-is-leans-from-the-corpus
  ;; the bundle's `default-instance` rows (scripts/dump_attrs.lean) replayed by ansatz.attrs:
  ;; Lean's table, in its order, restricted to the instances the bundled Init carries
  (let [env (a/env)
        expected (into {} (keep (fn [[c entries]]
                                  (let [present (filterv #(env/lookup env (name/from-string (first %))) entries)]
                                    (when (seq present) [c present]))))
                       (lean-table))]
    (is (not (env/get-extension env :default-instances-legacy false)))
    (is (= expected (di/default-instances env)))
    (is (= [["instHDiv" 1000]] (get (di/default-instances env) "HDiv")))
    (is (= [1000 501 500 100] (di/priorities (di/default-instances env))))))

(deftest a-legacy-corpus-gets-the-4-33-1-table
  ;; LEGACY: an attribute corpus without `default-instance` rows (a store imported before them)
  (let [env (a/env)
        tuples (vec (remove #(= "default-instance" (first %)) (attrs/bundled-attrs)))
        base (env/with-extension env :default-instances nil)
        legacy (:env (#'a/prepare-proof-session base nil nil
                                                {:attrs tuples :matchers {}
                                                 :instances (env/get-extension env :instances)}))]
    (is (true? (env/get-extension legacy :default-instances-legacy)))
    (is (= di/legacy-default-instances (env/get-extension legacy :default-instances)))
    (testing "a corpus with the rows is not legacy"
      (is (nil? (env/get-extension (:env (#'a/prepare-proof-session base nil nil
                                                                     {:attrs (attrs/bundled-attrs) :matchers {}
                                                                      :instances (env/get-extension env :instances)}))
                                   :default-instances-legacy))))))

(deftest an-env-without-the-extension-has-no-default-instances
  ;; Lean: defaultInstanceExtension's state is empty unless entries were added or imported
  (is (= {} (di/default-instances (env/with-extension (a/env) :default-instances nil)))))

(deftest default-instances-resolve-heterogeneous-operators
  (testing "HDiv Int ?β ?γ takes instHDiv before 2 falls back to Nat"
    (is (proves '[a :- Int, x :- Int, h :- (= Int x (HDiv.hDiv a 2))] '(= Int x (HDiv.hDiv a 2))
                '[(exact h)]))
    (is (proves '[a :- Int, x :- Int, h :- (= Int (* 2 x) a)] '(= Int x (HDiv.hDiv a 2)) '[(omega)])))
  (testing "all-numeral operands still default to Nat"
    (is (proves '[] '(= Nat (HAdd.hAdd 2 3) 5) '[(rfl)])))
  (testing "apply leaves the numeral to the goal"
    (is (proves '[] '(Exists (fn [n :- Int] (= Int n n))) '[(apply (Exists.intro 0)) (rfl)]))
    (is (proves '[] '(Exists (fn [n :- Nat] (= Nat n n))) '[(apply (Exists.intro 0)) (rfl)]))))
