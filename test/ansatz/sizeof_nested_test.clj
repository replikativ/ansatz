(ns ansatz.sizeof-nested-test
  "SizeOf for mutual and nested inductives (Lean Meta/SizeOf.lean): `_sizeOf_i` per motive,
   an instance per type of the block, auxiliary lemmas for the nested containers, and every
   constructor's spec. Lean parity: test/lean-parity/dsl/sizeof_nested.lean."
  (:require [clojure.test :refer [deftest testing is use-fixtures]]
            [ansatz.test-env :as test-env]
            [ansatz.fixtures :as fixtures]
            [ansatz.core :as a]
            [ansatz.inductive :as ind]
            [ansatz.kernel.env :as env]
            [ansatz.kernel.expr :as e]
            [ansatz.kernel.name :as name]))

(defn- with-env [f]
  (reset! a/ansatz-env @test-env/bundled-init-env)
  (binding [a/*verbose* false *ns* (the-ns 'ansatz.sizeof-nested-test)]
    (ind/define-mutual-inductive (a/env) []
      [["SzTree" [['leaf []] ['node '[t SzTree f SzForest]]]]
       ["SzForest" [['nil []] ['cons '[t SzTree f SzForest]]]]])
    (eval '(ansatz.core/inductive SzRose [α Type] (node [a α cs (List (SzRose α))])))
    (eval '(ansatz.core/inductive SzDeep [] (node [css (List (List SzDeep))])))
    (eval '(ansatz.core/inductive SzThunk [] (leaf) (node [f (=> Unit (List SzThunk))])))
    (eval '(ansatz.core/inductive SzFn [] (leaf) (node [f (=> Nat (List SzFn))])))
    (eval '(ansatz.core/inductive SzVecUse [] (node [v (Fin 2) xs (List SzVecUse)])))
    ;; a container whose own constructor has a function field and a field after it
    (eval '(ansatz.core/inductive SzBox [α Type] (mk [f (=> Nat Nat) n Nat v α])))
    (eval '(ansatz.core/inductive SzUseBox [] (leaf) (node [b (SzBox SzUseBox)])))
    ;; a universe-polymorphic container nesting a List at its own level
    (eval '(ansatz.core/inductive SzWrapU [α (Type u)] (mk [xs (List α)])))
    (eval '(ansatz.core/inductive SzUseWrap [] (leaf) (node [w (SzWrapU SzUseWrap)])))
    (f)))

(use-fixtures :once fixtures/isolated-session with-env)

(defn- ci [n] (env/lookup (a/env) (name/from-string n)))
(defn- binders [t] (loop [t t acc []] (if (e/forall? t) (recur (e/forall-body t) (conj acc (e/forall-info t))) acc)))

(deftest a-mutual-block
  (doseq [n ["SzTree._sizeOf_1" "SzTree._sizeOf_2" "SzTree._sizeOf_inst" "SzForest._sizeOf_inst"
             "SzTree.node.sizeOf_spec" "SzForest.cons.sizeOf_spec" "SzForest.nil.sizeOf_spec"]]
    (is (some? (ci n)) n))
  (testing "Forest's instance is the block's second function"
    (is (re-find #"SzTree\._sizeOf_2" (e/->string (.value (ci "SzForest._sizeOf_inst")))))))

(deftest a-nested-type
  (doseq [n ["SzRose._sizeOf_1" "SzRose._sizeOf_2" "SzRose._sizeOf_inst" "SzRose._sizeOf_2_eq"
             "SzRose.node.sizeOf_spec"]]
    (is (some? (ci n)) n))
  (testing "no instance for the List auxiliary"
    (is (nil? (ci "SzRose._sizeOf_inst_1"))))
  (testing "the aux lemma: ∀ {α} [SizeOf α] (x : List (Rose α)), _sizeOf_2 x = sizeOf x"
    (is (= [:implicit :inst-implicit :default] (binders (.type (ci "SzRose._sizeOf_2_eq"))))))
  (testing "the spec is stated with List's own sizeOf and is a checked theorem"
    (is (.isThm (ci "SzRose.node.sizeOf_spec")))
    (is (= [:implicit :inst-implicit :default :default] (binders (.type (ci "SzRose.node.sizeOf_spec"))))))
  (testing "the kernel computes sizeOf (Rose.node 0 [Rose.node 0 []]) = 5"
    (binding [a/*verbose* false *ns* (the-ns 'ansatz.sizeof-nested-test)]
      (eval '(ansatz.core/theorem sz-rose-5 []
                                  (= Nat (SizeOf.sizeOf (SzRose.node 0 (List.cons (SzRose.node 0 List.nil) List.nil))) 5) (rfl))))
    (is (some? (ci "sz-rose-5")))))

(deftest doubly-nested
  (testing "List (List Deep) and List Deep: the outer lemma uses the inner one"
    (doseq [n ["SzDeep._sizeOf_2_eq" "SzDeep._sizeOf_3_eq" "SzDeep.node.sizeOf_spec"]]
      (is (some? (ci n)) n))
    (let [dom (e/forall-type (.type (ci "SzDeep._sizeOf_2")))
          [h [arg]] (e/get-app-fn-args dom)]
      (is (= "List" (str (e/const-name h))))
      (is (= "List" (str (e/const-name (e/get-app-fn arg)))) "_sizeOf_2 : List (List Deep) → Nat (Lean's order)"))))

(deftest the-mutual-specs-compute
  (binding [a/*verbose* false *ns* (the-ns 'ansatz.sizeof-nested-test)]
    (eval '(ansatz.core/theorem sz-tree-4 []
                                (= Nat (SizeOf.sizeOf (SzTree.node SzTree.leaf SzForest.nil)) 3) (rfl))))
  (is (some? (ci "sz-tree-4"))))

(deftest review-cases
  (testing "a Unit thunk returning a nested container: its spec uses the lemma at f ()"
    (is (some? (ci "SzThunk.node.sizeOf_spec")))
    (is (some? (ci "SzThunk._sizeOf_2_eq"))))
  (testing "an ignored function field needs no auxiliary lemma (Lean: Eq.refl)"
    (is (some? (ci "SzFn.node.sizeOf_spec")))
    (is (nil? (ci "SzFn._sizeOf_2_eq"))))
  (testing "a non-recursive field of a container type is not an induction hypothesis"
    (is (some? (ci "SzVecUse.node.sizeOf_spec"))))
  (testing "the spec at symbolic fields states List's own sizeOf on the right"
    (let [t (.type (ci "SzRose.node.sizeOf_spec"))
          body (loop [t t] (if (e/forall? t) (recur (e/forall-body t)) t))
          rhs (last (e/get-app-args body))
          last-summand (last (e/get-app-args rhs))]
      (is (= "SizeOf.sizeOf" (str (e/const-name (e/get-app-fn last-summand)))))
      (is (re-find #"List\._sizeOf_inst" (e/->string last-summand)))))
  (testing "both members of the mutual block are SizeOf instances with simp specs"
    (let [simp (env/get-extension (a/env) :simp-lemmas #{})]
      (is (contains? simp "SzTree.node.sizeOf_spec"))
      (is (contains? simp "SzForest.cons.sizeOf_spec")))))

(deftest verification-cases
  (testing "a container's own fields (a function field, then data): positional IHs"
    (is (some? (ci "SzUseBox._sizeOf_2_eq")))
    (is (some? (ci "SzUseBox.node.sizeOf_spec"))))
  (testing "a polymorphic container's List at the instantiated universe: both lemmas and the spec"
    (doseq [n ["SzUseWrap._sizeOf_2_eq" "SzUseWrap._sizeOf_3_eq" "SzUseWrap.node.sizeOf_spec"]]
      (is (some? (ci n)) n)))
  (testing "an unsupported (indexed) container leaves the environment unchanged"
    (binding [a/*verbose* false *ns* (the-ns 'ansatz.sizeof-nested-test)]
      (eval '(ansatz.core/inductive SzVec [α Type] :indices [n Nat] :promote-indices? false
                                    (vnil [] :where [0]) (vcons [k Nat a α tl (SzVec α k)] :where [(Nat.succ k)])))
      (eval '(ansatz.core/inductive SzUseVec [] (leaf) (node [v (SzVec SzUseVec 2)]))))
    (is (nil? (ci "SzUseVec._sizeOf_inst")))
    (is (some? (ci "SzUseVec.rec")))))
