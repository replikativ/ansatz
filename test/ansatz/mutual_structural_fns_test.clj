(ns ansatz.mutual-structural-fns-test
  "Lean `mutual … end` for structurally recursive functions (a/mutual): every function is its
   type's brecOn with the block's motives and functionals. Lean parity:
   test/lean-parity/dsl/mutual_structural_fns.lean."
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
  (binding [a/*verbose* false *ns* (the-ns 'ansatz.mutual-structural-fns-test)]
    (ind/define-mutual-inductive (a/env) []
      [["MsTree" [['leaf []] ['node '[t MsTree f MsForest]]]]
       ["MsForest" [['nil []] ['cons '[t MsTree f MsForest]]]]])
    (eval '(ansatz.core/inductive MsRose [] (node [cs (List MsRose)])))
    (f)))

(use-fixtures :once fixtures/isolated-session with-env)

(defn- ci [n] (env/lookup (a/env) (name/from-string n)))
(defn- run [form] (binding [a/*verbose* false *ns* (the-ns 'ansatz.mutual-structural-fns-test)] (eval form)))

(deftest a-mutual-block-over-a-mutual-inductive
  (run '(ansatz.core/mutual
         (ansatz.core/defn ms-tsize [t :- MsTree] Nat
           (match t (MsTree.leaf) 1 (MsTree.node t f) (+ (+ (ms-tsize t) (ms-fsize f)) 1)))
         (ansatz.core/defn ms-fsize [f :- MsForest] Nat
           (match f (MsForest.nil) 0 (MsForest.cons t f) (+ (ms-tsize t) (ms-fsize f))))))
  (testing "each function is its type's brecOn (Lean: fun x => x.brecOn Tree.size._f Forest.size._f)"
    (is (re-find #"MsTree\.brecOn" (e/->string (.value (ci "ms-tsize")))))
    (is (re-find #"MsForest\.brecOn" (e/->string (.value (ci "ms-fsize"))))))
  (testing "the kernel computes them"
    (run '(ansatz.core/theorem ms-tsize-3 []
                               (= Nat (ms-tsize (MsTree.node MsTree.leaf (MsForest.cons MsTree.leaf MsForest.nil))) 3) (rfl)))
    (is (some? (ci "ms-tsize-3"))))
  (testing "constructor equations for both functions"
    (is (some? (ci "ms-fsize.eq_2"))))
  (testing "the runtime is direct mutual recursion"
    (run '(ansatz.core/defn ms-ex [u :- Nat] MsTree
            (MsTree.node MsTree.leaf (MsForest.cons MsTree.leaf MsForest.nil))))
    (is (= 3 ((resolve 'ansatz.mutual-structural-fns-test/ms-tsize)
              ((resolve 'ansatz.mutual-structural-fns-test/ms-ex) 0))))))

(deftest a-mutual-block-over-a-nested-inductive
  (run '(ansatz.core/mutual
         (ansatz.core/defn ms-rcount [r :- MsRose] Nat
           (match r (MsRose.node cs) (+ (ms-lcount cs) 1)))
         (ansatz.core/defn ms-lcount [cs :- (List MsRose)] Nat
           (match cs (List.nil) 0 (List.cons c cs) (+ (ms-rcount c) (ms-lcount cs))))))
  (testing "the list auxiliary's brecOn_1 (Lean: Rose.brecOn_1 x Rose.count._f countList._f)"
    (is (re-find #"MsRose\.brecOn_1" (e/->string (.value (ci "ms-lcount"))))))
  (run '(ansatz.core/theorem ms-rcount-3 []
                             (= Nat (ms-rcount (MsRose.node (List.cons (MsRose.node List.nil) (List.cons (MsRose.node List.nil) List.nil)))) 3)
                             (rfl)))
  (is (some? (ci "ms-rcount-3"))))

(deftest a-varying-argument
  (run '(ansatz.core/mutual
         (ansatz.core/defn ms-tdepth [t :- MsTree d :- Nat] Nat
           (match t (MsTree.leaf) d (MsTree.node t f) (Nat.max (ms-tdepth t (+ d 1)) (ms-fdepth f (+ d 1)))))
         (ansatz.core/defn ms-fdepth [f :- MsForest d :- Nat] Nat
           (match f (MsForest.nil) d (MsForest.cons t f) (Nat.max (ms-tdepth t d) (ms-fdepth f d))))))
  (run '(ansatz.core/theorem ms-tdepth-1 []
                             (= Nat (ms-tdepth (MsTree.node MsTree.leaf MsForest.nil) 0) 1) (rfl)))
  (is (some? (ci "ms-tdepth-1"))))

(deftest a-non-structural-call-is-rejected
  (let [before (a/env)
        msg (try (run '(ansatz.core/mutual
                        (ansatz.core/defn ms-bad-t [t :- MsTree] Nat
                          (match t (MsTree.leaf) 0 (MsTree.node u f) (ms-bad-f (MsForest.cons u f))))
                        (ansatz.core/defn ms-bad-f [f :- MsForest] Nat
                          (match f (MsForest.nil) 0 (MsForest.cons t g) (ms-bad-f g)))))
                 nil
                 (catch Throwable ex (ex-message (last (take-while some? (iterate ex-cause ex))))))]
    (is (re-find #"below dictionary" (str msg)))
    (is (identical? before (a/env)) "nothing of the block is published")))
