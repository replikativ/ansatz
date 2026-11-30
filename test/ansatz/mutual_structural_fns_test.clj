(ns ansatz.mutual-structural-fns-test
  "Lean `mutual … end` (a/mutual): structurally recursive functions, every function its type's
   brecOn with the block's motives and functionals (Lean parity:
   test/lean-parity/dsl/mutual_structural_fns.lean), and mutual inductive blocks of a/inductive
   and a/structure members (test/lean-parity/dsl/mutual_inductive_blocks.lean)."
  (:require [clojure.test :refer [deftest testing is use-fixtures]]
            [ansatz.test-env :as test-env]
            [ansatz.fixtures :as fixtures]
            [ansatz.core :as a]
            [ansatz.inductive :as ind]
            [ansatz.meta :as meta]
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

(defn- ci
  "The declaration `n`; a reserved equation name is realized first (Lean `#check @f.eq_1`)."
  [n]
  (a/realize-const! n))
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
  (testing "constructor equations for both functions, the sibling a constant on the right"
    (doseq [n ["ms-tsize.eq_1" "ms-tsize.eq_2" "ms-fsize.eq_1" "ms-fsize.eq_2"]]
      (is (some? (ci n)) n))
    (is (re-find #"ms-tsize" (e/->string (.type (ci "ms-fsize.eq_2"))))))
  (testing "both members record the block (Lean: all = [Tree.size, Forest.size])"
    (is (= ["ms-tsize" "ms-fsize"] (mapv str (.all (ci "ms-tsize")))))
    (is (= ["ms-tsize" "ms-fsize"] (mapv str (.all (ci "ms-fsize"))))))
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

(deftest functions-over-one-type-share-a-packed-motive
  ;; Lean Structural (BRecOn.lean mkBRecOnConst/mkBRecOnApp, Meta/PProdN.lean): the functions of a
  ;; block over the same type share that type's motive, the PProd of theirs; each is its
  ;; component of the brecOn (Lean: `fun x => (T.brecOn x fun t f => ⟨ev._f t f, od._f t f⟩).1`)
  (testing "two functions over Nat"
    (run '(ansatz.core/mutual
           (ansatz.core/defn ms-ev [n :- Nat] Bool (match n 0 true (Nat.succ k) (ms-od k)))
           (ansatz.core/defn ms-od [n :- Nat] Bool (match n 0 false (Nat.succ k) (ms-ev k)))))
    (is (re-find #"PProd" (e/->string (.value (ci "ms-ev")))))
    (run '(ansatz.core/theorem ms-ev-10 [] (= Bool (ms-ev 10) true) (rfl)))
    (is (some? (ci "ms-ev-10")))
    (is (some? (ci "ms-od.eq_2")))
    (run '(ansatz.core/theorem ms-od-succ [k :- Nat] (= Bool (ms-od (+ k 1)) (ms-ev k)) (simp [ms-od])))
    (is (some? (ci "ms-od-succ")))
    (is (= [true false] [((resolve 'ansatz.mutual-structural-fns-test/ms-ev) 10)
                         ((resolve 'ansatz.mutual-structural-fns-test/ms-od) 10)])))
  (testing "three functions over Nat (PProd nested to the right)"
    (run '(ansatz.core/mutual
           (ansatz.core/defn ms-a3 [n :- Nat] Nat (match n 0 0 (Nat.succ k) (+ (ms-b3 k) 1)))
           (ansatz.core/defn ms-b3 [n :- Nat] Nat (match n 0 1 (Nat.succ k) (+ (ms-c3 k) 1)))
           (ansatz.core/defn ms-c3 [n :- Nat] Nat (match n 0 2 (Nat.succ k) (+ (ms-a3 k) 1)))))
    (run '(ansatz.core/theorem ms-a3-5 [] (= Nat (ms-a3 5) 7) (rfl)))
    (is (some? (ci "ms-a3-5")))
    (is (= 7 ((resolve 'ansatz.mutual-structural-fns-test/ms-a3) 5))))
  (testing "two functions over one type of a mutual group, one over the other"
    (run '(ansatz.core/mutual
           (ansatz.core/defn ms-tl [t :- MsTree] Nat
             (match t (MsTree.leaf) 1 (MsTree.node u f) (+ (ms-tr u) (ms-fl f))))
           (ansatz.core/defn ms-tr [t :- MsTree] Nat
             (match t (MsTree.leaf) 2 (MsTree.node u f) (+ (ms-tl u) (ms-fl f))))
           (ansatz.core/defn ms-fl [f :- MsForest] Nat
             (match f (MsForest.nil) 0 (MsForest.cons t g) (+ (ms-tl t) (ms-fl g))))))
    (is (re-find #"MsTree\.brecOn" (e/->string (.value (ci "ms-tr")))))
    (run '(ansatz.core/theorem ms-tl-v [] (= Nat (ms-tl (MsTree.node MsTree.leaf (MsForest.cons MsTree.leaf MsForest.nil))) 3) (rfl)))
    (is (some? (ci "ms-tl-v")))))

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

(deftest review-cases
  (testing "a result that is itself a product is not a dictionary"
    (let [before (a/env)
          msg (try (run '(ansatz.core/mutual
                          (ansatz.core/defn ms-pt [t :- MsTree] (Prod Nat Nat)
                            (match t (MsTree.leaf) (Prod.mk 0 0)
                                   (MsTree.node u f) (Prod.mk (ms-pf MsForest.nil) 0)))
                          (ansatz.core/defn ms-pf [f :- MsForest] Nat
                            (match f (MsForest.nil) 1 (MsForest.cons t g) (ms-pf g)))))
                   nil
                   (catch Throwable ex (ex-message (last (take-while some? (iterate ex-cause ex))))))]
      (is (re-find #"below dictionary|structural|terminat" (str msg)))
      (is (identical? before (a/env)))
      (is (nil? (resolve 'ansatz.mutual-structural-fns-test/ms-pt)) "no Var is left behind")))
  (testing "an implicit argument passed through a sibling keeps one runtime convention"
    (run '(ansatz.core/mutual
           (ansatz.core/defn ms-ot [t :- MsTree o :- Nat] Nat
             (match t (MsTree.leaf) o (MsTree.node u f) (ms-of f o)))
           (ansatz.core/defn ms-of [f :- MsForest o :- Nat] Nat
             (match f (MsForest.nil) o (MsForest.cons t g) (+ (ms-ot t o) (ms-of g o))))))
    (run '(ansatz.core/theorem ms-ot-4 []
                               (= Nat (ms-ot (MsTree.node MsTree.leaf (MsForest.cons MsTree.leaf MsForest.nil)) 2) 4) (rfl)))
    (is (some? (ci "ms-ot-4")))
    (run '(ansatz.core/defn ms-ex2 [u :- Nat] MsTree
            (MsTree.node MsTree.leaf (MsForest.cons MsTree.leaf MsForest.nil))))
    (is (= 4 ((resolve 'ansatz.mutual-structural-fns-test/ms-ot)
              ((resolve 'ansatz.mutual-structural-fns-test/ms-ex2) 0) 2))))
  (testing "dotted names: the sibling is called through its escaped Var"
    (run '(ansatz.core/mutual
           (ansatz.core/defn MsTree.cnt [t :- MsTree] Nat
             (match t (MsTree.leaf) 1 (MsTree.node u f) (+ (MsTree.cnt u) (MsForest.cnt f))))
           (ansatz.core/defn MsForest.cnt [f :- MsForest] Nat
             (match f (MsForest.nil) 0 (MsForest.cons t g) (+ (MsTree.cnt t) (MsForest.cnt g))))))
    (is (= 2 ((resolve 'ansatz.mutual-structural-fns-test/MsTree$dot$cnt)
              ((resolve 'ansatz.mutual-structural-fns-test/ms-ex2) 0)))))
  (testing "a member with several body forms is refused"
    (is (thrown? Exception
                 (macroexpand '(ansatz.core/mutual
                                (ansatz.core/defn ms-bad [t :- MsTree] Nat 0 1)))))))

(deftest verification-cases
  (testing "positional typed binders [t MsTree] are accepted"
    (run '(ansatz.core/mutual
           (ansatz.core/defn ms-pos-t [t MsTree] Nat (match t (MsTree.leaf) 1 (MsTree.node u f) (ms-pos-f f)))
           (ansatz.core/defn ms-pos-f [f MsForest] Nat (match f (MsForest.nil) 0 (MsForest.cons t g) (ms-pos-t t)))))
    (is (some? (ci "ms-pos-t"))))
  (testing "duplicate runtime symbols are refused before anything is installed"
    (let [before (a/env)]
      (is (thrown-with-msg? Exception #"share a runtime symbol"
                            (a/define-mutual-verified
                              [{:name 'ms-d1 :params '[t :- MsTree] :ret 'Nat :body '0 :sym 'ansatz.mutual-structural-fns-test/ms-dup}
                               {:name 'ms-d2 :params '[f :- MsForest] :ret 'Nat :body '0 :sym 'ansatz.mutual-structural-fns-test/ms-dup}])))
      (is (identical? before (a/env)))
      (is (nil? (resolve 'ansatz.mutual-structural-fns-test/ms-dup)))))
  (testing "a private member's Var is private"
    (run '(ansatz.core/mutual
           (ansatz.core/defn ^:private ms-priv-t [t :- MsTree] Nat (match t (MsTree.leaf) 1 (MsTree.node u f) (ms-priv-f f)))
           (ansatz.core/defn ms-priv-f [f :- MsForest] Nat (match f (MsForest.nil) 0 (MsForest.cons t g) (ms-priv-t t)))))
    (is (:private (meta (resolve 'ansatz.mutual-structural-fns-test/ms-priv-t))))))

;; ---------------------------------------------------------------------------
;; Mutual inductive blocks: a/mutual over a/inductive and a/structure members
;; (Lean Elab/MutualInductive.lean elabInductiveViews; parity file
;; test/lean-parity/dsl/mutual_inductive_blocks.lean)

(defn- root-message [ex] (ex-message (last (take-while some? (iterate ex-cause ex)))))

(defn- refused [form]
  (try (run form) nil (catch Throwable ex (root-message ex))))

(deftest a-mutual-block-of-an-inductive-and-structures
  ;; the CljCore spike's shape: a term type with typed children, records containing terms
  (run '(ansatz.core/mutual
         (ansatz.core/inductive MiTm []
                                (var [i Nat])
                                (app [f MiTm] [as (List MiTm)])
                                (fnv [id Nat] [ars (List MiArity)])
                                (hmap [es (List MiEntry)])
                                (try_ [b MiTm] [cs (List MiCatch)] [fin (Option MiTm)]))
         (ansatz.core/structure MiArity [] (n Nat) (rest Bool) (body MiTm))
         (ansatz.core/structure MiEntry [] (k MiTm) (v MiTm))
         (ansatz.core/structure MiCatch [] (sel Nat) (h MiTm))))
  (testing "one declaration: a motive per type and per nested occurrence (Lean: 9)"
    (is (= ["MiTm" "MiArity" "MiEntry" "MiCatch"] (mapv str (.all (ci "MiCatch")))))
    (is (= 9 (.numMotives (ci "MiTm.rec"))))
    (is (= 5 (.numNested (ci "MiTm"))))
    (is (= 1 (count (.ctors (ci "MiArity")))) "a structure is a one-constructor member"))
  (testing "every member's auxiliary constructions, the nested ones named after the first type"
    (doseq [t ["MiTm" "MiArity" "MiEntry" "MiCatch"]
            s ["rec" "casesOn" "recOn" "below" "brecOn" "brecOn.go" "noConfusionType" "noConfusion" "ctorIdx"
               "_sizeOf_inst"]]
      (is (some? (ci (str t "." s))) (str t "." s)))
    (doseq [k (range 1 6)] (is (some? (ci (str "MiTm.brecOn_" k))) (str "MiTm.brecOn_" k))))
  (testing "injectivity for every member (G2): C.inj and the simp lemma C.injEq"
    (doseq [c ["MiTm.app" "MiTm.try_" "MiArity.mk" "MiEntry.mk" "MiCatch.mk"]]
      (is (some? (ci (str c ".inj"))) c)
      (is (some? (ci (str c ".injEq"))) c)))
  (testing "SizeOf for every member (Lean mkSizeOfInstances for the block)"
    (is (some? (ci "MiArity.mk.sizeOf_spec")))
    (is (some? (ci "MiTm.app.sizeOf_spec"))))
  (testing "structure projections, reducible (Meta/Structure.lean mkProjections), as Lean's"
    (doseq [p ["MiArity.n" "MiArity.rest" "MiArity.body" "MiEntry.k" "MiEntry.v" "MiCatch.sel" "MiCatch.h"]]
      (is (some? (ci p)) p)
      (is (= "reducible" (meta/get-reducibility-status (a/env) (name/from-string p))) p))
    (is (= "(∀ : MiArity, MiTm)" (e/->string (.type (ci "MiArity.body")))) "Lean: Arity.body : Arity → Tm")
    (doseq [n ["MiTm.casesOn" "MiArity.casesOn" "MiTm.below" "MiCatch.brecOn" "MiEntry.noConfusion"]]
      (is (= "reducible" (meta/get-reducibility-status (a/env) (name/from-string n))) n)))
  (testing "constructor binder names are Lean Names (PR #484)"
    (is (instance? ansatz.kernel.Name (e/forall-name (.type (ci "MiArity.mk"))))))
  (testing "projections compute; a field is reached through the structure"
    (run '(ansatz.core/theorem mi-body-proj [b :- MiTm] (= MiTm (MiArity.body (MiArity.mk 1 true b)) b) (rfl)))
    (is (some? (ci "mi-body-proj")))))

(deftest a-structural-mutual-function-over-a-mutual-inductive-block
  (run '(ansatz.core/mutual
         (ansatz.core/inductive MiExpr [] (lit [n Nat]) (call [c MiCall]))
         (ansatz.core/structure MiCall [] (fn Nat) (args (List MiExpr)))))
  (run '(ansatz.core/mutual
         (ansatz.core/defn mi-esize [x :- MiExpr] Nat
           (match x (MiExpr.lit n) 1 (MiExpr.call c) (+ (mi-csize c) 1)))
         (ansatz.core/defn mi-csize [c :- MiCall] Nat
           (match c (MiCall.mk f args) (mi-sizes args)))
         (ansatz.core/defn mi-sizes [xs :- (List MiExpr)] Nat
           (match xs (List.nil) 0 (List.cons x rest) (+ (mi-esize x) (mi-sizes rest))))))
  (testing "each function is its type's brecOn (the list auxiliary's brecOn_1)"
    (is (re-find #"MiExpr\.brecOn" (e/->string (.value (ci "mi-esize")))))
    (is (re-find #"MiCall\.brecOn" (e/->string (.value (ci "mi-csize")))))
    (is (re-find #"MiExpr\.brecOn_1" (e/->string (.value (ci "mi-sizes"))))))
  (testing "the kernel computes them"
    (run '(ansatz.core/theorem mi-esize-3 []
                               (= Nat (mi-esize (MiExpr.call (MiCall.mk 7 (List.cons (MiExpr.lit 1) (List.cons (MiExpr.lit 2) List.nil))))) 3)
                               (rfl)))
    (is (some? (ci "mi-esize-3"))))
  (testing "values run as Clojure: the structure member is a record, the inductive a tagged vector"
    (run '(ansatz.core/defn mi-ex [u :- Nat] MiExpr
            (MiExpr.call (MiCall.mk u (List.cons (MiExpr.lit 1) (List.cons (MiExpr.lit 2) List.nil))))))
    (let [esize (resolve 'ansatz.mutual-structural-fns-test/mi-esize)
          csize (resolve 'ansatz.mutual-structural-fns-test/mi-csize)
          v ((resolve 'ansatz.mutual-structural-fns-test/mi-ex) 7)
          call (resolve 'ansatz.mutual-structural-fns-test/->MiCall)]
      (is (= 3 (esize v)))
      (is (= [1 (call 7 (:args (second v)))] v) "a tagged constructor holding a MiCall record")
      (is (= 7 (:fn (second v))) "the record's keyword fields")
      (is (= 2 (csize (call 5 (:args (second v))))) "a record built in Clojure")))
  (testing "a mutual block of inductives only, with parameters"
    (run '(ansatz.core/mutual
           (ansatz.core/inductive MiPTree [α Type] (node [a α] [f (MiPForest α)]))
           (ansatz.core/inductive MiPForest [α Type] (nil) (cons [t (MiPTree α)] [f (MiPForest α)]))))
    (is (= 1 (.numParams (ci "MiPForest"))))
    (let [t (.type (ci "MiPForest.cons"))]
      ;; Lean: @PForest.cons : {α : Type} → PTree α → PForest α → PForest α
      (is (= :implicit (e/forall-info t)))
      (is (= "(∀ : (Sort 1), (∀ : (MiPTree #0), (∀ : (MiPForest #1), (MiPForest #2))))" (e/->string t))))
    (is (some? (ci "MiPTree.node.injEq")))))

(deftest a-mutual-pair-of-inductive-predicates
  (run '(ansatz.core/mutual
         (ansatz.core/inductive MiEven [] :in Prop :indices [n Nat]
                                (zero :where [0])
                                (succ [n Nat] [h (MiOdd n)] :where [(+ n 1)]))
         (ansatz.core/inductive MiOdd [] :in Prop :indices [n Nat]
                                (succ [n Nat] [h (MiEven n)] :where [(+ n 1)]))))
  (testing "an index that varies is not promoted (Lean: number of parameters 0)"
    (is (= 0 (.numParams (ci "MiEven"))))
    (is (= 1 (.numIndices (ci "MiOdd"))))
    (is (= 2 (.numMotives (ci "MiEven.rec")))))
  (testing "IndPredBelow: below is an inductive predicate over the block"
    (is (.isInduct (ci "MiEven.below")))
    (is (some? (ci "MiOdd.below"))))
  (run '(ansatz.core/theorem mi-even-2 [] (MiEven 2) (exact (MiEven.succ 1 (MiOdd.succ 0 MiEven.zero)))))
  (is (some? (ci "mi-even-2"))))

(deftest mutual-inductive-blocks-refuse-what-lean-refuses
  (let [before (a/env)]
    (is (re-find #"either all elements of the block must be inductive/structure declarations, or they must all be definitions"
                 (str (refused '(ansatz.core/mutual
                                 (ansatz.core/inductive MiBadA [] (mk [n Nat]))
                                 (ansatz.core/defn mi-bad-f [n :- Nat] Nat n))))))
    (is (re-find #"Mutually inductive classes are not supported"
                 (str (refused '(ansatz.core/mutual (ansatz.core/class MiC1 [] (x Nat)) (ansatz.core/class MiC2 [] (y Nat)))))))
    (is (re-find #"Structure cannot extend types defined in the same mutual block"
                 (str (refused '(ansatz.core/mutual
                                 (ansatz.core/structure MiS1 [] (x Nat))
                                 (ansatz.core/structure MiS2 [] :extends (MiS1) (y Nat)))))))
    (is (re-find #"Parameter names `β` and `α` differ but were expected to match"
                 (str (refused '(ansatz.core/mutual
                                 (ansatz.core/inductive MiP [α Type] (mk [q (MiQ α)]))
                                 (ansatz.core/inductive MiQ [β Type] (mk [p (MiP β)]) (z)))))))
    (is (re-find #"`MiQ2` has 0 parameter\(s\), but the preceding type `MiP2` has 1"
                 (str (refused '(ansatz.core/mutual
                                 (ansatz.core/inductive MiP2 [α Type] (mk [q MiQ2]))
                                 (ansatz.core/inductive MiQ2 [] (z)))))))
    (is (re-find #"The resulting type of this declaration"
                 (str (refused '(ansatz.core/mutual
                                 (ansatz.core/inductive MiR1 [] :in Type (mk [r MiR2]))
                                 (ansatz.core/inductive MiR2 [] :in Prop (z)))))))
    (is (re-find #"Cannot define multiple inductive types with the same name `MiDup`"
                 (str (refused '(ansatz.core/mutual
                                 (ansatz.core/inductive MiDup [] (a))
                                 (ansatz.core/inductive MiDup [] (b)))))))
    (is (identical? before (a/env)) "nothing of a refused block is published")))
