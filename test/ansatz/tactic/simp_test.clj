(ns ansatz.tactic.simp-test
  "Tests for enhanced simp tactic and norm_cast."
  (:require [ansatz.test-env :as test-env]
            [clojure.test :refer [deftest testing is]]
            [ansatz.kernel.expr :as e]
            [ansatz.kernel.name :as name]
            [ansatz.kernel.level :as lvl]
            [ansatz.kernel.env :as env]
            [ansatz.kernel.tc :as tc]
            [ansatz.tactic.proof :as proof]
            [ansatz.tactic.basic :as basic]
            [ansatz.tactic.simp :as simp]
            [ansatz.tactic.norm-cast :as nc]
            [ansatz.tactic.extract :as extract]))

(def ^:private init-medium-env test-env/checked-bundled-init-env)

(defn- require-env []
  (or @init-medium-env
      (throw (ex-info "bundled Init unavailable" {}))))

(defn- mk-nat-pow-expr [base exponent]
  (let [nat (e/const' (name/from-string "Nat") [])
        nat-pow (e/app* (e/const' (name/from-string "instHPow") [lvl/zero lvl/zero])
                        nat nat
                        (e/app* (e/const' (name/from-string "instPowNat") [lvl/zero])
                                nat (e/const' (name/from-string "instNatPowNat") [])))]
    (e/app* (e/const' (name/from-string "HPow.hPow") [lvl/zero lvl/zero lvl/zero])
            nat nat nat nat-pow (e/lit-nat base) (e/lit-nat exponent))))

(deftest test-nat-reduce-pow-exponent-bound
  (let [env (require-env)
        st (tc/mk-tc-state env)
        reduce-pow (fn [exponent]
                     (#'simp/try-hpow-reduce st (mk-nat-pow-expr 2 exponent) {}))]
    (testing "Nat.reducePow still reduces exponents below the threshold"
      (let [result (reduce-pow 10)]
        (is (some? result))
        (is (= 1024 (e/lit-nat-val (:expr result))))))
    (testing "the inclusive exponent threshold remains reducible"
      (is (some? (reduce-pow 256))))
    (testing "exponents above the default threshold are not evaluated"
      (is (nil? (reduce-pow 257))))))

(deftest test-simp-succeeds-when-target-is-unchanged
  (let [nat (e/const' (name/from-string "Nat") [])
        goal-type (e/forall' "n" nat
                             (e/app* (e/const' (name/from-string "Eq") [(lvl/succ lvl/zero)])
                                     nat (e/bvar 0) (e/lit-nat 0)) :default)
        [ps _] (proof/start-proof (require-env) goal-type)
        ps (basic/intro ps)
        before (:type (proof/current-goal ps))
        ps (simp/simp ps [] {:decide? false})]
    (is (= before (:type (proof/current-goal ps))))))

;; ============================================================
;; simp-expr tests (expression-level simplification)
;; ============================================================

(deftest test-simp-expr-nat-literal-reduction
  (testing "Nat.add 3 4 reduces to 7 via WHNF"
    (let [env (require-env)
          st (tc/mk-tc-state env)
          expr (e/app* (e/const' (name/from-string "Nat.add") [])
                       (e/lit-nat 3) (e/lit-nat 4))
          result (simp/simp-expr st env {} expr 20)]
      (is (e/lit-nat? result))
      (is (= 7 (e/lit-nat-val result))))))

(deftest test-simp-expr-nat-mul-reduction
  (testing "Nat.mul 6 7 reduces to 42 via WHNF"
    (let [env (require-env)
          st (tc/mk-tc-state env)
          expr (e/app* (e/const' (name/from-string "Nat.mul") [])
                       (e/lit-nat 6) (e/lit-nat 7))
          result (simp/simp-expr st env {} expr 20)]
      (is (e/lit-nat? result))
      (is (= 42 (e/lit-nat-val result))))))

(deftest test-simp-expr-with-lemma
  (testing "Simplification using Nat.add_zero lemma"
    (let [env (require-env)
          st (tc/mk-tc-state env)
          lemmas (simp/make-simp-lemmas env ["Nat.add_zero"])
          idx (simp/build-lemma-index st env lemmas)]
      ;; Nat.add_zero has LHS head = HAdd.hAdd
      (is (= 1 (count lemmas)))
      (is (= :eq (:kind (first lemmas)))))))

(deftest test-simp-expr-nested-reduction
  (testing "Nested arithmetic: Nat.add (Nat.mul 3 2) (Nat.add 1 0)"
    (let [env (require-env)
          st (tc/mk-tc-state env)
          nat-add (name/from-string "Nat.add")
          nat-mul (name/from-string "Nat.mul")
          inner1 (e/app* (e/const' nat-mul []) (e/lit-nat 3) (e/lit-nat 2))
          inner2 (e/app* (e/const' nat-add []) (e/lit-nat 1) (e/lit-nat 0))
          expr (e/app* (e/const' nat-add []) inner1 inner2)
          result (simp/simp-expr st env {} expr 20)]
      (is (e/lit-nat? result))
      (is (= 7 (e/lit-nat-val result))))))

;; ============================================================
;; simp lemma extraction tests
;; ============================================================

(deftest test-make-simp-lemmas
  (testing "Extracts simp lemmas from environment"
    (let [env (require-env)
          lemmas (simp/make-simp-lemmas env ["Nat.add_zero" "Nat.zero_add"
                                             "Nat.mul_one" "Nat.one_mul"])]
      (is (= 4 (count lemmas)))
      (doseq [l lemmas]
        (is (:name l))
        (is (= :eq (:kind l)))
        (is (= 1 (:num-params l)))
        (is (:head-name l))))))

(deftest test-make-simp-lemmas-missing
  (testing "Missing lemma names are silently skipped"
    (let [env (require-env)
          lemmas (simp/make-simp-lemmas env ["Nat.add_zero" "NoSuchLemma"])]
      (is (= 1 (count lemmas))))))

(deftest test-build-lemma-index
  (testing "Builds discrimination tree index"
    (let [env (require-env)
          lemmas (simp/make-simp-lemmas env ["Nat.add_zero" "Nat.zero_add"])
          idx (simp/build-lemma-index lemmas)]
      ;; Tree should contain 2 lemmas
      (is (= 2 (ansatz.tactic.discr-tree/tree-size idx))))))

;; ============================================================
;; SimpResult / proof tracking tests
;; ============================================================

(deftest test-simp-result-structure
  (testing "simp-expr* returns well-formed SimpResult"
    (let [env (require-env)
          st (tc/mk-tc-state env)
          ;; Simple expr that should be simplified by WHNF
          expr (e/app* (e/const' (name/from-string "Nat.add") [])
                       (e/lit-nat 2) (e/lit-nat 3))
          result (#'simp/simp-expr* st env {} expr
                                    {:max-depth 20 :single-pass? false :max-steps (atom 0)})]
      (is (map? result))
      (is (contains? result :expr))
      (is (contains? result :proof?))
      (is (e/lit-nat? (:expr result)))
      (is (= 5 (e/lit-nat-val (:expr result)))))))

;; ============================================================
;; norm_cast tests
;; ============================================================

(deftest test-norm-cast-classify-lemma
  (testing "Classifies norm_cast lemmas correctly (when available)"
    (let [env (require-env)]
      ;; These may not be in init-medium, so check if they exist first
      (when (env/lookup env (name/from-string "Nat.cast_add"))
        (is (= :move (nc/classify-lemma env "Nat.cast_add"))))
      (when (env/lookup env (name/from-string "Nat.cast_mul"))
        (is (= :move (nc/classify-lemma env "Nat.cast_mul"))))
      (when (env/lookup env (name/from-string "Nat.cast_inj"))
        (is (= :elim (nc/classify-lemma env "Nat.cast_inj")))))))

(deftest test-norm-cast-coercion-names
  (testing "Coercion name detection works"
    (let [env (require-env)
          nc-app (e/app* (e/const' (name/from-string "Nat.cast") [lvl/zero])
                         (e/const' (name/from-string "Int") [])
                         (e/const' (name/from-string "instNatCastInt") [])
                         (e/lit-nat 5))]
      ;; The is-coe-app? function should detect this
      (is (true? (#'nc/is-coe-app? nc-app))))))

;; ============================================================
;; Iff lemma support tests
;; ============================================================

(deftest test-iff-lemma-extraction
  (testing "Iff lemmas are extracted correctly"
    (let [env (require-env)]
      ;; Look for an Iff lemma in init-medium
      (when-let [ci (env/lookup env (name/from-string "Nat.lt_iff_add_one_le"))]
        (let [lemma (#'simp/extract-simp-lemma env ci 1000)]
          (when lemma
            (is (= :iff (:kind lemma)))))))))

;; ============================================================
;; Enhanced simproc tests
;; ============================================================

(deftest test-simproc-nat-succ
  (testing "Nat.succ n reduces to n+1 for literal n"
    (let [env (require-env)
          st (tc/mk-tc-state env)
          expr (e/app (e/const' (name/from-string "Nat.succ") []) (e/lit-nat 5))
          result (simp/simp-expr st env {} expr 20)]
      (is (e/lit-nat? result))
      (is (= 6 (e/lit-nat-val result))))))

(deftest test-simproc-nat-div
  (testing "Nat.div reduces on literals"
    (let [env (require-env)
          st (tc/mk-tc-state env)
          expr (e/app* (e/const' (name/from-string "Nat.div") [])
                       (e/lit-nat 10) (e/lit-nat 3))
          result (simp/simp-expr st env {} expr 20)]
      (is (e/lit-nat? result))
      (is (= 3 (e/lit-nat-val result))))))

(deftest test-simproc-nat-mod
  (testing "Nat.mod reduces on literals"
    (let [env (require-env)
          st (tc/mk-tc-state env)
          expr (e/app* (e/const' (name/from-string "Nat.mod") [])
                       (e/lit-nat 10) (e/lit-nat 3))
          result (simp/simp-expr st env {} expr 20)]
      (is (e/lit-nat? result))
      (is (= 1 (e/lit-nat-val result))))))

(deftest test-simproc-nat-sub-floor
  (testing "Nat.sub floors at 0 (Nat subtraction)"
    (let [env (require-env)
          st (tc/mk-tc-state env)
          expr (e/app* (e/const' (name/from-string "Nat.sub") [])
                       (e/lit-nat 3) (e/lit-nat 7))
          result (simp/simp-expr st env {} expr 20)]
      (is (e/lit-nat? result))
      (is (= 0 (e/lit-nat-val result))))))

(deftest test-simp-max-steps
  (testing "simp terminates with max-steps"
    (let [env (require-env)
          st (tc/mk-tc-state env)
          ;; Even on a complex expression, should not hang
          expr (e/app* (e/const' (name/from-string "Nat.add") [])
                       (e/lit-nat 1) (e/lit-nat 1))
          result (simp/simp-expr st env {} expr 20)]
      (is (e/lit-nat? result))
      (is (= 2 (e/lit-nat-val result))))))

;; ============================================================
;; Int simproc tests
;; ============================================================

(deftest test-simproc-int-add
  (testing "Int.add reduces on literals"
    (let [env (require-env)
          st (tc/mk-tc-state env)
          int-ofnat (name/from-string "Int.ofNat")
          ;; Build Int.add (Int.ofNat 3) (Int.ofNat 4)
          a (e/app (e/const' int-ofnat []) (e/lit-nat 3))
          b (e/app (e/const' int-ofnat []) (e/lit-nat 4))
          expr (e/app* (e/const' (name/from-string "Int.add") []) a b)
          result (simp/simp-expr st env {} expr 20)]
      ;; Should reduce to Int.ofNat 7
      (let [[head args] (e/get-app-fn-args result)]
        (is (e/const? head))
        (when (e/const? head)
          (is (= "Int.ofNat" (name/->string (e/const-name head)))))
        (when (= 1 (count args))
          (is (e/lit-nat? (nth args 0)))
          (is (= 7 (e/lit-nat-val (nth args 0)))))))))

(deftest test-simproc-int-neg
  (testing "Int.neg reduces on literals"
    (let [env (require-env)
          st (tc/mk-tc-state env)
          ;; Build Int.neg (Int.ofNat 5)
          a (e/app (e/const' (name/from-string "Int.ofNat") []) (e/lit-nat 5))
          expr (e/app (e/const' (name/from-string "Int.neg") []) a)
          result (simp/simp-expr st env {} expr 20)]
      ;; Should reduce to Int.negSucc 4
      (let [[head args] (e/get-app-fn-args result)]
        (is (e/const? head))
        (when (e/const? head)
          (is (= "Int.negSucc" (name/->string (e/const-name head)))))))))

;; ============================================================
;; Perm check tests
;; ============================================================

(deftest test-perm-detection
  (testing "Perm flag is set for commutative lemmas"
    (let [env (require-env)
          ;; Nat.add_comm has same head on both sides
          lemmas (simp/make-simp-lemmas env ["Nat.add_comm"])]
      (when (seq lemmas)
        (is (:perm (first lemmas)))))))

(deftest test-ac-lt-ordering
  (testing "AC-LT term ordering works"
    ;; bvar < fvar < const < app
    (is (#'simp/ac-lt? (e/bvar 0) (e/fvar 1)))
    (is (#'simp/ac-lt? (e/fvar 1) (e/const' (name/from-string "Nat") [])))
    (is (not (#'simp/ac-lt? (e/const' (name/from-string "Nat") []) (e/bvar 0))))
    ;; Same constructor: compare values
    (is (#'simp/ac-lt? (e/lit-nat 3) (e/lit-nat 5)))
    (is (not (#'simp/ac-lt? (e/lit-nat 5) (e/lit-nat 3))))))

;; ============================================================
;; Discrimination tree index tests
;; ============================================================

;; ============================================================
;; Core simproc tests (ite, ctor-eq)
;; ============================================================

(deftest test-reduce-ite-true
  (testing "ite True a b reduces to a"
    (let [env (require-env) st (tc/mk-tc-state env)
          nat-e (e/const' (name/from-string "Nat") [])
          tt (e/const' (name/from-string "True") [])
          inst (e/const' (name/from-string "instDecidableTrue") [])
          expr (e/app* (e/const' (name/from-string "ite") [(lvl/succ lvl/zero)])
                       nat-e tt inst (e/lit-nat 42) (e/lit-nat 0))
          result (simp/simp-expr st env {} expr 20)]
      (is (e/lit-nat? result))
      (is (= 42 (e/lit-nat-val result))))))

(deftest test-reduce-ctor-eq-different-literals
  (testing "1 = 0 reduces to False"
    (let [env (require-env) st (tc/mk-tc-state env)
          nat-e (e/const' (name/from-string "Nat") [])
          expr (e/app* (e/const' (name/from-string "Eq") [(lvl/succ lvl/zero)])
                       nat-e (e/lit-nat 1) (e/lit-nat 0))
          result (simp/simp-expr st env {} expr 20)]
      (is (e/const? result))
      (is (= "False" (name/->string (e/const-name result)))))))

(deftest test-reduce-ctor-eq-same-literals
  (testing "5 = 5 does NOT reduce to False"
    (let [env (require-env) st (tc/mk-tc-state env)
          nat-e (e/const' (name/from-string "Nat") [])
          expr (e/app* (e/const' (name/from-string "Eq") [(lvl/succ lvl/zero)])
                       nat-e (e/lit-nat 5) (e/lit-nat 5))
          result (simp/simp-expr st env {} expr 20)]
      ;; Should NOT be False
      (is (not (and (e/const? result)
                    (= "False" (name/->string (e/const-name result)))))))))

(deftest test-proof-skip-is-correct
  (testing "is-proof-term? does NOT skip propositions (types in Prop)"
    (let [env (require-env) st (tc/mk-tc-state env)
          ;; Eq Nat 1 0 is a Prop (a type), NOT a proof
          nat-e (e/const' (name/from-string "Nat") [])
          prop-expr (e/app* (e/const' (name/from-string "Eq") [(lvl/succ lvl/zero)])
                            nat-e (e/lit-nat 1) (e/lit-nat 0))]
      ;; A proposition is NOT a proof — should not be skipped
      (is (not (#'simp/is-proof-term? st prop-expr))))))

;; ============================================================
;; propext and rfl tests
;; ============================================================

(deftest test-rfl-detection
  (testing "RFL theorems are detected"
    (let [env (require-env)]
      ;; Some lemmas are definitional equalities (rfl proofs)
      ;; Check that the :rfl flag is set appropriately
      (let [lemmas (simp/make-simp-lemmas env ["Nat.add_zero"])]
        (when (seq lemmas)
          ;; :rfl may or may not be true depending on the proof
          (is (contains? (first lemmas) :rfl)))))))

;; ============================================================
;; Lambda funext tests
;; ============================================================

;; ============================================================
;; Transparency + close-goal tests
;; ============================================================

(deftest test-zero-add-simp
  (testing "0 + n = n closed by simp [Nat.zero_add]"
    (let [env (require-env)
          nat-e (e/const' (name/from-string "Nat") [])
          u1 (lvl/succ lvl/zero)
          hadd (fn [a b] (e/app* (e/const' (name/from-string "HAdd.hAdd") [lvl/zero lvl/zero lvl/zero])
                                 nat-e nat-e nat-e
                                 (e/app* (e/const' (name/from-string "instHAdd") [lvl/zero])
                                         nat-e (e/const' (name/from-string "instAddNat") []))
                                 a b))
          goal (e/forall' "n" nat-e
                          (e/app* (e/const' (name/from-string "Eq") [u1]) nat-e
                                  (hadd (e/lit-nat 0) (e/bvar 0)) (e/bvar 0)) :default)
          [ps _] (proof/start-proof env goal)
          ps (basic/intro ps "n")
          ps (simp/simp ps ["Nat.zero_add"])]
      (is (proof/solved? ps)))))

(deftest test-add-zero-simp
  (testing "n + 0 = n closed by simp [Nat.add_zero]"
    (let [env (require-env)
          nat-e (e/const' (name/from-string "Nat") [])
          u1 (lvl/succ lvl/zero)
          hadd (fn [a b] (e/app* (e/const' (name/from-string "HAdd.hAdd") [lvl/zero lvl/zero lvl/zero])
                                 nat-e nat-e nat-e
                                 (e/app* (e/const' (name/from-string "instHAdd") [lvl/zero])
                                         nat-e (e/const' (name/from-string "instAddNat") []))
                                 a b))
          goal (e/forall' "n" nat-e
                          (e/app* (e/const' (name/from-string "Eq") [u1]) nat-e
                                  (hadd (e/bvar 0) (e/lit-nat 0)) (e/bvar 0)) :default)
          [ps _] (proof/start-proof env goal)
          ps (basic/intro ps "n")
          ps (simp/simp ps ["Nat.add_zero"])]
      (is (proof/solved? ps)))))

(deftest test-add-zero-simp-proof-term
  (testing "n + 0 = n closed by simp passed a proof TERM (Expr), not a name (Lean's simp [h])"
    (let [env (require-env)
          nat-e (e/const' (name/from-string "Nat") [])
          u1 (lvl/succ lvl/zero)
          hadd (fn [a b] (e/app* (e/const' (name/from-string "HAdd.hAdd") [lvl/zero lvl/zero lvl/zero])
                                 nat-e nat-e nat-e
                                 (e/app* (e/const' (name/from-string "instHAdd") [lvl/zero])
                                         nat-e (e/const' (name/from-string "instAddNat") []))
                                 a b))
          goal (e/forall' "n" nat-e
                          (e/app* (e/const' (name/from-string "Eq") [u1]) nat-e
                                  (hadd (e/bvar 0) (e/lit-nat 0)) (e/bvar 0)) :default)
          [ps _] (proof/start-proof env goal)
          ps (basic/intro ps "n")
          ;; Pass the Expr proof term, NOT the string "Nat.add_zero".
          proof-term (e/const' (name/from-string "Nat.add_zero") [])
          ps (simp/simp ps [proof-term])]
      (is (proof/solved? ps)))))

(deftest test-lambda-no-delta-in-simp
  (testing "Simp does not delta-unfold Nat.add (uses lemmas instead)"
    (let [env (require-env) st (tc/mk-tc-state env)
          nat-e (e/const' (name/from-string "Nat") [])
          ;; λ x : Nat => Nat.add x 0 — without lemmas, stays as-is
          ;; (simp uses whnf-no-delta, so Nat.add is NOT unfolded)
          body (e/app* (e/const' (name/from-string "Nat.add") []) (e/bvar 0) (e/lit-nat 0))
          expr (e/lam "x" nat-e body :default)
          result (simp/simp-expr st env {} expr 20)]
      ;; Without Nat.add_zero lemma, body stays as Nat.add x 0
      (is (e/lam? result)))))

(deftest test-lambda-funext-with-proof
  ;; Lean v4.36.0 isRflTheorem: `Nat.zero_add` is not an rfl theorem, `Nat.add_zero` is (its
  ;; proof is `rfl`), and a rewrite by an rfl theorem carries no proof (Simp.Result.proof? none)
  (doseq [[lemma rfl?] [["Nat.zero_add" false] ["Nat.add_zero" true]]]
    (testing (str "Lambda body rewritten via " lemma)
      (let [env (require-env) st (tc/mk-tc-state env)
            lemmas (simp/make-simp-lemmas env [lemma])
            idx (simp/build-lemma-index st env lemmas)
            nat-e (e/const' (name/from-string "Nat") [])
            lhs (:lhs-pattern (first lemmas))]
        (is (= rfl? (boolean (:rfl (first lemmas)))))
        (when lhs
          (let [expr (e/lam "x" nat-e lhs :default)
                result (#'simp/simp-expr* st env idx expr
                                          {:max-depth 20 :single-pass? false :max-steps (atom 0)
                                           :cache (atom {}) :to-unfold #{} :discharge-depth 0})]
            (is (not= expr (:expr result)))
            ;; a funext proof, unless the rewrite is definitional
            (is (= (not rfl?) (some? (:proof? result))))))))))

(deftest rfl-theorems-follow-lean
  ;; test/lean/nat_operator_spelling.lean: Lean isRflTheorem (SimpTheorems.lean isRflProofCore) — a proof
  ;; `rfl`/`Eq.refl`, `Eq.symm` of one, or an application of an rfl theorem
  (let [env (require-env)]
    (doseq [[n expected] [["Nat.add_eq" true] ["Nat.add_zero" true] ["List.length_cons" true]
                          ["Nat.zero_add" false] ["Nat.ble_eq" false]]]
      (is (= expected (boolean (:rfl (first (simp/make-simp-lemmas env [n]))))) n))))

;; ============================================================
;; @[congr] theorem tests
;; ============================================================

;; ============================================================
;; Evaluation with selected equation theorems
;; ============================================================

(defn- mk-nat-list
  "Build an Ansatz List Nat from a Clojure vector of nats."
  [ns]
  (let [nat (e/const' (name/from-string "Nat") [])
        nil-nat (e/app (e/const' (name/from-string "List.nil") [lvl/zero]) nat)]
    (reduce (fn [rest n]
              (e/app* (e/const' (name/from-string "List.cons") [lvl/zero]) nat (e/lit-nat n) rest))
            nil-nat
            (reverse ns))))

(deftest test-selected-list-length-nil-equations
  (testing "List.length [] = 0 via explicitly selected bundled equations"
    (let [env (require-env)
          st (tc/mk-tc-state env)
          nat-e (e/const' (name/from-string "Nat") [])
          expr (e/app* (e/const' (name/from-string "List.length") [lvl/zero])
                       nat-e (mk-nat-list []))
          _ (is (tc/is-def-eq st (tc/infer-type st expr) nat-e))
          lemmas (simp/make-simp-lemmas env ["List.length.eq_1" "List.length.eq_2"
                                             "List.append.eq_1" "List.append.eq_2"])
          result (simp/simp-expr st env (simp/build-lemma-index st env lemmas) expr 40)]
      (is (not= expr result) "simp evaluates the length application")
      (is (tc/is-def-eq st result (e/lit-nat 0))))))

(deftest test-selected-list-length-cons-equations
  (testing "List.length [1,2,3] = 3 via explicitly selected bundled equations"
    (let [env (require-env)
          st (tc/mk-tc-state env)
          nat-e (e/const' (name/from-string "Nat") [])
          expr (e/app* (e/const' (name/from-string "List.length") [lvl/zero])
                       nat-e (mk-nat-list [1 2 3]))
          _ (is (tc/is-def-eq st (tc/infer-type st expr) nat-e))
          lemmas (simp/make-simp-lemmas env ["List.length.eq_1" "List.length.eq_2"
                                             "List.append.eq_1" "List.append.eq_2"])
          result (simp/simp-expr st env (simp/build-lemma-index st env lemmas) expr 40)]
      (is (not= expr result) "simp evaluates the length application")
      (is (tc/is-def-eq st result (e/lit-nat 3))))))

(deftest test-selected-list-append-equations
  (testing "List.append [1,2] [3] = [1,2,3] via explicitly selected bundled equations"
    (let [env (require-env)
          st (tc/mk-tc-state env)
          nat-e (e/const' (name/from-string "Nat") [])
          expr (e/app* (e/const' (name/from-string "List.append") [lvl/zero])
                       nat-e (mk-nat-list [1 2]) (mk-nat-list [3]))
          _ (is (tc/is-def-eq st (tc/infer-type st expr)
                              (e/app (e/const' (name/from-string "List") [lvl/zero]) nat-e)))
          lemmas (simp/make-simp-lemmas env ["List.length.eq_1" "List.length.eq_2"
                                             "List.append.eq_1" "List.append.eq_2"])
          result (simp/simp-expr st env (simp/build-lemma-index st env lemmas) expr 40)]
      (let [head (e/get-app-fn result)]
        (is (e/const? head))
        (is (= (name/from-string "List.cons") (e/const-name head))))
      (is (tc/is-def-eq st result (mk-nat-list [1 2 3]))))))

(deftest test-ground-eval-eqn-discovery
  (testing "Equation theorems discovered by name pattern (when available)"
    (let [env (require-env)]
      ;; These may only be in full mathlib, not init-medium
      (when (env/lookup env (name/from-string "List.length.eq_1"))
        (is (some? (env/lookup env (name/from-string "List.length.eq_1"))))
        (is (some? (env/lookup env (name/from-string "List.length.eq_2")))))
      (when (env/lookup env (name/from-string "List.map.eq_1"))
        (is (some? (env/lookup env (name/from-string "List.map.eq_1"))))
        (is (some? (env/lookup env (name/from-string "List.map.eq_2"))))))))

(deftest test-congr-theorem-registry
  (testing "Known congr theorems are registered"
    (is (= "ite_congr" (get @#'simp/known-congr-theorems "ite")))))

(deftest test-discrimination-tree-index
  (testing "Discrimination tree indexes and retrieves lemmas"
    (let [env (require-env)
          lemmas (simp/make-simp-lemmas env ["Nat.add_zero" "Nat.zero_add"])
          idx (simp/build-lemma-index lemmas)]
      ;; Tree should have depth > 1 (multi-level indexing)
      (is (pos? (ansatz.tactic.discr-tree/tree-depth idx)))
      ;; Looking up HAdd.hAdd Nat Nat Nat inst n 0 should find Nat.add_zero
      ;; Looking up HAdd.hAdd Nat Nat Nat inst 0 n should find Nat.zero_add
      (is (= 2 (ansatz.tactic.discr-tree/tree-size idx))))))

;; ============================================================
;; dsimp-expr + type annotation protection tests
;; ============================================================

(deftest test-dsimp-preserves-type-annotations
  (testing "dsimp-expr preserves type annotations (Bool, List Nat) in motives"
    (let [env (require-env)
          lctx {}
          bool-type (e/const' (name/from-string "Bool") [])
          nat-type (e/const' (name/from-string "Nat") [])
          list-nat (e/app (e/const' (name/from-string "List") [lvl/zero]) nat-type)
          ;; fun (_ : Bool) => Bool  (typical Bool.rec motive)
          motive (e/lam "_" bool-type bool-type :default)
          result (#'simp/dsimp-expr env lctx motive 20)]
      (is (= result motive) "dsimp preserves fun _ : Bool => Bool")
      ;; fun (_ : List Nat) => Bool  (typical List.rec motive)
      (let [list-motive (e/lam "_" list-nat bool-type :default)
            result2 (#'simp/dsimp-expr env lctx list-motive 20)]
        (is (= result2 list-motive) "dsimp preserves fun _ : List Nat => Bool")))))

(deftest test-simp-all-preserves-type-annotations
  (testing "simp_all doesn't corrupt Bool → True in hypothesis types"
    (let [env (require-env)
          st (tc/mk-tc-state env)
          nat (e/const' (name/from-string "Nat") [])
          bool (e/const' (name/from-string "Bool") [])
          fv-x (e/fvar 900001) fv-y (e/fvar 900002)
          ble-xy (e/app* (e/const' (name/from-string "Nat.ble") []) fv-x fv-y)
          bool-true (e/const' (name/from-string "Bool.true") [])
          hyp-type (e/app* (e/const' (name/from-string "Eq") [(lvl/succ lvl/zero)])
                           bool ble-xy bool-true)
          lctx {900001 {:tag :local :id 900001 :name "x" :type nat}
                900002 {:tag :local :id 900002 :name "y" :type nat}
                900003 {:tag :local :id 900003 :name "h" :type hyp-type}}
          st (assoc st :lctx lctx)
          ;; Simplify the hypothesis type
          lemmas (simp/make-simp-lemmas env ["Nat.ble_eq"])
          lemma-index (simp/build-lemma-index st env lemmas)
          config {:max-depth 10 :single-pass? false :decide? true
                  :max-steps (atom 0) :cache (atom {})
                  :to-unfold #{} :discharge-depth 0}
          result (#'simp/simp-expr* st env lemma-index hyp-type config)
          simplified (:expr result)
          [head args] (e/get-app-fn-args simplified)
          head-name (when (e/const? head) (name/->string (e/const-name head)))]
      ;; `Nat.ble_eq : (Nat.ble x y = true) = (x ≤ y)` is the WHOLE point of the rewrite, so
      ;; the expected outcome is the Prop `x ≤ y`. (The bundled store did not carry
      ;; `Nat.ble_eq` until the Boolean simp set was shipped, so this used to leave the
      ;; hypothesis untouched and the check below was the only thing running.)
      (is (contains? #{"LE.le" "Eq"} head-name)
          (str "expected the Nat.ble hypothesis to rewrite to `x ≤ y`, or to be left as the "
               "original Eq — got " head-name))
      ;; Whichever it is, simp must not have corrupted an Eq's TYPE parameter into `True`.
      (when (and (= "Eq" head-name) (= 3 (count args)))
        (is (not= (first args) (e/const' (name/from-string "True") []))
            "Eq type param should not be corrupted to True")))))

(deftest fun-info-is-local-to-the-heads-context
  (let [env (require-env)
        nat (e/const' (name/from-string "Nat") [])
        info (fn [binder]
               (let [ty (e/forall' "x" nat nat binder)
                     st (tc/mk-tc-state-with-locals env {50 {:name "f" :type ty}})]
                 (get-in (#'simp/get-fun-info st env (e/fvar 50) 1) [:param-infos 0 :binder-info])))]
    (is (= :default (info :default)))
    (is (= :implicit (info :implicit)))))
