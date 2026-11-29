(ns ansatz.tactic.simp-matcher-test
  "Lean pairs: test/lean/simp_matcher.lean."
  (:require [clojure.test :refer [deftest is use-fixtures]]
            [ansatz.core :as a]
            [ansatz.fixtures :as fixtures]
            [ansatz.meta :as meta]
            [ansatz.attrs :as attrs]
            [ansatz.kernel.env :as env]
            [ansatz.kernel.expr :as e]
            [ansatz.kernel.name :as name]
            [ansatz.kernel.reduce :as red]
            [ansatz.kernel.tc :as tc]
            [ansatz.kernel.level :as lvl]
            [ansatz.tactic.simp :as simp]))

(use-fixtures :once fixtures/isolated-session
  (fn [t]
    (a/load-init!)
    (binding [a/*verbose* false *ns* (the-ns 'ansatz.tactic.simp-matcher-test)]
      (eval '(a/defn matcher-option [n :- Nat] (Option Nat)
               (match n zero (Option.none Nat) (succ k) (Option.some Nat k))))
      (eval '(a/defn matcher-clamp [o :- (Option Nat)] Nat
               (match o none 0 (some m) (match (Nat.ble m 5) true m false 5))))
      (eval '(a/inductive MatcherStore [] (mk [a Nat] [b Nat])))
      (eval '(a/defn matcher-store-option [s :- MatcherStore, o :- (Option Nat)] (Option Nat)
               (match o none (Option.some Nat 0)
                      (some m) (match s (mk a b) (match (Nat.ble m a)
                                                   true (Option.some Nat a)
                                                   false (Option.some Nat b))))))
      (eval '(a/inductive MatcherKind [] (a) (b) (c)))
      (eval '(a/defn matcher-kind-ok [k :- Nat, t :- MatcherKind] Bool
               (match t a (== k 0) b true c false)))
      (t))))

(deftest rewritten-discriminant-reduces-before-split
  (is (true?
       (do (eval '(a/theorem matcher-rewritten-clamp
                             [n :- Nat, j :- Nat,
                              e :- (= (Option Nat) (matcher-option n) (Option.some Nat j))]
                             (<= (matcher-clamp (matcher-option n)) 5)
                             (simp only [matcher-clamp e]) (split) (omega) (omega)))
           true))))

(deftest nonrecursive-match-definition-unfolds-before-hypothesis
  ;; Lean Meta/Tactic/Simp/SimpTheorems.lean mkSimpEntryOfDeclToUnfold: a non-recursive `f`
  ;; contributes its equations f.eq_i AND `.toUnfold f` (Simp.unfoldEvenWithEqns). Main.lean
  ;; unfold? delta-expands `f k t` in the pre-visit, before the post rule `h : f k t = true`
  ;; can fire; the match on the variable `t` does not reduce (Lean v4.36.0).
  (is (true?
       (do (eval '(a/theorem matcher-kind-ok-unfolds
                             [k :- Nat, t :- MatcherKind, h :- (= Bool (matcher-kind-ok k t) true)]
                             (= Bool (matcher-kind-ok k t) true)
                             (simp only [matcher-kind-ok h]) (unfold matcher-kind-ok at h) (exact h)))
           true))))

(deftest structure-match-reduces-before-cases
  (is (true?
       (do (eval '(a/theorem matcher-store-not-none [s :- MatcherStore, o :- (Option Nat)]
                             (Not (= (Option Nat) (matcher-store-option s o) (Option.none Nat)))
                             (intro q) (cases o) (all_goals (simp only [matcher-store-option] at q))
                             (cases q) (cases s) (split at q) (all_goals (cases q))))
           true))))

(defn- c [n] (e/const' (name/from-string n) []))

(deftest structure-eta-respects-type-and-mode
  (let [environment (a/env)
        major (e/fvar 100)
        store (c "MatcherStore")
        st (tc/attach-lctx (tc/mk-tc-state environment)
                           {100 {:tag :local :id 100 :name "s" :type store}})
        rec-ci (env/lookup! environment (name/from-string "MatcherStore.rec"))
        expand (fn [environment opts]
                 (#'red/to-ctor-when-structure
                  environment rec-ci major
                  (fn [environment x] (red/whnf environment x (:lctx st)))
                  #(tc/infer-type st %) opts))
        expected (e/app* (c "MatcherStore.mk")
                         (e/proj (name/from-string "MatcherStore") 0 major)
                         (e/proj (name/from-string "MatcherStore") 1 major))]
    (is (= expected (expand environment {})))
    (is (= major (expand environment {:eta-struct :none})))
    (is (= expected (expand environment {:eta-struct :not-classes})))
    (is (= major (expand (env/with-extension environment :classes #{"MatcherStore"})
                         {:eta-struct :not-classes})))
    (is (= expected (expand (env/with-extension environment :classes #{"MatcherStore"})
                            {:eta-struct :all}))))
  (let [environment (a/env)
        nat (c "Nat")
        major (e/fvar 100)
        and-type (e/app* (c "And") (c "True") (c "True"))
        st (tc/attach-lctx (tc/mk-tc-state environment)
                           {100 {:tag :local :id 100 :name "h" :type and-type}})]
    ;; Proof structures must stay opaque to eta (K reduction is a separate rule).
    (is (= major (#'red/to-ctor-when-structure
                  environment (env/lookup! environment (name/from-string "And.rec")) major
                  (fn [environment x] (red/whnf environment x (:lctx st)))
                  #(tc/infer-type st %) {})))
    ;; Nat is recursive and has multiple constructors; its major stays stuck.
    (is (= major (#'red/to-ctor-when-structure
                  environment (env/lookup! environment (name/from-string "Nat.rec")) major
                  (fn [_ _] (throw (ex-info "unexpected inference" {})))
                  (fn [_] nat) {})))))

(deftest dsimp-opens-structure-match-binders
  (let [store (c "MatcherStore")
        matcher (e/const' (name/from-string "matcher-store-option.match_2") [(lvl/succ lvl/zero)])
        body (e/app* matcher (e/lam "_" store (c "Nat") :default) (e/bvar 0)
                     (e/lam "a" (c "Nat")
                            (e/lam "b" (c "Nat") (e/bvar 1) :default) :default))
        expr (e/lam "s" store body :default)
        expected (e/lam "s" store (e/proj (name/from-string "MatcherStore") 0 (e/bvar 0)) :default)]
    (is (= expected (#'simp/dsimp-expr (a/env) {} expr 20)))
    (is (tc/is-def-eq (tc/mk-tc-state (a/env)) expr expected))))

(deftest matcher-discriminant-reduces-class-arithmetic
  (eval '(a/defn matcher-arithmetic [n :- Nat] Bool
           (match (+ n 1) zero false (succ k) true)))
  (let [environment (a/env)
        unfolded (meta/unfold-const-app environment (e/app (c "matcher-arithmetic") (e/lit-nat 0)))
        result (#'simp/try-reduce-matcher (tc/mk-tc-state environment) unfolded)]
    (is (= (c "Bool.true") (:expr result))))
  (eval '(a/theorem matcher-arithmetic-zero [] (= Bool (matcher-arithmetic 0) true)
                    (simp only [matcher-arithmetic]))))

(deftest matcher-numeric-fields-unfold-despite-irreducible-status
  (eval '(a/defn matcher-numeric [n :- Nat] Bool
           (match n zero false (succ k) true)))
  (let [nat (c "Nat")
        cases [["OfNat.ofNat"
                (e/app* (e/const' (name/from-string "OfNat.ofNat") [lvl/zero])
                        nat (e/lit-nat 1) (e/app (c "instOfNatNat") (e/lit-nat 1))) "Bool.true"]
               ["NatCast.natCast"
                (e/app* (e/const' (name/from-string "NatCast.natCast") [lvl/zero])
                        nat (c "instNatCastNat") (e/lit-nat 1)) "Bool.true"]
               ["Zero.zero"
                (e/app* (e/const' (name/from-string "Zero.zero") [lvl/zero])
                        nat (e/app* (e/const' (name/from-string "Zero.mk") [lvl/zero]) nat (e/lit-nat 0))) "Bool.false"]]]
    (doseq [[field numeric expected] cases]
      (let [[environment _] (attrs/import-attr-tuples (a/env) [["reducibility" field "irreducible" nil]] {})
            st (tc/mk-tc-state environment)
            unfolded (meta/unfold-const-app environment (e/app (c "matcher-numeric") numeric))]
        (is (tc/is-def-eq st (tc/infer-type st numeric) nat))
        (is (false? (meta/can-unfold-default? environment (name/from-string field) :instances)))
        (is (#'simp/can-unfold-at-matcher? environment (name/from-string field)))
        (is (= (c expected) (:expr (#'simp/try-reduce-matcher st unfolded))))))
    ;; One is outside the shipped dependency closure; keep its native exception too.
    (is (contains? @#'simp/match-unfold-whitelist "One.one"))
    (let [[environment _] (attrs/import-attr-tuples (a/env) [["reducibility" "Add.add" "irreducible" nil]] {})]
      (is (false? (#'simp/can-unfold-at-matcher? environment (name/from-string "Add.add")))))))
