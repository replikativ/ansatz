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

(deftest equations-with-large-literals-close-by-simp
  ;; CljCore S1b's UTF-16 decoder: `simp [f, h…]` fires f's constructor equations and the
  ;; default set (Nat.sub_eq), and builds congruences over `(hi - 55296) * 1024`. The proof
  ;; builders infer types as Lean's inferType (no argument check); a checking inference unfolded
  ;; the literal subtraction (WHNF depth limit).
  (binding [a/*verbose* false *ns* (the-ns 'ansatz.tactic.simp-matcher-test)]
    (eval '(a/defn matcher-bmp [n :- Nat] Bool
             (Bool.or (Nat.blt n 55296) (Bool.and (Nat.blt 57343 n) (Nat.blt n 65536)))))
    (eval '(a/defn matcher-cons-o [c :- Char, r :- (Option (List Char))] (Option (List Char))
             (match r (Option.none) (Option.none (List Char))
                    (Option.some cs) (Option.some (List Char) (List.cons Char c cs)))))
    (eval '(a/defn matcher-unutf16 [u :- (List Nat)] (Option (List Char))
             (match u
               (List.nil) (Option.some (List Char) (List.nil Char))
               (List.cons x r)
               (match (matcher-bmp x)
                 true (matcher-cons-o (Char.ofNat x) (matcher-unutf16 r))
                 false (match (Bool.and (Nat.ble 55296 x) (Nat.blt x 56320))
                         false (Option.none (List Char))
                         true (match r
                                (List.nil) (Option.none (List Char))
                                (List.cons y r2)
                                (match (Bool.and (Nat.ble 56320 y) (Nat.blt y 57344))
                                  false (Option.none (List Char))
                                  true (matcher-cons-o (Char.ofNat (+ 65536 (+ (* (Nat.sub x 55296) 1024) (Nat.sub y 56320))))
                                                       (matcher-unutf16 r2)))))))))
    (is (true? (do (eval '(a/theorem matcher-unutf16-pair
                                     [hi :- Nat, lo :- Nat, r :- (List Nat),
                                      hb :- (= Bool (matcher-bmp hi) false),
                                      hh :- (= Bool (Bool.and (Nat.ble 55296 hi) (Nat.blt hi 56320)) true),
                                      hl :- (= Bool (Bool.and (Nat.ble 56320 lo) (Nat.blt lo 57344)) true)]
                                     (= (Option (List Char)) (matcher-unutf16 (List.cons Nat hi (List.cons Nat lo r)))
                                        (matcher-cons-o (Char.ofNat (+ 65536 (+ (* (Nat.sub hi 55296) 1024) (Nat.sub lo 56320))))
                                                        (matcher-unutf16 r)))
                                     (simp [matcher-unutf16 hb hh hl]))) true)))
    (is (true? (do (eval '(a/theorem matcher-unutf16-bmp
                                     [x :- Nat, r :- (List Nat), hb :- (= Bool (matcher-bmp x) true)]
                                     (= (Option (List Char)) (matcher-unutf16 (List.cons Nat x r))
                                        (matcher-cons-o (Char.ofNat x) (matcher-unutf16 r)))
                                     (cases r) (simp [matcher-unutf16 hb]) (simp [matcher-unutf16 hb]))) true)))))

(deftest overlapping-equations-close-by-simp
  ;; Lean pair test/lean/nonrec_equations.lean. `simp [f]` unfolds the non-recursive `f` and
  ;; rewrites its matcher with the matcher's equations (Simp/Rewrite.lean simpMatchCore); the
  ;; catch-all's overlap hypotheses `x = 0 → False`, `x = 1 → False` are discharged from the
  ;; context. `f.eq_3` states the same with the hypotheses as premises. (The hypotheses are stated
  ;; as `x = 0 → False`: Lean also discharges them from `x ≠ 0`, through its `Not` unification
  ;; hint (isDefEq.onFailure), which Ansatz's reducible isDefEq does not have.)
  (binding [a/*verbose* false *ns* (the-ns 'ansatz.tactic.simp-matcher-test)]
    (eval '(a/defn matcher-ff [n :- Nat] Nat (match n 0 1 1 2 k (+ k 10))))
    (eval '(a/defn matcher-ov [m :- Nat, n :- Nat] Nat (match [m n] [0 _] 0 [_ 0] 1 [a b] (+ a b))))
    (eval '(a/defn matcher-nt [x :- Nat] Nat (+ 5 (match x 0 1 _ 2)))))
  (is (= ["matcher-ff.eq_1" "matcher-ff.eq_2" "matcher-ff.eq_3"]
         (mapv str (ansatz.eqns/get-eqns-for? (ansatz.elab.eqns/realize-eqns (a/env) "matcher-ff") "matcher-ff"))))
  (doseq [[nm params prop tactics]
          [['matcher-ff-catchall '[x :- Nat, h0 :- (=> (= Nat x 0) False), h1 :- (=> (= Nat x 1) False)]
            '(= Nat (matcher-ff x) (+ x 10)) '[(simp [matcher-ff h0 h1])]]
           ['matcher-ff-catchall-ctx '[x :- Nat, h0 :- (=> (= Nat x 0) False), h1 :- (=> (= Nat x 1) False)]
            '(= Nat (matcher-ff x) (+ x 10)) '[(simp [matcher-ff])]]
           ['matcher-ff-literal '[] '(= Nat (matcher-ff 1) 2) '[(simp [matcher-ff])]]
           ['matcher-ff-eq3 '[x :- Nat, h0 :- (=> (= Nat x 0) False), h1 :- (=> (= Nat x 1) False)]
            '(= Nat (matcher-ff x) (+ x 10)) '[(rw [(matcher-ff.eq_3 x h0 h1)])]]
           ['matcher-ff-eq3-simp '[x :- Nat, h0 :- (=> (= Nat x 0) False), h1 :- (=> (= Nat x 1) False)]
            '(= Nat (matcher-ff x) (+ x 10)) '[(simp only [matcher-ff.eq_3 h0 h1])]]
           ['matcher-ov-catchall '[m :- Nat, n :- Nat, h0 :- (=> (= Nat m 0) False), h1 :- (=> (= Nat n 0) False)]
            '(= Nat (matcher-ov m n) (+ m n)) '[(simp [matcher-ov h0 h1])]]
           ['matcher-nt-below-head '[x :- Nat, h0 :- (=> (= Nat x 0) False)]
            '(= Nat (matcher-nt x) 7) '[(simp [matcher-nt h0])]]]]
    (is (true? (binding [a/*verbose* false] (a/prove-theorem nm params prop tactics) true)) (str nm))))
