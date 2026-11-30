(ns ansatz.structural-eqns-test
  "Structural equation theorems for a definition over an indexed family (Lean
   Elab/PreDefinition/Structural/Eqns.lean). Lean parity: test/lean-parity/dsl/structural_eqns.lean."
  (:require [clojure.test :refer [deftest testing is use-fixtures]]
            [clojure.string :as str]
            [ansatz.test-env :as test-env]
            [ansatz.core :as a]
            [ansatz.eqns :as eqns]
            [ansatz.kernel.env :as env]
            [ansatz.kernel.expr :as e]
            [ansatz.kernel.level :as lvl]
            [ansatz.kernel.name :as name]
            [ansatz.kernel.tc :as tc]
            [ansatz.surface.pp :as pp]
            [ansatz.elab.eqns :as elab-eqns]
            [ansatz.elab.structural-eqns :as structural-eqns]))

(defn- with-env [f]
  (let [saved @a/ansatz-env]
    (try (reset! a/ansatz-env @test-env/bundled-init-env)
         (binding [*ns* (the-ns 'ansatz.structural-eqns-test) a/*verbose* false]
           (eval '(ansatz.core/inductive SeqV [α Type] :indices [k Nat]
                                         (nil :where [0])
                                         (cons [n Nat] [x α] [xs (SeqV α n)] :where [(Nat.succ n)])))
           (eval '(ansatz.core/defn seqv-depth [α :- Type, n :- Nat, v :- (SeqV α n)] Nat
                    (match v (SeqV.nil) 0 (SeqV.cons m x xs) (+ (seqv-depth α m xs) 1))))
           (f))
         (finally (reset! a/ansatz-env saved)))))

(use-fixtures :once with-env)

(defn- ci
  "The declaration `n`; a reserved equation name is realized first, as Lean's `#check @f.eq_1`
   does (realizeGlobalName)."
  [n]
  (swap! a/ansatz-env #(or (:env (elab-eqns/realize-reserved-name* % n)) %))
  (env/lookup (a/env) (name/from-string n)))

(defn- defined
  "The declaration `n` if it exists (no realization)."
  [n]
  (env/lookup (a/env) (name/from-string n)))

(deftest indexed-family-equations
  (testing "eq_1, eq_2 and eq_def exist and are kernel-checked theorems"
    (doseq [n ["seqv-depth.eq_1" "seqv-depth.eq_2" "seqv-depth.eq_def"]]
      (is (some? (ci n)) n)
      (when (ci n) (is (env/verifies? (a/env) (.type (ci n)) (.value (ci n))) n))))
  (testing "eq_def unfolds the definition on a variable of the indexed family"
    (let [t (.type (ci "seqv-depth.eq_def"))
          body (loop [t t] (if (e/forall? t) (recur (e/forall-body t)) t))
          [_ lhs rhs] (e/get-app-args body)]
      (is (= "seqv-depth" (str (e/const-name (e/get-app-fn lhs)))))
      (is (every? e/bvar? (e/get-app-args lhs)) "f α n v on variables")
      (is (str/starts-with? (str (e/const-name (e/get-app-fn rhs))) "seqv-depth.match_"))))
  (testing "as in Lean, the unfolding equation needs a proof: the sides are not definitionally equal"
    (let [t (.type (ci "seqv-depth.eq_def"))
          ctx (ansatz.meta.constructions.util/context (a/env))
          [xs body] (ansatz.meta.constructions.util/forall-telescope ctx t)
          [_ lhs rhs] (e/get-app-args body)]
      (is (not (tc/is-def-eq @ctx lhs rhs)))))
  (testing "the proof rewrites with the `.brecOn.eq` theorem, as Lean's goUnfold does"
    (is (re-find #"SeqV\.brecOn\.eq" (e/->string (.value (ci "seqv-depth.eq_def")))))))

(deftest constructor-equations-are-numbered-as-in-lean
  (let [concl #(loop [t (.type (ci %))] (if (e/forall? t) (recur (e/forall-body t)) t))
        [_ l1 r1] (e/get-app-args (concl "seqv-depth.eq_1"))
        [_ l2 _] (e/get-app-args (concl "seqv-depth.eq_2"))]
    (is (= "SeqV.nil" (str (e/const-name (e/get-app-fn (last (e/get-app-args l1)))))) "eq_1 is the nil case")
    (is (= (e/lit-nat 0) r1))
    (is (= "SeqV.cons" (str (e/const-name (e/get-app-fn (last (e/get-app-args l2)))))) "eq_2 is the cons case")))

(deftest unfold-uses-eq-def-on-an-open-vector
  (binding [*ns* (the-ns 'ansatz.structural-eqns-test) a/*verbose* false]
    (eval '(ansatz.core/theorem seqv-depth-unfolds [α :- Type, n :- Nat, v :- (SeqV α n)]
                                (= Nat (seqv-depth α n v) (seqv-depth α n v))
                                (unfold seqv-depth) (rfl))))
  (is (some? (ci "seqv-depth-unfolds"))))

(deftest an-unprovable-unfold-equation-is-reported
  (testing "a failure is printed and recorded apart from the constructor-equation inventory"
    (let [err (java.io.StringWriter.)]
      (binding [*ns* (the-ns 'ansatz.structural-eqns-test) a/*verbose* false]
        (eval '(ansatz.core/defn seqv-len [α :- Type, n :- Nat, v :- (SeqV α n)] Nat
                 (match v (SeqV.nil) 0 (SeqV.cons m x xs) (+ (seqv-len α m xs) 1)))))
      (is (nil? (env/lookup (a/env) (name/from-string "seqv-len.eq_def"))) "nothing at definition time")
      ;; requested (Lean getUnfoldEqnFor?), it fails
      (with-redefs [structural-eqns/unfold-equation (fn [& _] (throw (ex-info "injected eq_def failure" {})))]
        (binding [*err* err]
          (swap! a/ansatz-env #(:env (elab-eqns/realize-unfold-eqn* % "seqv-len" false)))))
      (is (re-find #"seqv-len\.eq_def" (str err)))
      (is (= "seqv-len.eq_def"
             (:lemma (get (env/get-extension (a/env) :unfold-eqn-errors {}) (name/from-string "seqv-len")))))
      (testing "the constructor equations stay usable"
        (is (= 2 (count (eqns/get-eqns-for? (elab-eqns/realize-eqns (a/env) "seqv-len") "seqv-len"))))
        (binding [*ns* (the-ns 'ansatz.structural-eqns-test) a/*verbose* false]
          (eval '(ansatz.core/theorem seqv-len-nil [α :- Type] (= Nat (seqv-len α 0 (SeqV.nil α)) 0)
                                      (simp [seqv-len]))))
        (is (some? (ci "seqv-len-nil")))))))

;; ── Non-recursive definitions (Lean Elab/PreDefinition/Eqns.lean getEqnsFor? → mkEqns declName #[];
;; Lean pair: test/lean/nonrec_equations.lean) ────────────────────────────────────────────────────

(defn- nonrec-eqns
  "Definition `n`'s equations, realized into the session env (Lean getEqnsFor?)."
  [n]
  (swap! a/ansatz-env elab-eqns/realize-eqns n)
  (mapv (fn [q] [(str q) (pp/pp (.type (env/lookup (a/env) q)))])
        (eqns/get-eqns-for? (a/env) (name/from-string n))))

(deftest nonrec-definitions-split-at-their-matchers
  (binding [*ns* (the-ns 'ansatz.structural-eqns-test) a/*verbose* false]
    (eval '(ansatz.core/defn nr-ff [n :- Nat] Nat (match n 0 1 1 2 k (+ k 10))))
    (eval '(ansatz.core/defn nr-ov [m :- Nat, n :- Nat] Nat (match [m n] [0 _] 0 [_ 0] 1 [a b] (+ a b))))
    (eval '(ansatz.core/defn nr-two [l :- (List Nat), b :- Nat] Nat (match l (List.nil) b (List.cons y _) (+ y b))))
    (eval '(ansatz.core/inductive NrT [] (a [n Nat]) (b)))
    (eval '(ansatz.core/defn nr-me [t :- NrT] Nat (match t (NrT.a n) n _ 0)))
    (eval '(ansatz.core/defn nr-nm [m :- Nat, b :- Bool] Nat (match [m b] [0 true] 1 [0 false] 2 [_ _] 3)))
    (eval '(ansatz.core/defn nr-nd [x :- Nat] Nat (match (+ x 1) 0 1 _ 2)))
    (eval '(ansatz.core/defn nr-plain [x :- Nat] Nat (+ x 1))))
  (testing "as in Lean (addDecl creates no equation), nothing is generated at definition time"
    (is (nil? (defined "nr-ff.eq_1")))
    (is (nil? (eqns/get-eqns-for? (a/env) (name/from-string "nr-ff"))))
    (is (nil? (defined "nr-ff.match_1.eq_3")) "nor the matcher's conditional equations"))
  (testing "overlapping literal patterns: the catch-all carries one hypothesis per earlier arm"
    (is (= [["nr-ff.eq_1" "@Eq.{1} Nat (nr-ff 0) 1"]
            ["nr-ff.eq_2" "@Eq.{1} Nat (nr-ff 1) 2"]
            ["nr-ff.eq_3" (str "∀ (n : Nat), ∀ (b : @Eq.{1} Nat n 0 → False), ∀ (c : @Eq.{1} Nat n 1 → False), "
                               "@Eq.{1} Nat (nr-ff n) (HAdd.hAdd Nat Nat Nat (instHAdd Nat instAddNat) n 10)")]]
           (nonrec-eqns "nr-ff"))))
  (testing "two discriminants: simpH substitutes the earlier arm's pattern variables away"
    (is (= [["nr-ov.eq_1" "∀ (n : Nat), @Eq.{1} Nat (nr-ov 0 n) 0"]
            ["nr-ov.eq_2" "∀ (m : Nat), ∀ (b : @Eq.{1} Nat m 0 → False), @Eq.{1} Nat (nr-ov m 0) 1"]
            ["nr-ov.eq_3" (str "∀ (m : Nat), ∀ (n : Nat), ∀ (c : @Eq.{1} Nat m 0 → False), ∀ (d : @Eq.{1} Nat n 0 → False), "
                               "@Eq.{1} Nat (nr-ov m n) (HAdd.hAdd Nat Nat Nat (instHAdd Nat instAddNat) m n)")]]
           (nonrec-eqns "nr-ov")))
    (is (= (str "∀ (m : Nat), ∀ (b : Bool), ∀ (c : ∀ (c : @Eq.{1} Nat m 0), @Eq.{1} Bool b Bool.true → False), "
                "∀ (d : ∀ (d : @Eq.{1} Nat m 0), @Eq.{1} Bool b Bool.false → False), @Eq.{1} Nat (nr-nm m b) 3")
           (second (nth (nonrec-eqns "nr-nm") 2)))))
  (testing "a parameter independent of the discriminant stays in front of the pattern's fields"
    (is (= "∀ (b : Nat), ∀ (y : Nat), ∀ (_ : List Nat), @Eq.{1} Nat (nr-two (List.cons Nat y _) b) (HAdd.hAdd Nat Nat Nat (instHAdd Nat instAddNat) y b)"
           (second (second (nonrec-eqns "nr-two"))))))
  (testing "an earlier arm with fields: its hypothesis quantifies them"
    (is (= "∀ (t : NrT), ∀ (b : ∀ (x : Nat), @Eq.{1} NrT t (NrT.a x) → False), @Eq.{1} Nat (nr-me t) 0"
           (second (second (nonrec-eqns "nr-me"))))))
  (testing "no matcher on a variable: the single unfold equation"
    (is (= ["nr-nd.eq_1"] (mapv first (nonrec-eqns "nr-nd"))))
    (is (= [["nr-plain.eq_1" "∀ (x : Nat), @Eq.{1} Nat (nr-plain x) (HAdd.hAdd Nat Nat Nat (instHAdd Nat instAddNat) x 1)"]]
           (nonrec-eqns "nr-plain"))))
  (testing "every equation is a kernel-checked theorem"
    (doseq [f ["nr-ff" "nr-ov" "nr-two" "nr-me" "nr-nm"]
            [n] (nonrec-eqns f)]
      (is (env/verifies? (a/env) (.type (ci n)) (.value (ci n))) n))))

(deftest nonrec-equation-failure-is-an-error
  ;; Lean Elab/PreDefinition/Eqns.lean mkEqns: an equation that cannot be generated raises
  ;; "failed to generate equational theorem for `f`" (mkEqnProof); getEqnsFor? does not fall back
  ;; to the unfold equation
  (binding [*ns* (the-ns 'ansatz.structural-eqns-test) a/*verbose* false]
    (eval '(ansatz.core/defn nr-err [n :- Nat] Nat (match n 0 1 k (+ k 3)))))
  (let [env' (with-redefs [elab-eqns/nonrec-equations
                           (fn [& _] (throw (ex-info "injected proof failure" {})))]
               (:env (elab-eqns/realize-eqns* (a/env) "nr-err")))
        ex (try (eqns/get-eqns-for? env' (name/from-string "nr-err")) nil
                (catch clojure.lang.ExceptionInfo ex ex))]
    (is (nil? (env/lookup env' (name/from-string "nr-err.eq_1"))) "no unfold-equation fallback")
    (is (some? ex))
    (is (str/includes? (:message (first (:errors (ex-data ex))))
                       "failed to generate equational theorem for `nr-err`"))))

(deftest nonrec-equations-are-realized-into-the-proof-env
  ;; Lean getEqnsFor?/realizeConst: the first request builds the equations; here the proof's env
  ;; receives them and the session env only with the admitted proof.
  (binding [*ns* (the-ns 'ansatz.structural-eqns-test) a/*verbose* false]
    (eval '(ansatz.core/defn nr-lz [n :- Nat] Nat (match n 0 1 1 2 k (+ k 10))))
    (is (nil? (defined "nr-lz.eq_3")))
    (let [failed (try (eval '(ansatz.core/theorem nr-lz-fails [x :- Nat] (= Nat (nr-lz x) 0) (simp [nr-lz])))
                      false (catch Exception _ true))]
      (is failed)
      (is (nil? (defined "nr-lz.eq_3")) "a failed proof leaves the session env unchanged"))
    (eval '(ansatz.core/theorem nr-lz-catchall [x :- Nat, h0 :- (Not (= Nat x 0)), h1 :- (Not (= Nat x 1))]
                                (= Nat (nr-lz x) (+ x 10)) (rw [(nr-lz.eq_3 x h0 h1)])))
    (is (some? (ci "nr-lz-catchall")))
    (is (some? (defined "nr-lz.eq_3")) "the equations reach the session env with the proof")
    (is (= ["nr-lz.eq_1" "nr-lz.eq_2" "nr-lz.eq_3"]
           (mapv str (eqns/get-eqns-for? (a/env) (name/from-string "nr-lz")))))
    (testing "realized once: a second request changes nothing"
      (let [before (a/env)]
        (is (identical? before (elab-eqns/realize-eqns before "nr-lz")))))))

(deftest reserved-equation-names-are-realized-on-resolution
  ;; Lean ReservedNameAction.lean realizeGlobalName: resolving `f.eq_<i>`, `f.eq_def` or
  ;; `f.eq_unfold` anywhere realizes it, into the env of the command doing the resolving; it
  ;; reaches the session with that command. Lean pair: test/lean/reserved_eqn_names.lean
  (binding [*ns* (the-ns 'ansatz.structural-eqns-test) a/*verbose* false]
    (eval '(ansatz.core/defn rn-ff [n :- Nat] Nat (match n 0 1 1 2 k (+ k 10))))
    (eval '(ansatz.core/defn rn-len [l :- (List Nat)] Nat
             (match l (List.nil) 0 (List.cons _ t) (+ (rn-len t) 1)))))
  (testing "nothing exists after the definition, recursive or not"
    (is (nil? (defined "rn-ff.eq_1")))
    (is (nil? (defined "rn-len.eq_1")))
    (is (nil? (defined "rn-len.eq_def"))))
  (testing "a theorem statement mentioning an equation realizes it (the elaborator's name resolution)"
    (binding [*ns* (the-ns 'ansatz.structural-eqns-test) a/*verbose* false]
      (eval '(ansatz.core/theorem rn-ff-eq1-self [] (= (= Nat (rn-ff 0) 1) rn-ff.eq_1 rn-ff.eq_1) (rfl))))
    (is (some? (defined "rn-ff-eq1-self")))
    (is (some? (defined "rn-ff.eq_1"))))
  (testing "a failed theorem leaves the session env unchanged"
    (let [before (a/env)
          failed (try (binding [*ns* (the-ns 'ansatz.structural-eqns-test) a/*verbose* false]
                        (eval '(ansatz.core/theorem rn-len-bad [] (= (= Nat (rn-len (List.nil Nat)) 0) rn-len.eq_1 rn-len.eq_1)
                                                    (exact Nat.zero))))
                      false (catch Exception _ true))]
      (is failed)
      (is (identical? before (a/env)))
      (is (nil? (defined "rn-len.eq_1")))))
  (testing "a term-mode proof naming an equation of a structurally recursive definition"
    (binding [*ns* (the-ns 'ansatz.structural-eqns-test) a/*verbose* false]
      (eval '(ansatz.core/theorem rn-len-nil [] (= Nat (rn-len (List.nil Nat)) 0) (exact rn-len.eq_1))))
    (is (some? (defined "rn-len-nil")))
    (is (some? (defined "rn-len.eq_2"))))
  (testing "elaboration realizes into the env it uses, not the session's"
    (let [before (a/env)
          {env' :env} (ansatz.surface.elaborate/elaborate-in-context-with-env before {} 'rn-ff.eq_def nil {})]
      (is (some? (env/lookup env' (name/from-string "rn-ff.eq_def"))))
      (is (nil? (defined "rn-ff.eq_def")))
      (is (identical? before (a/env)))))
  (testing "eq_def and eq_unfold, as Lean states them"
    (is (= ["∀ (n : Nat), @Eq.{1} Nat (rn-ff n) (@rn-ff.match_1.{1} (fun (_x : Nat) => Nat) n (fun (_ : Unit) => 1) (fun (_ : Unit) => 2) (fun (k : Nat) => HAdd.hAdd Nat Nat Nat (instHAdd Nat instAddNat) k 10))"
            "@Eq.{1} (Nat → Nat) rn-ff (fun (n : Nat) => @rn-ff.match_1.{1} (fun (_x : Nat) => Nat) n (fun (_ : Unit) => 1) (fun (_ : Unit) => 2) (fun (k : Nat) => HAdd.hAdd Nat Nat Nat (instHAdd Nat instAddNat) k 10))"
            "∀ (l : List Nat), @Eq.{1} Nat (rn-len l) (@rn-len.match_1.{1} (fun (_x : List Nat) => Nat) l (fun (_ : Unit) => 0) (fun (_ : Nat) => fun (t : List Nat) => HAdd.hAdd Nat Nat Nat (instHAdd Nat instAddNat) (rn-len t) 1))"
            "@Eq.{1} (List Nat → Nat) rn-len (fun (l : List Nat) => @rn-len.match_1.{1} (fun (_x : List Nat) => Nat) l (fun (_ : Unit) => 0) (fun (_ : Nat) => fun (t : List Nat) => HAdd.hAdd Nat Nat Nat (instHAdd Nat instAddNat) (rn-len t) 1))"]
           (mapv #(pp/pp (.type (ci %))) ["rn-ff.eq_def" "rn-ff.eq_unfold" "rn-len.eq_def" "rn-len.eq_unfold"])))
    (doseq [n ["rn-ff.eq_def" "rn-ff.eq_unfold" "rn-len.eq_def" "rn-len.eq_unfold"]]
      (is (env/verifies? (a/env) (.type (ci n)) (.value (ci n))) n)))
  (testing "an index past the last equation stays unknown"
    (is (nil? (ci "rn-len.eq_3")))))

;; ── Equations of imported definitions (Lean getEqnsFor? on any definition) ─────────────────────
;; Lean v4.36.0 generates equations on request for any safe definition of the environment,
;; imported or not (Meta/Eqns.lean getEqnsFor? → Elab/PreDefinition/Eqns.lean, registerGetEqnsFn);
;; the reserved names are realized when a name is resolved. The bundled Init tier does not carry
;; them for Init's non-recursive definitions. Lean pair: test/lean/imported_eqns.lean

(deftest imported-definitions-have-equations-on-request
  (testing "as Lean states them (#check in test/lean/imported_eqns.lean)"
    (is (= {"Option.getD.eq_1" "∀ {α : Type u_1}, ∀ (dflt : α), ∀ (x : α), @Eq.{(u_1 + 1)} α (@Option.getD.{u_1} α (@Option.some.{u_1} α x) dflt) x"
            "Option.getD.eq_2" "∀ {α : Type u_1}, ∀ (dflt : α), @Eq.{(u_1 + 1)} α (@Option.getD.{u_1} α (@Option.none.{u_1} α) dflt) dflt"
            "Nat.pred.eq_2" "∀ (n : Nat), @Eq.{1} Nat (Nat.pred (Nat.succ n)) n"
            "List.isEmpty.eq_2" "∀ {α : Type u}, ∀ (a : α), ∀ (as : @List.{u} α), @Eq.{1} Bool (@List.isEmpty.{u} α (@List.cons.{u} α a as)) Bool.false"}
           (into {} (map (fn [n] [n (pp/pp (.type (a/realize-const! n)))]))
                 ["Option.getD.eq_1" "Option.getD.eq_2" "Nat.pred.eq_2" "List.isEmpty.eq_2"])))
    (is (re-find #"^∀ \{α : Sort u\}, ∀ \{β : Sort v\}, ∀ \{δ : Sort w\}, ∀ \(f : .*\), ∀ \(g : .*\), ∀ \(x : α\), @Eq.\{w\} δ \(@Function.comp.\{u, v, w\} α β δ f g x\) \(f \(g x\)\)$"
                 (pp/pp (.type (a/realize-const! "Function.comp.eq_1")))))
    (is (re-find #"^∀ \{α : Type u_1\}, ∀ \(opt : @Option.\{u_1\} α\), ∀ \(dflt : α\), @Eq.\{\(u_1 \+ 1\)\} α \(@Option.getD.\{u_1\} α opt dflt\) \(@Option.getD.match_1"
                 (pp/pp (.type (a/realize-const! "Option.getD.eq_def")))))
    (is (re-find #"^@Eq.\{\(u_1 \+ 2\)\} \(∀ \{α : Type u_1\}, .*\) @Option.getD.\{u_1\} \(fun \{α : Type u_1\} => "
                 (pp/pp (.type (a/realize-const! "Option.getD.eq_unfold")))))
    (doseq [n ["Option.getD.eq_1" "Option.getD.eq_2" "Function.comp.eq_1" "Nat.pred.eq_2" "List.isEmpty.eq_2"
               "Option.getD.eq_def" "Option.getD.eq_unfold"]]
      ;; kernel-checked at a universe instance (verifies? takes closed terms)
      (let [ci (defined n)
            at0 #(e/instantiate-level-params % (zipmap (vec (.levelParams ci)) (repeat lvl/zero)))]
        (is (env/verifies? (a/env) (at0 (.type ci)) (at0 (.value ci))) n))))
  (testing "a theorem is not a definition, and an index past the last equation stays unknown"
    (is (nil? (a/realize-const! "Nat.add_comm.eq_1")))
    (is (nil? (a/realize-const! "Option.getD.eq_3")))))

(deftest tactics-request-equations-of-imported-definitions
  (binding [a/*verbose* false]
    (a/theorem ie-getD-rw [x :- Nat] (= Nat (Option.getD (Option.some x) 0) x) (rw [Option.getD.eq_1]))
    (is (some? (defined "ie-getD-rw")))
    (a/theorem ie-isEmpty-simp [x :- Nat, xs :- (List Nat)] (= Bool (List.isEmpty (List.cons x xs)) false)
               (simp only [List.isEmpty]))
    (is (some? (defined "ie-isEmpty-simp")))))

;; ── Well-founded definitions: Lean's eq_<i>, eq_def, eq_unfold ─────────────────────────────────
;; `f.eq_def` the unfold equation `∀ xs, f xs = body`, `f.eq_<i>` its split at the matchers,
;; `f.eq_unfold` `f = fun xs => body`. A definition of the fuel encoding has none of them: its own
;; unfold lemma (one fuel step, not `body`) is the internal `f._fuel_unfold`.
;; Lean pair: test/lean/wf_equations.lean

(defn- with-wf-defs
  "`f` in a fresh bundled session (whether a domain has a SizeOf instance, and so a
   WellFounded.fix encoding, depends on whether an earlier definition loaded the SizeOf prelude)
   with the definitions of test/lean/wf_equations.lean, named wq-*."
  [f]
  (let [saved @a/ansatz-env]
    (try
      (reset! a/ansatz-env @test-env/bundled-init-env)
      (binding [a/*verbose* false *ns* (the-ns 'ansatz.structural-eqns-test)]
        (eval '(ansatz.core/defn wq-g [n :- Nat] Nat :termination-by n
                 (match n 0 0 (Nat.succ k) (+ (wq-g k) 1))))
        (eval '(ansatz.core/defn wq-h [n :- Nat] Nat :termination-by n
                 (if (== n 0) 0 (+ (wq-h (- n 1)) 2))))
        (eval '(ansatz.core/defn wq-m [x :- Nat, y :- Nat] Nat :termination-by (+ x y)
                 (match x 0 y (Nat.succ k) (+ 1 (wq-m k y)))))
        ;; an Int domain without the SizeOf prelude has no WellFounded.fix encoding: the fuel one
        (eval '(ansatz.core/defn wq-i [x :- Int] Nat :termination-by (Int.toNat x)
                 (if (<= x 0) 0 (+ 1 (wq-i (- x 1))))))
        (f))
      (finally (reset! a/ansatz-env saved)))))

(defn- stmt [n] (some-> (a/realize-const! n) .type pp/pp))

(deftest wf-equations-are-leans
  (with-wf-defs (fn []
                  (testing "nothing exists after the definition"
                    (doseq [n ["wq-g.eq_1" "wq-g.eq_def" "wq-g.eq_unfold"]]
                      (is (nil? (env/lookup (a/env) (name/from-string n))) n)))
                  (testing "split at the matcher"
                    (is (= "@Eq.{1} Nat (wq-g 0) 0" (stmt "wq-g.eq_1")))
                    (is (= "∀ (k : Nat), @Eq.{1} Nat (wq-g (Nat.succ k)) (HAdd.hAdd Nat Nat Nat (instHAdd Nat instAddNat) (wq-g k) 1)"
                           (stmt "wq-g.eq_2")))
                    (is (nil? (stmt "wq-g.eq_3"))))
                  (testing "eq_def: the unfold equation with the predefinition's body"
                    (is (= "∀ (n : Nat), @Eq.{1} Nat (wq-g n) (@wq-g.match_1.{1} (fun (_x : Nat) => Nat) n (fun (_ : Unit) => 0) (fun (k : Nat) => HAdd.hAdd Nat Nat Nat (instHAdd Nat instAddNat) (wq-g k) 1))"
                           (stmt "wq-g.eq_def")))
                    (is (= "@Eq.{1} (Nat → Nat) wq-g (fun (n : Nat) => @wq-g.match_1.{1} (fun (_x : Nat) => Nat) n (fun (_ : Unit) => 0) (fun (k : Nat) => HAdd.hAdd Nat Nat Nat (instHAdd Nat instAddNat) (wq-g k) 1))"
                           (stmt "wq-g.eq_unfold"))))
                  (testing "an `if` is not split: eq_1 is the unfold equation"
    ;; (Ansatz's `if` elaborates to `dite` where Lean's is `ite`)
                    (is (some? (stmt "wq-h.eq_1")))
                    (is (= (stmt "wq-h.eq_1") (stmt "wq-h.eq_def")))
                    (is (nil? (stmt "wq-h.eq_2"))))
                  (testing "two parameters, the measure over both"
                    (is (= "∀ (y : Nat), @Eq.{1} Nat (wq-m 0 y) y" (stmt "wq-m.eq_1")))
                    (is (= "∀ (y : Nat), ∀ (k : Nat), @Eq.{1} Nat (wq-m (Nat.succ k) y) (HAdd.hAdd Nat Nat Nat (instHAdd Nat instAddNat) 1 (wq-m k y))"
                           (stmt "wq-m.eq_2")))
                    (is (re-find #"^∀ \(x : Nat\), ∀ \(y : Nat\), @Eq.\{1\} Nat \(wq-m x y\) \(@wq-m.match_1" (stmt "wq-m.eq_def"))))
                  (testing "the equations are what simp and rw use"
                    (binding [a/*verbose* false *ns* (the-ns 'ansatz.structural-eqns-test)]
                      (eval '(ansatz.core/theorem wq-g-two [] (= Nat (wq-g 2) 2) (simp [wq-g])))
                      (eval '(ansatz.core/theorem wq-g-succ [k :- Nat] (= Nat (wq-g (+ k 1)) (+ (wq-g k) 1)) (rw [wq-g.eq_2])))
                      (eval '(ansatz.core/theorem wq-g-unfold [n :- Nat] (= Nat (wq-g n) (wq-g n)) (unfold wq-g) (rfl))))
                    (is (every? #(env/lookup (a/env) (name/from-string %)) ["wq-g-two" "wq-g-succ" "wq-g-unfold"]))))))

(deftest the-fuel-encoding-has-an-internal-unfold-lemma
  (with-wf-defs (fn []
                  (is (= :fuel (:encoding (ansatz.elab.eqns/eqn-info (a/env) "wq-i"))))
                  (is (nil? (stmt "wq-i.eq_1")))
                  (is (nil? (stmt "wq-i.eq_def")))
                  (is (nil? (stmt "wq-i.eq_unfold")))
                  (testing "its equation inventory is the internal unfold lemma (what simp [f] uses)"
                    (let [e (ansatz.elab.eqns/realize-eqns (a/env) "wq-i")]
                      (is (= ["wq-i._fuel_unfold"] (mapv str (eqns/eqns-for e (name/from-string "wq-i")))))
                      (is (= (name/from-string "wq-i._fuel_unfold") (eqns/get-unfold-eqn-for? e "wq-i"))))))))
