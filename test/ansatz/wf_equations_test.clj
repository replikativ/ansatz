(ns ansatz.wf-equations-test
  "The equations of a definition by well-founded recursion, as Lean v4.36.0 names them
   (test/lean/wf_equations.lean): `f.eq_def` the unfold equation `∀ xs, f xs = body`, `f.eq_<i>`
   its split at the matchers, `f.eq_unfold` `f = fun xs => body`. A definition of the fuel
   encoding has none of them: its own unfold lemma (one fuel step, not `body`) is the internal
   `f._fuel_unfold`."
  (:require [clojure.test :refer [deftest is testing use-fixtures]]
            [ansatz.core :as a]
            [ansatz.eqns :as eqns]
            [ansatz.fixtures :as fixtures]
            [ansatz.kernel.env :as env]
            [ansatz.kernel.name :as name]
            [ansatz.surface.pp :as pp]))

(defn- setup [f]
  (binding [a/*verbose* false *ns* (the-ns 'ansatz.wf-equations-test)]
    ;; a fresh bundled session: whether a domain has a SizeOf instance (and so a WellFounded.fix
    ;; encoding) depends on whether an earlier definition loaded the SizeOf prelude
    (reset! ansatz.state/ansatz-env nil)
    (a/load-init!)
    (eval '(ansatz.core/defn wq-g [n :- Nat] Nat :termination-by n
             (match n 0 0 (Nat.succ k) (+ (wq-g k) 1))))
    (eval '(ansatz.core/defn wq-h [n :- Nat] Nat :termination-by n
             (if (== n 0) 0 (+ (wq-h (- n 1)) 2))))
    (eval '(ansatz.core/defn wq-m [x :- Nat, y :- Nat] Nat :termination-by (+ x y)
             (match x 0 y (Nat.succ k) (+ 1 (wq-m k y)))))
    ;; an Int domain without the SizeOf prelude has no WellFounded.fix encoding: the fuel one
    (eval '(ansatz.core/defn wq-i [x :- Int] Nat :termination-by (Int.toNat x)
             (if (<= x 0) 0 (+ 1 (wq-i (- x 1))))))
    (f)))

(use-fixtures :once fixtures/isolated-session setup)

(defn- stmt [n] (some-> (a/realize-const! n) .type pp/pp))

(deftest wf-equations-are-leans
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
    (binding [a/*verbose* false *ns* (the-ns 'ansatz.wf-equations-test)]
      (eval '(ansatz.core/theorem wq-g-two [] (= Nat (wq-g 2) 2) (simp [wq-g])))
      (eval '(ansatz.core/theorem wq-g-succ [k :- Nat] (= Nat (wq-g (+ k 1)) (+ (wq-g k) 1)) (rw [wq-g.eq_2])))
      (eval '(ansatz.core/theorem wq-g-unfold [n :- Nat] (= Nat (wq-g n) (wq-g n)) (unfold wq-g) (rfl))))
    (is (every? #(env/lookup (a/env) (name/from-string %)) ["wq-g-two" "wq-g-succ" "wq-g-unfold"]))))

(deftest the-fuel-encoding-has-an-internal-unfold-lemma
  (is (= :fuel (:encoding (ansatz.elab.eqns/eqn-info (a/env) "wq-i"))))
  (is (nil? (stmt "wq-i.eq_1")))
  (is (nil? (stmt "wq-i.eq_def")))
  (is (nil? (stmt "wq-i.eq_unfold")))
  (testing "its equation inventory is the internal unfold lemma (what simp [f] uses)"
    (let [e (ansatz.elab.eqns/realize-eqns (a/env) "wq-i")]
      (is (= ["wq-i._fuel_unfold"] (mapv str (eqns/eqns-for e (name/from-string "wq-i")))))
      (is (= (name/from-string "wq-i._fuel_unfold") (eqns/get-unfold-eqn-for? e "wq-i"))))))
