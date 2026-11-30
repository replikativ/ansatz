(ns ansatz.imported-eqns-test
  "Lean v4.36.0 generates equations on request for any safe definition of the environment, imported
   or not (Meta/Eqns.lean getEqnsFor? → Elab/PreDefinition/Eqns.lean, registerGetEqnsFn); the
   reserved names `f.eq_<i>`, `f.eq_def`, `f.eq_unfold` are realized when a name is resolved. The
   bundled Init tier does not carry these for Init's non-recursive definitions; asking realizes
   them. test/lean/imported_eqns.lean is the Lean pair."
  (:require [clojure.test :refer [deftest is testing use-fixtures]]
            [ansatz.core :as a]
            [ansatz.fixtures :as fixtures]
            [ansatz.kernel.env :as env]
            [ansatz.kernel.expr :as e]
            [ansatz.kernel.level :as lvl]
            [ansatz.kernel.name :as name]
            [ansatz.surface.pp :as pp]))

(use-fixtures :once fixtures/isolated-session
  (fn [f] (binding [a/*verbose* false] (a/load-init!) (f))))

(defn- defined [n] (env/lookup (a/env) (name/from-string n)))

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
