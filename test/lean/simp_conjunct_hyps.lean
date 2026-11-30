set_option linter.unusedVariables false

-- Lean Meta/Tactic/Simp/SimpTheorems.lean preprocess (:319-390): a hypothesis is split at
-- conjunctions with And.left/And.right before its binders become rule parameters, so a rule
-- from `h : (A → B) ∧ C` is `fun h' => h.1 h' : A → B`.
example (A B C : Prop) (h : (A → B) ∧ C) (ha : A) : B ∧ C := by simp_all
example (n m : Nat) (h : (n = 0 → m = 1) ∧ n = 0) : m = 1 := by simp_all
example (p q : Nat → Prop) (n : Nat) (h : (∀ x, p x → q x) ∧ p n) : q n := by simp_all
example (f : Nat → Nat) (n : Nat) (h : f 0 = 1 ∧ ∀ x, f (x + 1) = f x) : f 1 = 1 := by simp_all
example (f : Nat → Nat) (h : ∀ x, f x = x ∧ f (f x) = x) : f (f 3) = 3 := by simp [h]
example (f : Nat → Nat) (A : Prop) (h : A → f 0 = 1 ∧ f 1 = 2) (ha : A) : f 1 = 2 := by simp [h, ha]
example (A B C D : Prop) (h : ((A → B) ∧ C) ∧ D) (ha : A) : B ∧ C ∧ D := by simp_all
