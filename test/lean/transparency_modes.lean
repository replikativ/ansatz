-- Lean v4.36.0: what each restricted transparency unfolds (Meta/GetUnfoldableConst.lean
-- canUnfoldDefault), and Lean's argument bump (Meta/ExprDefEq.lean isDefEqArgs: implicit and
-- instance-implicit arguments are compared at `.implicit`). test/ansatz/meta_transparency_test.clj
-- mirrors these. Check with
--   lean +leanprover/lean4:v4.36.0 test/lean/transparency_modes.lean
-- (no output: every example is accepted, every refusal is the expected error).

-- Nat literal arithmetic and Nat offsets need no unfolding (WHNF.lean reduceNat?,
-- ExprDefEq.lean isDefEqOffsetNat).
example : (1 + 1 : Nat) = Nat.add 1 1 := by with_reducible rfl
example (n : Nat) : n + 1 = Nat.succ n := by with_reducible rfl

-- `Nat.sub` and `instHSub` are instance-reducible: `.instances` unfolds them, `.reducible` not.
example (n : Nat) : n - 3 = Nat.sub n 3 := by with_reducible_and_instances rfl
/--
error: Tactic `rfl` failed: The left-hand side
  n - 3
is not definitionally equal to the right-hand side
  n.sub 3

n : Nat
⊢ n - 3 = n.sub 3
-/
#guard_msgs in
example (n : Nat) : n - 3 = Nat.sub n 3 := by with_reducible rfl

-- `id` is implicit-reducible: neither `.reducible` nor `.instances` unfolds it.
/--
error: Tactic `rfl` failed: The left-hand side
  id 0
is not definitionally equal to the right-hand side
  0

⊢ id 0 = 0
-/
#guard_msgs in
example : (id 0 : Nat) = 0 := by with_reducible rfl

-- The bump: an implicit argument is compared at `.implicit`, an explicit one is not.
example : (@List.nil (id Nat) : List Nat) = @List.nil Nat := by with_reducible rfl
/--
error: Tactic `rfl` failed: The left-hand side
  (id 0, 1)
is not definitionally equal to the right-hand side
  (0, 1)

⊢ (id 0, 1) = (0, 1)
-/
#guard_msgs in
example : ((id 0, 1) : Nat × Nat) = (0, 1) := by with_reducible rfl

-- `n - 65536 + 65536 = n` is refused at once, at `.reducible` and at `.instances`.
/--
error: Tactic `rfl` failed: The left-hand side
  n - 65536 + 65536
is not definitionally equal to the right-hand side
  n

n : Nat
⊢ n - 65536 + 65536 = n
-/
#guard_msgs in
example (n : Nat) : n - 65536 + 65536 = n := by with_reducible rfl
/--
error: Tactic `rfl` failed: The left-hand side
  n - 65536 + 65536
is not definitionally equal to the right-hand side
  n

n : Nat
⊢ n - 65536 + 65536 = n
-/
#guard_msgs in
example (n : Nat) : n - 65536 + 65536 = n := by with_reducible_and_instances rfl

-- Nat numerals are compared by value at every subterm (isDefEqOffset/evalNat), not only at the
-- top: a raw literal and its `OfNat.ofNat` spelling, and offsets written two ways.
example : [(OfNat.ofNat (nat_lit 5) : Nat)] = [nat_lit 5] := by with_reducible rfl
example (n : Nat) : [n + 2] = [Nat.succ (n + 1)] := by with_reducible rfl
example (n : Nat) : nat_lit 0 + n = n := by simp only [Nat.zero_add]
example (n : Nat) : n < Nat.add n 1 := by simp only [Nat.lt_add_one]

-- A metavariable assignment compares the types at `.instances` for an instance, at `.implicit`
-- otherwise (ExprDefEq.lean checkTypesAndAssign): `decide_eq_true_eq`'s `[Decidable p]` takes
-- `Int.decLt x 100 : Decidable (x < 100)` for `p := Int.lt x 100`.
theorem tm_Int_lt (a b : Int) : Int.lt a b = (a < b) := rfl
example (x : Int) (h : @decide (Int.lt x 100) (Int.decLt x 100) = true) : x < 100 := by
  simp [tm_Int_lt] at h; exact h

-- `Not` is @[implicit_reducible]: `.reducible` and `.instances` do not unfold it, yet `¬p` and
-- `p → False` unify there through Init/Hints.lean's unification hint `Not p =?= p → False`
-- (ExprDefEq.lean isDefEqOnFailure → tryUnificationHints). test/ansatz/meta_transparency_test.clj
-- not-unifies-with-its-arrow-through-inits-hint.
example (n : Nat) : (¬ n = 0) = (n = 0 → False) := by with_reducible rfl
example (n : Nat) : (n = 0 → False) = (¬ n = 0) := by with_reducible rfl
example (n : Nat) : (n ≠ 0) = (n = 0 → False) := by with_reducible_and_instances rfl
example (n : Nat) : ((¬ n = 0) ∧ True) = ((n = 0 → False) ∧ True) := by with_reducible rfl
/--
error: Tactic `rfl` failed: The left-hand side
  ¬n = 0
is not definitionally equal to the right-hand side
  n = 0 → True

n : Nat
⊢ (¬n = 0) = (n = 0 → True)
-/
#guard_msgs in
example (n : Nat) : (¬ n = 0) = (n = 0 → True) := by with_reducible rfl
