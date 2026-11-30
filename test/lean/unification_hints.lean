-- Lean v4.36.0: unification hints (Meta/UnificationHint.lean). The hints are a discrimination
-- tree keyed by each pattern's left-hand side (`UnificationHints.discrTree`, mkPath at reducible
-- transparency); a failed comparison asks it for candidates of either side (ExprDefEq.lean
-- isDefEqOnFailure → tryUnificationHints, getMatch), unifies the pattern at reducible
-- transparency, then the constraints. test/ansatz/meta_transparency_test.clj mirrors these.
-- Check with
--   lean +leanprover/lean4:v4.36.0 test/lean/unification_hints.lean
-- (no output: every example is accepted, every refusal is the expected error).

def myNot (p : Prop) : Prop := p → False
abbrev myNot' (p : Prop) : Prop := myNot p

-- Without a hint `.reducible` does not unfold the semireducible `myNot`.
/--
error: Tactic `rfl` failed: The left-hand side
  myNot (1 = 1)
is not definitionally equal to the right-hand side
  1 = 1 → False

⊢ myNot (1 = 1) = (1 = 1 → False)
-/
#guard_msgs in
example : myNot (1 = 1) = (1 = 1 → False) := by with_reducible rfl

unif_hint myNotHint (p : Prop) where
  ⊢ myNot p =?= p → False

-- The hint, either side.
example : myNot (1 = 1) = (1 = 1 → False) := by with_reducible rfl
example : (1 = 1 → False) = myNot (1 = 1) := by with_reducible rfl
-- Through the reducible `myNot'` (unfolded at `.reducible`; getMatch also keys a query after
-- reduceDT, so `myNot' p` is keyed as `myNot p`).
example : myNot' (1 = 1) = (1 = 1 → False) := by with_reducible rfl
-- The pattern decides: `myNot p =?= p → False` does not equate `myNot p` with `p → True`.
/--
error: Tactic `rfl` failed: The left-hand side
  myNot (1 = 1)
is not definitionally equal to the right-hand side
  1 = 1 → True

⊢ myNot (1 = 1) = (1 = 1 → True)
-/
#guard_msgs in
example : myNot (1 = 1) = (1 = 1 → True) := by with_reducible rfl

-- Constraints are unified after the pattern.
def myFst (p : Nat × Nat) : Nat := p.1

unif_hint myFstHint (p : Nat × Nat) (a b : Nat) where
  p =?= (a, b)
  ⊢ myFst p =?= a

example : myFst (3, 4) = 3 := by with_reducible rfl
/--
error: Tactic `rfl` failed: The left-hand side
  myFst (3, 4)
is not definitionally equal to the right-hand side
  4

⊢ myFst (3, 4) = 4
-/
#guard_msgs in
example : myFst (3, 4) = 4 := by with_reducible rfl

-- A hint is validated when it is declared: its pattern must unify at default transparency.
/--
error: invalid unification hint, failed to unify pattern left-hand-side
  myNot ?m.1
with right-hand-side
  ?m.1 → True
-/
#guard_msgs in
unif_hint badHint (p : Prop) where
  ⊢ myNot p =?= p → True
