-- Lean v4.36.0 (as 4.33.1): rw's kabstract runs at TransparencyMode.reducible (Init/Meta/Defs.lean
-- Rewrite.Config). `instNatCastInt` is instance-reducible, so the pattern `↑?n` does not
-- match `Int.ofNat a`; it matches the coercion `↑a`.
-- test/ansatz/tactic/rw_reducible_test.clj mirrors these. Check with
--   lean +leanprover/lean4:v4.36.0 test/lean/rw_reducible.lean

example (a b : Nat) (h : (a : Int) < (b : Int)) : a < b := by rw [Int.ofNat_lt] at h; exact h

/-- error: Tactic `rewrite` failed: Did not find an occurrence of the pattern
  ↑?m.6 < ↑?m.7
in the target expression
  Int.ofNat a < Int.ofNat b

a b : Nat
h : Int.ofNat a < Int.ofNat b
⊢ a < b -/
#guard_msgs (error) in
example (a b : Nat) (h : Int.ofNat a < Int.ofNat b) : a < b := by rw [Int.ofNat_lt] at h; exact h

-- rw ends with `try (with_reducible rfl)` (Init/Tactics.lean rwSeq). The closing rfl unfolds only
-- reducible definitions: `n - 65536 + 65536 = n` stays open (instHSub, Nat.sub are
-- instance-reducible), and omega proves it.
example (n : Nat) (h : 65536 ≤ n) : 65536 + (n - 65536) = n := by rw [Nat.add_comm]; omega
/--
error: unsolved goals
n : Nat
h : 65536 ≤ n
⊢ n - 65536 + 65536 = n
-/
#guard_msgs in
example (n : Nat) (h : 65536 ≤ n) : 65536 + (n - 65536) = n := by rw [Nat.add_comm]

-- A semireducible definition is not unfolded by the closing rfl.
def rrId (n : Nat) : Nat := n
/--
error: unsolved goals
a b : Nat
h : a = b
⊢ rrId b = b
-/
#guard_msgs in
example (a b : Nat) (h : a = b) : rrId b = a := by rw [h]
example (a b : Nat) (h : a = b) : rrId b = a := by rw [h]; rfl

-- A reducible one (`GT.gt`) is, and literal arithmetic needs no unfolding.
example (a b : Nat) (h : a = b) : (a > 0) = (0 < b) := by rw [h]
example (a : Nat) (h : a = 2) : a + 3 = 5 := by rw [h]
