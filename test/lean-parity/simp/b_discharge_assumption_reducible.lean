/-
Ansatz test: ansatz.tactic.simp-pre-test/an-assumption-discharges-only-at-reducible-transparency
Observed with Lean v4.36.0: `simp_all only [cond_ax]` closes `F a = G a` using `hp : P a` whether
`hq : Q a` (Q unfolds to P, but is not reducible) comes before or after it; with only `hq` it
makes no progress. (dischargeUsingAssumption?: findDeclRevM? + isDefEq under simp's reducible
meta config.)
-/
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
opaque P : Nat → Prop
opaque F : Nat → Nat
opaque G : Nat → Nat
opaque a : Nat
def Q (x : Nat) : Prop := P x
axiom cond_ax : P a → F a = G a

example (hq : Q a) (hp : P a) : F a = G a := by simp_all only [cond_ax]
example (hp : P a) (hq : Q a) : F a = G a := by simp_all only [cond_ax]

/-- error: simp_all made no progress -/
#guard_msgs in
example (hq : Q a) : F a = G a := by simp_all only [cond_ax]
