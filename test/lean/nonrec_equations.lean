/-
Equation theorems of non-recursive definitions (Lean v4.36.0
Elab/PreDefinition/Eqns.lean getEqnsFor? → mkEqns declName #[], backward.eqns.nonrecursive).
The unfold equation is split at every matcher with a free-variable discriminant; an
alternative overlapped by earlier ones carries their overlap hypotheses (Meta/Match/MatchEqs.lean).
Pairs: test/ansatz/structural_eqns_test.clj (nonrec-definitions-split-at-their-matchers) and
test/ansatz/tactic/simp_matcher_test.clj (overlapping-equations-close-by-simp).
Run: lean +leanprover/lean4:v4.36.0 test/lean/nonrec_equations.lean
-/

set_option linter.unusedSimpArgs false

-- overlapping literal patterns: the catch-all carries `x = 0 → False`, `x = 1 → False`
def nrFf : Nat → Nat
  | 0 => 1
  | 1 => 2
  | n => n + 10
/-- info: nrFf.eq_1 : nrFf 0 = 1 -/
#guard_msgs in #check @nrFf.eq_1
/-- info: nrFf.eq_2 : nrFf 1 = 2 -/
#guard_msgs in #check @nrFf.eq_2
/-- info: nrFf.eq_3 : ∀ (x : Nat), (x = 0 → False) → (x = 1 → False) → nrFf x = x + 10 -/
#guard_msgs in #check @nrFf.eq_3

-- simp [f] discharges the hypotheses from the local context
example (x : Nat) (h0 : x ≠ 0) (h1 : x ≠ 1) : nrFf x = x + 10 := by simp [nrFf, h0, h1]
example (x : Nat) (h0 : x ≠ 0) (h1 : x ≠ 1) : nrFf x = x + 10 := by rw [nrFf.eq_3 x h0 h1]
example (x : Nat) (h0 : x = 0 → False) (h1 : x = 1 → False) : nrFf x = x + 10 := by simp [nrFf]
example : nrFf 1 = 2 := by simp [nrFf]
example (x : Nat) (h0 : x ≠ 0) (h1 : x ≠ 1) : nrFf x = x + 10 := by simp only [nrFf.eq_3, h0, h1]

-- two discriminants: the third arm is guarded by both earlier arms
def nrOv : Nat → Nat → Nat
  | 0, _ => 0
  | _, 0 => 1
  | a, b => a + b
/-- info: nrOv.eq_2 : ∀ (x : Nat), (x = 0 → False) → nrOv x 0 = 1 -/
#guard_msgs in #check @nrOv.eq_2
/-- info: nrOv.eq_3 : ∀ (x x_1 : Nat), (x = 0 → False) → (x_1 = 0 → False) → nrOv x x_1 = x + x_1 -/
#guard_msgs in #check @nrOv.eq_3
example (m n : Nat) (h0 : m ≠ 0) (h1 : n ≠ 0) : nrOv m n = m + n := by simp [nrOv, h0, h1]

-- non-overlapping constructor patterns: one equation per constructor, no hypotheses
def nrHead : List Nat → Nat
  | [] => 0
  | x :: _ => x
/-- info: nrHead.eq_2 : ∀ (x_1 : Nat) (tail : List Nat), nrHead (x_1 :: tail) = x_1 -/
#guard_msgs in #check @nrHead.eq_2

-- a parameter before the discriminant stays in front of the pattern's fields
def nrTwo (x : List Nat) (b : Nat) : Nat := match x with | [] => b | y :: _ => y + b
/-- info: nrTwo.eq_2 : ∀ (b x_2 : Nat) (tail : List Nat), nrTwo (x_2 :: tail) b = x_2 + b -/
#guard_msgs in #check @nrTwo.eq_2

-- a match below the head is split as well
def nrNt (x : Nat) : Nat := 5 + (match x with | 0 => 1 | _ => 2)
/-- info: nrNt.eq_2 : ∀ (x : Nat), (x = 0 → False) → nrNt x = 5 + 2 -/
#guard_msgs in #check @nrNt.eq_2
example (x : Nat) (h0 : x ≠ 0) : nrNt x = 7 := by simp [nrNt, h0]

-- an earlier arm with fields: the hypothesis quantifies them
inductive NrT where
  | a (n : Nat)
  | b
def nrMe (t : NrT) : Nat := match t with | .a n => n | _ => 0
/-- info: nrMe.eq_2 : ∀ (t : NrT), (∀ (n : Nat), t = NrT.a n → False) → nrMe t = 0 -/
#guard_msgs in #check @nrMe.eq_2

-- no split: a body that is not a match on a variable keeps the single unfold equation
def nrNd (x : Nat) : Nat := match x + 1 with | 0 => 1 | _ => 2
/--
info: nrNd.eq_1 : ∀ (x : Nat),
  nrNd x =
    match x + 1 with
    | 0 => 1
    | x => 2
-/
#guard_msgs in #check @nrNd.eq_1
def nrIte (x : Nat) : Nat := if x = 0 then 1 else 2
/-- info: nrIte.eq_1 : ∀ (x : Nat), nrIte x = if x = 0 then 1 else 2 -/
#guard_msgs in #check @nrIte.eq_1
