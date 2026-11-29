/-
Ansatz test: ansatz.tactic.cases-test/cases-with-names-every-explicit-field
             ansatz.tactic.cases-test/bare-cases-fields-are-inaccessible
Observed with Lean v4.36.0 (core only): `cases h with | ctor x…` takes one name per explicit
constructor field after the parameters, in order, including fields that are index variables or
that unification eliminates (their names are consumed). Indices that are the leading fields of
every constructor are promoted to parameters, so they take no name. After a bare `cases`, the
fields are inaccessible: `exact h` does not see them; `rename_i` names them.
-/
set_option linter.unusedVariables false

inductive Tm where | v (n : Nat) | ap (a b : Tm)
inductive Res where | ok (n : Nat) | err (e : Nat)
def ev (w s : Nat) (t : Tm) : Res := match t with | .v n => .ok (n + w + s) | .ap _ _ => .err w

-- `ok` fixes the first index to 0, so no index is promoted: `err` has 8 fields.
inductive Correct : Nat → Nat → Nat → Tm → Res → Prop
  | ok (s : Nat) (t : Tm) (k : Nat) (h : ev 0 s t = .ok k) : Correct 0 s 0 t (.ok k)
  | err (w s n : Nat) (t t2 : Tm) (e : Nat) (h : e > 0) (hs : ev w n t2 = .err e) : Correct w s n t (.err e)

example (w s n : Nat) (t : Tm) (e : Nat) (hr : Correct w s n t (.err e)) : e > 0 := by
  cases hr with
  | err a b0 b c t3 d h3 hs3 => exact h3

-- Three names go to the first three fields (w s n, all eliminated); t2 h hs stay inaccessible.
example (w s n : Nat) (t : Tm) (e : Nat) (hr : Correct w s n t (.err e)) : e > 0 := by
  cases hr with
  | err t3 h3 hs3 => rename_i h _; exact h

/--
error: Too many variable names provided at alternative `err`: 9 provided, but 8 expected
-/
#guard_msgs in
example (w s n : Nat) (t : Tm) (e : Nat) (hr : Correct w s n t (.err e)) : True := by
  cases hr with
  | err a b0 b c t3 d h3 hs3 x => trivial

-- Every constructor starts with `w s n t`: those indices become parameters, `err` has 4 fields.
inductive Promoted : Nat → Nat → Nat → Tm → Res → Prop
  | ok (w s n : Nat) (t : Tm) (k : Nat) (h : ev w s t = .ok k) : Promoted w s n t (.ok k)
  | err (w s n : Nat) (t t2 : Tm) (e : Nat) (h : e > 0) (hs : ev w n t2 = .err e) : Promoted w s n t (.err e)

-- t3 names t2, h3 names e (eliminated), hs3 names h.
example (w s n : Nat) (t : Tm) (e : Nat) (hr : Promoted w s n t (.err e)) : e > 0 := by
  cases hr with
  | err t3 h3 hs3 => exact hs3

/--
error: Too many variable names provided at alternative `err`: 8 provided, but 4 expected
-/
#guard_msgs in
example (w s n : Nat) (t : Tm) (e : Nat) (hr : Promoted w s n t (.err e)) : True := by
  cases hr with
  | err a b0 b c t3 d h3 hs3 => trivial

-- Bare `cases`: the fields are inaccessible.
/--
error: Unknown identifier `h`
-/
#guard_msgs in
example (w s n : Nat) (t : Tm) (e : Nat) (hr : Correct w s n t (.err e)) : e > 0 := by
  cases hr
  exact h

example (w s n : Nat) (t : Tm) (e : Nat) (hr : Correct w s n t (.err e)) : e > 0 := by
  cases hr
  rename_i h _
  exact h

/-- error: too many variable names provided -/
#guard_msgs in
example (p : Prop) : p → p := by
  intro
  rename_i x y
  exact y
