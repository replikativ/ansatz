-- Lean v4.36.0: the equations of a definition by well-founded recursion. `f.eq_def` is the unfold
-- equation `∀ xs, f xs = body` (WF/Unfold.lean mkUnfoldEq, from fix_eq), `f.eq_<i>` split it at
-- its matchers (Elab/PreDefinition/Eqns.lean mkEqns), `f.eq_unfold` is `f = fun xs => body`
-- (Meta/Tactic/EqUnfold.lean). An `if` is not split. test/ansatz/structural_eqns_test.clj mirrors
-- these (its definitions are named wq-g, wq-h, wq-m). Check with
--   lean +leanprover/lean4:v4.36.0 test/lean/wf_equations.lean

def g (n : Nat) : Nat :=
  match n with
  | 0 => 0
  | k + 1 => g k + 1
termination_by n

def h (n : Nat) : Nat := if n = 0 then 0 else h (n - 1) + 2
termination_by n

def m (x y : Nat) : Nat :=
  match x with
  | 0 => y
  | k + 1 => 1 + m k y
termination_by x + y

/-- info: g.eq_1 : g 0 = 0 -/
#guard_msgs in #check @g.eq_1
/-- info: g.eq_2 : ∀ (k : Nat), g k.succ = g k + 1 -/
#guard_msgs in #check @g.eq_2
/--
info: g.eq_def : ∀ (n : Nat),
  g n =
    match n with
    | 0 => 0
    | k.succ => g k + 1
-/
#guard_msgs in #check @g.eq_def
/--
info: g.eq_unfold : g = fun n =>
  match n with
  | 0 => 0
  | k.succ => g k + 1
-/
#guard_msgs in #check @g.eq_unfold
/-- error: Unknown identifier `g.eq_3` -/
#guard_msgs in #check @g.eq_3

/-- info: h.eq_1 : ∀ (n : Nat), h n = if n = 0 then 0 else h (n - 1) + 2 -/
#guard_msgs in #check @h.eq_1
/-- info: h.eq_def : ∀ (n : Nat), h n = if n = 0 then 0 else h (n - 1) + 2 -/
#guard_msgs in #check @h.eq_def
/-- error: Unknown identifier `h.eq_2` -/
#guard_msgs in #check @h.eq_2

/-- info: m.eq_1 : ∀ (y : Nat), m 0 y = y -/
#guard_msgs in #check @m.eq_1
/-- info: m.eq_2 : ∀ (y k : Nat), m k.succ y = 1 + m k y -/
#guard_msgs in #check @m.eq_2
/--
info: m.eq_def : ∀ (x y : Nat),
  m x y =
    match x with
    | 0 => y
    | k.succ => 1 + m k y
-/
#guard_msgs in #check @m.eq_def
