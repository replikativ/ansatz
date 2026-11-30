-- Lean v4.36.0: equations are generated on request for ANY safe definition of the environment,
-- imported or not (Meta/Eqns.lean getEqnsFor?Core → Elab/PreDefinition/Eqns.lean getEqnsFor?,
-- registered with registerGetEqnsFn; the reserved names `f.eq_<i>`, `f.eq_def`, `f.eq_unfold`
-- are realized when a name is resolved). None of these is exported by Init's olean; asking
-- realizes them. test/ansatz/structural_eqns_test.clj mirrors these. Check with
--   lean +leanprover/lean4:v4.36.0 test/lean/imported_eqns.lean

/-- info: @Option.getD.eq_1 : ∀ {α : Type u_1} (dflt x : α), (some x).getD dflt = x -/
#guard_msgs in #check @Option.getD.eq_1
/-- info: @Option.getD.eq_2 : ∀ {α : Type u_1} (dflt : α), none.getD dflt = dflt -/
#guard_msgs in #check @Option.getD.eq_2
/--
info: @Function.comp.eq_1 : ∀ {α : Sort u_1} {β : Sort u_2} {δ : Sort u_3} (f : β → δ) (g : α → β) (x : α),
  (f ∘ g) x = f (g x)
-/
#guard_msgs in #check @Function.comp.eq_1
/-- info: Nat.pred.eq_2 : ∀ (n : Nat), n.succ.pred = n -/
#guard_msgs in #check @Nat.pred.eq_2
/-- info: @List.isEmpty.eq_2 : ∀ {α : Type u_1} (a : α) (as : List α), (a :: as).isEmpty = false -/
#guard_msgs in #check @List.isEmpty.eq_2
/--
info: @Option.getD.eq_def : ∀ {α : Type u_1} (opt : Option α) (dflt : α),
  opt.getD dflt =
    match opt with
    | some x => x
    | none => dflt
-/
#guard_msgs in #check @Option.getD.eq_def
/--
info: Option.getD.eq_unfold : @Option.getD = fun {α} opt dflt =>
  match opt with
  | some x => x
  | none => dflt
-/
#guard_msgs in #check @Option.getD.eq_unfold

-- A theorem is not a definition: no equations.
/-- error: Unknown constant `Nat.add_comm.eq_1` -/
#guard_msgs in #check @Nat.add_comm.eq_1

-- Used by `rw`, with an index out of range unknown.
example (x : Nat) : (some x).getD 0 = x := by rw [Option.getD.eq_1]
/-- error: Unknown identifier `Option.getD.eq_3` -/
#guard_msgs in #check @Option.getD.eq_3
