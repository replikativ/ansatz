/-! Structure projections (Lean v4.36.0 Meta/Structure.lean mkProjections).

A projection keeps the structure parameters' binder kinds — an instance parameter stays
instance-implicit — and a field whose type is a proposition is projected by a theorem
(the others by a reducible definition). A class projection takes its dictionary as
`[self : C α]`; Ansatz keeps that dictionary explicit (its surface API passes class
dictionaries), see test/ansatz/projection_binders_test.clj. -/

structure S (α : Type) [Inhabited α] where
  x : α
/-- info: @S.x : {α : Type} → [inst : Inhabited α] → S α → α -/
#guard_msgs in #check @S.x

structure P where
  n : Nat
  h : n > 0
/-- info: theorem P.h : ∀ (self : P), self.n > 0 :=
fun self => self.2 -/
#guard_msgs in #print P.h
/-- info: @[reducible] def P.n : P → Nat :=
fun self => self.1 -/
#guard_msgs in #print P.n

class C (α : Type) where
  op : α → α → α
/-- info: @C.op : {α : Type} → [self : C α] → α → α → α -/
#guard_msgs in #check @C.op
