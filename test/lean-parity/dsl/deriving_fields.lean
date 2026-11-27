/-! `deriving DecidableEq` for constructors with fields (Lean v4.36.0 Elab/Deriving/DecEq.lean).

The instance `instDecidableEqT : {params} → [DecidableEq α] → DecidableEq (T params)` is
`instDecidableEqT.decEq : (x x_1 : T params) → Decidable (x = x_1)`: equal constructors compare
their fields left to right (a recursive field by the function itself, others by their own
`DecidableEq`), different constructors are distinct. Structures derive it too.
Ansatz: test/ansatz/deriving_fields_test.clj. -/

inductive Shape where
  | circle (r : Nat)
  | rect (w h : Nat)
  | dot
  deriving DecidableEq

/-- info: instDecidableEqShape.decEq : (x x_1 : Shape) → Decidable (x = x_1) -/
#guard_msgs in #check @instDecidableEqShape.decEq
example : decide (Shape.rect 1 2 = Shape.rect 1 2) = true := rfl
example : decide (Shape.rect 1 2 = Shape.rect 1 3) = false := rfl
example : decide (Shape.circle 1 = Shape.dot) = false := rfl

inductive T (α : Type) where
  | leaf
  | node (a : α) (l r : T α)
  deriving DecidableEq

/-- info: @instDecidableEqT : {α : Type} → [DecidableEq α] → DecidableEq (T α) -/
#guard_msgs in #check @instDecidableEqT
/-- info: @instDecidableEqT.decEq : {α : Type} → [DecidableEq α] → (x x_1 : T α) → Decidable (x = x_1) -/
#guard_msgs in #check @instDecidableEqT.decEq
example : decide (T.node 1 .leaf .leaf = T.node 1 .leaf (T.node 2 .leaf .leaf)) = false := rfl
example : decide (T.node 1 .leaf .leaf = T.node 1 .leaf .leaf) = true := rfl

structure P where
  x : Nat
  y : Bool
  deriving DecidableEq

/-- info: instDecidableEqP : DecidableEq P -/
#guard_msgs in #check instDecidableEqP
example : decide (P.mk 1 true = P.mk 1 false) = false := rfl
