/-! SizeOf for mutual and nested inductives (Lean v4.36.0 Meta/SizeOf.lean).

One `_sizeOf_i` per motive of the block's recursor, all named after the block's first type
(`T._sizeOf_1`, `T._sizeOf_2`, …, the nested auxiliaries after the block's types, built from
`T.rec_k`); an instance `Tⱼ._sizeOf_inst` for each type of the block (none for an auxiliary
such as `List (Rose α)`); `C.sizeOf_spec` for each constructor of the block. A mutual block's
specs hold by `Eq.refl`; a nested field's `sizeOf` is the container's own instance, related to
`_sizeOf_k` by the auxiliary lemma `T._sizeOf_k_eq` (proved by the container's recursor).
Ansatz: test/ansatz/sizeof_nested_test.clj. -/

mutual
inductive Tree where
  | leaf : Tree
  | node : Tree → Forest → Tree
inductive Forest where
  | nil : Forest
  | cons : Tree → Forest → Forest
end

/-- info: Tree._sizeOf_2 (t : Forest) : Nat -/
#guard_msgs in #check Tree._sizeOf_2
/-- info: @[instance_reducible] def Forest._sizeOf_inst : SizeOf Forest :=
{ sizeOf := fun m => Tree._sizeOf_2 m } -/
#guard_msgs in #print Forest._sizeOf_inst
/-- info: Tree.node.sizeOf_spec (a✝ : Tree) (a✝¹ : Forest) : sizeOf (a✝.node a✝¹) = 1 + sizeOf a✝ + sizeOf a✝¹ -/
#guard_msgs in #check Tree.node.sizeOf_spec
theorem tree_spec_rfl (a : Tree) (b : Forest) : sizeOf (Tree.node a b) = 1 + sizeOf a + sizeOf b := rfl

inductive Rose (α : Type u) where | node : α → List (Rose α) → Rose α

/-- info: Rose._sizeOf_2.{u} {α : Type u} [SizeOf α] (t : List (Rose α)) : Nat -/
#guard_msgs in #check Rose._sizeOf_2
/-- info: Rose._sizeOf_2_eq.{u} {α : Type u} [SizeOf α] (x : List (Rose α)) : Rose._sizeOf_2 x = sizeOf x -/
#guard_msgs in #check Rose._sizeOf_2_eq
/-- info: Rose.node.sizeOf_spec.{u} {α : Type u} [SizeOf α] (a✝ : α) (a✝¹ : List (Rose α)) :
  sizeOf (Rose.node a✝ a✝¹) = 1 + sizeOf a✝ + sizeOf a✝¹ -/
#guard_msgs in #check Rose.node.sizeOf_spec
-- no instance for the auxiliary
/-- error: Unknown constant `Rose._sizeOf_inst_1` -/
#guard_msgs in #check Rose._sizeOf_inst_1

example : sizeOf (Rose.node 0 [Rose.node 0 []]) = 5 := by decide

-- doubly nested: one auxiliary per container occurrence, each with its lemma
inductive Deep where | node : List (List Deep) → Deep
/-- info: Deep._sizeOf_2 (t : List (List Deep)) : Nat -/
#guard_msgs in #check Deep._sizeOf_2
/-- info: Deep._sizeOf_3 (t : List Deep) : Nat -/
#guard_msgs in #check Deep._sizeOf_3
/-- info: Deep._sizeOf_3_eq (x : List Deep) : Deep._sizeOf_3 x = sizeOf x -/
#guard_msgs in #check Deep._sizeOf_3_eq
