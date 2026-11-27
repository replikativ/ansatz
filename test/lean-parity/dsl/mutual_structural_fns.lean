/-! Mutual structural recursion (Lean v4.36.0, Elab/PreDefinition/Structural).

A `mutual` block of functions over the types of one mutual (or nested) inductive group is
compiled with ONE brecOn per function, all sharing the same functionals: function `fᵢ` is
`fun x => x.brecOn f₁._f … fₙ._f` (its type's brecOn, or `brecOn_k` for a nested auxiliary),
and a call `fⱼ a` in any body is read from the `below` dictionary at `fⱼ`'s motive.
Ansatz: test/ansatz/mutual_structural_fns_test.clj (`a/mutual`). -/

mutual
inductive Tree where
  | leaf : Tree
  | node : Tree → Forest → Tree
inductive Forest where
  | nil : Forest
  | cons : Tree → Forest → Forest
end

mutual
def Tree.size : Tree → Nat
  | .leaf => 1
  | .node t f => t.size + f.size + 1
def Forest.size : Forest → Nat
  | .nil => 0
  | .cons t f => t.size + f.size
end

/-- info: def Tree.size : Tree → Nat :=
fun x => x.brecOn Tree.size._f Forest.size._f -/
#guard_msgs in #print Tree.size
/-- info: def Forest.size : Forest → Nat :=
fun x => x.brecOn Tree.size._f Forest.size._f -/
#guard_msgs in #print Forest.size

-- computed by the kernel
example : Tree.size (.node .leaf (.cons .leaf .nil)) = 3 := rfl
example : Forest.size (.cons .leaf (.cons .leaf .nil)) = 2 := rfl

-- constructor equations for every function of the block
/-- info: Forest.size.eq_2 (t : Tree) (f : Forest) : (Forest.cons t f).size = t.size + f.size -/
#guard_msgs in #check Forest.size.eq_2

-- nested: the list auxiliary gets its own motive and `brecOn_1`
inductive Rose where | node : List Rose → Rose

mutual
def Rose.count : Rose → Nat
  | .node cs => countList cs + 1
def countList : List Rose → Nat
  | [] => 0
  | c :: cs => c.count + countList cs
end

/-- info: def countList : List Rose → Nat :=
fun x => Rose.brecOn_1 x Rose.count._f countList._f -/
#guard_msgs in #print countList

example : Rose.count (.node [.node [], .node []]) = 3 := rfl

-- an extra argument varies with the recursion (it is part of the motive)
mutual
def Tree.depthFrom : Tree → Nat → Nat
  | .leaf, d => d
  | .node t f, d => max (t.depthFrom (d + 1)) (f.depthFrom (d + 1))
def Forest.depthFrom : Forest → Nat → Nat
  | .nil, d => d
  | .cons t f, d => max (t.depthFrom d) (f.depthFrom d)
end
example : Tree.depthFrom (.node .leaf .nil) 0 = 1 := rfl
