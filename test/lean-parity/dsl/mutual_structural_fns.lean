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

-- functions over the same type share that type's motive, packed with PProd
mutual
def ev : Nat → Bool
  | 0 => true
  | n+1 => od n
def od : Nat → Bool
  | 0 => false
  | n+1 => ev n
end

/-- info: def ev : Nat → Bool :=
fun x => (Nat.brecOn x fun t f => ⟨ev._f t f, od._f t f⟩).1 -/
#guard_msgs in #print ev

example : ev 10 = true := rfl
example (k : Nat) : od (k + 1) = ev k := by simp [od]

mutual
def a3 : Nat → Nat
  | 0 => 0
  | n+1 => b3 n + 1
def b3 : Nat → Nat
  | 0 => 1
  | n+1 => c3 n + 1
def c3 : Nat → Nat
  | 0 => 2
  | n+1 => a3 n + 1
end

example : a3 5 = 7 := rfl

mutual
def Tree.l : Tree → Nat
  | .leaf => 1
  | .node t f => t.r + f.l
def Tree.r : Tree → Nat
  | .leaf => 2
  | .node t f => t.l + f.l
def Forest.l : Forest → Nat
  | .nil => 0
  | .cons t f => t.l + f.l
end

example : Tree.l (.node .leaf (.cons .leaf .nil)) = 3 := rfl

-- a codomain `Sort u` does not fit the packed motive, which lives in `Sort (max 1 u)`
universe u
/--
error: failed to infer structural recursion:
Cannot use parameters #4 of ev2 and #4 of od2:
  brecOn is type incorrect
    Application type mismatch: The argument
      fun t => α ×' α
    has type
      Nat → Sort (max 1 u)
    of sort `Type (max 1 u)` but is expected to have type
      Nat → Sort u
    of sort `Type u` in the application
      @Nat.brecOn fun t => α ×' α
-/
#guard_msgs in
mutual
def ev2 {α : Sort u} (a b : α) : Nat → α
  | 0 => a
  | n+1 => od2 a b n
termination_by structural x => x
def od2 {α : Sort u} (a b : α) : Nat → α
  | 0 => b
  | n+1 => ev2 a b n
termination_by structural x => x
end
