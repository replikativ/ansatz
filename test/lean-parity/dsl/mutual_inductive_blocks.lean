/-
Pairs with: ansatz.mutual-structural-fns-test (`a/mutual` over a/inductive and a/structure
members) and ansatz.constructions-test (the block's constructions against the Lean export).
Observed with Lean v4.36.0 (core only), Elab/Declaration.lean elabMutual,
Elab/MutualInductive.lean elabInductiveViews, Elab/Structure.lean:
- a `mutual` block either declares only inductive types and structures or only definitions;
- its types are ONE declaration: every recursor has a motive per type of the block and per
  nested occurrence (`List Tm`, `Option Tm`, …), a structure being a one-constructor member;
- every type gets casesOn/recOn/below/brecOn (`brecOn_k` for the nested occurrences, named after
  the first type), noConfusion, SizeOf and injectivity; a structure gets its projections, which
  are reducible like the auxiliary constructions;
- the members have the same parameters (names, binder kinds, types) and one result universe;
  classes cannot be mutual and a structure cannot extend a type of its own block.
-/

namespace MI
mutual
inductive Tm where
  | var (i : Nat)
  | app (f : Tm) (as : List Tm)
  | fnv (id : Nat) (ars : List Arity)
  | hmap (es : List Entry)
  | try_ (b : Tm) (cs : List Catch) (fin : Option Tm)
structure Arity where
  n : Nat
  rest : Bool
  body : Tm
structure Entry where
  k : Tm
  v : Tm
structure Catch where
  sel : Nat
  h : Tm
end

-- one recursor per type, 4 types + 5 nested occurrences = 9 motives
/--
info: @Tm.below : {motive_1 : Tm → Sort u_1} →
  {motive_2 : Arity → Sort u_1} →
    {motive_3 : Entry → Sort u_1} →
      {motive_4 : Catch → Sort u_1} →
        {motive_5 : List Tm → Sort u_1} →
          {motive_6 : List Arity → Sort u_1} →
            {motive_7 : List Entry → Sort u_1} →
              {motive_8 : List Catch → Sort u_1} → {motive_9 : Option Tm → Sort u_1} → Tm → Sort (max 1 u_1)
-/
#guard_msgs in #check @Tm.below

-- every member's auxiliaries, the nested ones named after the first type; casesOn takes only
-- its own type's motive
/--
info: @Arity.casesOn : {motive_2 : Arity → Sort u_1} →
  (t : Arity) → ((n : Nat) → (rest : Bool) → (body : Tm) → motive_2 { n := n, rest := rest, body := body }) → motive_2 t
-/
#guard_msgs in #check @Arity.casesOn
#guard_msgs (drop info) in #check @Entry.recOn
#guard_msgs (drop info) in #check @Catch.brecOn
#guard_msgs (drop info) in #check @Tm.brecOn_5
#guard_msgs (drop info) in #check @Arity.noConfusion

-- structure projections
/-- info: Arity.body : Arity → Tm -/
#guard_msgs in #check @Arity.body
example (a : Arity) : Tm := a.body
example (n : Nat) (b : Tm) : (Arity.mk n true b).body = b := rfl

-- injectivity for inductive and structure members
/--
info: Tm.app.injEq : ∀ (f : Tm) (as : List Tm) (f_1 : Tm) (as_1 : List Tm), (f.app as = f_1.app as_1) = (f = f_1 ∧ as = as_1)
-/
#guard_msgs in #check @Tm.app.injEq
/--
info: @Arity.mk.inj : ∀ {n : Nat} {rest : Bool} {body : Tm} {n_1 : Nat} {rest_1 : Bool} {body_1 : Tm},
  { n := n, rest := rest, body := body } = { n := n_1, rest := rest_1, body := body_1 } →
    n = n_1 ∧ rest = rest_1 ∧ body = body_1
-/
#guard_msgs in #check @Arity.mk.inj

-- SizeOf for every member
/--
info: Arity.mk.sizeOf_spec : ∀ (n : Nat) (rest : Bool) (body : Tm),
  sizeOf { n := n, rest := rest, body := body } = 1 + sizeOf n + sizeOf rest + sizeOf body
-/
#guard_msgs in #check @Arity.mk.sizeOf_spec

-- a structure member with a nested occurrence, and structural mutual recursion over the group
mutual
inductive Expr where
  | lit (n : Nat)
  | call (c : Call)
structure Call where
  fn : Nat
  args : List Expr
end

mutual
def Expr.size : Expr → Nat
  | .lit _ => 1
  | .call c => c.size + 1
def Call.size : Call → Nat
  | .mk _ args => sizes args
def sizes : List Expr → Nat
  | [] => 0
  | e :: es => e.size + sizes es
end

example : Expr.size (.call ⟨7, [.lit 1, .lit 2]⟩) = 3 := rfl

-- an indexed mutual pair of inductive predicates
mutual
inductive Even : Nat → Prop where
  | zero : Even 0
  | succ (n : Nat) : Odd n → Even (n + 1)
inductive Odd : Nat → Prop where
  | succ (n : Nat) : Even n → Odd (n + 1)
end

-- the index is not fixed (it varies between constructors): no promotion
/--
info: inductive MI.Even : Nat → Prop
number of parameters: 0
constructors:
MI.Even.zero : Even 0
MI.Even.succ : ∀ (n : Nat), Odd n → Even (n + 1)
-/
#guard_msgs in #print Even
/--
info: @Even.below : {motive_1 : (a : Nat) → Even a → Prop} → {motive_2 : (a : Nat) → Odd a → Prop} → {a : Nat} → Even a → Prop
-/
#guard_msgs in #check @Even.below
example : Even 2 := Even.succ 1 (Odd.succ 0 Even.zero)

-- the members' parameters
mutual
inductive PTree (α : Type) where
  | node (a : α) (f : PForest α)
inductive PForest (α : Type) where
  | nil
  | cons (t : PTree α) (f : PForest α)
end
/-- info: @PForest.cons : {α : Type} → PTree α → PForest α → PForest α -/
#guard_msgs in #check @PForest.cons

-- errors
/--
error: invalid mutual block: either all elements of the block must be inductive/structure declarations, or they must all be definitions/theorems/abbrevs
-/
#guard_msgs in
mutual
inductive A where | mk (n : Nat)
def f : Nat := 1
end

/-- error: Invalid mutually inductive type: Mutually inductive classes are not supported -/
#guard_msgs in
mutual
class C1 where x : Nat
class C2 where y : Nat
end

/-- error: Structure cannot extend types defined in the same mutual block -/
#guard_msgs in
mutual
structure S1 where x : Nat
structure S2 extends S1 where y : Nat
end

/-- error: Invalid mutually inductive types: Parameter names `β` and `α` differ but were expected to match -/
#guard_msgs in
mutual
inductive P (α : Type) where | mk (q : Q α)
inductive Q (β : Type) where | mk (p : P β) | z
end

/--
error: Invalid mutually inductive types: `Q2` has 0 parameter(s), but the preceding type `P2` has 1

Note: All inductive types declared in the same `mutual` block must have the same parameters
-/
#guard_msgs in
mutual
inductive P2 (α : Type) where | mk (q : Q2)
inductive Q2 where | z
end

/--
error: Invalid mutually inductive types: The resulting type of this declaration
  Prop
differs from a preceding one
  Type

Note: All inductive types declared in the same `mutual` block must belong to the same type universe
-/
#guard_msgs in
mutual
inductive R1 : Type where | mk (r : R2)
inductive R2 : Prop where | z
end
end MI
