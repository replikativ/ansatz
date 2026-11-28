/-! Constructor patterns after index promotion (Lean v4.36.0).

`Tag`'s index is fixed in its only constructor, so it is promoted to a parameter
(`inductive.autoPromoteIndices`). The constructor keeps the user's binder kind:
`Tag.mk : (n : Nat) → Nat → Tag n`. A constructor pattern spells every explicit
argument, parameters included; a parameter position is an inaccessible term
(elaborated, never a pattern variable), so `_` is the usual spelling.
Ansatz: test/ansatz/promoted_patterns_test.clj. -/

inductive Tag : Nat → Type where
  | mk (n : Nat) (payload : Nat) : Tag n

/-- info: Tag.mk : (n : Nat) → Nat → Tag n -/
#guard_msgs in #check @Tag.mk

/-- info: @Tag.rec : {a : Nat} →
  {motive : Tag a → Sort u_1} → ((payload : Nat) → motive (Tag.mk a payload)) → (t : Tag a) → motive t -/
#guard_msgs in #check @Tag.rec

-- `_` in the parameter position
def f1 (t : Tag k) : Nat := match t with | Tag.mk _ payload => payload
def f1' : Tag k → Nat | .mk _ payload => payload

-- a term in the parameter position is checked against the scrutinee's parameter
def f6 (t : Tag 3) : Nat := match t with | Tag.mk 3 p => p

-- the parameter position is not a binder
/-- error: Unknown identifier `n` -/
#guard_msgs in def f2 (t : Tag k) : Nat := match t with | Tag.mk n payload => payload

-- the explicit parameter cannot be left out
/--
error: Invalid pattern: Not enough arguments to `Tag.mk`; expected 2 explicit arguments

Hint: To ignore all remaining arguments, use the ellipsis notation `..`
-/
#guard_msgs in def f4 (t : Tag k) : Nat := match t with | Tag.mk p => p

/--
error: Type mismatch
  Tag.mk 4 p
has type
  Tag 4
but is expected to have type
  Tag 3
-/
#guard_msgs in def f7 (t : Tag 3) : Nat := match t with | Tag.mk 4 p => p

-- an ordinary (implicit) parameter is not spelled
inductive Box (α : Type) : Type where
  | mk (a : α) : Box α
def g (b : Box Nat) : Nat := match b with | Box.mk a => a
/--
error: Invalid pattern: Too many arguments to `Box.mk`; expected 1 explicit argument
-/
#guard_msgs in def g' (b : Box Nat) : Nat := match b with | Box.mk _ a => a
