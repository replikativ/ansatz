import Lean
def matcherOption (n : Nat) : Option Nat :=
  match n with | 0 => none | k + 1 => some k

def matcherClamp (o : Option Nat) : Nat :=
  match o with
  | none => 0
  | some m => match m.ble 5 with | true => m | false => 5

example (n j : Nat) (e : matcherOption n = some j) : matcherClamp (matcherOption n) ≤ 5 := by
  simp only [matcherClamp, e]
  split
  · rename_i h
    exact Nat.le_of_ble_eq_true h
  · omega

inductive MatcherStore where
  | mk (a b : Nat)

def matcherStoreOption (s : MatcherStore) (o : Option Nat) : Option Nat :=
  match o with
  | none => some 0
  | some m => match s with
    | .mk a b => match m.ble a with | true => some a | false => some b

example (s : MatcherStore) (o : Option Nat) : matcherStoreOption s o ≠ none := by
  intro q
  cases o
  all_goals simp only [matcherStoreOption] at q
  · cases q
  · cases s
    split at q <;> cases q

-- Class projections stay semireducible but unfoldProjInst? reduces concrete
-- instances while whnfMatcher selects an alternative (Lean 4.33.1).
def matcherArithmetic (n : Nat) : Bool :=
  match n + 1 with | 0 => false | _ + 1 => true
example : matcherArithmetic 0 = true := by simp only [matcherArithmetic]

section
attribute [local irreducible] OfNat.ofNat NatCast.natCast Zero.zero One.one
open Lean Meta in
run_meta do
  for field in [``OfNat.ofNat, ``NatCast.natCast, ``Zero.zero, ``One.one] do
    let info ← getConstInfo field
    if (← canUnfoldDefault { transparency := .instances } info) then
      throwError "ordinary permission ignored irreducibility"
    unless (← canUnfoldAtMatcher { transparency := .instances } info) do
      throwError "numeric matcher exception was lost"
  let nat := mkConst ``Nat
  let one := mkNatLit 1
  let terms := #[
    (mkAppN (mkConst ``OfNat.ofNat [Level.zero]) #[nat, one, mkApp (mkConst ``instOfNatNat) one], one),
    (mkAppN (mkConst ``NatCast.natCast [Level.zero]) #[nat, mkConst ``instNatCastNat, one], one),
    (mkAppN (mkConst ``Zero.zero [Level.zero]) #[nat, mkAppN (mkConst ``Zero.mk [Level.zero]) #[nat, mkNatLit 0]], mkNatLit 0),
    (mkAppN (mkConst ``One.one [Level.zero]) #[nat, mkAppN (mkConst ``One.mk [Level.zero]) #[nat, one]], one)]
  for (term, expected) in terms do
    let result ← withTransparency .instances <| withCanUnfoldPred canUnfoldAtMatcher <| whnf term
    if result == term || result.getAppFn.isProj then
      throwError "numeric matcher field stayed folded"
    unless (← withTransparency .all (isDefEq result expected)) do
      throwError "numeric matcher field returned an incorrect value"
end

inductive MatcherKind where
  | a | b | c

def matcherKindOk (k : Nat) (t : MatcherKind) : Bool :=
  match t with | .a => k == 0 | .b => true | .c => false

-- Lean v4.36.0: no equation `matcherKindOk.eq_i` applies to a variable discriminant, so
-- `simp only [matcherKindOk, h]` unfolds the definition to its match and `h` never fires.
set_option linter.unusedSimpArgs false in
example (k : Nat) (t : MatcherKind) (h : matcherKindOk k t = true) : matcherKindOk k t = true := by
  simp only [matcherKindOk, h]
  unfold matcherKindOk at h
  exact h

-- CljCore S1b's UTF-16 decoder: constructor equations, the default set and large literals.
-- `simp [unutf16, hb]` on a general `x :: r` makes no progress (the equations are for `[x]`
-- and `x :: y :: r`), as in Ansatz: `cases r` first.
def bmpUnit (n : Nat) : Bool := Nat.blt n 55296 || (Nat.blt 57343 n && Nat.blt n 65536)
def consO (c : Char) : Option (List Char) → Option (List Char)
  | none => none
  | some cs => some (c :: cs)
def unutf16 : List Nat → Option (List Char)
  | [] => some []
  | x :: r =>
    match bmpUnit x with
    | true => consO (Char.ofNat x) (unutf16 r)
    | false => match Nat.ble 55296 x && Nat.blt x 56320 with
      | false => none
      | true => match r with
        | [] => none
        | y :: r2 => match Nat.ble 56320 y && Nat.blt y 57344 with
          | false => none
          | true => consO (Char.ofNat (65536 + (Nat.sub x 55296 * 1024 + Nat.sub y 56320))) (unutf16 r2)
example (hi lo : Nat) (r : List Nat) (hb : bmpUnit hi = false)
    (hh : (Nat.ble 55296 hi && Nat.blt hi 56320) = true)
    (hl : (Nat.ble 56320 lo && Nat.blt lo 57344) = true) :
    unutf16 (hi :: lo :: r) = consO (Char.ofNat (65536 + (Nat.sub hi 55296 * 1024 + Nat.sub lo 56320))) (unutf16 r) := by
  simp [unutf16, hb, hh, hl]
example (x : Nat) (r : List Nat) (hb : bmpUnit x = true) :
    unutf16 (x :: r) = consO (Char.ofNat x) (unutf16 r) := by
  fail_if_success simp [unutf16, hb]
  cases r <;> simp [unutf16, hb]
