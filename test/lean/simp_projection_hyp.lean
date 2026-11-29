-- simp reduces a projection's structure only at reducible transparency
-- (Simp/Types.lean mkMetaConfig: proj := .yesWithDelta, transparency := .reducible).
-- `(runKey r).id` stays stuck because `runKey` is an ordinary definition, so the
-- hypothesis `hk2`, stated over the same stuck projection, rewrites the unfolded goal.
namespace ProjectionHyp
structure RunRow where
  id : Nat
  alive : Bool

structure RunKey where
  id : Nat
  alive : Bool

def runKey (r : RunRow) : RunKey := ⟨r.id, r.alive⟩

def reachMem (x : Nat) : List Nat → Bool
  | [] => false
  | h :: t => (x == h) || reachMem x t

def rowOk (xs : List Nat) (b : Bool) (r : RunKey) : Bool :=
  Bool.or (reachMem r.id xs) b

theorem rowOkOfMem (xs : List Nat) (b : Bool) (r : RunRow) (hk : reachMem r.id xs = true) :
    rowOk xs b (runKey r) = true := by
  have hk2 : reachMem (runKey r).id xs = true := hk
  simp only [rowOk, hk2, Bool.true_or]

-- simp only does not reach the reduced form: `hk` (over `r.id`) fails to unify with
-- `reachMem (runKey r).id xs` and the goal stays open until `runKey` is unfolded.
example (xs : List Nat) (b : Bool) (r : RunRow) (hk : reachMem r.id xs = true) :
    rowOk xs b (runKey r) = true := by
  fail_if_success (simp only [rowOk, hk, Bool.true_or]; done)
  simp only [rowOk, runKey, hk, Bool.true_or]
end ProjectionHyp
