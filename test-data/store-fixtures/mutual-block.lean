-- Source of mutual-block.ndjson (store_fidelity_test): exported with lean4export 3.1.0 on Lean
-- v4.36.0 (`lean -o MutualFix.olean`, then `lean4export MutualFix -- MEven MOdd MEven.two
-- MEven.z1 … MEven.z27`). The 27 padding theorems put MOdd, the block's second type, at
-- rank 34 of 68: exactly where an unaligned two-worker split would start.
mutual
inductive MEven : Nat → Prop
  | zero : MEven 0
  | succ : MOdd n → MEven (n + 1)
inductive MOdd : Nat → Prop
  | succ : MEven n → MOdd (n + 1)
end
theorem MEven.two : MEven 2 := .succ (.succ .zero)
theorem MEven.z1 : MEven 0 := .zero
theorem MEven.z2 : MEven 0 := .zero
theorem MEven.z3 : MEven 0 := .zero
theorem MEven.z4 : MEven 0 := .zero
theorem MEven.z5 : MEven 0 := .zero
theorem MEven.z6 : MEven 0 := .zero
theorem MEven.z7 : MEven 0 := .zero
theorem MEven.z8 : MEven 0 := .zero
theorem MEven.z9 : MEven 0 := .zero
theorem MEven.z10 : MEven 0 := .zero
theorem MEven.z11 : MEven 0 := .zero
theorem MEven.z12 : MEven 0 := .zero
theorem MEven.z13 : MEven 0 := .zero
theorem MEven.z14 : MEven 0 := .zero
theorem MEven.z15 : MEven 0 := .zero
theorem MEven.z16 : MEven 0 := .zero
theorem MEven.z17 : MEven 0 := .zero
theorem MEven.z18 : MEven 0 := .zero
theorem MEven.z19 : MEven 0 := .zero
theorem MEven.z20 : MEven 0 := .zero
theorem MEven.z21 : MEven 0 := .zero
theorem MEven.z22 : MEven 0 := .zero
theorem MEven.z23 : MEven 0 := .zero
theorem MEven.z24 : MEven 0 := .zero
theorem MEven.z25 : MEven 0 := .zero
theorem MEven.z26 : MEven 0 := .zero
theorem MEven.z27 : MEven 0 := .zero
