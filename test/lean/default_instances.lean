-- Lean v4.36.0 default instances (Meta/Instances.lean defaultInstanceExtension,
-- Elab/SyntheticMVars.lean synthesizeUsingDefault). The #guard_msgs block pins Init's
-- @[default_instance] table in the extension's own order (getDefaultInstances: the latest
-- registration first). scripts/dump_attrs.lean emits it as `default-instance` rows and
-- ansatz.attrs replays them into :default-instances; test/ansatz/tactic/default_instance_test.clj
-- compares the bundled env with this block and mirrors the examples. Check with
--   lean +leanprover/lean4:v4.36.0 test/lean/default_instances.lean
import Lean
open Lean Meta

/--
info: ForIn instForInOfForIn' 1000
ForIn' Std.Rii.instForIn'InferInstanceMembershipOfLawfulUpwardEnumerableOfLawfulUpwardEnumerableLeast?OfMonadOfFiniteIteratorId 1000
ForIn' Std.Rio.instForIn'InferInstanceMembershipOfLawfulUpwardEnumerableOfLawfulUpwardEnumerableLTOfLawfulUpwardEnumerableLeast?OfMonadOfFiniteIteratorId 1000
ForIn' Std.Ric.instForIn'InferInstanceMembershipOfLawfulUpwardEnumerableOfLawfulUpwardEnumerableLEOfLawfulUpwardEnumerableLeast?OfMonadOfFiniteIteratorId 1000
ForIn' Std.Roi.instForIn'InferInstanceMembershipOfLawfulUpwardEnumerableOfLawfulUpwardEnumerableLTOfMonadOfFiniteIteratorId 1000
ForIn' Std.Roo.instForIn'InferInstanceMembershipOfLawfulUpwardEnumerableOfLawfulUpwardEnumerableLTOfMonadOfFiniteIteratorId 1000
ForIn' Std.Roc.instForIn'InferInstanceMembershipOfLawfulUpwardEnumerableOfLawfulUpwardEnumerableLEOfLawfulUpwardEnumerableLTOfMonadOfFiniteIteratorId 1000
ForIn' Std.Rci.instForIn'InferInstanceMembershipOfLawfulUpwardEnumerableOfLawfulUpwardEnumerableLEOfMonadOfFiniteIteratorId 1000
ForIn' Std.Rco.instForIn'InferInstanceMembershipOfLawfulUpwardEnumerableOfLawfulUpwardEnumerableLEOfLawfulUpwardEnumerableLTOfMonadOfFiniteIteratorId 1000
ForIn' Std.Rcc.instForIn'InferInstanceMembershipOfLawfulUpwardEnumerableOfLawfulUpwardEnumerableLEOfMonadOfFiniteIteratorId 1000
HAdd instHAdd 1000
HAnd instHAndOfAndOp 1000
HAndThen instHAndThenOfAndThen 1000
HAppend instHAppendOfAppend 1000
HDiv instHDiv 1000
HMod instHMod 1000
HMul instHMul 1000
HOr instHOrOfOrOp 1000
HOrElse instHOrElseOfOrElse 1000
HPow instHPow 1000
HSMul instHSMul 1000
HShiftLeft instHShiftLeftOfShiftLeft 1000
HShiftRight instHShiftRightOfShiftRight 1000
HSub instHSub 1000
HXor instHXorOfXorOp 1000
Neg Int.instNegInt 500
OfNat instOfNatNat 100
OfScientific instOfScientificFloat 501
Pow instPowOfHomogeneousPow 1000
Pow instPowNat 1000
String.Slice.Pattern.BackwardPattern String.Slice.Pattern.CharPred.instBackwardPatternForallCharBool 1000
String.Slice.Pattern.ForwardPattern String.Slice.Pattern.CharPred.instForwardPatternForallCharBool 1000
String.Slice.Pattern.ToBackwardSearcher String.Slice.Pattern.CharPred.instToBackwardSearcherForallCharBoolDefaultBackwardSearcher 1000
String.Slice.Pattern.ToForwardSearcher String.Slice.Pattern.CharPred.instToForwardSearcherForallCharBoolDefaultForwardSearcher 1000
-/
#guard_msgs in
#eval show MetaM Unit from do
  let env ← getEnv
  let st := defaultInstanceExtension.getState env
  let classes := (st.defaultInstances.toList.map (·.1)).toArray.qsort (·.toString < ·.toString)
  let mut rows : Array String := #[]
  for cls in classes do
    for (inst, prio) in (st.defaultInstances.find? cls).getD [] do
      if let some idx := env.getModuleIdxFor? inst then
        if env.header.moduleNames[idx.toNat]!.toString.startsWith "Init" then
          rows := rows.push s!"{cls} {inst} {prio}"
  logInfo (String.intercalate "\n" rows.toList)

-- `/` on Int: instHDiv (priority 1000) fixes `2 : Int` before OfNat's Nat default (100).
example (a x : Int) (h : x = HDiv.hDiv a 2) : x = HDiv.hDiv a 2 := h
example (a x : Int) (h : 2 * x = a) : x = HDiv.hDiv a 2 := by omega
example : HAdd.hAdd 2 3 = 5 := rfl
example : ∃ n : Int, n = n := by apply (Exists.intro 0); rfl
