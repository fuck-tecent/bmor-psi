import Mathlib.Tactic.DefEqTransformations
import Conjectures.Cuts.Taskf260ade737cb9fa6fb30d473.Rows
import Conjectures.Cuts.Taskf260ade737cb9fa6fb30d473.Mod7A
import Conjectures.Cuts.Taskf260ade737cb9fa6fb30d473.Fine5C
import Conjectures.Cuts.Taskf260ade737cb9fa6fb30d473.Fine3E
import Conjectures.Cuts.Taskf260ade737cb9fa6fb30d473.Mod23C

noncomputable section
namespace F260
namespace Certs
noncomputable section
open HistSieve RowSieve FastUnpack PowerEngine Stream F260Rows Comp CompSlice ZModEngine
private abbrev L3 := List (List (List Nat))

noncomputable def l7_1 : List LevelSum := (lookupTail spec7.st0 0 17 1 sd7_2_ev).getD []
noncomputable def l7_2 : List LevelSum := combC2Tail spec7.st0 2 0 17 17 sd7_2_ev sd7_2_od
noncomputable def l7_3 : List LevelSum := combC2Tail spec7.st0 3 0 18 18 sd7_34_ev sd7_34_od
noncomputable def l7_4 : List LevelSum := combC2Tail spec7.st0 4 0 18 18 sd7_34_ev sd7_34_od
noncomputable def l7_5 : List LevelSum := (lookupTail spec7.st0 2 17 5 sd7_567).getD []
noncomputable def l7_6 : List LevelSum := (lookupTail spec7.st0 2 17 6 sd7_567).getD []
noncomputable def l7_7 : List LevelSum := (lookupTail spec7.st0 2 17 7 sd7_567).getD []
set_option maxHeartbeats 0 in
noncomputable def kSome_7 : PLift ([
  (lookupTail spec7.st0 0 17 1 sd7_2_ev).isSome,
  (lookupRawGrp 2 sd7_2_ev).isSome,
  (lookupRawGrp 2 sd7_2_od).isSome,
  (lookupRawGrp 3 sd7_34_ev).isSome,
  (lookupRawGrp 3 sd7_34_od).isSome,
  (lookupRawGrp 4 sd7_34_ev).isSome,
  (lookupRawGrp 4 sd7_34_od).isSome,
  (lookupTail spec7.st0 2 17 5 sd7_567).isSome,
  (lookupTail spec7.st0 2 17 6 sd7_567).isSome,
  (lookupTail spec7.st0 2 17 7 sd7_567).isSome
].all id = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
noncomputable def k_chk_7_g0 : PLift (checkClassPairOpt spec7 17 18 18 17 17 17 kcsF4_v (kLogD_v.getD []) l7_1 l7_2 l7_3 l7_4 l7_5 l7_6 l7_7 0 1 3 1 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
noncomputable def k_chk_7_g1 : PLift (checkClassPairOpt spec7 17 18 18 17 17 17 kcsF4_v (kLogD_v.getD []) l7_1 l7_2 l7_3 l7_4 l7_5 l7_6 l7_7 1 1 4 1 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
noncomputable def k_chk_7_g2 : PLift (checkClassPairOpt spec7 17 18 18 17 17 17 kcsF4_v (kLogD_v.getD []) l7_1 l7_2 l7_3 l7_4 l7_5 l7_6 l7_7 2 1 5 1 = true) := ⟨by decide +kernel⟩


end
end Certs
end F260
