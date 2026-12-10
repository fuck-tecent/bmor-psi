import Mathlib.Tactic.DefEqTransformations
import Conjectures.Cuts.Taskf260ade737cb9fa6fb30d473.Rows
import Conjectures.Cuts.Taskf260ade737cb9fa6fb30d473.Mod23Ev
import Conjectures.Cuts.Taskf260ade737cb9fa6fb30d473.Mod23Od
import Conjectures.Cuts.Taskf260ade737cb9fa6fb30d473.Fine5B
import Conjectures.Cuts.Taskf260ade737cb9fa6fb30d473.Mod11B

noncomputable section
namespace F260
namespace Certs
noncomputable section
open HistSieve RowSieve FastUnpack PowerEngine Stream F260Rows Comp CompSlice ZModEngine
private abbrev L3 := List (List (List Nat))

noncomputable def l23_1 : List LevelSum := (lookupTail spec23.st0 1 16 1 sd23_1).getD []
noncomputable def l23_2 : List LevelSum := combC2Tail spec23.st0 2 2 20 20 sd23_234_ev sd23_234_od
noncomputable def l23_3 : List LevelSum := combC2Tail spec23.st0 3 2 20 20 sd23_234_ev sd23_234_od
noncomputable def l23_4 : List LevelSum := combC2Tail spec23.st0 4 2 20 20 sd23_234_ev sd23_234_od
noncomputable def l23_5 : List LevelSum := (lookupTail spec23.st0 4 19 5 sd23_567).getD []
noncomputable def l23_6 : List LevelSum := (lookupTail spec23.st0 4 19 6 sd23_567).getD []
noncomputable def l23_7 : List LevelSum := (lookupTail spec23.st0 4 19 7 sd23_567).getD []
set_option maxHeartbeats 0 in
noncomputable def kSome_23 : PLift ([
  (lookupTail spec23.st0 1 16 1 sd23_1).isSome,
  (lookupRawGrp 2 sd23_234_ev).isSome,
  (lookupRawGrp 2 sd23_234_od).isSome,
  (lookupRawGrp 3 sd23_234_ev).isSome,
  (lookupRawGrp 3 sd23_234_od).isSome,
  (lookupRawGrp 4 sd23_234_ev).isSome,
  (lookupRawGrp 4 sd23_234_od).isSome,
  (lookupTail spec23.st0 4 19 5 sd23_567).isSome,
  (lookupTail spec23.st0 4 19 6 sd23_567).isSome,
  (lookupTail spec23.st0 4 19 7 sd23_567).isSome
].all id = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
noncomputable def k_chk_23_g0 : PLift (checkClassPairOpt spec23 20 20 20 19 19 19 kcs16_v (kLogD_v.getD []) l23_1 l23_2 l23_3 l23_4 l23_5 l23_6 l23_7 0 2 11 2 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
noncomputable def k_chk_23_g1 : PLift (checkClassPairOpt spec23 20 20 20 19 19 19 kcs16_v (kLogD_v.getD []) l23_1 l23_2 l23_3 l23_4 l23_5 l23_6 l23_7 2 2 13 2 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
noncomputable def k_chk_23_g2 : PLift (checkClassPairOpt spec23 20 20 20 19 19 19 kcs16_v (kLogD_v.getD []) l23_1 l23_2 l23_3 l23_4 l23_5 l23_6 l23_7 4 2 15 2 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
noncomputable def k_chk_23_g3 : PLift (checkClassPairOpt spec23 20 20 20 19 19 19 kcs16_v (kLogD_v.getD []) l23_1 l23_2 l23_3 l23_4 l23_5 l23_6 l23_7 6 2 17 2 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
noncomputable def k_chk_23_g4 : PLift (checkClassPairOpt spec23 20 20 20 19 19 19 kcs16_v (kLogD_v.getD []) l23_1 l23_2 l23_3 l23_4 l23_5 l23_6 l23_7 8 2 19 2 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
noncomputable def k_chk_23_g5 : PLift (checkClassPairOpt spec23 20 20 20 19 19 19 kcs16_v (kLogD_v.getD []) l23_1 l23_2 l23_3 l23_4 l23_5 l23_6 l23_7 10 1 21 1 = true) := ⟨by decide +kernel⟩


end
end Certs
end F260
