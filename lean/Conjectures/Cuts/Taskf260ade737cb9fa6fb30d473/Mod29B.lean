import Mathlib.Tactic.DefEqTransformations
import Conjectures.Cuts.Taskf260ade737cb9fa6fb30d473.Rows
import Conjectures.Cuts.Taskf260ade737cb9fa6fb30d473.Mod29A1
import Conjectures.Cuts.Taskf260ade737cb9fa6fb30d473.Mod29A2
import Conjectures.Cuts.Taskf260ade737cb9fa6fb30d473.Mod3741B

noncomputable section
namespace F260
namespace Certs
noncomputable section
open HistSieve RowSieve FastUnpack PowerEngine Stream F260Rows Comp CompSlice ZModEngine
private abbrev L3 := List (List (List Nat))

noncomputable def l29_1 : List LevelSum := (lookupTail spec29.st0 2 20 1 sd29_23_ev).getD []
noncomputable def l29_2 : List LevelSum := combC2Tail spec29.st0 2 2 20 20 sd29_23_ev sd29_23_od
noncomputable def l29_3 : List LevelSum := combC2Tail spec29.st0 3 2 20 20 sd29_23_ev sd29_23_od
noncomputable def l29_4 : List LevelSum := combC2Tail spec29.st0 4 3 21 20 sd29_45_ev sd29_45_od
noncomputable def l29_5 : List LevelSum := combC2Tail spec29.st0 5 3 21 20 sd29_45_ev sd29_45_od
noncomputable def l29_6 : List LevelSum := (lookupTail spec29.st0 4 16 6 sd29_67).getD []
noncomputable def l29_7 : List LevelSum := (lookupTail spec29.st0 4 16 7 sd29_67).getD []
set_option maxHeartbeats 0 in
noncomputable def kSome_29 : PLift ([
  (lookupTail spec29.st0 2 20 1 sd29_23_ev).isSome,
  (lookupRawGrp 2 sd29_23_ev).isSome,
  (lookupRawGrp 2 sd29_23_od).isSome,
  (lookupRawGrp 3 sd29_23_ev).isSome,
  (lookupRawGrp 3 sd29_23_od).isSome,
  (lookupRawGrp 4 sd29_45_ev).isSome,
  (lookupRawGrp 4 sd29_45_od).isSome,
  (lookupRawGrp 5 sd29_45_ev).isSome,
  (lookupRawGrp 5 sd29_45_od).isSome,
  (lookupTail spec29.st0 4 16 6 sd29_67).isSome,
  (lookupTail spec29.st0 4 16 7 sd29_67).isSome
].all id = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
noncomputable def k_chk_29_g0 : PLift (checkClassPairOpt spec29 20 20 20 20 16 16 kcs32_v (kLogD_v.getD []) l29_1 l29_2 l29_3 l29_4 l29_5 l29_6 l29_7 0 3 14 3 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
noncomputable def k_chk_29_g1 : PLift (checkClassPairOpt spec29 20 20 20 20 16 16 kcs32_v (kLogD_v.getD []) l29_1 l29_2 l29_3 l29_4 l29_5 l29_6 l29_7 3 3 17 3 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
noncomputable def k_chk_29_g2 : PLift (checkClassPairOpt spec29 20 20 20 20 16 16 kcs32_v (kLogD_v.getD []) l29_1 l29_2 l29_3 l29_4 l29_5 l29_6 l29_7 6 3 20 3 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
noncomputable def k_chk_29_g3 : PLift (checkClassPairOpt spec29 20 20 20 20 16 16 kcs32_v (kLogD_v.getD []) l29_1 l29_2 l29_3 l29_4 l29_5 l29_6 l29_7 9 3 23 3 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
noncomputable def k_chk_29_g4 : PLift (checkClassPairOpt spec29 20 20 20 20 16 16 kcs32_v (kLogD_v.getD []) l29_1 l29_2 l29_3 l29_4 l29_5 l29_6 l29_7 12 2 26 2 = true) := ⟨by decide +kernel⟩


end
end Certs
end F260
