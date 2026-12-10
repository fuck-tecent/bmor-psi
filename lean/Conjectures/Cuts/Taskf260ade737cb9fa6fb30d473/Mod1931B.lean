import Mathlib.Tactic.DefEqTransformations
import Conjectures.Cuts.Taskf260ade737cb9fa6fb30d473.Rows
import Conjectures.Cuts.Taskf260ade737cb9fa6fb30d473.Mod19A1
import Conjectures.Cuts.Taskf260ade737cb9fa6fb30d473.Mod19A2
import Conjectures.Cuts.Taskf260ade737cb9fa6fb30d473.Mod31A1
import Conjectures.Cuts.Taskf260ade737cb9fa6fb30d473.Mod31A2
import Conjectures.Cuts.Taskf260ade737cb9fa6fb30d473.Mod43B

noncomputable section
namespace F260
namespace Certs
noncomputable section
open HistSieve RowSieve FastUnpack PowerEngine Stream F260Rows Comp CompSlice ZModEngine
private abbrev L3 := List (List (List Nat))

noncomputable def l19_1 : List LevelSum := (lookupTail spec19.st0 1 19 1 sd19_23_ev).getD []
noncomputable def l19_2 : List LevelSum := combC2Tail spec19.st0 2 1 19 19 sd19_23_ev sd19_23_od
noncomputable def l19_3 : List LevelSum := combC2Tail spec19.st0 3 1 19 19 sd19_23_ev sd19_23_od
noncomputable def l19_4 : List LevelSum := combC2Tail spec19.st0 4 2 20 20 sd19_4_ev sd19_4_od
noncomputable def l19_5 : List LevelSum := (lookupTail spec19.st0 4 19 5 sd19_567).getD []
noncomputable def l19_6 : List LevelSum := (lookupTail spec19.st0 4 19 6 sd19_567).getD []
noncomputable def l19_7 : List LevelSum := (lookupTail spec19.st0 4 19 7 sd19_567).getD []
set_option maxHeartbeats 0 in
noncomputable def kSome_19 : PLift ([
  (lookupTail spec19.st0 1 19 1 sd19_23_ev).isSome,
  (lookupRawGrp 2 sd19_23_ev).isSome,
  (lookupRawGrp 2 sd19_23_od).isSome,
  (lookupRawGrp 3 sd19_23_ev).isSome,
  (lookupRawGrp 3 sd19_23_od).isSome,
  (lookupRawGrp 4 sd19_4_ev).isSome,
  (lookupRawGrp 4 sd19_4_od).isSome,
  (lookupTail spec19.st0 4 19 5 sd19_567).isSome,
  (lookupTail spec19.st0 4 19 6 sd19_567).isSome,
  (lookupTail spec19.st0 4 19 7 sd19_567).isSome
].all id = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
noncomputable def k_chk_19_g0 : PLift (checkClassPairOpt spec19 19 19 20 19 19 19 kcs16_v (kLogD_v.getD []) l19_1 l19_2 l19_3 l19_4 l19_5 l19_6 l19_7 0 2 9 2 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
noncomputable def k_chk_19_g1 : PLift (checkClassPairOpt spec19 19 19 20 19 19 19 kcs16_v (kLogD_v.getD []) l19_1 l19_2 l19_3 l19_4 l19_5 l19_6 l19_7 2 2 11 2 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
noncomputable def k_chk_19_g2 : PLift (checkClassPairOpt spec19 19 19 20 19 19 19 kcs16_v (kLogD_v.getD []) l19_1 l19_2 l19_3 l19_4 l19_5 l19_6 l19_7 4 2 13 2 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
noncomputable def k_chk_19_g3 : PLift (checkClassPairOpt spec19 19 19 20 19 19 19 kcs16_v (kLogD_v.getD []) l19_1 l19_2 l19_3 l19_4 l19_5 l19_6 l19_7 6 2 15 2 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
noncomputable def k_chk_19_g4 : PLift (checkClassPairOpt spec19 19 19 20 19 19 19 kcs16_v (kLogD_v.getD []) l19_1 l19_2 l19_3 l19_4 l19_5 l19_6 l19_7 8 1 17 1 = true) := ⟨by decide +kernel⟩


noncomputable def l31_1 : List LevelSum := (lookupTail spec31.st0 2 20 1 sd31_23_ev).getD []
noncomputable def l31_2 : List LevelSum := combC2Tail spec31.st0 2 2 20 20 sd31_23_ev sd31_23_od
noncomputable def l31_3 : List LevelSum := combC2Tail spec31.st0 3 2 20 20 sd31_23_ev sd31_23_od
noncomputable def l31_4 : List LevelSum := combC2Tail spec31.st0 4 3 21 20 sd31_45_ev sd31_45_od
noncomputable def l31_5 : List LevelSum := combC2Tail spec31.st0 5 3 21 20 sd31_45_ev sd31_45_od
noncomputable def l31_6 : List LevelSum := (lookupTail spec31.st0 4 16 6 sd31_67).getD []
noncomputable def l31_7 : List LevelSum := (lookupTail spec31.st0 4 16 7 sd31_67).getD []
set_option maxHeartbeats 0 in
noncomputable def kSome_31 : PLift ([
  (lookupTail spec31.st0 2 20 1 sd31_23_ev).isSome,
  (lookupRawGrp 2 sd31_23_ev).isSome,
  (lookupRawGrp 2 sd31_23_od).isSome,
  (lookupRawGrp 3 sd31_23_ev).isSome,
  (lookupRawGrp 3 sd31_23_od).isSome,
  (lookupRawGrp 4 sd31_45_ev).isSome,
  (lookupRawGrp 4 sd31_45_od).isSome,
  (lookupRawGrp 5 sd31_45_ev).isSome,
  (lookupRawGrp 5 sd31_45_od).isSome,
  (lookupTail spec31.st0 4 16 6 sd31_67).isSome,
  (lookupTail spec31.st0 4 16 7 sd31_67).isSome
].all id = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
noncomputable def k_chk_31_g0 : PLift (checkClassPairOpt spec31 20 20 20 20 16 16 kcs32_v (kLogD_v.getD []) l31_1 l31_2 l31_3 l31_4 l31_5 l31_6 l31_7 0 3 15 3 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
noncomputable def k_chk_31_g1 : PLift (checkClassPairOpt spec31 20 20 20 20 16 16 kcs32_v (kLogD_v.getD []) l31_1 l31_2 l31_3 l31_4 l31_5 l31_6 l31_7 3 3 18 3 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
noncomputable def k_chk_31_g2 : PLift (checkClassPairOpt spec31 20 20 20 20 16 16 kcs32_v (kLogD_v.getD []) l31_1 l31_2 l31_3 l31_4 l31_5 l31_6 l31_7 6 3 21 3 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
noncomputable def k_chk_31_g3 : PLift (checkClassPairOpt spec31 20 20 20 20 16 16 kcs32_v (kLogD_v.getD []) l31_1 l31_2 l31_3 l31_4 l31_5 l31_6 l31_7 9 3 24 3 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
noncomputable def k_chk_31_g4 : PLift (checkClassPairOpt spec31 20 20 20 20 16 16 kcs32_v (kLogD_v.getD []) l31_1 l31_2 l31_3 l31_4 l31_5 l31_6 l31_7 12 3 27 3 = true) := ⟨by decide +kernel⟩


end
end Certs
end F260
