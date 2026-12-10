import Mathlib.Tactic.DefEqTransformations
import Conjectures.Cuts.Taskf260ade737cb9fa6fb30d473.Rows
import Conjectures.Cuts.Taskf260ade737cb9fa6fb30d473.Mod13A
import Conjectures.Cuts.Taskf260ade737cb9fa6fb30d473.Mod17A1
import Conjectures.Cuts.Taskf260ade737cb9fa6fb30d473.Mod17A2
import Conjectures.Cuts.Taskf260ade737cb9fa6fb30d473.Mod47Ev
import Conjectures.Cuts.Taskf260ade737cb9fa6fb30d473.Mod47C

noncomputable section
namespace F260
namespace Certs
noncomputable section
open HistSieve RowSieve FastUnpack PowerEngine Stream F260Rows Comp CompSlice ZModEngine
private abbrev L3 := List (List (List Nat))

noncomputable def l13_1 : List LevelSum := (lookupTail spec13.st0 1 19 1 sd13_234_ev).getD []
noncomputable def l13_2 : List LevelSum := combC2Tail spec13.st0 2 1 19 19 sd13_234_ev sd13_234_od
noncomputable def l13_3 : List LevelSum := combC2Tail spec13.st0 3 1 19 19 sd13_234_ev sd13_234_od
noncomputable def l13_4 : List LevelSum := combC2Tail spec13.st0 4 1 19 19 sd13_234_ev sd13_234_od
noncomputable def l13_5 : List LevelSum := combC2Tail spec13.st0 5 3 19 19 sd13_5_ev sd13_5_od
noncomputable def l13_6 : List LevelSum := (lookupTail spec13.st0 4 16 6 sd13_67).getD []
noncomputable def l13_7 : List LevelSum := (lookupTail spec13.st0 4 16 7 sd13_67).getD []
set_option maxHeartbeats 0 in
noncomputable def kSome_13 : PLift ([
  (lookupTail spec13.st0 1 19 1 sd13_234_ev).isSome,
  (lookupRawGrp 2 sd13_234_ev).isSome,
  (lookupRawGrp 2 sd13_234_od).isSome,
  (lookupRawGrp 3 sd13_234_ev).isSome,
  (lookupRawGrp 3 sd13_234_od).isSome,
  (lookupRawGrp 4 sd13_234_ev).isSome,
  (lookupRawGrp 4 sd13_234_od).isSome,
  (lookupRawGrp 5 sd13_5_ev).isSome,
  (lookupRawGrp 5 sd13_5_od).isSome,
  (lookupTail spec13.st0 4 16 6 sd13_67).isSome,
  (lookupTail spec13.st0 4 16 7 sd13_67).isSome
].all id = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
noncomputable def k_chk_13_g0 : PLift (checkClassPairOpt spec13 19 19 19 19 16 16 kcs16_v (kLogD_v.getD []) l13_1 l13_2 l13_3 l13_4 l13_5 l13_6 l13_7 0 1 6 1 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
noncomputable def k_chk_13_g1 : PLift (checkClassPairOpt spec13 19 19 19 19 16 16 kcs16_v (kLogD_v.getD []) l13_1 l13_2 l13_3 l13_4 l13_5 l13_6 l13_7 1 1 7 1 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
noncomputable def k_chk_13_g2 : PLift (checkClassPairOpt spec13 19 19 19 19 16 16 kcs16_v (kLogD_v.getD []) l13_1 l13_2 l13_3 l13_4 l13_5 l13_6 l13_7 2 1 8 1 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
noncomputable def k_chk_13_g3 : PLift (checkClassPairOpt spec13 19 19 19 19 16 16 kcs16_v (kLogD_v.getD []) l13_1 l13_2 l13_3 l13_4 l13_5 l13_6 l13_7 3 1 9 1 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
noncomputable def k_chk_13_g4 : PLift (checkClassPairOpt spec13 19 19 19 19 16 16 kcs16_v (kLogD_v.getD []) l13_1 l13_2 l13_3 l13_4 l13_5 l13_6 l13_7 4 1 10 1 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
noncomputable def k_chk_13_g5 : PLift (checkClassPairOpt spec13 19 19 19 19 16 16 kcs16_v (kLogD_v.getD []) l13_1 l13_2 l13_3 l13_4 l13_5 l13_6 l13_7 5 1 11 1 = true) := ⟨by decide +kernel⟩


noncomputable def l17_1 : List LevelSum := (lookupTail spec17.st0 1 16 1 sd17_1).getD []
noncomputable def l17_2 : List LevelSum := (lookupTail spec17.st0 1 18 2 sd17_23).getD []
noncomputable def l17_3 : List LevelSum := (lookupTail spec17.st0 1 18 3 sd17_23).getD []
noncomputable def l17_4 : List LevelSum := (lookupTail spec17.st0 2 19 4 sd17_4).getD []
noncomputable def l17_5 : List LevelSum := (lookupTail spec17.st0 3 18 5 sd17_5).getD []
noncomputable def l17_6 : List LevelSum := (lookupTail spec17.st0 4 16 6 sd17_67).getD []
noncomputable def l17_7 : List LevelSum := (lookupTail spec17.st0 4 16 7 sd17_67).getD []
set_option maxHeartbeats 0 in
noncomputable def kSome_17 : PLift ([
  (lookupTail spec17.st0 1 16 1 sd17_1).isSome,
  (lookupTail spec17.st0 1 18 2 sd17_23).isSome,
  (lookupTail spec17.st0 1 18 3 sd17_23).isSome,
  (lookupTail spec17.st0 2 19 4 sd17_4).isSome,
  (lookupTail spec17.st0 3 18 5 sd17_5).isSome,
  (lookupTail spec17.st0 4 16 6 sd17_67).isSome,
  (lookupTail spec17.st0 4 16 7 sd17_67).isSome
].all id = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
noncomputable def k_chk_17_g0 : PLift (checkClassRangeOpt spec17 18 18 19 18 16 16 kcs16_v (kLogD_v.getD []) l17_1 l17_2 l17_3 l17_4 l17_5 l17_6 l17_7 0 1 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
noncomputable def k_chk_17_g1 : PLift (checkClassRangeOpt spec17 18 18 19 18 16 16 kcs16_v (kLogD_v.getD []) l17_1 l17_2 l17_3 l17_4 l17_5 l17_6 l17_7 1 1 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
noncomputable def k_chk_17_g2 : PLift (checkClassRangeOpt spec17 18 18 19 18 16 16 kcs16_v (kLogD_v.getD []) l17_1 l17_2 l17_3 l17_4 l17_5 l17_6 l17_7 2 1 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
noncomputable def k_chk_17_g3 : PLift (checkClassRangeOpt spec17 18 18 19 18 16 16 kcs16_v (kLogD_v.getD []) l17_1 l17_2 l17_3 l17_4 l17_5 l17_6 l17_7 3 1 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
noncomputable def k_chk_17_g4 : PLift (checkClassRangeOpt spec17 18 18 19 18 16 16 kcs16_v (kLogD_v.getD []) l17_1 l17_2 l17_3 l17_4 l17_5 l17_6 l17_7 4 1 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
noncomputable def k_chk_17_g5 : PLift (checkClassRangeOpt spec17 18 18 19 18 16 16 kcs16_v (kLogD_v.getD []) l17_1 l17_2 l17_3 l17_4 l17_5 l17_6 l17_7 5 1 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
noncomputable def k_chk_17_g6 : PLift (checkClassRangeOpt spec17 18 18 19 18 16 16 kcs16_v (kLogD_v.getD []) l17_1 l17_2 l17_3 l17_4 l17_5 l17_6 l17_7 6 1 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
noncomputable def k_chk_17_g7 : PLift (checkClassRangeOpt spec17 18 18 19 18 16 16 kcs16_v (kLogD_v.getD []) l17_1 l17_2 l17_3 l17_4 l17_5 l17_6 l17_7 7 1 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
noncomputable def k_chk_17_g8 : PLift (checkClassRangeOpt spec17 18 18 19 18 16 16 kcs16_v (kLogD_v.getD []) l17_1 l17_2 l17_3 l17_4 l17_5 l17_6 l17_7 8 1 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
noncomputable def k_chk_17_g9 : PLift (checkClassRangeOpt spec17 18 18 19 18 16 16 kcs16_v (kLogD_v.getD []) l17_1 l17_2 l17_3 l17_4 l17_5 l17_6 l17_7 9 1 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
noncomputable def k_chk_17_g10 : PLift (checkClassRangeOpt spec17 18 18 19 18 16 16 kcs16_v (kLogD_v.getD []) l17_1 l17_2 l17_3 l17_4 l17_5 l17_6 l17_7 10 1 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
noncomputable def k_chk_17_g11 : PLift (checkClassRangeOpt spec17 18 18 19 18 16 16 kcs16_v (kLogD_v.getD []) l17_1 l17_2 l17_3 l17_4 l17_5 l17_6 l17_7 11 1 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
noncomputable def k_chk_17_g12 : PLift (checkClassRangeOpt spec17 18 18 19 18 16 16 kcs16_v (kLogD_v.getD []) l17_1 l17_2 l17_3 l17_4 l17_5 l17_6 l17_7 12 1 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
noncomputable def k_chk_17_g13 : PLift (checkClassRangeOpt spec17 18 18 19 18 16 16 kcs16_v (kLogD_v.getD []) l17_1 l17_2 l17_3 l17_4 l17_5 l17_6 l17_7 13 1 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
noncomputable def k_chk_17_g14 : PLift (checkClassRangeOpt spec17 18 18 19 18 16 16 kcs16_v (kLogD_v.getD []) l17_1 l17_2 l17_3 l17_4 l17_5 l17_6 l17_7 14 1 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
noncomputable def k_chk_17_g15 : PLift (checkClassRangeOpt spec17 18 18 19 18 16 16 kcs16_v (kLogD_v.getD []) l17_1 l17_2 l17_3 l17_4 l17_5 l17_6 l17_7 15 1 = true) := ⟨by decide +kernel⟩


end
end Certs
end F260
