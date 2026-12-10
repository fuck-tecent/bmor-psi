import Mathlib.Tactic.DefEqTransformations
import Conjectures.Cuts.Taskf260ade737cb9fa6fb30d473.Rows
import Conjectures.Cuts.Taskf260ade737cb9fa6fb30d473.Mod37A
import Conjectures.Cuts.Taskf260ade737cb9fa6fb30d473.Mod37B
import Conjectures.Cuts.Taskf260ade737cb9fa6fb30d473.Mod37C
import Conjectures.Cuts.Taskf260ade737cb9fa6fb30d473.Mod41A1
import Conjectures.Cuts.Taskf260ade737cb9fa6fb30d473.Mod41A2
import Conjectures.Cuts.Taskf260ade737cb9fa6fb30d473.Mod41A3
import Conjectures.Cuts.Taskf260ade737cb9fa6fb30d473.Mod1931B

noncomputable section
namespace F260
namespace Certs
noncomputable section
open HistSieve RowSieve FastUnpack PowerEngine Stream F260Rows Comp CompSlice ZModEngine
private abbrev L3 := List (List (List Nat))

noncomputable def l37_1 : List LevelSum := (lookupTail spec37.st0 2 20 1 sd37_23_ev).getD []
noncomputable def l37_2 : List LevelSum := combC2Tail spec37.st0 2 2 20 20 sd37_23_ev sd37_23_od
noncomputable def l37_3 : List LevelSum := combC2Tail spec37.st0 3 2 20 20 sd37_23_ev sd37_23_od
noncomputable def l37_4 : List LevelSum := combC2Tail spec37.st0 4 3 21 20 sd37_4_ev sd37_4_od
noncomputable def l37_5 : List LevelSum := (lookupTail spec37.st0 4 19 5 sd37_567).getD []
noncomputable def l37_6 : List LevelSum := (lookupTail spec37.st0 4 19 6 sd37_567).getD []
noncomputable def l37_7 : List LevelSum := (lookupTail spec37.st0 4 19 7 sd37_567).getD []
set_option maxHeartbeats 0 in
noncomputable def kSome_37 : PLift ([
  (lookupTail spec37.st0 2 20 1 sd37_23_ev).isSome,
  (lookupRawGrp 2 sd37_23_ev).isSome,
  (lookupRawGrp 2 sd37_23_od).isSome,
  (lookupRawGrp 3 sd37_23_ev).isSome,
  (lookupRawGrp 3 sd37_23_od).isSome,
  (lookupRawGrp 4 sd37_4_ev).isSome,
  (lookupRawGrp 4 sd37_4_od).isSome,
  (lookupTail spec37.st0 4 19 5 sd37_567).isSome,
  (lookupTail spec37.st0 4 19 6 sd37_567).isSome,
  (lookupTail spec37.st0 4 19 7 sd37_567).isSome
].all id = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
noncomputable def k_chk_37_g0 : PLift (checkClassPairOpt spec37 20 20 20 19 19 19 kcs32_v (kLogD_v.getD []) l37_1 l37_2 l37_3 l37_4 l37_5 l37_6 l37_7 0 3 18 3 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
noncomputable def k_chk_37_g1 : PLift (checkClassPairOpt spec37 20 20 20 19 19 19 kcs32_v (kLogD_v.getD []) l37_1 l37_2 l37_3 l37_4 l37_5 l37_6 l37_7 3 3 21 3 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
noncomputable def k_chk_37_g2 : PLift (checkClassPairOpt spec37 20 20 20 19 19 19 kcs32_v (kLogD_v.getD []) l37_1 l37_2 l37_3 l37_4 l37_5 l37_6 l37_7 6 3 24 3 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
noncomputable def k_chk_37_g3 : PLift (checkClassPairOpt spec37 20 20 20 19 19 19 kcs32_v (kLogD_v.getD []) l37_1 l37_2 l37_3 l37_4 l37_5 l37_6 l37_7 9 3 27 3 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
noncomputable def k_chk_37_g4 : PLift (checkClassPairOpt spec37 20 20 20 19 19 19 kcs32_v (kLogD_v.getD []) l37_1 l37_2 l37_3 l37_4 l37_5 l37_6 l37_7 12 3 30 3 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
noncomputable def k_chk_37_g5 : PLift (checkClassPairOpt spec37 20 20 20 19 19 19 kcs32_v (kLogD_v.getD []) l37_1 l37_2 l37_3 l37_4 l37_5 l37_6 l37_7 15 3 33 3 = true) := ⟨by decide +kernel⟩


noncomputable def l41_1 : List LevelSum := (lookupTail spec41.st0 2 16 1 sd41_1).getD []
noncomputable def l41_2 : List LevelSum := combC2Tail spec41.st0 2 2 19 19 sd41_2_ev sd41_2_od
noncomputable def l41_3 : List LevelSum := combC2Tail spec41.st0 3 3 21 20 sd41_34_ev sd41_34_od
noncomputable def l41_4 : List LevelSum := combC2Tail spec41.st0 4 3 21 20 sd41_34_ev sd41_34_od
noncomputable def l41_5 : List LevelSum := (lookupTail spec41.st0 4 19 5 sd41_567).getD []
noncomputable def l41_6 : List LevelSum := (lookupTail spec41.st0 4 19 6 sd41_567).getD []
noncomputable def l41_7 : List LevelSum := (lookupTail spec41.st0 4 19 7 sd41_567).getD []
set_option maxHeartbeats 0 in
noncomputable def kSome_41 : PLift ([
  (lookupTail spec41.st0 2 16 1 sd41_1).isSome,
  (lookupRawGrp 2 sd41_2_ev).isSome,
  (lookupRawGrp 2 sd41_2_od).isSome,
  (lookupRawGrp 3 sd41_34_ev).isSome,
  (lookupRawGrp 3 sd41_34_od).isSome,
  (lookupRawGrp 4 sd41_34_ev).isSome,
  (lookupRawGrp 4 sd41_34_od).isSome,
  (lookupTail spec41.st0 4 19 5 sd41_567).isSome,
  (lookupTail spec41.st0 4 19 6 sd41_567).isSome,
  (lookupTail spec41.st0 4 19 7 sd41_567).isSome
].all id = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
noncomputable def k_chk_41_g0 : PLift (checkClassPairOpt spec41 19 20 20 19 19 19 kcs32_v (kLogD_v.getD []) l41_1 l41_2 l41_3 l41_4 l41_5 l41_6 l41_7 0 3 20 3 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
noncomputable def k_chk_41_g1 : PLift (checkClassPairOpt spec41 19 20 20 19 19 19 kcs32_v (kLogD_v.getD []) l41_1 l41_2 l41_3 l41_4 l41_5 l41_6 l41_7 3 3 23 3 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
noncomputable def k_chk_41_g2 : PLift (checkClassPairOpt spec41 19 20 20 19 19 19 kcs32_v (kLogD_v.getD []) l41_1 l41_2 l41_3 l41_4 l41_5 l41_6 l41_7 6 3 26 3 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
noncomputable def k_chk_41_g3 : PLift (checkClassPairOpt spec41 19 20 20 19 19 19 kcs32_v (kLogD_v.getD []) l41_1 l41_2 l41_3 l41_4 l41_5 l41_6 l41_7 9 3 29 3 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
noncomputable def k_chk_41_g4 : PLift (checkClassPairOpt spec41 19 20 20 19 19 19 kcs32_v (kLogD_v.getD []) l41_1 l41_2 l41_3 l41_4 l41_5 l41_6 l41_7 12 3 32 3 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
noncomputable def k_chk_41_g5 : PLift (checkClassPairOpt spec41 19 20 20 19 19 19 kcs32_v (kLogD_v.getD []) l41_1 l41_2 l41_3 l41_4 l41_5 l41_6 l41_7 15 3 35 3 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
noncomputable def k_chk_41_g6 : PLift (checkClassPairOpt spec41 19 20 20 19 19 19 kcs32_v (kLogD_v.getD []) l41_1 l41_2 l41_3 l41_4 l41_5 l41_6 l41_7 18 2 38 2 = true) := ⟨by decide +kernel⟩


end
end Certs
end F260
