import Mathlib.Tactic.DefEqTransformations
import Conjectures.Cuts.Taskf260ade737cb9fa6fb30d473.Rows
import Conjectures.Cuts.Taskf260ade737cb9fa6fb30d473.Mod47Ev
import Conjectures.Cuts.Taskf260ade737cb9fa6fb30d473.Mod47Od
import Conjectures.Cuts.Taskf260ade737cb9fa6fb30d473.Mod47C
import Conjectures.Cuts.Taskf260ade737cb9fa6fb30d473.Mod11A
import Conjectures.Cuts.Taskf260ade737cb9fa6fb30d473.Mod19A2
import Conjectures.Cuts.Taskf260ade737cb9fa6fb30d473.Mod1317B

noncomputable section
namespace F260
namespace Certs
noncomputable section
open HistSieve RowSieve FastUnpack PowerEngine Stream F260Rows Comp CompSlice ZModEngine
private abbrev L3 := List (List (List Nat))

noncomputable def l47_1 : List LevelSum := (lookupTail spec47.st0 2 16 1 sd47_1).getD []
noncomputable def l47_2 : List LevelSum := combC2Tail spec47.st0 2 3 21 20 sd47_234_ev sd47_234_od
noncomputable def l47_3 : List LevelSum := combC2Tail spec47.st0 3 3 21 20 sd47_234_ev sd47_234_od
noncomputable def l47_4 : List LevelSum := combC2Tail spec47.st0 4 3 21 20 sd47_234_ev sd47_234_od
noncomputable def l47_5 : List LevelSum := combC2Tail spec47.st0 5 4 20 20 sd47_5_ev sd47_5_od
noncomputable def l47_6 : List LevelSum := (lookupTail spec47.st0 4 16 6 sd47_67).getD []
noncomputable def l47_7 : List LevelSum := (lookupTail spec47.st0 4 16 7 sd47_67).getD []
set_option maxHeartbeats 0 in
noncomputable def kSome_47 : PLift ([
  (lookupTail spec47.st0 2 16 1 sd47_1).isSome,
  (lookupRawGrp 2 sd47_234_ev).isSome,
  (lookupRawGrp 2 sd47_234_od).isSome,
  (lookupRawGrp 3 sd47_234_ev).isSome,
  (lookupRawGrp 3 sd47_234_od).isSome,
  (lookupRawGrp 4 sd47_234_ev).isSome,
  (lookupRawGrp 4 sd47_234_od).isSome,
  (lookupRawGrp 5 sd47_5_ev).isSome,
  (lookupRawGrp 5 sd47_5_od).isSome,
  (lookupTail spec47.st0 4 16 6 sd47_67).isSome,
  (lookupTail spec47.st0 4 16 7 sd47_67).isSome
].all id = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
noncomputable def k_chk_47_g0 : PLift (checkClassPairOpt spec47 20 20 20 20 16 16 kcs32_v (kLogD_v.getD []) l47_1 l47_2 l47_3 l47_4 l47_5 l47_6 l47_7 0 3 23 3 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
noncomputable def k_chk_47_g1 : PLift (checkClassPairOpt spec47 20 20 20 20 16 16 kcs32_v (kLogD_v.getD []) l47_1 l47_2 l47_3 l47_4 l47_5 l47_6 l47_7 3 3 26 3 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
noncomputable def k_chk_47_g2 : PLift (checkClassPairOpt spec47 20 20 20 20 16 16 kcs32_v (kLogD_v.getD []) l47_1 l47_2 l47_3 l47_4 l47_5 l47_6 l47_7 6 3 29 3 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
noncomputable def k_chk_47_g3 : PLift (checkClassPairOpt spec47 20 20 20 20 16 16 kcs32_v (kLogD_v.getD []) l47_1 l47_2 l47_3 l47_4 l47_5 l47_6 l47_7 9 3 32 3 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
noncomputable def k_chk_47_g4 : PLift (checkClassPairOpt spec47 20 20 20 20 16 16 kcs32_v (kLogD_v.getD []) l47_1 l47_2 l47_3 l47_4 l47_5 l47_6 l47_7 12 3 35 3 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
noncomputable def k_chk_47_g5 : PLift (checkClassPairOpt spec47 20 20 20 20 16 16 kcs32_v (kLogD_v.getD []) l47_1 l47_2 l47_3 l47_4 l47_5 l47_6 l47_7 15 3 38 3 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
noncomputable def k_chk_47_g6 : PLift (checkClassPairOpt spec47 20 20 20 20 16 16 kcs32_v (kLogD_v.getD []) l47_1 l47_2 l47_3 l47_4 l47_5 l47_6 l47_7 18 3 41 3 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
noncomputable def k_chk_47_g7 : PLift (checkClassPairOpt spec47 20 20 20 20 16 16 kcs32_v (kLogD_v.getD []) l47_1 l47_2 l47_3 l47_4 l47_5 l47_6 l47_7 21 2 44 2 = true) := ⟨by decide +kernel⟩


end
end Certs
end F260
