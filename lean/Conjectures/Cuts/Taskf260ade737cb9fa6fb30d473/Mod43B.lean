import Mathlib.Tactic.DefEqTransformations
import Conjectures.Cuts.Taskf260ade737cb9fa6fb30d473.Rows
import Conjectures.Cuts.Taskf260ade737cb9fa6fb30d473.Mod43Ev
import Conjectures.Cuts.Taskf260ade737cb9fa6fb30d473.Mod43Od
import Conjectures.Cuts.Taskf260ade737cb9fa6fb30d473.Mod47E

noncomputable section
namespace F260
namespace Certs
noncomputable section
open HistSieve RowSieve FastUnpack PowerEngine Stream F260Rows Comp CompSlice ZModEngine
private abbrev L3 := List (List (List Nat))

noncomputable def l43_1 : List LevelSum := (lookupTail spec43.st0 2 16 1 sd43_1).getD []
noncomputable def l43_2 : List LevelSum := combC2Tail spec43.st0 2 3 21 20 sd43_2345_ev sd43_2345_od
noncomputable def l43_3 : List LevelSum := combC2Tail spec43.st0 3 3 21 20 sd43_2345_ev sd43_2345_od
noncomputable def l43_4 : List LevelSum := combC2Tail spec43.st0 4 3 21 20 sd43_2345_ev sd43_2345_od
noncomputable def l43_5 : List LevelSum := combC2Tail spec43.st0 5 3 21 20 sd43_2345_ev sd43_2345_od
noncomputable def l43_6 : List LevelSum := (lookupTail spec43.st0 4 16 6 sd43_67).getD []
noncomputable def l43_7 : List LevelSum := (lookupTail spec43.st0 4 16 7 sd43_67).getD []
set_option maxHeartbeats 0 in
noncomputable def kSome_43 : PLift ([
  (lookupTail spec43.st0 2 16 1 sd43_1).isSome,
  (lookupRawGrp 2 sd43_2345_ev).isSome,
  (lookupRawGrp 2 sd43_2345_od).isSome,
  (lookupRawGrp 3 sd43_2345_ev).isSome,
  (lookupRawGrp 3 sd43_2345_od).isSome,
  (lookupRawGrp 4 sd43_2345_ev).isSome,
  (lookupRawGrp 4 sd43_2345_od).isSome,
  (lookupRawGrp 5 sd43_2345_ev).isSome,
  (lookupRawGrp 5 sd43_2345_od).isSome,
  (lookupTail spec43.st0 4 16 6 sd43_67).isSome,
  (lookupTail spec43.st0 4 16 7 sd43_67).isSome
].all id = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
noncomputable def k_chk_43_g0 : PLift (checkClassPairOpt spec43 20 20 20 20 16 16 kcs32_v (kLogD_v.getD []) l43_1 l43_2 l43_3 l43_4 l43_5 l43_6 l43_7 0 3 21 3 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
noncomputable def k_chk_43_g1 : PLift (checkClassPairOpt spec43 20 20 20 20 16 16 kcs32_v (kLogD_v.getD []) l43_1 l43_2 l43_3 l43_4 l43_5 l43_6 l43_7 3 3 24 3 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
noncomputable def k_chk_43_g2 : PLift (checkClassPairOpt spec43 20 20 20 20 16 16 kcs32_v (kLogD_v.getD []) l43_1 l43_2 l43_3 l43_4 l43_5 l43_6 l43_7 6 3 27 3 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
noncomputable def k_chk_43_g3 : PLift (checkClassPairOpt spec43 20 20 20 20 16 16 kcs32_v (kLogD_v.getD []) l43_1 l43_2 l43_3 l43_4 l43_5 l43_6 l43_7 9 3 30 3 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
noncomputable def k_chk_43_g4 : PLift (checkClassPairOpt spec43 20 20 20 20 16 16 kcs32_v (kLogD_v.getD []) l43_1 l43_2 l43_3 l43_4 l43_5 l43_6 l43_7 12 3 33 3 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
noncomputable def k_chk_43_g5 : PLift (checkClassPairOpt spec43 20 20 20 20 16 16 kcs32_v (kLogD_v.getD []) l43_1 l43_2 l43_3 l43_4 l43_5 l43_6 l43_7 15 3 36 3 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
noncomputable def k_chk_43_g6 : PLift (checkClassPairOpt spec43 20 20 20 20 16 16 kcs32_v (kLogD_v.getD []) l43_1 l43_2 l43_3 l43_4 l43_5 l43_6 l43_7 18 3 39 3 = true) := ⟨by decide +kernel⟩


end
end Certs
end F260
