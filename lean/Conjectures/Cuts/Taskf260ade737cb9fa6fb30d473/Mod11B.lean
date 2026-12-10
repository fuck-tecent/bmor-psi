import Mathlib.Tactic.DefEqTransformations
import Conjectures.Cuts.Taskf260ade737cb9fa6fb30d473.Rows
import Conjectures.Cuts.Taskf260ade737cb9fa6fb30d473.Mod11A
import Conjectures.Cuts.Taskf260ade737cb9fa6fb30d473.Mod29B

noncomputable section
namespace F260
namespace Certs
noncomputable section
open HistSieve RowSieve FastUnpack PowerEngine Stream F260Rows Comp CompSlice ZModEngine
private abbrev L3 := List (List (List Nat))

noncomputable def l11_1 : List LevelSum := (lookupTail spec11.st0 0 16 1 sd11_1).getD []
noncomputable def l11_2 : List LevelSum := combC2Tail spec11.st0 2 1 19 19 sd11_234_ev sd11_234_od
noncomputable def l11_3 : List LevelSum := combC2Tail spec11.st0 3 1 19 19 sd11_234_ev sd11_234_od
noncomputable def l11_4 : List LevelSum := combC2Tail spec11.st0 4 1 19 19 sd11_234_ev sd11_234_od
noncomputable def l11_5 : List LevelSum := combC2Tail spec11.st0 5 2 18 18 sd11_5_ev sd11_5_od
noncomputable def l11_6 : List LevelSum := (lookupTail spec11.st0 3 16 6 sd11_67).getD []
noncomputable def l11_7 : List LevelSum := (lookupTail spec11.st0 3 16 7 sd11_67).getD []
set_option maxHeartbeats 0 in
noncomputable def kSome_11 : PLift ([
  (lookupTail spec11.st0 0 16 1 sd11_1).isSome,
  (lookupRawGrp 2 sd11_234_ev).isSome,
  (lookupRawGrp 2 sd11_234_od).isSome,
  (lookupRawGrp 3 sd11_234_ev).isSome,
  (lookupRawGrp 3 sd11_234_od).isSome,
  (lookupRawGrp 4 sd11_234_ev).isSome,
  (lookupRawGrp 4 sd11_234_od).isSome,
  (lookupRawGrp 5 sd11_5_ev).isSome,
  (lookupRawGrp 5 sd11_5_od).isSome,
  (lookupTail spec11.st0 3 16 6 sd11_67).isSome,
  (lookupTail spec11.st0 3 16 7 sd11_67).isSome
].all id = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
noncomputable def k_chk_11_g0 : PLift (checkClassPairOpt spec11 19 19 19 18 16 16 kcs8_v (kLogD_v.getD []) l11_1 l11_2 l11_3 l11_4 l11_5 l11_6 l11_7 0 1 5 1 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
noncomputable def k_chk_11_g1 : PLift (checkClassPairOpt spec11 19 19 19 18 16 16 kcs8_v (kLogD_v.getD []) l11_1 l11_2 l11_3 l11_4 l11_5 l11_6 l11_7 1 1 6 1 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
noncomputable def k_chk_11_g2 : PLift (checkClassPairOpt spec11 19 19 19 18 16 16 kcs8_v (kLogD_v.getD []) l11_1 l11_2 l11_3 l11_4 l11_5 l11_6 l11_7 2 1 7 1 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
noncomputable def k_chk_11_g3 : PLift (checkClassPairOpt spec11 19 19 19 18 16 16 kcs8_v (kLogD_v.getD []) l11_1 l11_2 l11_3 l11_4 l11_5 l11_6 l11_7 3 1 8 1 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
noncomputable def k_chk_11_g4 : PLift (checkClassPairOpt spec11 19 19 19 18 16 16 kcs8_v (kLogD_v.getD []) l11_1 l11_2 l11_3 l11_4 l11_5 l11_6 l11_7 4 1 9 1 = true) := ⟨by decide +kernel⟩


end
end Certs
end F260
