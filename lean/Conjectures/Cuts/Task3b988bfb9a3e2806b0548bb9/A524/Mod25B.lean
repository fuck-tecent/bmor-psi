import Conjectures.Cuts.Task3b988bfb9a3e2806b0548bb9.A524.Mod45A

noncomputable section
namespace A524
namespace Certs
noncomputable section
open HistSieve RowSieve FastUnpack PowerEngine Stream A524Rows Comp CompSlice
private abbrev L3 := List (List (List Nat))

noncomputable def l25_1 : List LevelSum := (lookupTail spec25.st0 2 19 1 sd25_2).getD []
noncomputable def l25_2 : List LevelSum := (lookupTail spec25.st0 2 19 2 sd25_2).getD []
noncomputable def l25_3 : List LevelSum := (lookupTail spec25.st0 2 19 3 sd25_3).getD []
noncomputable def l25_4 : List LevelSum := (lookupTail spec25.st0 2 19 4 sd25_4).getD []
noncomputable def l25_5 : List LevelSum := (lookupTail spec25.st0 3 18 5 sd25_567).getD []
noncomputable def l25_6 : List LevelSum := (lookupTail spec25.st0 3 18 6 sd25_567).getD []
noncomputable def l25_7 : List LevelSum := (lookupTail spec25.st0 3 18 7 sd25_567).getD []
set_option maxHeartbeats 0 in
noncomputable def kSome_25 : PLift ([
  (lookupTail spec25.st0 2 19 1 sd25_2).isSome,
  (lookupTail spec25.st0 2 19 2 sd25_2).isSome,
  (lookupTail spec25.st0 2 19 3 sd25_3).isSome,
  (lookupTail spec25.st0 2 19 4 sd25_4).isSome,
  (lookupTail spec25.st0 3 18 5 sd25_567).isSome,
  (lookupTail spec25.st0 3 18 6 sd25_567).isSome,
  (lookupTail spec25.st0 3 18 7 sd25_567).isSome
].all id = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem kchk_25_b0 : (checkClassRangeOpt spec25 19 19 19 18 18 18 kcs16_v (kLogD_v.getD []) l25_1 l25_2 l25_3 l25_4 l25_5 l25_6 l25_7 0 3 = true) ∧ (checkClassRangeOpt spec25 19 19 19 18 18 18 kcs16_v (kLogD_v.getD []) l25_1 l25_2 l25_3 l25_4 l25_5 l25_6 l25_7 9 3 = true) ∧ (checkClassRangeOpt spec25 19 19 19 18 18 18 kcs16_v (kLogD_v.getD []) l25_1 l25_2 l25_3 l25_4 l25_5 l25_6 l25_7 18 2 = true) := And.intro (by decide +kernel) (And.intro (by decide +kernel) ((by decide +kernel)))
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem kchk_25_b1 : (checkClassRangeOpt spec25 19 19 19 18 18 18 kcs16_v (kLogD_v.getD []) l25_1 l25_2 l25_3 l25_4 l25_5 l25_6 l25_7 3 3 = true) ∧ (checkClassRangeOpt spec25 19 19 19 18 18 18 kcs16_v (kLogD_v.getD []) l25_1 l25_2 l25_3 l25_4 l25_5 l25_6 l25_7 12 3 = true) := And.intro (by decide +kernel) ((by decide +kernel))
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem kchk_25_b2 : (checkClassRangeOpt spec25 19 19 19 18 18 18 kcs16_v (kLogD_v.getD []) l25_1 l25_2 l25_3 l25_4 l25_5 l25_6 l25_7 6 3 = true) ∧ (checkClassRangeOpt spec25 19 19 19 18 18 18 kcs16_v (kLogD_v.getD []) l25_1 l25_2 l25_3 l25_4 l25_5 l25_6 l25_7 15 3 = true) := And.intro (by decide +kernel) ((by decide +kernel))
noncomputable def k_chk_25_g0 : PLift (checkClassRangeOpt spec25 19 19 19 18 18 18 kcs16_v (kLogD_v.getD []) l25_1 l25_2 l25_3 l25_4 l25_5 l25_6 l25_7 0 3 = true) := ⟨kchk_25_b0.1⟩
noncomputable def k_chk_25_g3 : PLift (checkClassRangeOpt spec25 19 19 19 18 18 18 kcs16_v (kLogD_v.getD []) l25_1 l25_2 l25_3 l25_4 l25_5 l25_6 l25_7 9 3 = true) := ⟨kchk_25_b0.2.1⟩
noncomputable def k_chk_25_g6 : PLift (checkClassRangeOpt spec25 19 19 19 18 18 18 kcs16_v (kLogD_v.getD []) l25_1 l25_2 l25_3 l25_4 l25_5 l25_6 l25_7 18 2 = true) := ⟨kchk_25_b0.2.2⟩
noncomputable def k_chk_25_g1 : PLift (checkClassRangeOpt spec25 19 19 19 18 18 18 kcs16_v (kLogD_v.getD []) l25_1 l25_2 l25_3 l25_4 l25_5 l25_6 l25_7 3 3 = true) := ⟨kchk_25_b1.1⟩
noncomputable def k_chk_25_g4 : PLift (checkClassRangeOpt spec25 19 19 19 18 18 18 kcs16_v (kLogD_v.getD []) l25_1 l25_2 l25_3 l25_4 l25_5 l25_6 l25_7 12 3 = true) := ⟨kchk_25_b1.2⟩
noncomputable def k_chk_25_g2 : PLift (checkClassRangeOpt spec25 19 19 19 18 18 18 kcs16_v (kLogD_v.getD []) l25_1 l25_2 l25_3 l25_4 l25_5 l25_6 l25_7 6 3 = true) := ⟨kchk_25_b2.1⟩
noncomputable def k_chk_25_g5 : PLift (checkClassRangeOpt spec25 19 19 19 18 18 18 kcs16_v (kLogD_v.getD []) l25_1 l25_2 l25_3 l25_4 l25_5 l25_6 l25_7 15 3 = true) := ⟨kchk_25_b2.2⟩

end
end Certs
end A524
