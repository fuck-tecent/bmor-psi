import Conjectures.Cuts.Task8a134f5e610b68feac708f69.OddComposite.Mod9A

/- Adapted from Conjectures.Cuts.Taska524b481c147274b52d61807.Mod15B at b186280b594b8ecd8cf3f6fef9c0bc8f083f3490, Apache-2.0. Relocated module and names. -/

noncomputable section
namespace EvenEightA524
namespace Certs
noncomputable section
open HistSieve RowSieve FastUnpack PowerEngine Stream EvenEightA524Rows Comp CompSlice
private abbrev L3 := List (List (List Nat))

noncomputable def l15_1 : List LevelSum := (lookupTail spec15.st0 0 18 1 sd15_23_ev).getD []
noncomputable def l15_2 : List LevelSum := combC2Tail spec15.st0 2 0 18 18 sd15_23_ev sd15_23_od
noncomputable def l15_3 : List LevelSum := combC2Tail spec15.st0 3 0 18 18 sd15_23_ev sd15_23_od
noncomputable def l15_4 : List LevelSum := (lookupTail spec15.st0 1 18 4 sd15_4).getD []
noncomputable def l15_5 : List LevelSum := (lookupTail spec15.st0 2 17 5 sd15_567).getD []
noncomputable def l15_6 : List LevelSum := (lookupTail spec15.st0 2 17 6 sd15_567).getD []
noncomputable def l15_7 : List LevelSum := (lookupTail spec15.st0 2 17 7 sd15_567).getD []
set_option maxHeartbeats 0 in
noncomputable def kSome_15 : PLift ([
  (lookupTail spec15.st0 0 18 1 sd15_23_ev).isSome,
  (lookupRawGrp 2 sd15_23_ev).isSome,
  (lookupRawGrp 2 sd15_23_od).isSome,
  (lookupRawGrp 3 sd15_23_ev).isSome,
  (lookupRawGrp 3 sd15_23_od).isSome,
  (lookupTail spec15.st0 1 18 4 sd15_4).isSome,
  (lookupTail spec15.st0 2 17 5 sd15_567).isSome,
  (lookupTail spec15.st0 2 17 6 sd15_567).isSome,
  (lookupTail spec15.st0 2 17 7 sd15_567).isSome
].all id = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem kchk_15_b0 : (checkClassPairOpt spec15 18 18 18 17 17 17 kcs8_v (kLogD_v.getD []) l15_1 l15_2 l15_3 l15_4 l15_5 l15_6 l15_7 0 1 4 1 = true) ∧ (checkClassPairOpt spec15 18 18 18 17 17 17 kcs8_v (kLogD_v.getD []) l15_1 l15_2 l15_3 l15_4 l15_5 l15_6 l15_7 2 1 6 1 = true) := And.intro (by decide +kernel) ((by decide +kernel))
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem kchk_15_b1 : (checkClassPairOpt spec15 18 18 18 17 17 17 kcs8_v (kLogD_v.getD []) l15_1 l15_2 l15_3 l15_4 l15_5 l15_6 l15_7 1 1 5 1 = true) ∧ (checkClassPairOpt spec15 18 18 18 17 17 17 kcs8_v (kLogD_v.getD []) l15_1 l15_2 l15_3 l15_4 l15_5 l15_6 l15_7 3 1 7 1 = true) := And.intro (by decide +kernel) ((by decide +kernel))
noncomputable def k_chk_15_g0 : PLift (checkClassPairOpt spec15 18 18 18 17 17 17 kcs8_v (kLogD_v.getD []) l15_1 l15_2 l15_3 l15_4 l15_5 l15_6 l15_7 0 1 4 1 = true) := ⟨kchk_15_b0.1⟩
noncomputable def k_chk_15_g2 : PLift (checkClassPairOpt spec15 18 18 18 17 17 17 kcs8_v (kLogD_v.getD []) l15_1 l15_2 l15_3 l15_4 l15_5 l15_6 l15_7 2 1 6 1 = true) := ⟨kchk_15_b0.2⟩
noncomputable def k_chk_15_g1 : PLift (checkClassPairOpt spec15 18 18 18 17 17 17 kcs8_v (kLogD_v.getD []) l15_1 l15_2 l15_3 l15_4 l15_5 l15_6 l15_7 1 1 5 1 = true) := ⟨kchk_15_b1.1⟩
noncomputable def k_chk_15_g3 : PLift (checkClassPairOpt spec15 18 18 18 17 17 17 kcs8_v (kLogD_v.getD []) l15_1 l15_2 l15_3 l15_4 l15_5 l15_6 l15_7 3 1 7 1 = true) := ⟨kchk_15_b1.2⟩

end
end Certs
end EvenEightA524
