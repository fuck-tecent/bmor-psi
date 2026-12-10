import Conjectures.Cuts.Task8a134f5e610b68feac708f69.OddComposite.Mod39A

/- Adapted from Conjectures.Cuts.Taska524b481c147274b52d61807.Mod39B at b186280b594b8ecd8cf3f6fef9c0bc8f083f3490, Apache-2.0. Relocated module and names. -/

noncomputable section
namespace EvenEightA524
namespace Certs
noncomputable section
open HistSieve RowSieve FastUnpack PowerEngine Stream EvenEightA524Rows Comp CompSlice
private abbrev L3 := List (List (List Nat))

noncomputable def l39_1 : List LevelSum := (lookupTail spec39.st0 2 20 1 sd39_234_ev).getD []
noncomputable def l39_2 : List LevelSum := combC2Tail spec39.st0 2 2 20 20 sd39_234_ev sd39_234_od
noncomputable def l39_3 : List LevelSum := combC2Tail spec39.st0 3 2 20 20 sd39_234_ev sd39_234_od
noncomputable def l39_4 : List LevelSum := combC2Tail spec39.st0 4 2 20 20 sd39_234_ev sd39_234_od
noncomputable def l39_5 : List LevelSum := (lookupTail spec39.st0 3 18 5 sd39_567).getD []
noncomputable def l39_6 : List LevelSum := (lookupTail spec39.st0 3 18 6 sd39_567).getD []
noncomputable def l39_7 : List LevelSum := (lookupTail spec39.st0 3 18 7 sd39_567).getD []
set_option maxHeartbeats 0 in
noncomputable def kSome_39 : PLift ([
  (lookupTail spec39.st0 2 20 1 sd39_234_ev).isSome,
  (lookupRawGrp 2 sd39_234_ev).isSome,
  (lookupRawGrp 2 sd39_234_od).isSome,
  (lookupRawGrp 3 sd39_234_ev).isSome,
  (lookupRawGrp 3 sd39_234_od).isSome,
  (lookupRawGrp 4 sd39_234_ev).isSome,
  (lookupRawGrp 4 sd39_234_od).isSome,
  (lookupTail spec39.st0 3 18 5 sd39_567).isSome,
  (lookupTail spec39.st0 3 18 6 sd39_567).isSome,
  (lookupTail spec39.st0 3 18 7 sd39_567).isSome
].all id = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem kchk_39_b0 : (checkClassPairOpt spec39 20 20 20 18 18 18 kcs32_v (kLogD_v.getD []) l39_1 l39_2 l39_3 l39_4 l39_5 l39_6 l39_7 0 3 12 3 = true) ∧ (checkClassPairOpt spec39 20 20 20 18 18 18 kcs32_v (kLogD_v.getD []) l39_1 l39_2 l39_3 l39_4 l39_5 l39_6 l39_7 6 3 18 3 = true) := And.intro (by decide +kernel) ((by decide +kernel))
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem kchk_39_b1 : (checkClassPairOpt spec39 20 20 20 18 18 18 kcs32_v (kLogD_v.getD []) l39_1 l39_2 l39_3 l39_4 l39_5 l39_6 l39_7 3 3 15 3 = true) ∧ (checkClassPairOpt spec39 20 20 20 18 18 18 kcs32_v (kLogD_v.getD []) l39_1 l39_2 l39_3 l39_4 l39_5 l39_6 l39_7 9 3 21 3 = true) := And.intro (by decide +kernel) ((by decide +kernel))
noncomputable def k_chk_39_g0 : PLift (checkClassPairOpt spec39 20 20 20 18 18 18 kcs32_v (kLogD_v.getD []) l39_1 l39_2 l39_3 l39_4 l39_5 l39_6 l39_7 0 3 12 3 = true) := ⟨kchk_39_b0.1⟩
noncomputable def k_chk_39_g2 : PLift (checkClassPairOpt spec39 20 20 20 18 18 18 kcs32_v (kLogD_v.getD []) l39_1 l39_2 l39_3 l39_4 l39_5 l39_6 l39_7 6 3 18 3 = true) := ⟨kchk_39_b0.2⟩
noncomputable def k_chk_39_g1 : PLift (checkClassPairOpt spec39 20 20 20 18 18 18 kcs32_v (kLogD_v.getD []) l39_1 l39_2 l39_3 l39_4 l39_5 l39_6 l39_7 3 3 15 3 = true) := ⟨kchk_39_b1.1⟩
noncomputable def k_chk_39_g3 : PLift (checkClassPairOpt spec39 20 20 20 18 18 18 kcs32_v (kLogD_v.getD []) l39_1 l39_2 l39_3 l39_4 l39_5 l39_6 l39_7 9 3 21 3 = true) := ⟨kchk_39_b1.2⟩

end
end Certs
end EvenEightA524
