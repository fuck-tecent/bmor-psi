import Conjectures.Cuts.Task8a134f5e610b68feac708f69.OddComposite.Mod33B
import Conjectures.Cuts.Task8a134f5e610b68feac708f69.OddComposite.Mod21A

/- Adapted from Conjectures.Cuts.Taska524b481c147274b52d61807.Mod45B at b186280b594b8ecd8cf3f6fef9c0bc8f083f3490, Apache-2.0. Relocated module and names. -/

noncomputable section
namespace EvenEightA524
namespace Certs
noncomputable section
open HistSieve RowSieve FastUnpack PowerEngine Stream EvenEightA524Rows Comp CompSlice
private abbrev L3 := List (List (List Nat))

noncomputable def l45_1 : List LevelSum := (lookupTail spec45.st0 2 20 1 sd45_234_ev).getD []
noncomputable def l45_2 : List LevelSum := combC2Tail spec45.st0 2 2 20 20 sd45_234_ev sd45_234_od
noncomputable def l45_3 : List LevelSum := combC2Tail spec45.st0 3 2 20 20 sd45_234_ev sd45_234_od
noncomputable def l45_4 : List LevelSum := combC2Tail spec45.st0 4 2 20 20 sd45_234_ev sd45_234_od
noncomputable def l45_5 : List LevelSum := (lookupTail spec45.st0 3 18 5 sd45_567).getD []
noncomputable def l45_6 : List LevelSum := (lookupTail spec45.st0 3 18 6 sd45_567).getD []
noncomputable def l45_7 : List LevelSum := (lookupTail spec45.st0 3 18 7 sd45_567).getD []
set_option maxHeartbeats 0 in
noncomputable def kSome_45 : PLift ([
  (lookupTail spec45.st0 2 20 1 sd45_234_ev).isSome,
  (lookupRawGrp 2 sd45_234_ev).isSome,
  (lookupRawGrp 2 sd45_234_od).isSome,
  (lookupRawGrp 3 sd45_234_ev).isSome,
  (lookupRawGrp 3 sd45_234_od).isSome,
  (lookupRawGrp 4 sd45_234_ev).isSome,
  (lookupRawGrp 4 sd45_234_od).isSome,
  (lookupTail spec45.st0 3 18 5 sd45_567).isSome,
  (lookupTail spec45.st0 3 18 6 sd45_567).isSome,
  (lookupTail spec45.st0 3 18 7 sd45_567).isSome
].all id = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem kchk_45_b0 : (checkClassPairOpt spec45 20 20 20 18 18 18 kcs32_v (kLogD_v.getD []) l45_1 l45_2 l45_3 l45_4 l45_5 l45_6 l45_7 0 3 12 3 = true) ∧ (checkClassPairOpt spec45 20 20 20 18 18 18 kcs32_v (kLogD_v.getD []) l45_1 l45_2 l45_3 l45_4 l45_5 l45_6 l45_7 6 3 18 3 = true) := And.intro (by decide +kernel) ((by decide +kernel))
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem kchk_45_b1 : (checkClassPairOpt spec45 20 20 20 18 18 18 kcs32_v (kLogD_v.getD []) l45_1 l45_2 l45_3 l45_4 l45_5 l45_6 l45_7 3 3 15 3 = true) ∧ (checkClassPairOpt spec45 20 20 20 18 18 18 kcs32_v (kLogD_v.getD []) l45_1 l45_2 l45_3 l45_4 l45_5 l45_6 l45_7 9 3 21 3 = true) := And.intro (by decide +kernel) ((by decide +kernel))
noncomputable def k_chk_45_g0 : PLift (checkClassPairOpt spec45 20 20 20 18 18 18 kcs32_v (kLogD_v.getD []) l45_1 l45_2 l45_3 l45_4 l45_5 l45_6 l45_7 0 3 12 3 = true) := ⟨kchk_45_b0.1⟩
noncomputable def k_chk_45_g2 : PLift (checkClassPairOpt spec45 20 20 20 18 18 18 kcs32_v (kLogD_v.getD []) l45_1 l45_2 l45_3 l45_4 l45_5 l45_6 l45_7 6 3 18 3 = true) := ⟨kchk_45_b0.2⟩
noncomputable def k_chk_45_g1 : PLift (checkClassPairOpt spec45 20 20 20 18 18 18 kcs32_v (kLogD_v.getD []) l45_1 l45_2 l45_3 l45_4 l45_5 l45_6 l45_7 3 3 15 3 = true) := ⟨kchk_45_b1.1⟩
noncomputable def k_chk_45_g3 : PLift (checkClassPairOpt spec45 20 20 20 18 18 18 kcs32_v (kLogD_v.getD []) l45_1 l45_2 l45_3 l45_4 l45_5 l45_6 l45_7 9 3 21 3 = true) := ⟨kchk_45_b1.2⟩

end
end Certs
end EvenEightA524
