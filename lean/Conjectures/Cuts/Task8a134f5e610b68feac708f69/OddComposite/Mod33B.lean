import Conjectures.Cuts.Task8a134f5e610b68feac708f69.OddComposite.Mod25B
import Conjectures.Cuts.Task8a134f5e610b68feac708f69.OddComposite.Mod33A

/- Adapted from Conjectures.Cuts.Taska524b481c147274b52d61807.Mod33B at b186280b594b8ecd8cf3f6fef9c0bc8f083f3490, Apache-2.0. Relocated module and names. -/

noncomputable section
namespace EvenEightA524
namespace Certs
noncomputable section
open HistSieve RowSieve FastUnpack PowerEngine Stream EvenEightA524Rows Comp CompSlice
private abbrev L3 := List (List (List Nat))

noncomputable def l33_1 : List LevelSum := (lookupTail spec33.st0 2 20 1 sd33_234_ev).getD []
noncomputable def l33_2 : List LevelSum := combC2Tail spec33.st0 2 2 20 20 sd33_234_ev sd33_234_od
noncomputable def l33_3 : List LevelSum := combC2Tail spec33.st0 3 2 20 20 sd33_234_ev sd33_234_od
noncomputable def l33_4 : List LevelSum := combC2Tail spec33.st0 4 2 20 20 sd33_234_ev sd33_234_od
noncomputable def l33_5 : List LevelSum := (lookupTail spec33.st0 3 18 5 sd33_567).getD []
noncomputable def l33_6 : List LevelSum := (lookupTail spec33.st0 3 18 6 sd33_567).getD []
noncomputable def l33_7 : List LevelSum := (lookupTail spec33.st0 3 18 7 sd33_567).getD []
set_option maxHeartbeats 0 in
noncomputable def kSome_33 : PLift ([
  (lookupTail spec33.st0 2 20 1 sd33_234_ev).isSome,
  (lookupRawGrp 2 sd33_234_ev).isSome,
  (lookupRawGrp 2 sd33_234_od).isSome,
  (lookupRawGrp 3 sd33_234_ev).isSome,
  (lookupRawGrp 3 sd33_234_od).isSome,
  (lookupRawGrp 4 sd33_234_ev).isSome,
  (lookupRawGrp 4 sd33_234_od).isSome,
  (lookupTail spec33.st0 3 18 5 sd33_567).isSome,
  (lookupTail spec33.st0 3 18 6 sd33_567).isSome,
  (lookupTail spec33.st0 3 18 7 sd33_567).isSome
].all id = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem kchk_33_b0 : (checkClassPairOpt spec33 20 20 20 18 18 18 kcs16_v (kLogD_v.getD []) l33_1 l33_2 l33_3 l33_4 l33_5 l33_6 l33_7 0 2 10 2 = true) ∧ (checkClassPairOpt spec33 20 20 20 18 18 18 kcs16_v (kLogD_v.getD []) l33_1 l33_2 l33_3 l33_4 l33_5 l33_6 l33_7 6 2 16 2 = true) := And.intro (by decide +kernel) ((by decide +kernel))
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem kchk_33_b1 : (checkClassPairOpt spec33 20 20 20 18 18 18 kcs16_v (kLogD_v.getD []) l33_1 l33_2 l33_3 l33_4 l33_5 l33_6 l33_7 2 2 12 2 = true) ∧ (checkClassPairOpt spec33 20 20 20 18 18 18 kcs16_v (kLogD_v.getD []) l33_1 l33_2 l33_3 l33_4 l33_5 l33_6 l33_7 8 2 18 2 = true) := And.intro (by decide +kernel) ((by decide +kernel))
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem kchk_33_b2 : (checkClassPairOpt spec33 20 20 20 18 18 18 kcs16_v (kLogD_v.getD []) l33_1 l33_2 l33_3 l33_4 l33_5 l33_6 l33_7 4 2 14 2 = true) := (by decide +kernel)
noncomputable def k_chk_33_g0 : PLift (checkClassPairOpt spec33 20 20 20 18 18 18 kcs16_v (kLogD_v.getD []) l33_1 l33_2 l33_3 l33_4 l33_5 l33_6 l33_7 0 2 10 2 = true) := ⟨kchk_33_b0.1⟩
noncomputable def k_chk_33_g3 : PLift (checkClassPairOpt spec33 20 20 20 18 18 18 kcs16_v (kLogD_v.getD []) l33_1 l33_2 l33_3 l33_4 l33_5 l33_6 l33_7 6 2 16 2 = true) := ⟨kchk_33_b0.2⟩
noncomputable def k_chk_33_g1 : PLift (checkClassPairOpt spec33 20 20 20 18 18 18 kcs16_v (kLogD_v.getD []) l33_1 l33_2 l33_3 l33_4 l33_5 l33_6 l33_7 2 2 12 2 = true) := ⟨kchk_33_b1.1⟩
noncomputable def k_chk_33_g4 : PLift (checkClassPairOpt spec33 20 20 20 18 18 18 kcs16_v (kLogD_v.getD []) l33_1 l33_2 l33_3 l33_4 l33_5 l33_6 l33_7 8 2 18 2 = true) := ⟨kchk_33_b1.2⟩
noncomputable def k_chk_33_g2 : PLift (checkClassPairOpt spec33 20 20 20 18 18 18 kcs16_v (kLogD_v.getD []) l33_1 l33_2 l33_3 l33_4 l33_5 l33_6 l33_7 4 2 14 2 = true) := ⟨kchk_33_b2⟩

end
end Certs
end EvenEightA524
