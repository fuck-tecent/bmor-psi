import Conjectures.Cuts.Task8a134f5e610b68feac708f69.OddComposite.Mod33B
import Conjectures.Cuts.Task8a134f5e610b68feac708f69.OddComposite.Mod21A

/- Adapted from Conjectures.Cuts.Taska524b481c147274b52d61807.Mod21B at b186280b594b8ecd8cf3f6fef9c0bc8f083f3490, Apache-2.0. Relocated module and names. -/

noncomputable section
namespace EvenEightA524
namespace Certs
noncomputable section
open HistSieve RowSieve FastUnpack PowerEngine Stream EvenEightA524Rows Comp CompSlice
private abbrev L3 := List (List (List Nat))

noncomputable def l21_1 : List LevelSum := (lookupTail spec21.st0 1 19 1 sd21_234_ev).getD []
noncomputable def l21_2 : List LevelSum := combC2Tail spec21.st0 2 1 19 19 sd21_234_ev sd21_234_od
noncomputable def l21_3 : List LevelSum := combC2Tail spec21.st0 3 1 19 19 sd21_234_ev sd21_234_od
noncomputable def l21_4 : List LevelSum := combC2Tail spec21.st0 4 1 19 19 sd21_234_ev sd21_234_od
noncomputable def l21_5 : List LevelSum := (lookupTail spec21.st0 3 18 5 sd21_567).getD []
noncomputable def l21_6 : List LevelSum := (lookupTail spec21.st0 3 18 6 sd21_567).getD []
noncomputable def l21_7 : List LevelSum := (lookupTail spec21.st0 3 18 7 sd21_567).getD []
set_option maxHeartbeats 0 in
noncomputable def kSome_21 : PLift ([
  (lookupTail spec21.st0 1 19 1 sd21_234_ev).isSome,
  (lookupRawGrp 2 sd21_234_ev).isSome,
  (lookupRawGrp 2 sd21_234_od).isSome,
  (lookupRawGrp 3 sd21_234_ev).isSome,
  (lookupRawGrp 3 sd21_234_od).isSome,
  (lookupRawGrp 4 sd21_234_ev).isSome,
  (lookupRawGrp 4 sd21_234_od).isSome,
  (lookupTail spec21.st0 3 18 5 sd21_567).isSome,
  (lookupTail spec21.st0 3 18 6 sd21_567).isSome,
  (lookupTail spec21.st0 3 18 7 sd21_567).isSome
].all id = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem kchk_21_b0 : (checkClassPairOpt spec21 19 19 19 18 18 18 kcs16_v (kLogD_v.getD []) l21_1 l21_2 l21_3 l21_4 l21_5 l21_6 l21_7 0 2 6 2 = true) ∧ (checkClassPairOpt spec21 19 19 19 18 18 18 kcs16_v (kLogD_v.getD []) l21_1 l21_2 l21_3 l21_4 l21_5 l21_6 l21_7 4 2 10 2 = true) := And.intro (by decide +kernel) ((by decide +kernel))
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem kchk_21_b1 : (checkClassPairOpt spec21 19 19 19 18 18 18 kcs16_v (kLogD_v.getD []) l21_1 l21_2 l21_3 l21_4 l21_5 l21_6 l21_7 2 2 8 2 = true) := (by decide +kernel)
noncomputable def k_chk_21_g0 : PLift (checkClassPairOpt spec21 19 19 19 18 18 18 kcs16_v (kLogD_v.getD []) l21_1 l21_2 l21_3 l21_4 l21_5 l21_6 l21_7 0 2 6 2 = true) := ⟨kchk_21_b0.1⟩
noncomputable def k_chk_21_g2 : PLift (checkClassPairOpt spec21 19 19 19 18 18 18 kcs16_v (kLogD_v.getD []) l21_1 l21_2 l21_3 l21_4 l21_5 l21_6 l21_7 4 2 10 2 = true) := ⟨kchk_21_b0.2⟩
noncomputable def k_chk_21_g1 : PLift (checkClassPairOpt spec21 19 19 19 18 18 18 kcs16_v (kLogD_v.getD []) l21_1 l21_2 l21_3 l21_4 l21_5 l21_6 l21_7 2 2 8 2 = true) := ⟨kchk_21_b1⟩

end
end Certs
end EvenEightA524
