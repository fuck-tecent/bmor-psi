import Conjectures.Cuts.Task8a134f5e610b68feac708f69.OddComposite.Mod9A

/- Adapted from Conjectures.Cuts.Taska524b481c147274b52d61807.Mod9B at b186280b594b8ecd8cf3f6fef9c0bc8f083f3490, Apache-2.0. Relocated module and names. -/

noncomputable section
namespace EvenEightA524
namespace Certs
noncomputable section
open HistSieve RowSieve FastUnpack PowerEngine Stream EvenEightA524Rows Comp CompSlice
private abbrev L3 := List (List (List Nat))

noncomputable def l9_1 : List LevelSum := (lookupTail spec9.st0 0 18 1 sd9_234_ev).getD []
noncomputable def l9_2 : List LevelSum := combC2Tail spec9.st0 2 0 18 18 sd9_234_ev sd9_234_od
noncomputable def l9_3 : List LevelSum := combC2Tail spec9.st0 3 0 18 18 sd9_234_ev sd9_234_od
noncomputable def l9_4 : List LevelSum := combC2Tail spec9.st0 4 0 18 18 sd9_234_ev sd9_234_od
noncomputable def l9_5 : List LevelSum := (lookupTail spec9.st0 1 17 5 sd9_567).getD []
noncomputable def l9_6 : List LevelSum := (lookupTail spec9.st0 1 17 6 sd9_567).getD []
noncomputable def l9_7 : List LevelSum := (lookupTail spec9.st0 1 17 7 sd9_567).getD []
set_option maxHeartbeats 0 in
noncomputable def kSome_9 : PLift ([
  (lookupTail spec9.st0 0 18 1 sd9_234_ev).isSome,
  (lookupRawGrp 2 sd9_234_ev).isSome,
  (lookupRawGrp 2 sd9_234_od).isSome,
  (lookupRawGrp 3 sd9_234_ev).isSome,
  (lookupRawGrp 3 sd9_234_od).isSome,
  (lookupRawGrp 4 sd9_234_ev).isSome,
  (lookupRawGrp 4 sd9_234_od).isSome,
  (lookupTail spec9.st0 1 17 5 sd9_567).isSome,
  (lookupTail spec9.st0 1 17 6 sd9_567).isSome,
  (lookupTail spec9.st0 1 17 7 sd9_567).isSome
].all id = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem kchk_9_b0 : (checkClassPairOpt spec9 18 18 18 17 17 17 kcs8_v (kLogD_v.getD []) l9_1 l9_2 l9_3 l9_4 l9_5 l9_6 l9_7 0 1 3 1 = true) ∧ (checkClassPairOpt spec9 18 18 18 17 17 17 kcs8_v (kLogD_v.getD []) l9_1 l9_2 l9_3 l9_4 l9_5 l9_6 l9_7 2 1 5 1 = true) := And.intro (by decide +kernel) ((by decide +kernel))
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem kchk_9_b1 : (checkClassPairOpt spec9 18 18 18 17 17 17 kcs8_v (kLogD_v.getD []) l9_1 l9_2 l9_3 l9_4 l9_5 l9_6 l9_7 1 1 4 1 = true) := (by decide +kernel)
noncomputable def k_chk_9_g0 : PLift (checkClassPairOpt spec9 18 18 18 17 17 17 kcs8_v (kLogD_v.getD []) l9_1 l9_2 l9_3 l9_4 l9_5 l9_6 l9_7 0 1 3 1 = true) := ⟨kchk_9_b0.1⟩
noncomputable def k_chk_9_g2 : PLift (checkClassPairOpt spec9 18 18 18 17 17 17 kcs8_v (kLogD_v.getD []) l9_1 l9_2 l9_3 l9_4 l9_5 l9_6 l9_7 2 1 5 1 = true) := ⟨kchk_9_b0.2⟩
noncomputable def k_chk_9_g1 : PLift (checkClassPairOpt spec9 18 18 18 17 17 17 kcs8_v (kLogD_v.getD []) l9_1 l9_2 l9_3 l9_4 l9_5 l9_6 l9_7 1 1 4 1 = true) := ⟨kchk_9_b1⟩

end
end Certs
end EvenEightA524
