import Conjectures.Cuts.Task8a134f5e610b68feac708f69.OddComposite.Mod51A

/- Adapted from Conjectures.Cuts.Taska524b481c147274b52d61807.Mod51B2 at b186280b594b8ecd8cf3f6fef9c0bc8f083f3490, Apache-2.0. Relocated module and names. -/

noncomputable section
namespace EvenEightA524
namespace Certs
noncomputable section
open HistSieve RowSieve FastUnpack PowerEngine Stream EvenEightA524Rows Comp CompSlice
private abbrev L3 := List (List (List Nat))

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem kchk_51_2_b0 : (checkClassPairOpt spec51 19 20 20 20 20 20 kcs16_v (kLogD_v.getD []) l51_1 l51_2 l51_3 l51_4 l51_5 l51_6 l51_7 8 2 24 2 = true) ∧ (checkClassPairOpt spec51 19 20 20 20 20 20 kcs16_v (kLogD_v.getD []) l51_1 l51_2 l51_3 l51_4 l51_5 l51_6 l51_7 12 2 28 2 = true) := And.intro (by decide +kernel) ((by decide +kernel))
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem kchk_51_2_b1 : (checkClassPairOpt spec51 19 20 20 20 20 20 kcs16_v (kLogD_v.getD []) l51_1 l51_2 l51_3 l51_4 l51_5 l51_6 l51_7 10 2 26 2 = true) ∧ (checkClassPairOpt spec51 19 20 20 20 20 20 kcs16_v (kLogD_v.getD []) l51_1 l51_2 l51_3 l51_4 l51_5 l51_6 l51_7 14 2 30 2 = true) := And.intro (by decide +kernel) ((by decide +kernel))
noncomputable def k_chk_51_g4 : PLift (checkClassPairOpt spec51 19 20 20 20 20 20 kcs16_v (kLogD_v.getD []) l51_1 l51_2 l51_3 l51_4 l51_5 l51_6 l51_7 8 2 24 2 = true) := ⟨kchk_51_2_b0.1⟩
noncomputable def k_chk_51_g6 : PLift (checkClassPairOpt spec51 19 20 20 20 20 20 kcs16_v (kLogD_v.getD []) l51_1 l51_2 l51_3 l51_4 l51_5 l51_6 l51_7 12 2 28 2 = true) := ⟨kchk_51_2_b0.2⟩
noncomputable def k_chk_51_g5 : PLift (checkClassPairOpt spec51 19 20 20 20 20 20 kcs16_v (kLogD_v.getD []) l51_1 l51_2 l51_3 l51_4 l51_5 l51_6 l51_7 10 2 26 2 = true) := ⟨kchk_51_2_b1.1⟩
noncomputable def k_chk_51_g7 : PLift (checkClassPairOpt spec51 19 20 20 20 20 20 kcs16_v (kLogD_v.getD []) l51_1 l51_2 l51_3 l51_4 l51_5 l51_6 l51_7 14 2 30 2 = true) := ⟨kchk_51_2_b1.2⟩

end
end Certs
end EvenEightA524
