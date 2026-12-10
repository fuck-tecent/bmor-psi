import Conjectures.Cuts.Task8a134f5e610b68feac708f69.OddComposite.Mod49B

/- Adapted from Conjectures.Cuts.Taska524b481c147274b52d61807.Mod49D1 at b186280b594b8ecd8cf3f6fef9c0bc8f083f3490, Apache-2.0. Relocated module and names. -/

noncomputable section
namespace EvenEightA524
namespace Certs
noncomputable section
open HistSieve RowSieve FastUnpack PowerEngine Stream EvenEightA524Rows Comp CompSlice
private abbrev L3 := List (List (List Nat))

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem kchk_49_1_b0 : (checkClassPairOpt spec49 20 20 20 20 20 20 kcs16_v (kLogD_v.getD []) l49_1 l49_2 l49_3 l49_4 l49_5 l49_6 l49_7 0 3 21 3 = true) ∧ (checkClassPairOpt spec49 20 20 20 20 20 20 kcs16_v (kLogD_v.getD []) l49_1 l49_2 l49_3 l49_4 l49_5 l49_6 l49_7 6 3 27 3 = true) := And.intro (by decide +kernel) ((by decide +kernel))
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem kchk_49_1_b1 : (checkClassPairOpt spec49 20 20 20 20 20 20 kcs16_v (kLogD_v.getD []) l49_1 l49_2 l49_3 l49_4 l49_5 l49_6 l49_7 3 3 24 3 = true) ∧ (checkClassPairOpt spec49 20 20 20 20 20 20 kcs16_v (kLogD_v.getD []) l49_1 l49_2 l49_3 l49_4 l49_5 l49_6 l49_7 9 3 30 3 = true) := And.intro (by decide +kernel) ((by decide +kernel))
noncomputable def k_chk_49_g0 : PLift (checkClassPairOpt spec49 20 20 20 20 20 20 kcs16_v (kLogD_v.getD []) l49_1 l49_2 l49_3 l49_4 l49_5 l49_6 l49_7 0 3 21 3 = true) := ⟨kchk_49_1_b0.1⟩
noncomputable def k_chk_49_g2 : PLift (checkClassPairOpt spec49 20 20 20 20 20 20 kcs16_v (kLogD_v.getD []) l49_1 l49_2 l49_3 l49_4 l49_5 l49_6 l49_7 6 3 27 3 = true) := ⟨kchk_49_1_b0.2⟩
noncomputable def k_chk_49_g1 : PLift (checkClassPairOpt spec49 20 20 20 20 20 20 kcs16_v (kLogD_v.getD []) l49_1 l49_2 l49_3 l49_4 l49_5 l49_6 l49_7 3 3 24 3 = true) := ⟨kchk_49_1_b1.1⟩
noncomputable def k_chk_49_g3 : PLift (checkClassPairOpt spec49 20 20 20 20 20 20 kcs16_v (kLogD_v.getD []) l49_1 l49_2 l49_3 l49_4 l49_5 l49_6 l49_7 9 3 30 3 = true) := ⟨kchk_49_1_b1.2⟩

end
end Certs
end EvenEightA524
