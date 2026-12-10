import Conjectures.Cuts.Task3b988bfb9a3e2806b0548bb9.A524.Mod49B

noncomputable section
namespace A524
namespace Certs
noncomputable section
open HistSieve RowSieve FastUnpack PowerEngine Stream A524Rows Comp CompSlice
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
end A524
