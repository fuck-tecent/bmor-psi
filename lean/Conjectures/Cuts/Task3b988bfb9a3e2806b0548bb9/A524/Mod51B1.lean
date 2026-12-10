import Conjectures.Cuts.Task3b988bfb9a3e2806b0548bb9.A524.Mod51A

noncomputable section
namespace A524
namespace Certs
noncomputable section
open HistSieve RowSieve FastUnpack PowerEngine Stream A524Rows Comp CompSlice
private abbrev L3 := List (List (List Nat))

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem kchk_51_1_b0 : (checkClassPairOpt spec51 19 20 20 20 20 20 kcs16_v (kLogD_v.getD []) l51_1 l51_2 l51_3 l51_4 l51_5 l51_6 l51_7 0 2 16 2 = true) ∧ (checkClassPairOpt spec51 19 20 20 20 20 20 kcs16_v (kLogD_v.getD []) l51_1 l51_2 l51_3 l51_4 l51_5 l51_6 l51_7 4 2 20 2 = true) := And.intro (by decide +kernel) ((by decide +kernel))
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem kchk_51_1_b1 : (checkClassPairOpt spec51 19 20 20 20 20 20 kcs16_v (kLogD_v.getD []) l51_1 l51_2 l51_3 l51_4 l51_5 l51_6 l51_7 2 2 18 2 = true) ∧ (checkClassPairOpt spec51 19 20 20 20 20 20 kcs16_v (kLogD_v.getD []) l51_1 l51_2 l51_3 l51_4 l51_5 l51_6 l51_7 6 2 22 2 = true) := And.intro (by decide +kernel) ((by decide +kernel))
noncomputable def k_chk_51_g0 : PLift (checkClassPairOpt spec51 19 20 20 20 20 20 kcs16_v (kLogD_v.getD []) l51_1 l51_2 l51_3 l51_4 l51_5 l51_6 l51_7 0 2 16 2 = true) := ⟨kchk_51_1_b0.1⟩
noncomputable def k_chk_51_g2 : PLift (checkClassPairOpt spec51 19 20 20 20 20 20 kcs16_v (kLogD_v.getD []) l51_1 l51_2 l51_3 l51_4 l51_5 l51_6 l51_7 4 2 20 2 = true) := ⟨kchk_51_1_b0.2⟩
noncomputable def k_chk_51_g1 : PLift (checkClassPairOpt spec51 19 20 20 20 20 20 kcs16_v (kLogD_v.getD []) l51_1 l51_2 l51_3 l51_4 l51_5 l51_6 l51_7 2 2 18 2 = true) := ⟨kchk_51_1_b1.1⟩
noncomputable def k_chk_51_g3 : PLift (checkClassPairOpt spec51 19 20 20 20 20 20 kcs16_v (kLogD_v.getD []) l51_1 l51_2 l51_3 l51_4 l51_5 l51_6 l51_7 6 2 22 2 = true) := ⟨kchk_51_1_b1.2⟩

end
end Certs
end A524
