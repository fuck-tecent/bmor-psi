import Conjectures.Cuts.Task3b988bfb9a3e2806b0548bb9.A524.Mod27A

noncomputable section
namespace A524
namespace Certs
noncomputable section
open HistSieve RowSieve FastUnpack PowerEngine Stream A524Rows Comp CompSlice
private abbrev L3 := List (List (List Nat))

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem kchk_27_1_b0 : (checkClassPairOpt spec27 19 19 20 18 18 18 kcs16_v (kLogD_v.getD []) l27_1 l27_2 l27_3 l27_4 l27_5 l27_6 l27_7 0 2 9 2 = true) := (by decide +kernel)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem kchk_27_1_b1 : (checkClassPairOpt spec27 19 19 20 18 18 18 kcs16_v (kLogD_v.getD []) l27_1 l27_2 l27_3 l27_4 l27_5 l27_6 l27_7 2 2 11 2 = true) := (by decide +kernel)
noncomputable def k_chk_27_g0 : PLift (checkClassPairOpt spec27 19 19 20 18 18 18 kcs16_v (kLogD_v.getD []) l27_1 l27_2 l27_3 l27_4 l27_5 l27_6 l27_7 0 2 9 2 = true) := ⟨kchk_27_1_b0⟩
noncomputable def k_chk_27_g1 : PLift (checkClassPairOpt spec27 19 19 20 18 18 18 kcs16_v (kLogD_v.getD []) l27_1 l27_2 l27_3 l27_4 l27_5 l27_6 l27_7 2 2 11 2 = true) := ⟨kchk_27_1_b1⟩

end
end Certs
end A524
