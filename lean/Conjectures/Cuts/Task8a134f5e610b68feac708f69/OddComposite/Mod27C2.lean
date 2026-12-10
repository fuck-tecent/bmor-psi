import Conjectures.Cuts.Task8a134f5e610b68feac708f69.OddComposite.Mod27A

/- Adapted from Conjectures.Cuts.Taska524b481c147274b52d61807.Mod27C2 at b186280b594b8ecd8cf3f6fef9c0bc8f083f3490, Apache-2.0. Relocated module and names. -/

noncomputable section
namespace EvenEightA524
namespace Certs
noncomputable section
open HistSieve RowSieve FastUnpack PowerEngine Stream EvenEightA524Rows Comp CompSlice
private abbrev L3 := List (List (List Nat))

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem kchk_27_2_b0 : (checkClassPairOpt spec27 19 19 20 18 18 18 kcs16_v (kLogD_v.getD []) l27_1 l27_2 l27_3 l27_4 l27_5 l27_6 l27_7 4 2 13 2 = true) := (by decide +kernel)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem kchk_27_2_b1 : (checkClassPairOpt spec27 19 19 20 18 18 18 kcs16_v (kLogD_v.getD []) l27_1 l27_2 l27_3 l27_4 l27_5 l27_6 l27_7 6 2 15 2 = true) := (by decide +kernel)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem kchk_27_2_b2 : (checkClassPairOpt spec27 19 19 20 18 18 18 kcs16_v (kLogD_v.getD []) l27_1 l27_2 l27_3 l27_4 l27_5 l27_6 l27_7 8 1 17 1 = true) := (by decide +kernel)
noncomputable def k_chk_27_g2 : PLift (checkClassPairOpt spec27 19 19 20 18 18 18 kcs16_v (kLogD_v.getD []) l27_1 l27_2 l27_3 l27_4 l27_5 l27_6 l27_7 4 2 13 2 = true) := ⟨kchk_27_2_b0⟩
noncomputable def k_chk_27_g3 : PLift (checkClassPairOpt spec27 19 19 20 18 18 18 kcs16_v (kLogD_v.getD []) l27_1 l27_2 l27_3 l27_4 l27_5 l27_6 l27_7 6 2 15 2 = true) := ⟨kchk_27_2_b1⟩
noncomputable def k_chk_27_g4 : PLift (checkClassPairOpt spec27 19 19 20 18 18 18 kcs16_v (kLogD_v.getD []) l27_1 l27_2 l27_3 l27_4 l27_5 l27_6 l27_7 8 1 17 1 = true) := ⟨kchk_27_2_b2⟩

end
end Certs
end EvenEightA524
