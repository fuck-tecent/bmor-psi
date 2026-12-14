import Conjectures.Cuts.Task4791bc7b846a11d507c88136.BaseCDModAPI
import Conjectures.Cuts.Task4791bc7b846a11d507c88136.Orb40
import Conjectures.Cuts.Task4791bc7b846a11d507c88136.Orb54
import Conjectures.Cuts.Task4791bc7b846a11d507c88136.Orb41
import Conjectures.Cuts.Task4791bc7b846a11d507c88136.Orb55
import Conjectures.Cuts.Task4791bc7b846a11d507c88136.Orb44
import Conjectures.Cuts.Task4791bc7b846a11d507c88136.Orb45
import Conjectures.Cuts.Task4791bc7b846a11d507c88136.Orb46
import Conjectures.Cuts.Task4791bc7b846a11d507c88136.Orb48
import Conjectures.Cuts.Task4791bc7b846a11d507c88136.Tables1

namespace Task4791Bundle
open Task4791Tiers Task4791Bridge Task4791Tables
noncomputable def items21 : List (DirectOrbit 1 × (ℕ → List ℤ × Bool)) :=
    [ (dirOrb_1_3_0, pickDirectFn 3 ind_3_0 rowsL2 mapL2),
      (dirOrb_1_7_0, pickDirectFn 7 ind_7_0 rowsL6 mapL6),
      (dirOrb_1_7_1, pickDirectFn 7 ind_7_1 rowsL3 mapL3),
      (dirOrb_1_7_2, pickDirectFn 7 ind_7_2 rowsL2 mapL2),
      (dirOrb_1_21_0, pickDirectFn 21 ind_21_0 rowsL6 mapL6),
      (dirOrb_1_21_1, pickDirectFn 21 ind_21_1 rowsL6 mapL6),
      (dirOrb_1_21_2, pickDirectFn 21 ind_21_2 rowsL2 mapL2) ]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem dir21_0 : directModRawOKL 1 309443 21 (twValOf 1) (primResValOf 1) (biasValOf 1)
    (items21.map fun it => (it.1.quads, it.2)) [1, 2] = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem dir21_1 : directModRawOKL 1 309443 21 (twValOf 1) (primResValOf 1) (biasValOf 1)
    (items21.map fun it => (it.1.quads, it.2)) [4, 5] = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem dir21_2 : directModRawOKL 1 309443 21 (twValOf 1) (primResValOf 1) (biasValOf 1)
    (items21.map fun it => (it.1.quads, it.2)) [8, 10] = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem dir21_3 : directModRawOKL 1 309443 21 (twValOf 1) (primResValOf 1) (biasValOf 1)
    (items21.map fun it => (it.1.quads, it.2)) [11, 13] = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem dir21_4 : directModRawOKL 1 309443 21 (twValOf 1) (primResValOf 1) (biasValOf 1)
    (items21.map fun it => (it.1.quads, it.2)) [16, 17] = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem dir21_5 : directModRawOKL 1 309443 21 (twValOf 1) (primResValOf 1) (biasValOf 1)
    (items21.map fun it => (it.1.quads, it.2)) [19, 20] = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem low_21 : LowBandPsiOK 21 :=
  lowBand_of_direct (tk := 1) (nCells := 309443) (q := 21) (by decide) (by decide) (by decide) (by decide +kernel)
    items21 (by decide +kernel)
    (directModRawOK_of_L (directModRawOKL_append (directModRawOKL_append (directModRawOKL_append (directModRawOKL_append (directModRawOKL_append dir21_0 dir21_1) dir21_2) dir21_3) dir21_4) dir21_5) (by decide +kernel))
end Task4791Bundle
