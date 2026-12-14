import Conjectures.Cuts.Task4791bc7b846a11d507c88136.BaseCDModAPI
import Conjectures.Cuts.Task4791bc7b846a11d507c88136.Orb31
import Conjectures.Cuts.Task4791bc7b846a11d507c88136.Orb49
import Conjectures.Cuts.Task4791bc7b846a11d507c88136.Orb38
import Conjectures.Cuts.Task4791bc7b846a11d507c88136.Orb50
import Conjectures.Cuts.Task4791bc7b846a11d507c88136.Orb39
import Conjectures.Cuts.Task4791bc7b846a11d507c88136.Orb53
import Conjectures.Cuts.Task4791bc7b846a11d507c88136.Tables1

namespace Task4791Bundle
open Task4791Tiers Task4791Bridge Task4791Tables
noncomputable def items9 : List (DirectOrbit 0 × (ℕ → List ℤ × Bool)) :=
    [ (dirOrb_0_3_0, pickDirectFn 3 ind_3_0 rowsL2 mapL2),
      (dirOrb_0_9_0, pickDirectFn 9 ind_9_0 rowsL6 mapL6),
      (dirOrb_0_9_1, pickDirectFn 9 ind_9_1 rowsL3 mapL3) ]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem dir9_0 : directModRawOKL 0 633318 9 (twValOf 0) (primResValOf 0) (biasValOf 0)
    (items9.map fun it => (it.1.quads, it.2)) [1, 2] = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem dir9_1 : directModRawOKL 0 633318 9 (twValOf 0) (primResValOf 0) (biasValOf 0)
    (items9.map fun it => (it.1.quads, it.2)) [4, 5] = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem dir9_2 : directModRawOKL 0 633318 9 (twValOf 0) (primResValOf 0) (biasValOf 0)
    (items9.map fun it => (it.1.quads, it.2)) [7, 8] = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem low_9 : LowBandPsiOK 9 :=
  lowBand_of_direct (tk := 0) (nCells := 633318) (q := 9) (by decide) (by decide) (by decide) (by decide +kernel)
    items9 (by decide +kernel)
    (directModRawOK_of_L (directModRawOKL_append (directModRawOKL_append dir9_0 dir9_1) dir9_2) (by decide +kernel))
end Task4791Bundle
