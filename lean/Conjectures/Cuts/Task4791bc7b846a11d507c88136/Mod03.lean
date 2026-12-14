import Conjectures.Cuts.Task4791bc7b846a11d507c88136.BaseCDModAPI
import Conjectures.Cuts.Task4791bc7b846a11d507c88136.Orb21
import Conjectures.Cuts.Task4791bc7b846a11d507c88136.Orb22
import Conjectures.Cuts.Task4791bc7b846a11d507c88136.Orb23
import Conjectures.Cuts.Task4791bc7b846a11d507c88136.Orb58
import Conjectures.Cuts.Task4791bc7b846a11d507c88136.Orb24
import Conjectures.Cuts.Task4791bc7b846a11d507c88136.Orb28
import Conjectures.Cuts.Task4791bc7b846a11d507c88136.Orb56
import Conjectures.Cuts.Task4791bc7b846a11d507c88136.Orb29
import Conjectures.Cuts.Task4791bc7b846a11d507c88136.Orb30
import Conjectures.Cuts.Task4791bc7b846a11d507c88136.Orb36
import Conjectures.Cuts.Task4791bc7b846a11d507c88136.Orb40
import Conjectures.Cuts.Task4791bc7b846a11d507c88136.Orb54
import Conjectures.Cuts.Task4791bc7b846a11d507c88136.Tables1

namespace Task4791Bundle
open Task4791Tiers Task4791Bridge Task4791Tables
noncomputable def items65 : List (DirectOrbit 3 × (ℕ → List ℤ × Bool)) :=
    [ (dirOrb_3_5_0, pickDirectFn 5 ind_5_0 rowsL4 mapL4),
      (dirOrb_3_5_1, pickDirectFn 5 ind_5_1 rowsL2 mapL2),
      (dirOrb_3_13_0, pickDirectFn 13 ind_13_0 rowsL12 mapL12),
      (dirOrb_3_13_1, pickDirectFn 13 ind_13_1 rowsL6 mapL6),
      (dirOrb_3_13_2, pickDirectFn 13 ind_13_2 rowsL4 mapL4),
      (dirOrb_3_13_3, pickDirectFn 13 ind_13_3 rowsL3 mapL3),
      (dirOrb_3_13_4, pickDirectFn 13 ind_13_4 rowsL2 mapL2),
      (dirOrb_3_65_0, pickDirectFn 65 ind_65_0 rowsL12 mapL12),
      (dirOrb_3_65_1, pickDirectFn 65 ind_65_1 rowsL12 mapL12),
      (dirOrb_3_65_2, pickDirectFn 65 ind_65_2 rowsL4 mapL4),
      (dirOrb_3_65_3, pickDirectFn 65 ind_65_3 rowsL12 mapL12),
      (dirOrb_3_65_4, pickDirectFn 65 ind_65_4 rowsL4 mapL4),
      (dirOrb_3_65_5, pickDirectFn 65 ind_65_5 rowsL12 mapL12),
      (dirOrb_3_65_6, pickDirectFn 65 ind_65_6 rowsL4 mapL4),
      (dirOrb_3_65_7, pickDirectFn 65 ind_65_7 rowsL12 mapL12),
      (dirOrb_3_65_8, pickDirectFn 65 ind_65_8 rowsL6 mapL6),
      (dirOrb_3_65_9, pickDirectFn 65 ind_65_9 rowsL4 mapL4),
      (dirOrb_3_65_10, pickDirectFn 65 ind_65_10 rowsL6 mapL6),
      (dirOrb_3_65_11, pickDirectFn 65 ind_65_11 rowsL2 mapL2) ]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem dir65_0 : directModRawOKL 3 152840 65 (twValOf 3) (primResValOf 3) (biasValOf 3)
    (items65.map fun it => (it.1.quads, it.2)) [1, 2, 3, 4, 6, 7, 8, 9] = true := by decide +kernel
end Task4791Bundle
