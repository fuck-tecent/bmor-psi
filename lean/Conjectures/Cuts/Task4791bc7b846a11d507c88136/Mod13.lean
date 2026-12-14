import Conjectures.Cuts.Task4791bc7b846a11d507c88136.Mod04
import Conjectures.Cuts.Task4791bc7b846a11d507c88136.Mod12

namespace Task4791Bundle
open Task4791Tiers Task4791Bridge Task4791Tables
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem dir69_6 : directModRawOKL 3 154722 69 (twValOf 3) (primResValOf 3) (biasValOf 3)
    (items69.map fun it => (it.1.quads, it.2)) [58, 59, 61, 62, 64, 65] = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem dir69_7 : directModRawOKL 3 154722 69 (twValOf 3) (primResValOf 3) (biasValOf 3)
    (items69.map fun it => (it.1.quads, it.2)) [67, 68] = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem low_69 : LowBandPsiOK 69 :=
  lowBand_of_direct (tk := 3) (nCells := 154722) (q := 69) (by decide) (by decide) (by decide) (by decide +kernel)
    items69 (by decide +kernel)
    (directModRawOK_of_L (directModRawOKL_append (directModRawOKL_append (directModRawOKL_append (directModRawOKL_append (directModRawOKL_append (directModRawOKL_append (directModRawOKL_append dir69_0 dir69_1) dir69_2) dir69_3) dir69_4) dir69_5) dir69_6) dir69_7) (by decide +kernel))
end Task4791Bundle
