import Conjectures.Cuts.Task4791bc7b846a11d507c88136.Mod04

namespace Task4791Bundle
open Task4791Tiers Task4791Bridge Task4791Tables
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem dir69_3 : directModRawOKL 3 154722 69 (twValOf 3) (primResValOf 3) (biasValOf 3)
    (items69.map fun it => (it.1.quads, it.2)) [29, 31, 32, 34, 35, 37] = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem dir69_4 : directModRawOKL 3 154722 69 (twValOf 3) (primResValOf 3) (biasValOf 3)
    (items69.map fun it => (it.1.quads, it.2)) [38, 40, 41, 43, 44, 47] = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem dir69_5 : directModRawOKL 3 154722 69 (twValOf 3) (primResValOf 3) (biasValOf 3)
    (items69.map fun it => (it.1.quads, it.2)) [49, 50, 52, 53, 55, 56] = true := by decide +kernel
end Task4791Bundle
