import Conjectures.Cuts.Task4791bc7b846a11d507c88136.Mod03
import Conjectures.Cuts.Task4791bc7b846a11d507c88136.BaseCDModAPI
import Conjectures.Cuts.Task4791bc7b846a11d507c88136.Orb23
import Conjectures.Cuts.Task4791bc7b846a11d507c88136.Orb58
import Conjectures.Cuts.Task4791bc7b846a11d507c88136.Orb26
import Conjectures.Cuts.Task4791bc7b846a11d507c88136.Orb27
import Conjectures.Cuts.Task4791bc7b846a11d507c88136.Orb57
import Conjectures.Cuts.Task4791bc7b846a11d507c88136.Orb28
import Conjectures.Cuts.Task4791bc7b846a11d507c88136.Orb56
import Conjectures.Cuts.Task4791bc7b846a11d507c88136.Orb31
import Conjectures.Cuts.Task4791bc7b846a11d507c88136.Orb49
import Conjectures.Cuts.Task4791bc7b846a11d507c88136.Orb32
import Conjectures.Cuts.Task4791bc7b846a11d507c88136.Orb52
import Conjectures.Cuts.Task4791bc7b846a11d507c88136.Orb33
import Conjectures.Cuts.Task4791bc7b846a11d507c88136.Orb34
import Conjectures.Cuts.Task4791bc7b846a11d507c88136.Orb39
import Conjectures.Cuts.Task4791bc7b846a11d507c88136.Orb53
import Conjectures.Cuts.Task4791bc7b846a11d507c88136.Orb46
import Conjectures.Cuts.Task4791bc7b846a11d507c88136.Orb47
import Conjectures.Cuts.Task4791bc7b846a11d507c88136.Tables1

namespace Task4791Bundle
open Task4791Tiers Task4791Bridge Task4791Tables
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem low_35 : LowBandPsiOK 35 :=
  lowBand_of_env (tk := 2) (nCells := 152840) (q := 35) (by decide) (by decide) (by decide) (by decide +kernel)
    [1826488205, 2236723897, 2700212104, 3069680427, 3392726738, 3597142065, 3518306212, 3283695041] (by decide +kernel)
    [ (envOrb_2_5_0, pickEnvFn 5 ind_5_0 mapL4),
      (envOrb_2_5_1, pickEnvFn 5 ind_5_1 mapL2),
      (envOrb_2_7_0, pickEnvFn 7 ind_7_0 mapL6),
      (envOrb_2_7_1, pickEnvFn 7 ind_7_1 mapL3),
      (envOrb_2_7_2, pickEnvFn 7 ind_7_2 mapL2),
      (envOrb_2_35_0, pickEnvFn 35 ind_35_0 mapL12),
      (envOrb_2_35_1, pickEnvFn 35 ind_35_1 mapL12),
      (envOrb_2_35_2, pickEnvFn 35 ind_35_2 mapL4),
      (envOrb_2_35_3, pickEnvFn 35 ind_35_3 mapL6),
      (envOrb_2_35_4, pickEnvFn 35 ind_35_4 mapL6),
      (envOrb_2_35_5, pickEnvFn 35 ind_35_5 mapL2) ]
    (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem low_39 : LowBandPsiOK 39 :=
  lowBand_of_env (tk := 2) (nCells := 154100) (q := 39) (by decide) (by decide) (by decide) (by decide +kernel)
    [1762255863, 2154706854, 2592228777, 2937460866, 3228446947, 3357263757, 3200609006, 2897491700] (by decide +kernel)
    [ (envOrb_2_3_0, pickEnvFn 3 ind_3_0 mapL2),
      (envOrb_2_13_0, pickEnvFn 13 ind_13_0 mapL12),
      (envOrb_2_13_1, pickEnvFn 13 ind_13_1 mapL6),
      (envOrb_2_13_2, pickEnvFn 13 ind_13_2 mapL4),
      (envOrb_2_13_3, pickEnvFn 13 ind_13_3 mapL3),
      (envOrb_2_13_4, pickEnvFn 13 ind_13_4 mapL2),
      (envOrb_2_39_0, pickEnvFn 39 ind_39_0 mapL12),
      (envOrb_2_39_1, pickEnvFn 39 ind_39_1 mapL6),
      (envOrb_2_39_2, pickEnvFn 39 ind_39_2 mapL4),
      (envOrb_2_39_3, pickEnvFn 39 ind_39_3 mapL6),
      (envOrb_2_39_4, pickEnvFn 39 ind_39_4 mapL2) ]
    (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem dir65_4 : directModRawOKL 3 152840 65 (twValOf 3) (primResValOf 3) (biasValOf 3)
    (items65.map fun it => (it.1.quads, it.2)) [44, 46, 47, 48, 49, 51, 53, 54] = true := by decide +kernel
end Task4791Bundle
