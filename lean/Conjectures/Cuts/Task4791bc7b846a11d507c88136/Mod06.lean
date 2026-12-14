import Conjectures.Cuts.Task4791bc7b846a11d507c88136.Mod03
import Conjectures.Cuts.Task4791bc7b846a11d507c88136.BaseCDModAPI
import Conjectures.Cuts.Task4791bc7b846a11d507c88136.Orb07
import Conjectures.Cuts.Task4791bc7b846a11d507c88136.Orb08
import Conjectures.Cuts.Task4791bc7b846a11d507c88136.Orb21
import Conjectures.Cuts.Task4791bc7b846a11d507c88136.Orb22
import Conjectures.Cuts.Task4791bc7b846a11d507c88136.Orb25
import Conjectures.Cuts.Task4791bc7b846a11d507c88136.Orb26
import Conjectures.Cuts.Task4791bc7b846a11d507c88136.Orb39
import Conjectures.Cuts.Task4791bc7b846a11d507c88136.Orb53
import Conjectures.Cuts.Task4791bc7b846a11d507c88136.Orb42
import Conjectures.Cuts.Task4791bc7b846a11d507c88136.Orb43
import Conjectures.Cuts.Task4791bc7b846a11d507c88136.Orb44
import Conjectures.Cuts.Task4791bc7b846a11d507c88136.Tables1

namespace Task4791Bundle
open Task4791Tiers Task4791Bridge Task4791Tables
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem low_27 : LowBandPsiOK 27 :=
  lowBand_of_env (tk := 1) (nCells := 311893) (q := 27) (by decide) (by decide) (by decide) (by decide +kernel)
    [4736128989, 5796901308, 7103750989, 8337154919, 9687257199, 11078789456, 12227677782, 13501150648] (by decide +kernel)
    [ (envOrb_1_3_0, pickEnvFn 3 ind_3_0 mapL2),
      (envOrb_1_9_0, pickEnvFn 9 ind_9_0 mapL6),
      (envOrb_1_9_1, pickEnvFn 9 ind_9_1 mapL3),
      (envOrb_1_27_0, pickEnvFn 27 ind_27_0 mapL18),
      (envOrb_1_27_1, pickEnvFn 27 ind_27_1 mapL9) ]
    (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem low_33 : LowBandPsiOK 33 :=
  lowBand_of_env (tk := 1) (nCells := 308200) (q := 33) (by decide) (by decide) (by decide) (by decide +kernel)
    [6704685613, 8162192050, 9943218812, 11702005211, 13671403874, 15825110132, 17824572722, 20078029325] (by decide +kernel)
    [ (envOrb_1_3_0, pickEnvFn 3 ind_3_0 mapL2),
      (envOrb_1_11_0, pickEnvFn 11 ind_11_0 mapL10),
      (envOrb_1_11_1, pickEnvFn 11 ind_11_1 mapL5),
      (envOrb_1_11_2, pickEnvFn 11 ind_11_2 mapL2),
      (envOrb_1_33_0, pickEnvFn 33 ind_33_0 mapL10),
      (envOrb_1_33_1, pickEnvFn 33 ind_33_1 mapL10),
      (envOrb_1_33_2, pickEnvFn 33 ind_33_2 mapL2) ]
    (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem dir65_2 : directModRawOKL 3 152840 65 (twValOf 3) (primResValOf 3) (biasValOf 3)
    (items65.map fun it => (it.1.quads, it.2)) [22, 23, 24, 27, 28, 29, 31, 32] = true := by decide +kernel
end Task4791Bundle
