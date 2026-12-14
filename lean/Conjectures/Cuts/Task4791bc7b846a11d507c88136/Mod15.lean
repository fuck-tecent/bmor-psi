import Conjectures.Cuts.Task4791bc7b846a11d507c88136.BaseCDModAPI
import Conjectures.Cuts.Task4791bc7b846a11d507c88136.Orb15
import Conjectures.Cuts.Task4791bc7b846a11d507c88136.Orb16
import Conjectures.Cuts.Task4791bc7b846a11d507c88136.Orb23
import Conjectures.Cuts.Task4791bc7b846a11d507c88136.Orb58
import Conjectures.Cuts.Task4791bc7b846a11d507c88136.Orb24
import Conjectures.Cuts.Task4791bc7b846a11d507c88136.Orb26
import Conjectures.Cuts.Task4791bc7b846a11d507c88136.Orb27
import Conjectures.Cuts.Task4791bc7b846a11d507c88136.Orb57
import Conjectures.Cuts.Task4791bc7b846a11d507c88136.Orb34
import Conjectures.Cuts.Task4791bc7b846a11d507c88136.Orb35
import Conjectures.Cuts.Task4791bc7b846a11d507c88136.Orb37
import Conjectures.Cuts.Task4791bc7b846a11d507c88136.Orb51
import Conjectures.Cuts.Task4791bc7b846a11d507c88136.Orb38
import Conjectures.Cuts.Task4791bc7b846a11d507c88136.Orb50
import Conjectures.Cuts.Task4791bc7b846a11d507c88136.Orb40
import Conjectures.Cuts.Task4791bc7b846a11d507c88136.Orb54
import Conjectures.Cuts.Task4791bc7b846a11d507c88136.Orb41
import Conjectures.Cuts.Task4791bc7b846a11d507c88136.Orb55
import Conjectures.Cuts.Task4791bc7b846a11d507c88136.Orb44
import Conjectures.Cuts.Task4791bc7b846a11d507c88136.Orb45
import Conjectures.Cuts.Task4791bc7b846a11d507c88136.Orb46
import Conjectures.Cuts.Task4791bc7b846a11d507c88136.Orb47
import Conjectures.Cuts.Task4791bc7b846a11d507c88136.Tables1

namespace Task4791Bundle
open Task4791Tiers Task4791Bridge Task4791Tables
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem low_95 : LowBandPsiOK 95 :=
  lowBand_of_env (tk := 3) (nCells := 152840) (q := 95) (by decide) (by decide) (by decide) (by decide +kernel)
    [6513825228, 7843568217, 9428176430, 11039746705, 12811175667, 14750646671, 16615790608, 18626305369] (by decide +kernel)
    [ (envOrb_3_5_0, pickEnvFn 5 ind_5_0 mapL4),
      (envOrb_3_5_1, pickEnvFn 5 ind_5_1 mapL2),
      (envOrb_3_19_0, pickEnvFn 19 ind_19_0 mapL18),
      (envOrb_3_19_1, pickEnvFn 19 ind_19_1 mapL9),
      (envOrb_3_19_2, pickEnvFn 19 ind_19_2 mapL6),
      (envOrb_3_19_3, pickEnvFn 19 ind_19_3 mapL3),
      (envOrb_3_19_4, pickEnvFn 19 ind_19_4 mapL2),
      (envOrb_3_95_0, pickEnvFn 95 ind_95_0 mapL36),
      (envOrb_3_95_1, pickEnvFn 95 ind_95_1 mapL36),
      (envOrb_3_95_2, pickEnvFn 95 ind_95_2 mapL12),
      (envOrb_3_95_3, pickEnvFn 95 ind_95_3 mapL12),
      (envOrb_3_95_4, pickEnvFn 95 ind_95_4 mapL4),
      (envOrb_3_95_5, pickEnvFn 95 ind_95_5 mapL18),
      (envOrb_3_95_6, pickEnvFn 95 ind_95_6 mapL18),
      (envOrb_3_95_7, pickEnvFn 95 ind_95_7 mapL6),
      (envOrb_3_95_8, pickEnvFn 95 ind_95_8 mapL6),
      (envOrb_3_95_9, pickEnvFn 95 ind_95_9 mapL2) ]
    (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem low_99 : LowBandPsiOK 99 :=
  lowBand_of_env (tk := 3) (nCells := 152840) (q := 99) (by decide) (by decide) (by decide) (by decide +kernel)
    [3737572358, 4541562872, 5491349135, 6401040253, 7352105488, 8290507689, 9056134232, 9799328899] (by decide +kernel)
    [ (envOrb_3_3_0, pickEnvFn 3 ind_3_0 mapL2),
      (envOrb_3_9_0, pickEnvFn 9 ind_9_0 mapL6),
      (envOrb_3_9_1, pickEnvFn 9 ind_9_1 mapL3),
      (envOrb_3_11_0, pickEnvFn 11 ind_11_0 mapL10),
      (envOrb_3_11_1, pickEnvFn 11 ind_11_1 mapL5),
      (envOrb_3_11_2, pickEnvFn 11 ind_11_2 mapL2),
      (envOrb_3_33_0, pickEnvFn 33 ind_33_0 mapL10),
      (envOrb_3_33_1, pickEnvFn 33 ind_33_1 mapL10),
      (envOrb_3_33_2, pickEnvFn 33 ind_33_2 mapL2),
      (envOrb_3_99_0, pickEnvFn 99 ind_99_0 mapL30),
      (envOrb_3_99_1, pickEnvFn 99 ind_99_1 mapL30),
      (envOrb_3_99_2, pickEnvFn 99 ind_99_2 mapL6),
      (envOrb_3_99_3, pickEnvFn 99 ind_99_3 mapL30),
      (envOrb_3_99_4, pickEnvFn 99 ind_99_4 mapL15),
      (envOrb_3_99_5, pickEnvFn 99 ind_99_5 mapL6) ]
    (by decide +kernel)
end Task4791Bundle
