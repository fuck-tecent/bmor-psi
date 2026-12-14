import Conjectures.Cuts.Task4791bc7b846a11d507c88136.Mod03
import Conjectures.Cuts.Task4791bc7b846a11d507c88136.BaseCDModAPI
import Conjectures.Cuts.Task4791bc7b846a11d507c88136.Orb03
import Conjectures.Cuts.Task4791bc7b846a11d507c88136.Orb04
import Conjectures.Cuts.Task4791bc7b846a11d507c88136.Orb23
import Conjectures.Cuts.Task4791bc7b846a11d507c88136.Orb58
import Conjectures.Cuts.Task4791bc7b846a11d507c88136.Orb24
import Conjectures.Cuts.Task4791bc7b846a11d507c88136.Orb27
import Conjectures.Cuts.Task4791bc7b846a11d507c88136.Orb57
import Conjectures.Cuts.Task4791bc7b846a11d507c88136.Orb28
import Conjectures.Cuts.Task4791bc7b846a11d507c88136.Orb56
import Conjectures.Cuts.Task4791bc7b846a11d507c88136.Orb29
import Conjectures.Cuts.Task4791bc7b846a11d507c88136.Orb30
import Conjectures.Cuts.Task4791bc7b846a11d507c88136.Orb39
import Conjectures.Cuts.Task4791bc7b846a11d507c88136.Orb53
import Conjectures.Cuts.Task4791bc7b846a11d507c88136.Orb42
import Conjectures.Cuts.Task4791bc7b846a11d507c88136.Orb43
import Conjectures.Cuts.Task4791bc7b846a11d507c88136.Orb44
import Conjectures.Cuts.Task4791bc7b846a11d507c88136.Orb45
import Conjectures.Cuts.Task4791bc7b846a11d507c88136.Orb47
import Conjectures.Cuts.Task4791bc7b846a11d507c88136.Orb48
import Conjectures.Cuts.Task4791bc7b846a11d507c88136.Tables1

namespace Task4791Bundle
open Task4791Tiers Task4791Bridge Task4791Tables
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem low_45 : LowBandPsiOK 45 :=
  lowBand_of_env (tk := 1) (nCells := 306946) (q := 45) (by decide) (by decide) (by decide) (by decide +kernel)
    [8166306628, 10021668482, 12303485771, 14601971222, 17188298499, 20033355368, 22716711863, 25785016327] (by decide +kernel)
    [ (envOrb_1_3_0, pickEnvFn 3 ind_3_0 mapL2),
      (envOrb_1_5_0, pickEnvFn 5 ind_5_0 mapL4),
      (envOrb_1_5_1, pickEnvFn 5 ind_5_1 mapL2),
      (envOrb_1_9_0, pickEnvFn 9 ind_9_0 mapL6),
      (envOrb_1_9_1, pickEnvFn 9 ind_9_1 mapL3),
      (envOrb_1_15_0, pickEnvFn 15 ind_15_0 mapL4),
      (envOrb_1_15_1, pickEnvFn 15 ind_15_1 mapL2),
      (envOrb_1_45_0, pickEnvFn 45 ind_45_0 mapL12),
      (envOrb_1_45_1, pickEnvFn 45 ind_45_1 mapL6),
      (envOrb_1_45_2, pickEnvFn 45 ind_45_2 mapL12),
      (envOrb_1_45_3, pickEnvFn 45 ind_45_3 mapL6) ]
    (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem low_75 : LowBandPsiOK 75 :=
  lowBand_of_env (tk := 1) (nCells := 305679) (q := 75) (by decide) (by decide) (by decide) (by decide +kernel)
    [19800355984, 23955849027, 29065489271, 34451865964, 40637242049, 47762765531, 55031891157, 63411966369] (by decide +kernel)
    [ (envOrb_1_3_0, pickEnvFn 3 ind_3_0 mapL2),
      (envOrb_1_5_0, pickEnvFn 5 ind_5_0 mapL4),
      (envOrb_1_5_1, pickEnvFn 5 ind_5_1 mapL2),
      (envOrb_1_15_0, pickEnvFn 15 ind_15_0 mapL4),
      (envOrb_1_15_1, pickEnvFn 15 ind_15_1 mapL2),
      (envOrb_1_25_0, pickEnvFn 25 ind_25_0 mapL20),
      (envOrb_1_25_1, pickEnvFn 25 ind_25_1 mapL10),
      (envOrb_1_25_2, pickEnvFn 25 ind_25_2 mapL5),
      (envOrb_1_75_0, pickEnvFn 75 ind_75_0 mapL20),
      (envOrb_1_75_1, pickEnvFn 75 ind_75_1 mapL10),
      (envOrb_1_75_2, pickEnvFn 75 ind_75_2 mapL10) ]
    (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem dir65_3 : directModRawOKL 3 152840 65 (twValOf 3) (primResValOf 3) (biasValOf 3)
    (items65.map fun it => (it.1.quads, it.2)) [33, 34, 36, 37, 38, 41, 42, 43] = true := by decide +kernel
end Task4791Bundle
