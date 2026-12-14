import Conjectures.Cuts.Task4791bc7b846a11d507c88136.Mod03
import Conjectures.Cuts.Task4791bc7b846a11d507c88136.Mod05
import Conjectures.Cuts.Task4791bc7b846a11d507c88136.Mod06
import Conjectures.Cuts.Task4791bc7b846a11d507c88136.Mod07
import Conjectures.Cuts.Task4791bc7b846a11d507c88136.Mod08
import Conjectures.Cuts.Task4791bc7b846a11d507c88136.Mod09
import Conjectures.Cuts.Task4791bc7b846a11d507c88136.BaseCDModAPI
import Conjectures.Cuts.Task4791bc7b846a11d507c88136.Orb11
import Conjectures.Cuts.Task4791bc7b846a11d507c88136.Orb12
import Conjectures.Cuts.Task4791bc7b846a11d507c88136.Orb21
import Conjectures.Cuts.Task4791bc7b846a11d507c88136.Orb22
import Conjectures.Cuts.Task4791bc7b846a11d507c88136.Orb23
import Conjectures.Cuts.Task4791bc7b846a11d507c88136.Orb58
import Conjectures.Cuts.Task4791bc7b846a11d507c88136.Orb24
import Conjectures.Cuts.Task4791bc7b846a11d507c88136.Orb27
import Conjectures.Cuts.Task4791bc7b846a11d507c88136.Orb57
import Conjectures.Cuts.Task4791bc7b846a11d507c88136.Orb31
import Conjectures.Cuts.Task4791bc7b846a11d507c88136.Orb49
import Conjectures.Cuts.Task4791bc7b846a11d507c88136.Orb32
import Conjectures.Cuts.Task4791bc7b846a11d507c88136.Orb52
import Conjectures.Cuts.Task4791bc7b846a11d507c88136.Orb35
import Conjectures.Cuts.Task4791bc7b846a11d507c88136.Orb36
import Conjectures.Cuts.Task4791bc7b846a11d507c88136.Orb37
import Conjectures.Cuts.Task4791bc7b846a11d507c88136.Orb51
import Conjectures.Cuts.Task4791bc7b846a11d507c88136.Orb38
import Conjectures.Cuts.Task4791bc7b846a11d507c88136.Orb50
import Conjectures.Cuts.Task4791bc7b846a11d507c88136.Orb39
import Conjectures.Cuts.Task4791bc7b846a11d507c88136.Orb53
import Conjectures.Cuts.Task4791bc7b846a11d507c88136.Orb46
import Conjectures.Cuts.Task4791bc7b846a11d507c88136.Tables1

namespace Task4791Bundle
open Task4791Tiers Task4791Bridge Task4791Tables
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem low_55 : LowBandPsiOK 55 :=
  lowBand_of_env (tk := 2) (nCells := 152840) (q := 55) (by decide) (by decide) (by decide) (by decide +kernel)
    [6728574482, 8180730990, 9929118488, 11694372898, 13645603055, 15769572740, 17777774409, 20007338911] (by decide +kernel)
    [ (envOrb_2_5_0, pickEnvFn 5 ind_5_0 mapL4),
      (envOrb_2_5_1, pickEnvFn 5 ind_5_1 mapL2),
      (envOrb_2_11_0, pickEnvFn 11 ind_11_0 mapL10),
      (envOrb_2_11_1, pickEnvFn 11 ind_11_1 mapL5),
      (envOrb_2_11_2, pickEnvFn 11 ind_11_2 mapL2),
      (envOrb_2_55_0, pickEnvFn 55 ind_55_0 mapL20),
      (envOrb_2_55_1, pickEnvFn 55 ind_55_1 mapL20),
      (envOrb_2_55_2, pickEnvFn 55 ind_55_2 mapL4),
      (envOrb_2_55_3, pickEnvFn 55 ind_55_3 mapL10),
      (envOrb_2_55_4, pickEnvFn 55 ind_55_4 mapL10),
      (envOrb_2_55_5, pickEnvFn 55 ind_55_5 mapL2) ]
    (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem low_57 : LowBandPsiOK 57 :=
  lowBand_of_env (tk := 2) (nCells := 154722) (q := 57) (by decide) (by decide) (by decide) (by decide +kernel)
    [5193979622, 6323724377, 7679795441, 9012807825, 10460525346, 11976458213, 13322645731, 14786092463] (by decide +kernel)
    [ (envOrb_2_3_0, pickEnvFn 3 ind_3_0 mapL2),
      (envOrb_2_19_0, pickEnvFn 19 ind_19_0 mapL18),
      (envOrb_2_19_1, pickEnvFn 19 ind_19_1 mapL9),
      (envOrb_2_19_2, pickEnvFn 19 ind_19_2 mapL6),
      (envOrb_2_19_3, pickEnvFn 19 ind_19_3 mapL3),
      (envOrb_2_19_4, pickEnvFn 19 ind_19_4 mapL2),
      (envOrb_2_57_0, pickEnvFn 57 ind_57_0 mapL18),
      (envOrb_2_57_1, pickEnvFn 57 ind_57_1 mapL18),
      (envOrb_2_57_2, pickEnvFn 57 ind_57_2 mapL6),
      (envOrb_2_57_3, pickEnvFn 57 ind_57_3 mapL6),
      (envOrb_2_57_4, pickEnvFn 57 ind_57_4 mapL2) ]
    (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem low_65 : LowBandPsiOK 65 :=
  lowBand_of_direct (tk := 3) (nCells := 152840) (q := 65) (by decide) (by decide) (by decide) (by decide +kernel)
    items65 (by decide +kernel)
    (directModRawOK_of_L (directModRawOKL_append (directModRawOKL_append (directModRawOKL_append (directModRawOKL_append (directModRawOKL_append dir65_0 dir65_1) dir65_2) dir65_3) dir65_4) dir65_5) (by decide +kernel))
end Task4791Bundle
