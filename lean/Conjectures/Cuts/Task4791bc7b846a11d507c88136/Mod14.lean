import Conjectures.Cuts.Task4791bc7b846a11d507c88136.BaseCDModAPI
import Conjectures.Cuts.Task4791bc7b846a11d507c88136.Orb23
import Conjectures.Cuts.Task4791bc7b846a11d507c88136.Orb58
import Conjectures.Cuts.Task4791bc7b846a11d507c88136.Orb24
import Conjectures.Cuts.Task4791bc7b846a11d507c88136.Orb25
import Conjectures.Cuts.Task4791bc7b846a11d507c88136.Orb31
import Conjectures.Cuts.Task4791bc7b846a11d507c88136.Orb49
import Conjectures.Cuts.Task4791bc7b846a11d507c88136.Orb32
import Conjectures.Cuts.Task4791bc7b846a11d507c88136.Orb52
import Conjectures.Cuts.Task4791bc7b846a11d507c88136.Orb33
import Conjectures.Cuts.Task4791bc7b846a11d507c88136.Orb35
import Conjectures.Cuts.Task4791bc7b846a11d507c88136.Orb36
import Conjectures.Cuts.Task4791bc7b846a11d507c88136.Orb37
import Conjectures.Cuts.Task4791bc7b846a11d507c88136.Orb51
import Conjectures.Cuts.Task4791bc7b846a11d507c88136.Orb38
import Conjectures.Cuts.Task4791bc7b846a11d507c88136.Orb50
import Conjectures.Cuts.Task4791bc7b846a11d507c88136.Orb41
import Conjectures.Cuts.Task4791bc7b846a11d507c88136.Orb55
import Conjectures.Cuts.Task4791bc7b846a11d507c88136.Orb42
import Conjectures.Cuts.Task4791bc7b846a11d507c88136.Orb43
import Conjectures.Cuts.Task4791bc7b846a11d507c88136.Orb47
import Conjectures.Cuts.Task4791bc7b846a11d507c88136.Tables1

namespace Task4791Bundle
open Task4791Tiers Task4791Bridge Task4791Tables
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem low_91 : LowBandPsiOK 91 :=
  lowBand_of_env (tk := 3) (nCells := 152201) (q := 91) (by decide) (by decide) (by decide) (by decide +kernel)
    [6811809731, 8184550956, 9818013130, 11485189048, 13324386032, 15355397855, 17330526388, 19465197177] (by decide +kernel)
    [ (envOrb_3_7_0, pickEnvFn 7 ind_7_0 mapL6),
      (envOrb_3_7_1, pickEnvFn 7 ind_7_1 mapL3),
      (envOrb_3_7_2, pickEnvFn 7 ind_7_2 mapL2),
      (envOrb_3_13_0, pickEnvFn 13 ind_13_0 mapL12),
      (envOrb_3_13_1, pickEnvFn 13 ind_13_1 mapL6),
      (envOrb_3_13_2, pickEnvFn 13 ind_13_2 mapL4),
      (envOrb_3_13_3, pickEnvFn 13 ind_13_3 mapL3),
      (envOrb_3_13_4, pickEnvFn 13 ind_13_4 mapL2),
      (envOrb_3_91_0, pickEnvFn 91 ind_91_0 mapL12),
      (envOrb_3_91_1, pickEnvFn 91 ind_91_1 mapL6),
      (envOrb_3_91_2, pickEnvFn 91 ind_91_2 mapL12),
      (envOrb_3_91_3, pickEnvFn 91 ind_91_3 mapL6),
      (envOrb_3_91_4, pickEnvFn 91 ind_91_4 mapL12),
      (envOrb_3_91_5, pickEnvFn 91 ind_91_5 mapL6),
      (envOrb_3_91_6, pickEnvFn 91 ind_91_6 mapL6),
      (envOrb_3_91_7, pickEnvFn 91 ind_91_7 mapL6),
      (envOrb_3_91_8, pickEnvFn 91 ind_91_8 mapL12),
      (envOrb_3_91_9, pickEnvFn 91 ind_91_9 mapL6),
      (envOrb_3_91_10, pickEnvFn 91 ind_91_10 mapL12),
      (envOrb_3_91_11, pickEnvFn 91 ind_91_11 mapL3),
      (envOrb_3_91_12, pickEnvFn 91 ind_91_12 mapL12),
      (envOrb_3_91_13, pickEnvFn 91 ind_91_13 mapL6),
      (envOrb_3_91_14, pickEnvFn 91 ind_91_14 mapL3),
      (envOrb_3_91_15, pickEnvFn 91 ind_91_15 mapL6),
      (envOrb_3_91_16, pickEnvFn 91 ind_91_16 mapL12),
      (envOrb_3_91_17, pickEnvFn 91 ind_91_17 mapL6),
      (envOrb_3_91_18, pickEnvFn 91 ind_91_18 mapL4),
      (envOrb_3_91_19, pickEnvFn 91 ind_91_19 mapL6),
      (envOrb_3_91_20, pickEnvFn 91 ind_91_20 mapL2) ]
    (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem low_93 : LowBandPsiOK 93 :=
  lowBand_of_env (tk := 3) (nCells := 154722) (q := 93) (by decide) (by decide) (by decide) (by decide +kernel)
    [4880647105, 5834319278, 6953931205, 8058302630, 9243557915, 10500173434, 11648127366, 12826791857] (by decide +kernel)
    [ (envOrb_3_3_0, pickEnvFn 3 ind_3_0 mapL2),
      (envOrb_3_31_0, pickEnvFn 31 ind_31_0 mapL30),
      (envOrb_3_31_1, pickEnvFn 31 ind_31_1 mapL15),
      (envOrb_3_31_2, pickEnvFn 31 ind_31_2 mapL10),
      (envOrb_3_31_3, pickEnvFn 31 ind_31_3 mapL6),
      (envOrb_3_31_4, pickEnvFn 31 ind_31_4 mapL5),
      (envOrb_3_31_5, pickEnvFn 31 ind_31_5 mapL3),
      (envOrb_3_31_6, pickEnvFn 31 ind_31_6 mapL2),
      (envOrb_3_93_0, pickEnvFn 93 ind_93_0 mapL30),
      (envOrb_3_93_1, pickEnvFn 93 ind_93_1 mapL30),
      (envOrb_3_93_2, pickEnvFn 93 ind_93_2 mapL10),
      (envOrb_3_93_3, pickEnvFn 93 ind_93_3 mapL6),
      (envOrb_3_93_4, pickEnvFn 93 ind_93_4 mapL10),
      (envOrb_3_93_5, pickEnvFn 93 ind_93_5 mapL6),
      (envOrb_3_93_6, pickEnvFn 93 ind_93_6 mapL2) ]
    (by decide +kernel)
end Task4791Bundle
