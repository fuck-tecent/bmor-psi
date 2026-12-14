import Conjectures.Cuts.Task4791bc7b846a11d507c88136.BaseCDModAPI
import Conjectures.Cuts.Task4791bc7b846a11d507c88136.Orb21
import Conjectures.Cuts.Task4791bc7b846a11d507c88136.Orb22
import Conjectures.Cuts.Task4791bc7b846a11d507c88136.Orb23
import Conjectures.Cuts.Task4791bc7b846a11d507c88136.Orb58
import Conjectures.Cuts.Task4791bc7b846a11d507c88136.Orb24
import Conjectures.Cuts.Task4791bc7b846a11d507c88136.Orb25
import Conjectures.Cuts.Task4791bc7b846a11d507c88136.Orb26
import Conjectures.Cuts.Task4791bc7b846a11d507c88136.Orb27
import Conjectures.Cuts.Task4791bc7b846a11d507c88136.Orb57
import Conjectures.Cuts.Task4791bc7b846a11d507c88136.Orb28
import Conjectures.Cuts.Task4791bc7b846a11d507c88136.Orb56
import Conjectures.Cuts.Task4791bc7b846a11d507c88136.Orb29
import Conjectures.Cuts.Task4791bc7b846a11d507c88136.Orb30
import Conjectures.Cuts.Task4791bc7b846a11d507c88136.Orb31
import Conjectures.Cuts.Task4791bc7b846a11d507c88136.Orb49
import Conjectures.Cuts.Task4791bc7b846a11d507c88136.Orb32
import Conjectures.Cuts.Task4791bc7b846a11d507c88136.Orb52
import Conjectures.Cuts.Task4791bc7b846a11d507c88136.Orb37
import Conjectures.Cuts.Task4791bc7b846a11d507c88136.Orb51
import Conjectures.Cuts.Task4791bc7b846a11d507c88136.Orb38
import Conjectures.Cuts.Task4791bc7b846a11d507c88136.Orb50
import Conjectures.Cuts.Task4791bc7b846a11d507c88136.Orb39
import Conjectures.Cuts.Task4791bc7b846a11d507c88136.Orb53
import Conjectures.Cuts.Task4791bc7b846a11d507c88136.Orb40
import Conjectures.Cuts.Task4791bc7b846a11d507c88136.Orb54
import Conjectures.Cuts.Task4791bc7b846a11d507c88136.Orb41
import Conjectures.Cuts.Task4791bc7b846a11d507c88136.Orb55
import Conjectures.Cuts.Task4791bc7b846a11d507c88136.Orb42
import Conjectures.Cuts.Task4791bc7b846a11d507c88136.Orb43
import Conjectures.Cuts.Task4791bc7b846a11d507c88136.Orb46
import Conjectures.Cuts.Task4791bc7b846a11d507c88136.Orb47
import Conjectures.Cuts.Task4791bc7b846a11d507c88136.Tables1
import Conjectures.Cuts.Task4791bc7b846a11d507c88136.Orb01
import Conjectures.Cuts.Task4791bc7b846a11d507c88136.Orb02
import Conjectures.Cuts.Task4791bc7b846a11d507c88136.Orb34
import Conjectures.Cuts.Task4791bc7b846a11d507c88136.Orb35
import Conjectures.Cuts.Task4791bc7b846a11d507c88136.Orb44
import Conjectures.Cuts.Task4791bc7b846a11d507c88136.Orb45
import Conjectures.Cuts.Task4791bc7b846a11d507c88136.Orb13
import Conjectures.Cuts.Task4791bc7b846a11d507c88136.Orb14
import Conjectures.Cuts.Task4791bc7b846a11d507c88136.Orb48

namespace Task4791Bundle
open Task4791Tiers Task4791Bridge Task4791Tables
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem low_63 : LowBandPsiOK 63 :=
  lowBand_of_env (tk := 2) (nCells := 152840) (q := 63) (by decide) (by decide) (by decide) (by decide +kernel)
    [4496979477, 5544301122, 6806976527, 8031601180, 9351625566, 10692249486, 11827869749, 13051532187] (by decide +kernel)
    [ (envOrb_2_3_0, pickEnvFn 3 ind_3_0 mapL2),
      (envOrb_2_7_0, pickEnvFn 7 ind_7_0 mapL6),
      (envOrb_2_7_1, pickEnvFn 7 ind_7_1 mapL3),
      (envOrb_2_7_2, pickEnvFn 7 ind_7_2 mapL2),
      (envOrb_2_9_0, pickEnvFn 9 ind_9_0 mapL6),
      (envOrb_2_9_1, pickEnvFn 9 ind_9_1 mapL3),
      (envOrb_2_21_0, pickEnvFn 21 ind_21_0 mapL6),
      (envOrb_2_21_1, pickEnvFn 21 ind_21_1 mapL6),
      (envOrb_2_21_2, pickEnvFn 21 ind_21_2 mapL2),
      (envOrb_2_63_0, pickEnvFn 63 ind_63_0 mapL6),
      (envOrb_2_63_1, pickEnvFn 63 ind_63_1 mapL6),
      (envOrb_2_63_2, pickEnvFn 63 ind_63_2 mapL6),
      (envOrb_2_63_3, pickEnvFn 63 ind_63_3 mapL6),
      (envOrb_2_63_4, pickEnvFn 63 ind_63_4 mapL6),
      (envOrb_2_63_5, pickEnvFn 63 ind_63_5 mapL6),
      (envOrb_2_63_6, pickEnvFn 63 ind_63_6 mapL3),
      (envOrb_2_63_7, pickEnvFn 63 ind_63_7 mapL6),
      (envOrb_2_63_8, pickEnvFn 63 ind_63_8 mapL3),
      (envOrb_2_63_9, pickEnvFn 63 ind_63_9 mapL6) ]
    (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem low_105 : LowBandPsiOK 105 :=
  lowBand_of_env (tk := 2) (nCells := 150903) (q := 105) (by decide) (by decide) (by decide) (by decide +kernel)
    [10831513405, 13072016225, 15767665843, 18581948683, 21766319864, 25412053484, 29110942890, 33279140610] (by decide +kernel)
    [ (envOrb_2_3_0, pickEnvFn 3 ind_3_0 mapL2),
      (envOrb_2_5_0, pickEnvFn 5 ind_5_0 mapL4),
      (envOrb_2_5_1, pickEnvFn 5 ind_5_1 mapL2),
      (envOrb_2_7_0, pickEnvFn 7 ind_7_0 mapL6),
      (envOrb_2_7_1, pickEnvFn 7 ind_7_1 mapL3),
      (envOrb_2_7_2, pickEnvFn 7 ind_7_2 mapL2),
      (envOrb_2_15_0, pickEnvFn 15 ind_15_0 mapL4),
      (envOrb_2_15_1, pickEnvFn 15 ind_15_1 mapL2),
      (envOrb_2_21_0, pickEnvFn 21 ind_21_0 mapL6),
      (envOrb_2_21_1, pickEnvFn 21 ind_21_1 mapL6),
      (envOrb_2_21_2, pickEnvFn 21 ind_21_2 mapL2),
      (envOrb_2_35_0, pickEnvFn 35 ind_35_0 mapL12),
      (envOrb_2_35_1, pickEnvFn 35 ind_35_1 mapL12),
      (envOrb_2_35_2, pickEnvFn 35 ind_35_2 mapL4),
      (envOrb_2_35_3, pickEnvFn 35 ind_35_3 mapL6),
      (envOrb_2_35_4, pickEnvFn 35 ind_35_4 mapL6),
      (envOrb_2_35_5, pickEnvFn 35 ind_35_5 mapL2),
      (envOrb_2_105_0, pickEnvFn 105 ind_105_0 mapL12),
      (envOrb_2_105_1, pickEnvFn 105 ind_105_1 mapL12),
      (envOrb_2_105_2, pickEnvFn 105 ind_105_2 mapL4),
      (envOrb_2_105_3, pickEnvFn 105 ind_105_3 mapL6),
      (envOrb_2_105_4, pickEnvFn 105 ind_105_4 mapL6),
      (envOrb_2_105_5, pickEnvFn 105 ind_105_5 mapL2) ]
    (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem low_77 : LowBandPsiOK 77 :=
  lowBand_of_env (tk := 3) (nCells := 152201) (q := 77) (by decide) (by decide) (by decide) (by decide +kernel)
    [4244136175, 5120917097, 6153289817, 7158365443, 8222606414, 9315756190, 10267309073, 11222273303] (by decide +kernel)
    [ (envOrb_3_7_0, pickEnvFn 7 ind_7_0 mapL6),
      (envOrb_3_7_1, pickEnvFn 7 ind_7_1 mapL3),
      (envOrb_3_7_2, pickEnvFn 7 ind_7_2 mapL2),
      (envOrb_3_11_0, pickEnvFn 11 ind_11_0 mapL10),
      (envOrb_3_11_1, pickEnvFn 11 ind_11_1 mapL5),
      (envOrb_3_11_2, pickEnvFn 11 ind_11_2 mapL2),
      (envOrb_3_77_0, pickEnvFn 77 ind_77_0 mapL30),
      (envOrb_3_77_1, pickEnvFn 77 ind_77_1 mapL30),
      (envOrb_3_77_2, pickEnvFn 77 ind_77_2 mapL6),
      (envOrb_3_77_3, pickEnvFn 77 ind_77_3 mapL30),
      (envOrb_3_77_4, pickEnvFn 77 ind_77_4 mapL15),
      (envOrb_3_77_5, pickEnvFn 77 ind_77_5 mapL6),
      (envOrb_3_77_6, pickEnvFn 77 ind_77_6 mapL10),
      (envOrb_3_77_7, pickEnvFn 77 ind_77_7 mapL10),
      (envOrb_3_77_8, pickEnvFn 77 ind_77_8 mapL2) ]
    (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem low_81 : LowBandPsiOK 81 :=
  lowBand_of_env (tk := 3) (nCells := 154722) (q := 81) (by decide) (by decide) (by decide) (by decide +kernel)
    [1982680819, 2450093784, 2984646512, 3458395342, 3880151388, 4142153230, 4087633734, 3793231049] (by decide +kernel)
    [ (envOrb_3_3_0, pickEnvFn 3 ind_3_0 mapL2),
      (envOrb_3_9_0, pickEnvFn 9 ind_9_0 mapL6),
      (envOrb_3_9_1, pickEnvFn 9 ind_9_1 mapL3),
      (envOrb_3_27_0, pickEnvFn 27 ind_27_0 mapL18),
      (envOrb_3_27_1, pickEnvFn 27 ind_27_1 mapL9),
      (envOrb_3_81_0, pickEnvFn 81 ind_81_0 mapL54),
      (envOrb_3_81_1, pickEnvFn 81 ind_81_1 mapL27) ]
    (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem low_85 : LowBandPsiOK 85 :=
  lowBand_of_env (tk := 3) (nCells := 152840) (q := 85) (by decide) (by decide) (by decide) (by decide +kernel)
    [3927324821, 4799539296, 5839495887, 6842660298, 7900994851, 8945542332, 9804284390, 10660853805] (by decide +kernel)
    [ (envOrb_3_5_0, pickEnvFn 5 ind_5_0 mapL4),
      (envOrb_3_5_1, pickEnvFn 5 ind_5_1 mapL2),
      (envOrb_3_17_0, pickEnvFn 17 ind_17_0 mapL16),
      (envOrb_3_17_1, pickEnvFn 17 ind_17_1 mapL8),
      (envOrb_3_17_2, pickEnvFn 17 ind_17_2 mapL4),
      (envOrb_3_17_3, pickEnvFn 17 ind_17_3 mapL2),
      (envOrb_3_85_0, pickEnvFn 85 ind_85_0 mapL16),
      (envOrb_3_85_1, pickEnvFn 85 ind_85_1 mapL8),
      (envOrb_3_85_2, pickEnvFn 85 ind_85_2 mapL16),
      (envOrb_3_85_3, pickEnvFn 85 ind_85_3 mapL4),
      (envOrb_3_85_4, pickEnvFn 85 ind_85_4 mapL8),
      (envOrb_3_85_5, pickEnvFn 85 ind_85_5 mapL4),
      (envOrb_3_85_6, pickEnvFn 85 ind_85_6 mapL4),
      (envOrb_3_85_7, pickEnvFn 85 ind_85_7 mapL16),
      (envOrb_3_85_8, pickEnvFn 85 ind_85_8 mapL8),
      (envOrb_3_85_9, pickEnvFn 85 ind_85_9 mapL4),
      (envOrb_3_85_10, pickEnvFn 85 ind_85_10 mapL2) ]
    (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem low_87 : LowBandPsiOK 87 :=
  lowBand_of_env (tk := 3) (nCells := 154722) (q := 87) (by decide) (by decide) (by decide) (by decide +kernel)
    [4196498557, 5011051763, 5959845554, 6877145055, 7845065189, 8844420425, 9717696969, 10576144095] (by decide +kernel)
    [ (envOrb_3_3_0, pickEnvFn 3 ind_3_0 mapL2),
      (envOrb_3_29_0, pickEnvFn 29 ind_29_0 mapL28),
      (envOrb_3_29_1, pickEnvFn 29 ind_29_1 mapL14),
      (envOrb_3_29_2, pickEnvFn 29 ind_29_2 mapL7),
      (envOrb_3_29_3, pickEnvFn 29 ind_29_3 mapL4),
      (envOrb_3_29_4, pickEnvFn 29 ind_29_4 mapL2),
      (envOrb_3_87_0, pickEnvFn 87 ind_87_0 mapL28),
      (envOrb_3_87_1, pickEnvFn 87 ind_87_1 mapL14),
      (envOrb_3_87_2, pickEnvFn 87 ind_87_2 mapL14),
      (envOrb_3_87_3, pickEnvFn 87 ind_87_3 mapL4),
      (envOrb_3_87_4, pickEnvFn 87 ind_87_4 mapL2) ]
    (by decide +kernel)
end Task4791Bundle
