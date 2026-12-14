import Conjectures.Vizing.TwelveVertexRankFourAllPartners.Search
import Conjectures.Vizing.TwelveVertexRankFourAllPartners.InitialCatalog
import Conjectures.Vizing.TwelveVertexRankFourAllPartners.Sweep7Part0
import Conjectures.Vizing.TwelveVertexRankFourAllPartners.Sweep7Part1
import Conjectures.Vizing.TwelveVertexRankFourAllPartners.Sweep7Part2
import Conjectures.Vizing.TwelveVertexRankFourAllPartners.Sweep7Part3
import Conjectures.Vizing.TwelveVertexRankFourAllPartners.Sweep7Part4
import Conjectures.Vizing.TwelveVertexRankFourAllPartners.Sweep7Part5
import Conjectures.Vizing.TwelveVertexRankFourAllPartners.Sweep7Part6
import Conjectures.Vizing.TwelveVertexRankFourAllPartners.Sweep7Part7
import Conjectures.Vizing.TwelveVertexRankFourAllPartners.Sweep7Part8
import Conjectures.Vizing.TwelveVertexRankFourAllPartners.Sweep7Part9
import Conjectures.Vizing.TwelveVertexRankFourAllPartners.Sweep7Part10
import Conjectures.Vizing.TwelveVertexRankFourAllPartners.Sweep7Part11
import Conjectures.Vizing.TwelveVertexRankFourAllPartners.Sweep7Part12
import Conjectures.Vizing.TwelveVertexRankFourAllPartners.Sweep7Part13
import Conjectures.Vizing.TwelveVertexRankFourAllPartners.Sweep7Part14
import Conjectures.Vizing.TwelveVertexRankFourAllPartners.Sweep7Part15
import Conjectures.Vizing.TwelveVertexRankFourAllPartners.Sweep7Part16
import Conjectures.Vizing.TwelveVertexRankFourAllPartners.Sweep7Part17
import Conjectures.Vizing.TwelveVertexRankFourAllPartners.Sweep7Part18
import Conjectures.Vizing.TwelveVertexRankFourAllPartners.Sweep7Part19
import Conjectures.Vizing.TwelveVertexRankFourAllPartners.Sweep7Part20
import Conjectures.Vizing.TwelveVertexRankFourAllPartners.Sweep7Part21
import Conjectures.Vizing.TwelveVertexRankFourAllPartners.Sweep7Part22
import Conjectures.Vizing.TwelveVertexRankFourAllPartners.Sweep7Part23

namespace Vizing12

set_option maxHeartbeats 150000000 in
set_option maxRecDepth 200000 in
theorem sends7_0 : Sends 7 mid7 [0, 1, 3, 7, 11, 15, 19, 31, 33, 51, 63, 75, 79, 95, 127, 139] := by
  have hm : (7 : ℕ) ≤ 8 := by decide
  exact
    Sends.cons hm (first_region hm first7_0_0) (by decide +kernel) <|
    Sends.cons hm (first_region hm first7_1_0) (by decide +kernel) <|
    Sends.cons hm (first_region hm first7_2_0) (by decide +kernel) <|
    Sends.cons hm (first_region hm first7_3_0) (by decide +kernel) <|
    Sends.cons hm (first_region hm first7_4_0) (by decide +kernel) <|
    Sends.cons hm (first_region hm first7_5_0) (by decide +kernel) <|
    Sends.cons hm (first_region hm first7_6_0) (by decide +kernel) <|
    Sends.cons hm (first_region hm first7_7_0) (by decide +kernel) <|
    Sends.cons hm (first_region hm first7_8_0) (by decide +kernel) <|
    Sends.cons hm (first_region hm first7_9_0) (by decide +kernel) <|
    Sends.cons hm (first_region hm first7_10_0) (by decide +kernel) <|
    Sends.cons hm (first_region hm first7_11_0) (by decide +kernel) <|
    Sends.cons hm (first_region hm first7_12_0) (by decide +kernel) <|
    Sends.cons hm (first_region hm first7_13_0) (by decide +kernel) <|
    Sends.cons hm (first_region hm first7_14_0) (by decide +kernel) <|
    Sends.cons hm (first_region hm first7_15_0) (by decide +kernel) <|
    Sends.nil

set_option maxHeartbeats 150000000 in
set_option maxRecDepth 200000 in
theorem sends7_1 : Sends 7 mid7 [143, 223, 255, 275, 287, 351, 395, 511, 515, 519, 527, 591, 655, 787, 799, 863] := by
  have hm : (7 : ℕ) ≤ 8 := by decide
  exact
    Sends.cons hm (first_region hm first7_16_0) (by decide +kernel) <|
    Sends.cons hm (first_region hm first7_17_0) (by decide +kernel) <|
    Sends.cons hm (first_region hm first7_18_0) (by decide +kernel) <|
    Sends.cons hm (first_region hm first7_19_0) (by decide +kernel) <|
    Sends.cons hm (first_region hm first7_20_0) (by decide +kernel) <|
    Sends.cons hm (first_region hm first7_21_0) (by decide +kernel) <|
    Sends.cons hm (first_region hm first7_22_0) (by decide +kernel) <|
    Sends.cons hm (first_region hm first7_23_0) (by decide +kernel) <|
    Sends.cons hm (first_region hm first7_24_0) (by decide +kernel) <|
    Sends.cons hm (first_region hm first7_25_0) (by decide +kernel) <|
    Sends.cons hm (first_region hm first7_26_0) (by decide +kernel) <|
    Sends.cons hm (first_region hm first7_27_0) (by decide +kernel) <|
    Sends.cons hm (first_region hm first7_28_0) (by decide +kernel) <|
    Sends.cons hm (first_region hm first7_29_0) (by decide +kernel) <|
    Sends.cons hm (first_region hm first7_30_0) (by decide +kernel) <|
    Sends.cons hm (first_region hm first7_31_0) (by decide +kernel) <|
    Sends.nil

set_option maxHeartbeats 150000000 in
set_option maxRecDepth 200000 in
theorem sends7_2 : Sends 7 mid7 [907, 1023, 2123, 2127, 2143, 2175, 2187, 2399, 2443, 2639, 2911, 4191, 4235, 4239, 4319, 4351] := by
  have hm : (7 : ℕ) ≤ 8 := by decide
  exact
    Sends.cons hm (first_region hm first7_32_0) (by decide +kernel) <|
    Sends.cons hm (first_region hm first7_33_0) (by decide +kernel) <|
    Sends.cons hm (first_region hm first7_34_0) (by decide +kernel) <|
    Sends.cons hm (first_region hm first7_35_0) (by decide +kernel) <|
    Sends.cons hm (first_region hm first7_36_0) (by decide +kernel) <|
    Sends.cons hm (first_region hm first7_37_0) (by decide +kernel) <|
    Sends.cons hm (first_region hm first7_38_0) (by decide +kernel) <|
    Sends.cons hm (first_region hm first7_39_0) (by decide +kernel) <|
    Sends.cons hm (first_region hm first7_40_0) (by decide +kernel) <|
    Sends.cons hm (first_region hm first7_41_0) (by decide +kernel) <|
    Sends.cons hm (first_region hm first7_42_0) (by decide +kernel) <|
    Sends.cons hm (first_region hm first7_43_0) (by decide +kernel) <|
    Sends.cons hm (first_region hm first7_44_0) (by decide +kernel) <|
    Sends.cons hm (first_region hm first7_45_0) (by decide +kernel) <|
    Sends.cons hm (first_region hm first7_46_0) (by decide +kernel) <|
    Sends.cons hm (first_region hm first7_47_0) (by decide +kernel) <|
    Sends.nil

set_option maxHeartbeats 150000000 in
set_option maxRecDepth 200000 in
theorem sends7_3 : Sends 7 mid7 [4751, 6219, 6223, 6495, 6539, 6735, 7007, 7051, 8271, 8335, 8467, 8479, 8543, 8587, 8703, 8707] := by
  have hm : (7 : ℕ) ≤ 8 := by decide
  exact
    Sends.cons hm (first_region hm first7_48_0) (by decide +kernel) <|
    Sends.cons hm (first_region hm first7_49_0) (by decide +kernel) <|
    Sends.cons hm (first_region hm first7_50_0) (by decide +kernel) <|
    Sends.cons hm (first_region hm first7_51_0) (by decide +kernel) <|
    Sends.cons hm (first_region hm first7_52_0) (by decide +kernel) <|
    Sends.cons hm (first_region hm first7_53_0) (by decide +kernel) <|
    Sends.cons hm (first_region hm first7_54_0) (by decide +kernel) <|
    Sends.cons hm (first_region hm first7_55_0) (by decide +kernel) <|
    Sends.cons hm (first_region hm first7_56_0) (by decide +kernel) <|
    Sends.cons hm (first_region hm first7_57_0) (by decide +kernel) <|
    Sends.cons hm (first_region hm first7_58_0) (by decide +kernel) <|
    Sends.cons hm (first_region hm first7_59_0) (by decide +kernel) <|
    Sends.cons hm (first_region hm first7_60_0) (by decide +kernel) <|
    Sends.cons hm (first_region hm first7_61_0) (by decide +kernel) <|
    Sends.cons hm (first_region hm first7_62_0) (by decide +kernel) <|
    Sends.cons hm (first_region hm first7_63_0) (by decide +kernel) <|
    Sends.nil

set_option maxHeartbeats 150000000 in
set_option maxRecDepth 200000 in
theorem sends7_4 : Sends 7 mid7 [8711, 8719, 8847, 10319, 10591, 10635, 10831, 12383, 12511, 12543, 12943, 14411, 14415, 14927, 15199, 15243] := by
  have hm : (7 : ℕ) ≤ 8 := by decide
  exact
    Sends.cons hm (first_region hm first7_64_0) (by decide +kernel) <|
    Sends.cons hm (first_region hm first7_65_0) (by decide +kernel) <|
    Sends.cons hm (first_region hm first7_66_0) (by decide +kernel) <|
    Sends.cons hm (first_region hm first7_67_0) (by decide +kernel) <|
    Sends.cons hm (first_region hm first7_68_0) (by decide +kernel) <|
    Sends.cons hm (first_region hm first7_69_0) (by decide +kernel) <|
    Sends.cons hm (first_region hm first7_70_0) (by decide +kernel) <|
    Sends.cons hm (first_region hm first7_71_0) (by decide +kernel) <|
    Sends.cons hm (first_region hm first7_72_0) (by decide +kernel) <|
    Sends.cons hm (first_region hm first7_73_0) (by decide +kernel) <|
    Sends.cons hm (first_region hm first7_74_0) (by decide +kernel) <|
    Sends.cons hm (first_region hm first7_75_0) (by decide +kernel) <|
    Sends.cons hm (first_region hm first7_76_0) (by decide +kernel) <|
    Sends.cons hm (first_region hm first7_77_0) (by decide +kernel) <|
    Sends.cons hm (first_region hm first7_78_0) (by decide +kernel) <|
    Sends.cons hm (first_region hm first7_79_0) (by decide +kernel) <|
    Sends.nil

set_option maxHeartbeats 150000000 in
set_option maxRecDepth 200000 in
theorem sends7_5 : Sends 7 mid7 [16395, 16399, 16403, 16415, 16417, 16435, 16447, 16479, 16511, 16523, 16639, 16671, 16779, 16911, 17183, 18527] := by
  have hm : (7 : ℕ) ≤ 8 := by decide
  exact
    Sends.cons hm (first_region hm first7_80_0) (by decide +kernel) <|
    Sends.cons hm (first_region hm first7_81_0) (by decide +kernel) <|
    Sends.cons hm (first_region hm first7_82_0) (by decide +kernel) <|
    Sends.cons hm (first_region hm first7_83_0) (by decide +kernel) <|
    Sends.cons hm (first_region hm first7_84_0) (by decide +kernel) <|
    Sends.cons hm (first_region hm first7_85_0) (by decide +kernel) <|
    Sends.cons hm (first_region hm first7_86_0) (by decide +kernel) <|
    Sends.cons hm (first_region hm first7_87_0) (by decide +kernel) <|
    Sends.cons hm (first_region hm first7_88_0) (by decide +kernel) <|
    Sends.cons hm (first_region hm first7_89_0) (by decide +kernel) <|
    Sends.cons hm (first_region hm first7_90_0) (by decide +kernel) <|
    Sends.cons hm (first_region hm first7_91_0) (by decide +kernel) <|
    Sends.cons hm (first_region hm first7_92_0) (by decide +kernel) <|
    Sends.cons hm (first_region hm first7_93_0) (by decide +kernel) <|
    Sends.cons hm (first_region hm first7_94_0) (by decide +kernel) <|
    Sends.cons hm (first_region hm first7_95_0) (by decide +kernel) <|
    Sends.nil

set_option maxHeartbeats 150000000 in
set_option maxRecDepth 200000 in
theorem sends7_6 : Sends 7 mid7 [18559, 18783, 19295, 20575, 20619, 20735, 24655, 24719, 24851, 24863, 24927, 24971, 25087, 25095, 25103, 25231] := by
  have hm : (7 : ℕ) ≤ 8 := by decide
  exact
    Sends.cons hm (first_region hm first7_96_0) (by decide +kernel) <|
    Sends.cons hm (first_region hm first7_97_0) (by decide +kernel) <|
    Sends.cons hm (first_region hm first7_98_0) (by decide +kernel) <|
    Sends.cons hm (first_region hm first7_99_0) (by decide +kernel) <|
    Sends.cons hm (first_region hm first7_100_0) (by decide +kernel) <|
    Sends.cons hm (first_region hm first7_101_0) (by decide +kernel) <|
    Sends.cons hm (first_region hm first7_102_0) (by decide +kernel) <|
    Sends.cons hm (first_region hm first7_103_0) (by decide +kernel) <|
    Sends.cons hm (first_region hm first7_104_0) (by decide +kernel) <|
    Sends.cons hm (first_region hm first7_105_0) (by decide +kernel) <|
    Sends.cons hm (first_region hm first7_106_0) (by decide +kernel) <|
    Sends.cons hm (first_region hm first7_107_0) (by decide +kernel) <|
    Sends.cons hm (first_region hm first7_108_0) (by decide +kernel) <|
    Sends.cons hm (first_region hm first7_109_0) (by decide +kernel) <|
    Sends.cons hm (first_region hm first7_110_0) (by decide +kernel) <|
    Sends.cons hm (first_region hm first7_111_0) (by decide +kernel) <|
    Sends.nil

set_option maxHeartbeats 150000000 in
set_option maxRecDepth 200000 in
theorem sends7_7 : Sends 7 mid7 [26703, 26975, 28767, 28895, 28927, 29327, 30795, 30799, 31311, 31583, 133195, 133199, 133215, 133247, 133259, 133515] := by
  have hm : (7 : ℕ) ≤ 8 := by decide
  exact
    Sends.cons hm (first_region hm first7_112_0) (by decide +kernel) <|
    Sends.cons hm (first_region hm first7_113_0) (by decide +kernel) <|
    Sends.cons hm (first_region hm first7_114_0) (by decide +kernel) <|
    Sends.cons hm (first_region hm first7_115_0) (by decide +kernel) <|
    Sends.cons hm (first_region hm first7_116_0) (by decide +kernel) <|
    Sends.cons hm (first_region hm first7_117_0) (by decide +kernel) <|
    Sends.cons hm (first_region hm first7_118_0) (by decide +kernel) <|
    Sends.cons hm (first_region hm first7_119_0) (by decide +kernel) <|
    Sends.cons hm (first_region hm first7_120_0) (by decide +kernel) <|
    Sends.cons hm (first_region hm first7_121_0) (by decide +kernel) <|
    Sends.cons hm (first_region hm first7_122_0) (by decide +kernel) <|
    Sends.cons hm (first_region hm first7_123_0) (by decide +kernel) <|
    Sends.cons hm (first_region hm first7_124_0) (by decide +kernel) <|
    Sends.cons hm (first_region hm first7_125_0) (by decide +kernel) <|
    Sends.cons hm (first_region hm first7_126_0) (by decide +kernel) <|
    Sends.cons hm (first_region hm first7_127_0) (by decide +kernel) <|
    Sends.nil

set_option maxHeartbeats 150000000 in
set_option maxRecDepth 200000 in
theorem sends7_8 : Sends 7 mid7 [133711, 141391, 149599, 264271, 264543, 264587, 266335, 266379, 266383, 266463, 266495, 268363, 268367, 268683, 282763, 395359] := by
  have hm : (7 : ℕ) ≤ 8 := by decide
  exact
    Sends.cons hm (first_region hm first7_128_0) (by decide +kernel) <|
    Sends.cons hm (first_region hm first7_129_0) (by decide +kernel) <|
    Sends.cons hm (first_region hm first7_130_0) (by decide +kernel) <|
    Sends.cons hm (first_region hm first7_131_0) (by decide +kernel) <|
    Sends.cons hm (first_region hm first7_132_0) (by decide +kernel) <|
    Sends.cons hm (first_region hm first7_133_0) (by decide +kernel) <|
    Sends.cons hm (first_region hm first7_134_0) (by decide +kernel) <|
    Sends.cons hm (first_region hm first7_135_0) (by decide +kernel) <|
    Sends.cons hm (first_region hm first7_136_0) (by decide +kernel) <|
    Sends.cons hm (first_region hm first7_137_0) (by decide +kernel) <|
    Sends.cons hm (first_region hm first7_138_0) (by decide +kernel) <|
    Sends.cons hm (first_region hm first7_139_0) (by decide +kernel) <|
    Sends.cons hm (first_region hm first7_140_0) (by decide +kernel) <|
    Sends.cons hm (first_region hm first7_141_0) (by decide +kernel) <|
    Sends.cons hm (first_region hm first7_142_0) (by decide +kernel) <|
    Sends.cons hm (first_region hm first7_143_0) (by decide +kernel) <|
    Sends.nil

set_option maxHeartbeats 150000000 in
set_option maxRecDepth 200000 in
theorem sends7_9 : Sends 7 mid7 [411743, 528479, 528523, 530827, 532559, 532623, 532755, 532999, 533007, 533135, 534607, 536671, 540691, 540723, 657547, 665679] := by
  have hm : (7 : ℕ) ≤ 8 := by decide
  exact
    Sends.cons hm (first_region hm first7_144_0) (by decide +kernel) <|
    Sends.cons hm (first_region hm first7_145_0) (by decide +kernel) <|
    Sends.cons hm (first_region hm first7_146_0) (by decide +kernel) <|
    Sends.cons hm (first_region hm first7_147_0) (by decide +kernel) <|
    Sends.cons hm (first_region hm first7_148_0) (by decide +kernel) <|
    Sends.cons hm (first_region hm first7_149_0) (by decide +kernel) <|
    Sends.cons hm (first_region hm first7_150_0) (by decide +kernel) <|
    Sends.cons hm (first_region hm first7_151_0) (by decide +kernel) <|
    Sends.cons hm (first_region hm first7_152_0) (by decide +kernel) <|
    Sends.cons hm (first_region hm first7_153_0) (by decide +kernel) <|
    Sends.cons hm (first_region hm first7_154_0) (by decide +kernel) <|
    Sends.cons hm (first_region hm first7_155_0) (by decide +kernel) <|
    Sends.cons hm (first_region hm first7_156_0) (by decide +kernel) <|
    Sends.cons hm (first_region hm first7_157_0) (by decide +kernel) <|
    Sends.cons hm (first_region hm first7_158_0) (by decide +kernel) <|
    Sends.cons hm (first_region hm first7_159_0) (by decide +kernel) <|
    Sends.nil

set_option maxHeartbeats 150000000 in
set_option maxRecDepth 200000 in
theorem sends7_10 : Sends 7 mid7 [792651, 792971, 1048715, 1048719, 1048851, 1048863, 1048971, 1049091, 1049095, 1049103, 1049231, 1049363, 1049375, 1049483, 1053327, 1057163] := by
  have hm : (7 : ℕ) ≤ 8 := by decide
  exact
    Sends.cons hm (first_region hm first7_160_0) (by decide +kernel) <|
    Sends.cons hm (first_region hm first7_161_0) (by decide +kernel) <|
    Sends.cons hm (first_region hm first7_162_0) (by decide +kernel) <|
    Sends.cons hm (first_region hm first7_163_0) (by decide +kernel) <|
    Sends.cons hm (first_region hm first7_164_0) (by decide +kernel) <|
    Sends.cons hm (first_region hm first7_165_0) (by decide +kernel) <|
    Sends.cons hm (first_region hm first7_166_0) (by decide +kernel) <|
    Sends.cons hm (first_region hm first7_167_0) (by decide +kernel) <|
    Sends.cons hm (first_region hm first7_168_0) (by decide +kernel) <|
    Sends.cons hm (first_region hm first7_169_0) (by decide +kernel) <|
    Sends.cons hm (first_region hm first7_170_0) (by decide +kernel) <|
    Sends.cons hm (first_region hm first7_171_0) (by decide +kernel) <|
    Sends.cons hm (first_region hm first7_172_0) (by decide +kernel) <|
    Sends.cons hm (first_region hm first7_173_0) (by decide +kernel) <|
    Sends.cons hm (first_region hm first7_174_0) (by decide +kernel) <|
    Sends.cons hm (first_region hm first7_175_0) (by decide +kernel) <|
    Sends.nil

set_option maxHeartbeats 150000000 in
set_option maxRecDepth 200000 in
theorem sends7_11 : Sends 7 mid7 [1182091, 1313163, 1581331, 1581575] := by
  have hm : (7 : ℕ) ≤ 8 := by decide
  exact
    Sends.cons hm (first_region hm first7_176_0) (by decide +kernel) <|
    Sends.cons hm (first_region hm first7_177_0) (by decide +kernel) <|
    Sends.cons hm (first_region hm first7_178_0) (by decide +kernel) <|
    Sends.cons hm (first_region hm first7_179_0) (by decide +kernel) <|
    Sends.nil

set_option maxRecDepth 200000 in
set_option maxHeartbeats 150000000 in
theorem sends7 : Sends 7 mid7 (aTable 7) :=
  (Sends.append (Sends.append (Sends.append sends7_0
      (Sends.append sends7_1
      sends7_2))
      (Sends.append sends7_3
      (Sends.append sends7_4
      sends7_5)))
      (Sends.append (Sends.append sends7_6
      (Sends.append sends7_7
      sends7_8))
      (Sends.append sends7_9
      (Sends.append sends7_10
      sends7_11))))

end Vizing12
