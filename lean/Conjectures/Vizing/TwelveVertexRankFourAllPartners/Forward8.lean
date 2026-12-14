import Conjectures.Vizing.TwelveVertexRankFourAllPartners.Search
import Conjectures.Vizing.TwelveVertexRankFourAllPartners.InitialCatalog
import Conjectures.Vizing.TwelveVertexRankFourAllPartners.Sweep8Part0
import Conjectures.Vizing.TwelveVertexRankFourAllPartners.Sweep8Part1
import Conjectures.Vizing.TwelveVertexRankFourAllPartners.Sweep8Part2
import Conjectures.Vizing.TwelveVertexRankFourAllPartners.Sweep8Part3
import Conjectures.Vizing.TwelveVertexRankFourAllPartners.Sweep8Part4
import Conjectures.Vizing.TwelveVertexRankFourAllPartners.Sweep8Part5

namespace Vizing12

set_option maxHeartbeats 150000000 in
set_option maxRecDepth 200000 in
theorem sends8_0 : Sends 8 mid8 [0, 1, 3, 7, 11, 15, 19, 31, 33, 51, 63, 139, 143, 275, 287, 395] := by
  have hm : (8 : ℕ) ≤ 8 := by decide
  exact
    Sends.cons hm (first_region hm first8_0_0) (by decide +kernel) <|
    Sends.cons hm (first_region hm first8_1_0) (by decide +kernel) <|
    Sends.cons hm (first_region hm first8_2_0) (by decide +kernel) <|
    Sends.cons hm (first_region hm first8_3_0) (by decide +kernel) <|
    Sends.cons hm (first_region hm first8_4_0) (by decide +kernel) <|
    Sends.cons hm (first_region hm first8_5_0) (by decide +kernel) <|
    Sends.cons hm (first_region hm first8_6_0) (by decide +kernel) <|
    Sends.cons hm (first_region hm first8_7_0) (by decide +kernel) <|
    Sends.cons hm (first_region hm first8_8_0) (by decide +kernel) <|
    Sends.cons hm (first_region hm first8_9_0) (by decide +kernel) <|
    Sends.cons hm (first_region hm first8_10_0) (by decide +kernel) <|
    Sends.cons hm (first_region hm first8_11_0) (by decide +kernel) <|
    Sends.cons hm (first_region hm first8_12_0) (by decide +kernel) <|
    Sends.cons hm (first_region hm first8_13_0) (by decide +kernel) <|
    Sends.cons hm (first_region hm first8_14_0) (by decide +kernel) <|
    Sends.cons hm (first_region hm first8_15_0) (by decide +kernel) <|
    Sends.nil

set_option maxHeartbeats 150000000 in
set_option maxRecDepth 200000 in
theorem sends8_1 : Sends 8 mid8 [515, 519, 527, 655, 787, 799, 907, 2187, 2443, 4235, 4239, 4751, 6539, 7051, 8335, 8467] := by
  have hm : (8 : ℕ) ≤ 8 := by decide
  exact
    Sends.cons hm (first_region hm first8_16_0) (by decide +kernel) <|
    Sends.cons hm (first_region hm first8_17_0) (by decide +kernel) <|
    Sends.cons hm (first_region hm first8_18_0) (by decide +kernel) <|
    Sends.cons hm (first_region hm first8_19_0) (by decide +kernel) <|
    Sends.cons hm (first_region hm first8_20_0) (by decide +kernel) <|
    Sends.cons hm (first_region hm first8_21_0) (by decide +kernel) <|
    Sends.cons hm (first_region hm first8_22_0) (by decide +kernel) <|
    Sends.cons hm (first_region hm first8_23_0) (by decide +kernel) <|
    Sends.cons hm (first_region hm first8_24_0) (by decide +kernel) <|
    Sends.cons hm (first_region hm first8_25_0) (by decide +kernel) <|
    Sends.cons hm (first_region hm first8_26_0) (by decide +kernel) <|
    Sends.cons hm (first_region hm first8_27_0) (by decide +kernel) <|
    Sends.cons hm (first_region hm first8_28_0) (by decide +kernel) <|
    Sends.cons hm (first_region hm first8_29_0) (by decide +kernel) <|
    Sends.cons hm (first_region hm first8_30_0) (by decide +kernel) <|
    Sends.cons hm (first_region hm first8_31_0) (by decide +kernel) <|
    Sends.nil

set_option maxHeartbeats 150000000 in
set_option maxRecDepth 200000 in
theorem sends8_2 : Sends 8 mid8 [8479, 8587, 8707, 8711, 8719, 8847, 10635, 12943, 15243, 16395, 16399, 16403, 16415, 16417, 16435, 16447] := by
  have hm : (8 : ℕ) ≤ 8 := by decide
  exact
    Sends.cons hm (first_region hm first8_32_0) (by decide +kernel) <|
    Sends.cons hm (first_region hm first8_33_0) (by decide +kernel) <|
    Sends.cons hm (first_region hm first8_34_0) (by decide +kernel) <|
    Sends.cons hm (first_region hm first8_35_0) (by decide +kernel) <|
    Sends.cons hm (first_region hm first8_36_0) (by decide +kernel) <|
    Sends.cons hm (first_region hm first8_37_0) (by decide +kernel) <|
    Sends.cons hm (first_region hm first8_38_0) (by decide +kernel) <|
    Sends.cons hm (first_region hm first8_39_0) (by decide +kernel) <|
    Sends.cons hm (first_region hm first8_40_0) (by decide +kernel) <|
    Sends.cons hm (first_region hm first8_41_0) (by decide +kernel) <|
    Sends.cons hm (first_region hm first8_42_0) (by decide +kernel) <|
    Sends.cons hm (first_region hm first8_43_0) (by decide +kernel) <|
    Sends.cons hm (first_region hm first8_44_0) (by decide +kernel) <|
    Sends.cons hm (first_region hm first8_45_0) (by decide +kernel) <|
    Sends.cons hm (first_region hm first8_46_0) (by decide +kernel) <|
    Sends.cons hm (first_region hm first8_47_0) (by decide +kernel) <|
    Sends.nil

set_option maxHeartbeats 150000000 in
set_option maxRecDepth 200000 in
theorem sends8_3 : Sends 8 mid8 [16523, 16671, 16779, 16911, 17183, 20619, 24719, 24851, 24863, 24971, 25095, 25103, 25231, 29327, 133259, 133515] := by
  have hm : (8 : ℕ) ≤ 8 := by decide
  exact
    Sends.cons hm (first_region hm first8_48_0) (by decide +kernel) <|
    Sends.cons hm (first_region hm first8_49_0) (by decide +kernel) <|
    Sends.cons hm (first_region hm first8_50_0) (by decide +kernel) <|
    Sends.cons hm (first_region hm first8_51_0) (by decide +kernel) <|
    Sends.cons hm (first_region hm first8_52_0) (by decide +kernel) <|
    Sends.cons hm (first_region hm first8_53_0) (by decide +kernel) <|
    Sends.cons hm (first_region hm first8_54_0) (by decide +kernel) <|
    Sends.cons hm (first_region hm first8_55_0) (by decide +kernel) <|
    Sends.cons hm (first_region hm first8_56_0) (by decide +kernel) <|
    Sends.cons hm (first_region hm first8_57_0) (by decide +kernel) <|
    Sends.cons hm (first_region hm first8_58_0) (by decide +kernel) <|
    Sends.cons hm (first_region hm first8_59_0) (by decide +kernel) <|
    Sends.cons hm (first_region hm first8_60_0) (by decide +kernel) <|
    Sends.cons hm (first_region hm first8_61_0) (by decide +kernel) <|
    Sends.cons hm (first_region hm first8_62_0) (by decide +kernel) <|
    Sends.cons hm (first_region hm first8_63_0) (by decide +kernel) <|
    Sends.nil

set_option maxHeartbeats 150000000 in
set_option maxRecDepth 200000 in
theorem sends8_4 : Sends 8 mid8 [141707, 264587, 266379, 266383, 266895, 268683, 269195, 270479, 282763, 286863, 395403, 403851, 528523, 530827, 532623, 532755] := by
  have hm : (8 : ℕ) ≤ 8 := by decide
  exact
    Sends.cons hm (first_region hm first8_64_0) (by decide +kernel) <|
    Sends.cons hm (first_region hm first8_65_0) (by decide +kernel) <|
    Sends.cons hm (first_region hm first8_66_0) (by decide +kernel) <|
    Sends.cons hm (first_region hm first8_67_0) (by decide +kernel) <|
    Sends.cons hm (first_region hm first8_68_0) (by decide +kernel) <|
    Sends.cons hm (first_region hm first8_69_0) (by decide +kernel) <|
    Sends.cons hm (first_region hm first8_70_0) (by decide +kernel) <|
    Sends.cons hm (first_region hm first8_71_0) (by decide +kernel) <|
    Sends.cons hm (first_region hm first8_72_0) (by decide +kernel) <|
    Sends.cons hm (first_region hm first8_73_0) (by decide +kernel) <|
    Sends.cons hm (first_region hm first8_74_0) (by decide +kernel) <|
    Sends.cons hm (first_region hm first8_75_0) (by decide +kernel) <|
    Sends.cons hm (first_region hm first8_76_0) (by decide +kernel) <|
    Sends.cons hm (first_region hm first8_77_0) (by decide +kernel) <|
    Sends.cons hm (first_region hm first8_78_0) (by decide +kernel) <|
    Sends.cons hm (first_region hm first8_79_0) (by decide +kernel) <|
    Sends.nil

set_option maxHeartbeats 150000000 in
set_option maxRecDepth 200000 in
theorem sends8_5 : Sends 8 mid8 [532767, 532875, 532999, 533007, 533135, 537231, 540683, 540687, 540691, 540703, 540723, 540735, 540811, 540959, 541199, 544907] := by
  have hm : (8 : ℕ) ≤ 8 := by decide
  exact
    Sends.cons hm (first_region hm first8_80_0) (by decide +kernel) <|
    Sends.cons hm (first_region hm first8_81_0) (by decide +kernel) <|
    Sends.cons hm (first_region hm first8_82_0) (by decide +kernel) <|
    Sends.cons hm (first_region hm first8_83_0) (by decide +kernel) <|
    Sends.cons hm (first_region hm first8_84_0) (by decide +kernel) <|
    Sends.cons hm (first_region hm first8_85_0) (by decide +kernel) <|
    Sends.cons hm (first_region hm first8_86_0) (by decide +kernel) <|
    Sends.cons hm (first_region hm first8_87_0) (by decide +kernel) <|
    Sends.cons hm (first_region hm first8_88_0) (by decide +kernel) <|
    Sends.cons hm (first_region hm first8_89_0) (by decide +kernel) <|
    Sends.cons hm (first_region hm first8_90_0) (by decide +kernel) <|
    Sends.cons hm (first_region hm first8_91_0) (by decide +kernel) <|
    Sends.cons hm (first_region hm first8_92_0) (by decide +kernel) <|
    Sends.cons hm (first_region hm first8_93_0) (by decide +kernel) <|
    Sends.cons hm (first_region hm first8_94_0) (by decide +kernel) <|
    Sends.cons hm (first_region hm first8_95_0) (by decide +kernel) <|
    Sends.nil

set_option maxHeartbeats 150000000 in
set_option maxRecDepth 200000 in
theorem sends8_6 : Sends 8 mid8 [549151, 657547, 790671, 791183, 792971, 807051, 811151, 919691, 1048715, 1048719, 1048851, 1048863, 1048971, 1049091, 1049095, 1049103] := by
  have hm : (8 : ℕ) ≤ 8 := by decide
  exact
    Sends.cons hm (first_region hm first8_96_0) (by decide +kernel) <|
    Sends.cons hm (first_region hm first8_97_0) (by decide +kernel) <|
    Sends.cons hm (first_region hm first8_98_0) (by decide +kernel) <|
    Sends.cons hm (first_region hm first8_99_0) (by decide +kernel) <|
    Sends.cons hm (first_region hm first8_100_0) (by decide +kernel) <|
    Sends.cons hm (first_region hm first8_101_0) (by decide +kernel) <|
    Sends.cons hm (first_region hm first8_102_0) (by decide +kernel) <|
    Sends.cons hm (first_region hm first8_103_0) (by decide +kernel) <|
    Sends.cons hm (first_region hm first8_104_0) (by decide +kernel) <|
    Sends.cons hm (first_region hm first8_105_0) (by decide +kernel) <|
    Sends.cons hm (first_region hm first8_106_0) (by decide +kernel) <|
    Sends.cons hm (first_region hm first8_107_0) (by decide +kernel) <|
    Sends.cons hm (first_region hm first8_108_0) (by decide +kernel) <|
    Sends.cons hm (first_region hm first8_109_0) (by decide +kernel) <|
    Sends.cons hm (first_region hm first8_110_0) (by decide +kernel) <|
    Sends.cons hm (first_region hm first8_111_0) (by decide +kernel) <|
    Sends.nil

set_option maxHeartbeats 150000000 in
set_option maxRecDepth 200000 in
theorem sends8_7 : Sends 8 mid8 [1049231, 1049363, 1049375, 1049483, 1053327, 1056911, 1057163, 1057423, 1065099, 1065247, 1065487, 1065759, 1073295, 1182091, 1190283, 1313163] := by
  have hm : (8 : ℕ) ≤ 8 := by decide
  exact
    Sends.cons hm (first_region hm first8_112_0) (by decide +kernel) <|
    Sends.cons hm (first_region hm first8_113_0) (by decide +kernel) <|
    Sends.cons hm (first_region hm first8_114_0) (by decide +kernel) <|
    Sends.cons hm (first_region hm first8_115_0) (by decide +kernel) <|
    Sends.cons hm (first_region hm first8_116_0) (by decide +kernel) <|
    Sends.cons hm (first_region hm first8_117_0) (by decide +kernel) <|
    Sends.cons hm (first_region hm first8_118_0) (by decide +kernel) <|
    Sends.cons hm (first_region hm first8_119_0) (by decide +kernel) <|
    Sends.cons hm (first_region hm first8_120_0) (by decide +kernel) <|
    Sends.cons hm (first_region hm first8_121_0) (by decide +kernel) <|
    Sends.cons hm (first_region hm first8_122_0) (by decide +kernel) <|
    Sends.cons hm (first_region hm first8_123_0) (by decide +kernel) <|
    Sends.cons hm (first_region hm first8_124_0) (by decide +kernel) <|
    Sends.cons hm (first_region hm first8_125_0) (by decide +kernel) <|
    Sends.cons hm (first_region hm first8_126_0) (by decide +kernel) <|
    Sends.cons hm (first_region hm first8_127_0) (by decide +kernel) <|
    Sends.nil

set_option maxHeartbeats 150000000 in
set_option maxRecDepth 200000 in
theorem sends8_8 : Sends 8 mid8 [1315471, 1317771, 1319055, 1335439, 1577099, 1581199, 1581331, 1581343, 1581451, 1581575, 1581583, 1581711, 1585807, 1589259, 1589263, 1589279] := by
  have hm : (8 : ℕ) ≤ 8 := by decide
  exact
    Sends.cons hm (first_region hm first8_128_0) (by decide +kernel) <|
    Sends.cons hm (first_region hm first8_129_0) (by decide +kernel) <|
    Sends.cons hm (first_region hm first8_130_0) (by decide +kernel) <|
    Sends.cons hm (first_region hm first8_131_0) (by decide +kernel) <|
    Sends.cons hm (first_region hm first8_132_0) (by decide +kernel) <|
    Sends.cons hm (first_region hm first8_133_0) (by decide +kernel) <|
    Sends.cons hm (first_region hm first8_134_0) (by decide +kernel) <|
    Sends.cons hm (first_region hm first8_135_0) (by decide +kernel) <|
    Sends.cons hm (first_region hm first8_136_0) (by decide +kernel) <|
    Sends.cons hm (first_region hm first8_137_0) (by decide +kernel) <|
    Sends.cons hm (first_region hm first8_138_0) (by decide +kernel) <|
    Sends.cons hm (first_region hm first8_139_0) (by decide +kernel) <|
    Sends.cons hm (first_region hm first8_140_0) (by decide +kernel) <|
    Sends.cons hm (first_region hm first8_141_0) (by decide +kernel) <|
    Sends.cons hm (first_region hm first8_142_0) (by decide +kernel) <|
    Sends.cons hm (first_region hm first8_143_0) (by decide +kernel) <|
    Sends.nil

set_option maxHeartbeats 150000000 in
set_option maxRecDepth 200000 in
theorem sends8_9 : Sends 8 mid8 [1589311, 1589535, 1589775, 1597727, 1839247, 1839759, 8521867, 9046155, 16910475, 16910731, 16918923, 17041803, 17043599, 17045899, 17434763, 17567887] := by
  have hm : (8 : ℕ) ≤ 8 := by decide
  exact
    Sends.cons hm (first_region hm first8_144_0) (by decide +kernel) <|
    Sends.cons hm (first_region hm first8_145_0) (by decide +kernel) <|
    Sends.cons hm (first_region hm first8_146_0) (by decide +kernel) <|
    Sends.cons hm (first_region hm first8_147_0) (by decide +kernel) <|
    Sends.cons hm (first_region hm first8_148_0) (by decide +kernel) <|
    Sends.cons hm (first_region hm first8_149_0) (by decide +kernel) <|
    Sends.cons hm (first_region hm first8_150_0) (by decide +kernel) <|
    Sends.cons hm (first_region hm first8_151_0) (by decide +kernel) <|
    Sends.cons hm (first_region hm first8_152_0) (by decide +kernel) <|
    Sends.cons hm (first_region hm first8_153_0) (by decide +kernel) <|
    Sends.cons hm (first_region hm first8_154_0) (by decide +kernel) <|
    Sends.cons hm (first_region hm first8_155_0) (by decide +kernel) <|
    Sends.cons hm (first_region hm first8_156_0) (by decide +kernel) <|
    Sends.cons hm (first_region hm first8_157_0) (by decide +kernel) <|
    Sends.cons hm (first_region hm first8_158_0) (by decide +kernel) <|
    Sends.cons hm (first_region hm first8_159_0) (by decide +kernel) <|
    Sends.nil

set_option maxHeartbeats 150000000 in
set_option maxRecDepth 200000 in
theorem sends8_10 : Sends 8 mid8 [17570187, 17959307, 18090379, 18616463, 33687691, 33687947, 33696139, 33820811, 33820815, 33821327, 33823115, 33824911, 33837195, 33841295, 33949835, 34082955] := by
  have hm : (8 : ℕ) ≤ 8 := by decide
  exact
    Sends.cons hm (first_region hm first8_160_0) (by decide +kernel) <|
    Sends.cons hm (first_region hm first8_161_0) (by decide +kernel) <|
    Sends.cons hm (first_region hm first8_162_0) (by decide +kernel) <|
    Sends.cons hm (first_region hm first8_163_0) (by decide +kernel) <|
    Sends.cons hm (first_region hm first8_164_0) (by decide +kernel) <|
    Sends.cons hm (first_region hm first8_165_0) (by decide +kernel) <|
    Sends.cons hm (first_region hm first8_166_0) (by decide +kernel) <|
    Sends.cons hm (first_region hm first8_167_0) (by decide +kernel) <|
    Sends.cons hm (first_region hm first8_168_0) (by decide +kernel) <|
    Sends.cons hm (first_region hm first8_169_0) (by decide +kernel) <|
    Sends.cons hm (first_region hm first8_170_0) (by decide +kernel) <|
    Sends.cons hm (first_region hm first8_171_0) (by decide +kernel) <|
    Sends.cons hm (first_region hm first8_172_0) (by decide +kernel) <|
    Sends.cons hm (first_region hm first8_173_0) (by decide +kernel) <|
    Sends.cons hm (first_region hm first8_174_0) (by decide +kernel) <|
    Sends.cons hm (first_region hm first8_175_0) (by decide +kernel) <|
    Sends.nil

set_option maxHeartbeats 150000000 in
set_option maxRecDepth 200000 in
theorem sends8_11 : Sends 8 mid8 [34087439, 34869903, 34873487, 34889871, 35131531, 35136015, 42600587, 50465163, 50473355, 51122319, 51513739, 51521931, 52170895, 67242379, 67373451, 67375759] := by
  have hm : (8 : ℕ) ≤ 8 := by decide
  exact
    Sends.cons hm (first_region hm first8_176_0) (by decide +kernel) <|
    Sends.cons hm (first_region hm first8_177_0) (by decide +kernel) <|
    Sends.cons hm (first_region hm first8_178_0) (by decide +kernel) <|
    Sends.cons hm (first_region hm first8_179_0) (by decide +kernel) <|
    Sends.cons hm (first_region hm first8_180_0) (by decide +kernel) <|
    Sends.cons hm (first_region hm first8_181_0) (by decide +kernel) <|
    Sends.cons hm (first_region hm first8_182_0) (by decide +kernel) <|
    Sends.cons hm (first_region hm first8_183_0) (by decide +kernel) <|
    Sends.cons hm (first_region hm first8_184_0) (by decide +kernel) <|
    Sends.cons hm (first_region hm first8_185_0) (by decide +kernel) <|
    Sends.cons hm (first_region hm first8_186_0) (by decide +kernel) <|
    Sends.cons hm (first_region hm first8_187_0) (by decide +kernel) <|
    Sends.cons hm (first_region hm first8_188_0) (by decide +kernel) <|
    Sends.cons hm (first_region hm first8_189_0) (by decide +kernel) <|
    Sends.cons hm (first_region hm first8_190_0) (by decide +kernel) <|
    Sends.cons hm (first_region hm first8_191_0) (by decide +kernel) <|
    Sends.nil

set_option maxHeartbeats 150000000 in
set_option maxRecDepth 200000 in
theorem sends8_12 : Sends 8 mid8 [67379343, 67395727, 67637387, 67639691, 67641487, 67641619, 67641631, 67641739, 67641863, 67641871, 67641999, 67646095, 67649547, 67649551, 67649555, 67649567] := by
  have hm : (8 : ℕ) ≤ 8 := by decide
  exact
    Sends.cons hm (first_region hm first8_192_0) (by decide +kernel) <|
    Sends.cons hm (first_region hm first8_193_0) (by decide +kernel) <|
    Sends.cons hm (first_region hm first8_194_0) (by decide +kernel) <|
    Sends.cons hm (first_region hm first8_195_0) (by decide +kernel) <|
    Sends.cons hm (first_region hm first8_196_0) (by decide +kernel) <|
    Sends.cons hm (first_region hm first8_197_0) (by decide +kernel) <|
    Sends.cons hm (first_region hm first8_198_0) (by decide +kernel) <|
    Sends.cons hm (first_region hm first8_199_0) (by decide +kernel) <|
    Sends.cons hm (first_region hm first8_200_0) (by decide +kernel) <|
    Sends.cons hm (first_region hm first8_201_0) (by decide +kernel) <|
    Sends.cons hm (first_region hm first8_202_0) (by decide +kernel) <|
    Sends.cons hm (first_region hm first8_203_0) (by decide +kernel) <|
    Sends.cons hm (first_region hm first8_204_0) (by decide +kernel) <|
    Sends.cons hm (first_region hm first8_205_0) (by decide +kernel) <|
    Sends.cons hm (first_region hm first8_206_0) (by decide +kernel) <|
    Sends.cons hm (first_region hm first8_207_0) (by decide +kernel) <|
    Sends.nil

set_option maxHeartbeats 150000000 in
set_option maxRecDepth 200000 in
theorem sends8_13 : Sends 8 mid8 [67649587, 67649599, 67649823, 67650063, 67658015, 67899535, 67900047, 67901835, 67920015, 68028555, 68157579, 68157583, 68157715, 68157727, 68157835, 68157967] := by
  have hm : (8 : ℕ) ≤ 8 := by decide
  exact
    Sends.cons hm (first_region hm first8_208_0) (by decide +kernel) <|
    Sends.cons hm (first_region hm first8_209_0) (by decide +kernel) <|
    Sends.cons hm (first_region hm first8_210_0) (by decide +kernel) <|
    Sends.cons hm (first_region hm first8_211_0) (by decide +kernel) <|
    Sends.cons hm (first_region hm first8_212_0) (by decide +kernel) <|
    Sends.cons hm (first_region hm first8_213_0) (by decide +kernel) <|
    Sends.cons hm (first_region hm first8_214_0) (by decide +kernel) <|
    Sends.cons hm (first_region hm first8_215_0) (by decide +kernel) <|
    Sends.cons hm (first_region hm first8_216_0) (by decide +kernel) <|
    Sends.cons hm (first_region hm first8_217_0) (by decide +kernel) <|
    Sends.cons hm (first_region hm first8_218_0) (by decide +kernel) <|
    Sends.cons hm (first_region hm first8_219_0) (by decide +kernel) <|
    Sends.cons hm (first_region hm first8_220_0) (by decide +kernel) <|
    Sends.cons hm (first_region hm first8_221_0) (by decide +kernel) <|
    Sends.cons hm (first_region hm first8_222_0) (by decide +kernel) <|
    Sends.cons hm (first_region hm first8_223_0) (by decide +kernel) <|
    Sends.nil

set_option maxHeartbeats 150000000 in
set_option maxRecDepth 200000 in
theorem sends8_14 : Sends 8 mid8 [68158095, 68158227, 68158239, 68158347, 68162191, 68166027, 68290955, 68424335, 68690315, 68948623, 76155019, 84019595, 84543627, 84676751, 84679051, 85068171] := by
  have hm : (8 : ℕ) ≤ 8 := by decide
  exact
    Sends.cons hm (first_region hm first8_224_0) (by decide +kernel) <|
    Sends.cons hm (first_region hm first8_225_0) (by decide +kernel) <|
    Sends.cons hm (first_region hm first8_226_0) (by decide +kernel) <|
    Sends.cons hm (first_region hm first8_227_0) (by decide +kernel) <|
    Sends.cons hm (first_region hm first8_228_0) (by decide +kernel) <|
    Sends.cons hm (first_region hm first8_229_0) (by decide +kernel) <|
    Sends.cons hm (first_region hm first8_230_0) (by decide +kernel) <|
    Sends.cons hm (first_region hm first8_231_0) (by decide +kernel) <|
    Sends.cons hm (first_region hm first8_232_0) (by decide +kernel) <|
    Sends.cons hm (first_region hm first8_233_0) (by decide +kernel) <|
    Sends.cons hm (first_region hm first8_234_0) (by decide +kernel) <|
    Sends.cons hm (first_region hm first8_235_0) (by decide +kernel) <|
    Sends.cons hm (first_region hm first8_236_0) (by decide +kernel) <|
    Sends.cons hm (first_region hm first8_237_0) (by decide +kernel) <|
    Sends.cons hm (first_region hm first8_238_0) (by decide +kernel) <|
    Sends.cons hm (first_region hm first8_239_0) (by decide +kernel) <|
    Sends.nil

set_option maxHeartbeats 150000000 in
set_option maxRecDepth 200000 in
theorem sends8_15 : Sends 8 mid8 [85199243, 100929675, 100933775, 101058699, 101978767, 102244879, 119279759, 134219915, 134220171, 134221963, 134221967, 134222479, 134224267, 134224779, 134226063, 134226195] := by
  have hm : (8 : ℕ) ≤ 8 := by decide
  exact
    Sends.cons hm (first_region hm first8_240_0) (by decide +kernel) <|
    Sends.cons hm (first_region hm first8_241_0) (by decide +kernel) <|
    Sends.cons hm (first_region hm first8_242_0) (by decide +kernel) <|
    Sends.cons hm (first_region hm first8_243_0) (by decide +kernel) <|
    Sends.cons hm (first_region hm first8_244_0) (by decide +kernel) <|
    Sends.cons hm (first_region hm first8_245_0) (by decide +kernel) <|
    Sends.cons hm (first_region hm first8_246_0) (by decide +kernel) <|
    Sends.cons hm (first_region hm first8_247_0) (by decide +kernel) <|
    Sends.cons hm (first_region hm first8_248_0) (by decide +kernel) <|
    Sends.cons hm (first_region hm first8_249_0) (by decide +kernel) <|
    Sends.cons hm (first_region hm first8_250_0) (by decide +kernel) <|
    Sends.cons hm (first_region hm first8_251_0) (by decide +kernel) <|
    Sends.cons hm (first_region hm first8_252_0) (by decide +kernel) <|
    Sends.cons hm (first_region hm first8_253_0) (by decide +kernel) <|
    Sends.cons hm (first_region hm first8_254_0) (by decide +kernel) <|
    Sends.cons hm (first_region hm first8_255_0) (by decide +kernel) <|
    Sends.nil

set_option maxHeartbeats 150000000 in
set_option maxRecDepth 200000 in
theorem sends8_16 : Sends 8 mid8 [134226207, 134226315, 134226435, 134226439, 134226447, 134226575, 134228363, 134230671, 134232971, 134234123, 134234127, 134234131, 134234143, 134234145, 134234163, 134234175] := by
  have hm : (8 : ℕ) ≤ 8 := by decide
  exact
    Sends.cons hm (first_region hm first8_256_0) (by decide +kernel) <|
    Sends.cons hm (first_region hm first8_257_0) (by decide +kernel) <|
    Sends.cons hm (first_region hm first8_258_0) (by decide +kernel) <|
    Sends.cons hm (first_region hm first8_259_0) (by decide +kernel) <|
    Sends.cons hm (first_region hm first8_260_0) (by decide +kernel) <|
    Sends.cons hm (first_region hm first8_261_0) (by decide +kernel) <|
    Sends.cons hm (first_region hm first8_262_0) (by decide +kernel) <|
    Sends.cons hm (first_region hm first8_263_0) (by decide +kernel) <|
    Sends.cons hm (first_region hm first8_264_0) (by decide +kernel) <|
    Sends.cons hm (first_region hm first8_265_0) (by decide +kernel) <|
    Sends.cons hm (first_region hm first8_266_0) (by decide +kernel) <|
    Sends.cons hm (first_region hm first8_267_0) (by decide +kernel) <|
    Sends.cons hm (first_region hm first8_268_0) (by decide +kernel) <|
    Sends.cons hm (first_region hm first8_269_0) (by decide +kernel) <|
    Sends.cons hm (first_region hm first8_270_0) (by decide +kernel) <|
    Sends.cons hm (first_region hm first8_271_0) (by decide +kernel) <|
    Sends.nil

set_option maxHeartbeats 150000000 in
set_option maxRecDepth 200000 in
theorem sends8_17 : Sends 8 mid8 [134234251, 134234399, 134234507, 134234639, 134234911, 134238347, 134242447, 134242579, 134242591, 134242699, 134242823, 134242831, 134242959, 134247055, 134350987, 134359435] := by
  have hm : (8 : ℕ) ≤ 8 := by decide
  exact
    Sends.cons hm (first_region hm first8_272_0) (by decide +kernel) <|
    Sends.cons hm (first_region hm first8_273_0) (by decide +kernel) <|
    Sends.cons hm (first_region hm first8_274_0) (by decide +kernel) <|
    Sends.cons hm (first_region hm first8_275_0) (by decide +kernel) <|
    Sends.cons hm (first_region hm first8_276_0) (by decide +kernel) <|
    Sends.cons hm (first_region hm first8_277_0) (by decide +kernel) <|
    Sends.cons hm (first_region hm first8_278_0) (by decide +kernel) <|
    Sends.cons hm (first_region hm first8_279_0) (by decide +kernel) <|
    Sends.cons hm (first_region hm first8_280_0) (by decide +kernel) <|
    Sends.cons hm (first_region hm first8_281_0) (by decide +kernel) <|
    Sends.cons hm (first_region hm first8_282_0) (by decide +kernel) <|
    Sends.cons hm (first_region hm first8_283_0) (by decide +kernel) <|
    Sends.cons hm (first_region hm first8_284_0) (by decide +kernel) <|
    Sends.cons hm (first_region hm first8_285_0) (by decide +kernel) <|
    Sends.cons hm (first_region hm first8_286_0) (by decide +kernel) <|
    Sends.cons hm (first_region hm first8_287_0) (by decide +kernel) <|
    Sends.nil

set_option maxHeartbeats 150000000 in
set_option maxRecDepth 200000 in
theorem sends8_18 : Sends 8 mid8 [134482315, 134484111, 134484623, 134486411, 134486923, 134500491, 134504591, 134746251, 134750495, 134750603, 134750735, 134754959, 134766879, 134875275, 135271055, 135274639] := by
  have hm : (8 : ℕ) ≤ 8 := by decide
  exact
    Sends.cons hm (first_region hm first8_288_0) (by decide +kernel) <|
    Sends.cons hm (first_region hm first8_289_0) (by decide +kernel) <|
    Sends.cons hm (first_region hm first8_290_0) (by decide +kernel) <|
    Sends.cons hm (first_region hm first8_291_0) (by decide +kernel) <|
    Sends.cons hm (first_region hm first8_292_0) (by decide +kernel) <|
    Sends.cons hm (first_region hm first8_293_0) (by decide +kernel) <|
    Sends.cons hm (first_region hm first8_294_0) (by decide +kernel) <|
    Sends.cons hm (first_region hm first8_295_0) (by decide +kernel) <|
    Sends.cons hm (first_region hm first8_296_0) (by decide +kernel) <|
    Sends.cons hm (first_region hm first8_297_0) (by decide +kernel) <|
    Sends.cons hm (first_region hm first8_298_0) (by decide +kernel) <|
    Sends.cons hm (first_region hm first8_299_0) (by decide +kernel) <|
    Sends.cons hm (first_region hm first8_300_0) (by decide +kernel) <|
    Sends.cons hm (first_region hm first8_301_0) (by decide +kernel) <|
    Sends.cons hm (first_region hm first8_302_0) (by decide +kernel) <|
    Sends.cons hm (first_region hm first8_303_0) (by decide +kernel) <|
    Sends.nil

set_option maxHeartbeats 150000000 in
set_option maxRecDepth 200000 in
theorem sends8_19 : Sends 8 mid8 [135274891, 135275151, 135282827, 135282975, 135283215, 135283487, 135291023, 135408011, 135530891, 135535499, 151128203, 151136651, 151261327, 151652491, 167905419, 167913867] := by
  have hm : (8 : ℕ) ≤ 8 := by decide
  exact
    Sends.cons hm (first_region hm first8_304_0) (by decide +kernel) <|
    Sends.cons hm (first_region hm first8_305_0) (by decide +kernel) <|
    Sends.cons hm (first_region hm first8_306_0) (by decide +kernel) <|
    Sends.cons hm (first_region hm first8_307_0) (by decide +kernel) <|
    Sends.cons hm (first_region hm first8_308_0) (by decide +kernel) <|
    Sends.cons hm (first_region hm first8_309_0) (by decide +kernel) <|
    Sends.cons hm (first_region hm first8_310_0) (by decide +kernel) <|
    Sends.cons hm (first_region hm first8_311_0) (by decide +kernel) <|
    Sends.cons hm (first_region hm first8_312_0) (by decide +kernel) <|
    Sends.cons hm (first_region hm first8_313_0) (by decide +kernel) <|
    Sends.cons hm (first_region hm first8_314_0) (by decide +kernel) <|
    Sends.cons hm (first_region hm first8_315_0) (by decide +kernel) <|
    Sends.cons hm (first_region hm first8_316_0) (by decide +kernel) <|
    Sends.cons hm (first_region hm first8_317_0) (by decide +kernel) <|
    Sends.cons hm (first_region hm first8_318_0) (by decide +kernel) <|
    Sends.cons hm (first_region hm first8_319_0) (by decide +kernel) <|
    Sends.nil

set_option maxHeartbeats 150000000 in
set_option maxRecDepth 200000 in
theorem sends8_20 : Sends 8 mid8 [168038543, 168039055, 168040843, 168054923, 168059023, 168305167, 184691083, 185739659, 201460107, 201591179, 201593487, 201597071, 201613455, 201855115, 201859215, 201859347] := by
  have hm : (8 : ℕ) ≤ 8 := by decide
  exact
    Sends.cons hm (first_region hm first8_320_0) (by decide +kernel) <|
    Sends.cons hm (first_region hm first8_321_0) (by decide +kernel) <|
    Sends.cons hm (first_region hm first8_322_0) (by decide +kernel) <|
    Sends.cons hm (first_region hm first8_323_0) (by decide +kernel) <|
    Sends.cons hm (first_region hm first8_324_0) (by decide +kernel) <|
    Sends.cons hm (first_region hm first8_325_0) (by decide +kernel) <|
    Sends.cons hm (first_region hm first8_326_0) (by decide +kernel) <|
    Sends.cons hm (first_region hm first8_327_0) (by decide +kernel) <|
    Sends.cons hm (first_region hm first8_328_0) (by decide +kernel) <|
    Sends.cons hm (first_region hm first8_329_0) (by decide +kernel) <|
    Sends.cons hm (first_region hm first8_330_0) (by decide +kernel) <|
    Sends.cons hm (first_region hm first8_331_0) (by decide +kernel) <|
    Sends.cons hm (first_region hm first8_332_0) (by decide +kernel) <|
    Sends.cons hm (first_region hm first8_333_0) (by decide +kernel) <|
    Sends.cons hm (first_region hm first8_334_0) (by decide +kernel) <|
    Sends.cons hm (first_region hm first8_335_0) (by decide +kernel) <|
    Sends.nil

set_option maxHeartbeats 150000000 in
set_option maxRecDepth 200000 in
theorem sends8_21 : Sends 8 mid8 [201859359, 201859467, 201859591, 201859599, 201859727, 201863823, 201867275, 201867279, 201867295, 201867315, 201867327, 201867551, 201867791, 201875743, 202137743, 202375307] := by
  have hm : (8 : ℕ) ≤ 8 := by decide
  exact
    Sends.cons hm (first_region hm first8_336_0) (by decide +kernel) <|
    Sends.cons hm (first_region hm first8_337_0) (by decide +kernel) <|
    Sends.cons hm (first_region hm first8_338_0) (by decide +kernel) <|
    Sends.cons hm (first_region hm first8_339_0) (by decide +kernel) <|
    Sends.cons hm (first_region hm first8_340_0) (by decide +kernel) <|
    Sends.cons hm (first_region hm first8_341_0) (by decide +kernel) <|
    Sends.cons hm (first_region hm first8_342_0) (by decide +kernel) <|
    Sends.cons hm (first_region hm first8_343_0) (by decide +kernel) <|
    Sends.cons hm (first_region hm first8_344_0) (by decide +kernel) <|
    Sends.cons hm (first_region hm first8_345_0) (by decide +kernel) <|
    Sends.cons hm (first_region hm first8_346_0) (by decide +kernel) <|
    Sends.cons hm (first_region hm first8_347_0) (by decide +kernel) <|
    Sends.cons hm (first_region hm first8_348_0) (by decide +kernel) <|
    Sends.cons hm (first_region hm first8_349_0) (by decide +kernel) <|
    Sends.cons hm (first_region hm first8_350_0) (by decide +kernel) <|
    Sends.cons hm (first_region hm first8_351_0) (by decide +kernel) <|
    Sends.nil

set_option maxHeartbeats 150000000 in
set_option maxRecDepth 200000 in
theorem sends8_22 : Sends 8 mid8 [202375311, 202375455, 202375563, 202375695, 202375823, 202375967, 202376075, 202379919, 218237323, 218761355] := by
  have hm : (8 : ℕ) ≤ 8 := by decide
  exact
    Sends.cons hm (first_region hm first8_352_0) (by decide +kernel) <|
    Sends.cons hm (first_region hm first8_353_0) (by decide +kernel) <|
    Sends.cons hm (first_region hm first8_354_0) (by decide +kernel) <|
    Sends.cons hm (first_region hm first8_355_0) (by decide +kernel) <|
    Sends.cons hm (first_region hm first8_356_0) (by decide +kernel) <|
    Sends.cons hm (first_region hm first8_357_0) (by decide +kernel) <|
    Sends.cons hm (first_region hm first8_358_0) (by decide +kernel) <|
    Sends.cons hm (first_region hm first8_359_0) (by decide +kernel) <|
    Sends.cons hm (first_region hm first8_360_0) (by decide +kernel) <|
    Sends.cons hm (first_region hm first8_361_0) (by decide +kernel) <|
    Sends.nil

set_option maxRecDepth 200000 in
set_option maxHeartbeats 150000000 in
theorem sends8 : Sends 8 mid8 (aTable 8) :=
  (Sends.append (Sends.append (Sends.append (Sends.append sends8_0
      sends8_1)
      (Sends.append sends8_2
      (Sends.append sends8_3
      sends8_4)))
      (Sends.append (Sends.append sends8_5
      (Sends.append sends8_6
      sends8_7))
      (Sends.append sends8_8
      (Sends.append sends8_9
      sends8_10))))
      (Sends.append (Sends.append (Sends.append sends8_11
      (Sends.append sends8_12
      sends8_13))
      (Sends.append sends8_14
      (Sends.append sends8_15
      sends8_16)))
      (Sends.append (Sends.append sends8_17
      (Sends.append sends8_18
      sends8_19))
      (Sends.append sends8_20
      (Sends.append sends8_21
      sends8_22)))))

end Vizing12
