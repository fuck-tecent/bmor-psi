import Conjectures.EmberEdisonNumberTheory.BuchstabK2FineOrdinaryDpFast.BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.LoopRSplit
import Conjectures.EmberEdisonNumberTheory.BuchstabK2FineOrdinaryDpFast.BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.StepHelpers
import Conjectures.EmberEdisonNumberTheory.BuchstabK2OrdSegT8LCData001.Archive
import Conjectures.EmberEdisonNumberTheory.BuchstabK2OrdSegT8LCSteps001.Archive
import Conjectures.EmberEdisonNumberTheory.BuchstabK2OrdSegT8LCSteps002.Archive
import Conjectures.EmberEdisonNumberTheory.BuchstabK2OrdSegT8LCSteps003.Archive


namespace BuchstabSwitchingK2.FiniteSlabs
namespace TrajT8L

set_option maxRecDepth 16384 in
theorem c_0_eq : runCountDp18 (bins18For 8) 0 982 = c_0 := rfl

set_option maxRecDepth 16384 in
theorem c_25_eq : runCountDp18 (bins18For 8) 25 982 = c_25 := runCountDp18_step (by decide) c_0_eq cstep_25
set_option maxRecDepth 16384 in
theorem c_31_eq : runCountDp18 (bins18For 8) 31 982 = c_31 := runCountDp18_step (by decide) c_25_eq cstep_31
set_option maxRecDepth 16384 in
theorem c_35_eq : runCountDp18 (bins18For 8) 35 982 = c_35 := runCountDp18_step (by decide) c_31_eq cstep_35
set_option maxRecDepth 16384 in
theorem c_38_eq : runCountDp18 (bins18For 8) 38 982 = c_38 := runCountDp18_step (by decide) c_35_eq cstep_38
set_option maxRecDepth 16384 in
theorem c_40_eq : runCountDp18 (bins18For 8) 40 982 = c_40 := runCountDp18_step (by decide) c_38_eq cstep_40
set_option maxRecDepth 16384 in
theorem c_42_eq : runCountDp18 (bins18For 8) 42 982 = c_42 := runCountDp18_step (by decide) c_40_eq cstep_42
set_option maxRecDepth 16384 in
theorem c_43_eq : runCountDp18 (bins18For 8) 43 982 = c_43 := runCountDp18_step (by decide) c_42_eq cstep_43
set_option maxRecDepth 16384 in
theorem c_44_eq : runCountDp18 (bins18For 8) 44 982 = c_44 := runCountDp18_step (by decide) c_43_eq cstep_44
set_option maxRecDepth 16384 in
theorem c_45_eq : runCountDp18 (bins18For 8) 45 982 = c_45 := runCountDp18_step (by decide) c_44_eq cstep_45
set_option maxRecDepth 16384 in
theorem c_46_eq : runCountDp18 (bins18For 8) 46 982 = c_46 := runCountDp18_step (by decide) c_45_eq cstep_46
set_option maxRecDepth 16384 in
theorem c_47_eq : runCountDp18 (bins18For 8) 47 982 = c_47 := runCountDp18_step (by decide) c_46_eq cstep_47
set_option maxRecDepth 16384 in
theorem c_48_eq : runCountDp18 (bins18For 8) 48 982 = c_48 := runCountDp18_step (by decide) c_47_eq cstep_48
set_option maxRecDepth 16384 in
theorem c_49_eq : runCountDp18 (bins18For 8) 49 982 = c_49 := runCountDp18_step (by decide) c_48_eq cstep_49
set_option maxRecDepth 16384 in
theorem c_50_eq : runCountDp18 (bins18For 8) 50 982 = c_50 := runCountDp18_step (by decide) c_49_eq cstep_50
set_option maxRecDepth 16384 in
theorem c_51_eq : runCountDp18 (bins18For 8) 51 982 = c_51 := runCountDp18_step (by decide) c_50_eq cstep_51
set_option maxRecDepth 16384 in
theorem cr_52_0_eq : addCountBin18.loopR c_51 52 1 cpref_52_0 c_51 = cr_52_0 := crstep_52_0
set_option maxRecDepth 16384 in
theorem cr_52_1_eq : addCountBin18.loopR c_51 52 1 cpref_52_1 c_51 = c_52 := cnt_loopR_step cr_52_0_eq crstep_52_1
set_option maxRecDepth 16384 in
theorem c_52_eq : runCountDp18 (bins18For 8) 52 982 = c_52 := runCountDp18_oneBin_of_loopR c_51_eq cnonempty_52 crmax_52 ccoeffs_52 cr_52_1_eq
set_option maxRecDepth 16384 in
theorem c_53_eq : runCountDp18 (bins18For 8) 53 982 = c_53 := runCountDp18_step (by decide) c_52_eq cstep_53
set_option maxRecDepth 16384 in
theorem c_54_eq : runCountDp18 (bins18For 8) 54 982 = c_54 := runCountDp18_step (by decide) c_53_eq cstep_54
set_option maxRecDepth 16384 in
theorem c_55_eq : runCountDp18 (bins18For 8) 55 982 = c_55 := runCountDp18_step (by decide) c_54_eq cstep_55
set_option maxRecDepth 16384 in
theorem c_56_eq : runCountDp18 (bins18For 8) 56 982 = c_56 := runCountDp18_step (by decide) c_55_eq cstep_56
set_option maxRecDepth 16384 in
theorem c_57_eq : runCountDp18 (bins18For 8) 57 982 = c_57 := runCountDp18_step (by decide) c_56_eq cstep_57
set_option maxRecDepth 16384 in
theorem c_58_eq : runCountDp18 (bins18For 8) 58 982 = c_58 := runCountDp18_step (by decide) c_57_eq cstep_58
set_option maxRecDepth 16384 in
theorem c_59_eq : runCountDp18 (bins18For 8) 59 982 = c_59 := runCountDp18_step (by decide) c_58_eq cstep_59
set_option maxRecDepth 16384 in
theorem c_60_eq : runCountDp18 (bins18For 8) 60 982 = c_60 := runCountDp18_step (by decide) c_59_eq cstep_60
set_option maxRecDepth 16384 in
theorem c_61_eq : runCountDp18 (bins18For 8) 61 982 = c_61 := runCountDp18_step (by decide) c_60_eq cstep_61
set_option maxRecDepth 16384 in
theorem c_62_eq : runCountDp18 (bins18For 8) 62 982 = c_62 := runCountDp18_step (by decide) c_61_eq cstep_62
set_option maxRecDepth 16384 in
theorem c_63_eq : runCountDp18 (bins18For 8) 63 982 = c_63 := runCountDp18_step (by decide) c_62_eq cstep_63
set_option maxRecDepth 16384 in
theorem c_64_eq : runCountDp18 (bins18For 8) 64 982 = c_64 := runCountDp18_step (by decide) c_63_eq cstep_64
set_option maxRecDepth 16384 in
theorem c_65_eq : runCountDp18 (bins18For 8) 65 982 = c_65 := runCountDp18_step (by decide) c_64_eq cstep_65
set_option maxRecDepth 16384 in
theorem c_66_eq : runCountDp18 (bins18For 8) 66 982 = c_66 := runCountDp18_step (by decide) c_65_eq cstep_66
set_option maxRecDepth 16384 in
theorem c_67_eq : runCountDp18 (bins18For 8) 67 982 = c_67 := runCountDp18_step (by decide) c_66_eq cstep_67
set_option maxRecDepth 16384 in
theorem c_68_eq : runCountDp18 (bins18For 8) 68 982 = c_68 := runCountDp18_step (by decide) c_67_eq cstep_68
set_option maxRecDepth 16384 in
theorem c_69_eq : runCountDp18 (bins18For 8) 69 982 = c_69 := runCountDp18_step (by decide) c_68_eq cstep_69
set_option maxRecDepth 16384 in
theorem c_70_eq : runCountDp18 (bins18For 8) 70 982 = c_70 := runCountDp18_step (by decide) c_69_eq cstep_70
set_option maxRecDepth 16384 in
theorem c_71_eq : runCountDp18 (bins18For 8) 71 982 = c_71 := runCountDp18_step (by decide) c_70_eq cstep_71
set_option maxRecDepth 16384 in
theorem c_72_eq : runCountDp18 (bins18For 8) 72 982 = c_72 := runCountDp18_step (by decide) c_71_eq cstep_72
set_option maxRecDepth 16384 in
theorem c_73_eq : runCountDp18 (bins18For 8) 73 982 = c_73 := runCountDp18_step (by decide) c_72_eq cstep_73
set_option maxRecDepth 16384 in
theorem c_74_eq : runCountDp18 (bins18For 8) 74 982 = c_74 := runCountDp18_step (by decide) c_73_eq cstep_74
set_option maxRecDepth 16384 in
theorem c_75_eq : runCountDp18 (bins18For 8) 75 982 = c_75 := runCountDp18_step (by decide) c_74_eq cstep_75
set_option maxRecDepth 16384 in
theorem c_76_eq : runCountDp18 (bins18For 8) 76 982 = c_76 := runCountDp18_step (by decide) c_75_eq cstep_76
set_option maxRecDepth 16384 in
theorem c_77_eq : runCountDp18 (bins18For 8) 77 982 = c_77 := runCountDp18_step (by decide) c_76_eq cstep_77
set_option maxRecDepth 16384 in
theorem c_78_eq : runCountDp18 (bins18For 8) 78 982 = c_78 := runCountDp18_step (by decide) c_77_eq cstep_78
set_option maxRecDepth 16384 in
theorem c_79_eq : runCountDp18 (bins18For 8) 79 982 = c_79 := runCountDp18_step (by decide) c_78_eq cstep_79
set_option maxRecDepth 16384 in
theorem c_80_eq : runCountDp18 (bins18For 8) 80 982 = c_80 := runCountDp18_step (by decide) c_79_eq cstep_80
set_option maxRecDepth 16384 in
theorem c_81_eq : runCountDp18 (bins18For 8) 81 982 = c_81 := runCountDp18_step (by decide) c_80_eq cstep_81
set_option maxRecDepth 16384 in
theorem c_82_eq : runCountDp18 (bins18For 8) 82 982 = c_82 := runCountDp18_step (by decide) c_81_eq cstep_82
set_option maxRecDepth 16384 in
theorem c_83_eq : runCountDp18 (bins18For 8) 83 982 = c_83 := runCountDp18_step (by decide) c_82_eq cstep_83
set_option maxRecDepth 16384 in
theorem c_84_eq : runCountDp18 (bins18For 8) 84 982 = c_84 := runCountDp18_step (by decide) c_83_eq cstep_84
set_option maxRecDepth 16384 in
theorem c_85_eq : runCountDp18 (bins18For 8) 85 982 = c_85 := runCountDp18_step (by decide) c_84_eq cstep_85
set_option maxRecDepth 16384 in
theorem c_86_eq : runCountDp18 (bins18For 8) 86 982 = c_86 := runCountDp18_step (by decide) c_85_eq cstep_86
set_option maxRecDepth 16384 in
theorem c_87_eq : runCountDp18 (bins18For 8) 87 982 = c_87 := runCountDp18_step (by decide) c_86_eq cstep_87
set_option maxRecDepth 16384 in
theorem c_88_eq : runCountDp18 (bins18For 8) 88 982 = c_88 := runCountDp18_step (by decide) c_87_eq cstep_88
set_option maxRecDepth 16384 in
theorem c_89_eq : runCountDp18 (bins18For 8) 89 982 = c_89 := runCountDp18_step (by decide) c_88_eq cstep_89
set_option maxRecDepth 16384 in
theorem c_90_eq : runCountDp18 (bins18For 8) 90 982 = c_90 := runCountDp18_step (by decide) c_89_eq cstep_90
set_option maxRecDepth 16384 in
theorem c_91_eq : runCountDp18 (bins18For 8) 91 982 = c_91 := runCountDp18_step (by decide) c_90_eq cstep_91
set_option maxRecDepth 16384 in
theorem c_93_eq : runCountDp18 (bins18For 8) 93 982 = c_93 := runCountDp18_step (by decide) c_91_eq cstep_93
set_option maxRecDepth 16384 in
theorem c_95_eq : runCountDp18 (bins18For 8) 95 982 = c_95 := runCountDp18_step (by decide) c_93_eq cstep_95
set_option maxRecDepth 16384 in
theorem c_97_eq : runCountDp18 (bins18For 8) 97 982 = c_97 := runCountDp18_step (by decide) c_95_eq cstep_97
set_option maxRecDepth 16384 in
theorem c_98_eq : runCountDp18 (bins18For 8) 98 982 = c_98 := runCountDp18_step (by decide) c_97_eq cstep_98

end TrajT8L
end BuchstabSwitchingK2.FiniteSlabs


namespace BuchstabSwitchingK2.FiniteSlabs
namespace TrajT8L

set_option maxRecDepth 16384 in
theorem c_99_eq : runCountDp18 (bins18For 8) 99 982 = c_99 := runCountDp18_step (by decide) c_98_eq cstep_99
set_option maxRecDepth 16384 in
theorem c_101_eq : runCountDp18 (bins18For 8) 101 982 = c_101 := runCountDp18_step (by decide) c_99_eq cstep_101
set_option maxRecDepth 16384 in
theorem c_102_eq : runCountDp18 (bins18For 8) 102 982 = c_102 := runCountDp18_step (by decide) c_101_eq cstep_102
set_option maxRecDepth 16384 in
theorem c_103_eq : runCountDp18 (bins18For 8) 103 982 = c_103 := runCountDp18_step (by decide) c_102_eq cstep_103
set_option maxRecDepth 16384 in
theorem c_104_eq : runCountDp18 (bins18For 8) 104 982 = c_104 := runCountDp18_step (by decide) c_103_eq cstep_104
set_option maxRecDepth 16384 in
theorem c_105_eq : runCountDp18 (bins18For 8) 105 982 = c_105 := runCountDp18_step (by decide) c_104_eq cstep_105
set_option maxRecDepth 16384 in
theorem c_106_eq : runCountDp18 (bins18For 8) 106 982 = c_106 := runCountDp18_step (by decide) c_105_eq cstep_106
set_option maxRecDepth 16384 in
theorem c_107_eq : runCountDp18 (bins18For 8) 107 982 = c_107 := runCountDp18_step (by decide) c_106_eq cstep_107
set_option maxRecDepth 16384 in
theorem c_108_eq : runCountDp18 (bins18For 8) 108 982 = c_108 := runCountDp18_step (by decide) c_107_eq cstep_108
set_option maxRecDepth 16384 in
theorem c_109_eq : runCountDp18 (bins18For 8) 109 982 = c_109 := runCountDp18_step (by decide) c_108_eq cstep_109
set_option maxRecDepth 16384 in
theorem c_110_eq : runCountDp18 (bins18For 8) 110 982 = c_110 := runCountDp18_step (by decide) c_109_eq cstep_110
set_option maxRecDepth 16384 in
theorem c_111_eq : runCountDp18 (bins18For 8) 111 982 = c_111 := runCountDp18_step (by decide) c_110_eq cstep_111
set_option maxRecDepth 16384 in
theorem c_112_eq : runCountDp18 (bins18For 8) 112 982 = c_112 := runCountDp18_step (by decide) c_111_eq cstep_112
set_option maxRecDepth 16384 in
theorem c_113_eq : runCountDp18 (bins18For 8) 113 982 = c_113 := runCountDp18_step (by decide) c_112_eq cstep_113
set_option maxRecDepth 16384 in
theorem c_114_eq : runCountDp18 (bins18For 8) 114 982 = c_114 := runCountDp18_step (by decide) c_113_eq cstep_114
set_option maxRecDepth 16384 in
theorem c_115_eq : runCountDp18 (bins18For 8) 115 982 = c_115 := runCountDp18_step (by decide) c_114_eq cstep_115
set_option maxRecDepth 16384 in
theorem c_116_eq : runCountDp18 (bins18For 8) 116 982 = c_116 := runCountDp18_step (by decide) c_115_eq cstep_116
set_option maxRecDepth 16384 in
theorem c_117_eq : runCountDp18 (bins18For 8) 117 982 = c_117 := runCountDp18_step (by decide) c_116_eq cstep_117
set_option maxRecDepth 16384 in
theorem c_118_eq : runCountDp18 (bins18For 8) 118 982 = c_118 := runCountDp18_step (by decide) c_117_eq cstep_118
set_option maxRecDepth 16384 in
theorem c_119_eq : runCountDp18 (bins18For 8) 119 982 = c_119 := runCountDp18_step (by decide) c_118_eq cstep_119
set_option maxRecDepth 16384 in
theorem c_120_eq : runCountDp18 (bins18For 8) 120 982 = c_120 := runCountDp18_step (by decide) c_119_eq cstep_120
set_option maxRecDepth 16384 in
theorem c_121_eq : runCountDp18 (bins18For 8) 121 982 = c_121 := runCountDp18_step (by decide) c_120_eq cstep_121
set_option maxRecDepth 16384 in
theorem c_122_eq : runCountDp18 (bins18For 8) 122 982 = c_122 := runCountDp18_step (by decide) c_121_eq cstep_122
set_option maxRecDepth 16384 in
theorem c_123_eq : runCountDp18 (bins18For 8) 123 982 = c_123 := runCountDp18_step (by decide) c_122_eq cstep_123
set_option maxRecDepth 16384 in
theorem c_124_eq : runCountDp18 (bins18For 8) 124 982 = c_124 := runCountDp18_step (by decide) c_123_eq cstep_124
set_option maxRecDepth 16384 in
theorem c_125_eq : runCountDp18 (bins18For 8) 125 982 = c_125 := runCountDp18_step (by decide) c_124_eq cstep_125
set_option maxRecDepth 16384 in
theorem c_126_eq : runCountDp18 (bins18For 8) 126 982 = c_126 := runCountDp18_step (by decide) c_125_eq cstep_126
set_option maxRecDepth 16384 in
theorem c_127_eq : runCountDp18 (bins18For 8) 127 982 = c_127 := runCountDp18_step (by decide) c_126_eq cstep_127
set_option maxRecDepth 16384 in
theorem c_128_eq : runCountDp18 (bins18For 8) 128 982 = c_128 := runCountDp18_step (by decide) c_127_eq cstep_128
set_option maxRecDepth 16384 in
theorem c_129_eq : runCountDp18 (bins18For 8) 129 982 = c_129 := runCountDp18_step (by decide) c_128_eq cstep_129
set_option maxRecDepth 16384 in
theorem c_130_eq : runCountDp18 (bins18For 8) 130 982 = c_130 := runCountDp18_step (by decide) c_129_eq cstep_130
set_option maxRecDepth 16384 in
theorem c_131_eq : runCountDp18 (bins18For 8) 131 982 = c_131 := runCountDp18_step (by decide) c_130_eq cstep_131
set_option maxRecDepth 16384 in
theorem c_132_eq : runCountDp18 (bins18For 8) 132 982 = c_132 := runCountDp18_step (by decide) c_131_eq cstep_132
set_option maxRecDepth 16384 in
theorem c_133_eq : runCountDp18 (bins18For 8) 133 982 = c_133 := runCountDp18_step (by decide) c_132_eq cstep_133
set_option maxRecDepth 16384 in
theorem c_134_eq : runCountDp18 (bins18For 8) 134 982 = c_134 := runCountDp18_step (by decide) c_133_eq cstep_134
set_option maxRecDepth 16384 in
theorem c_135_eq : runCountDp18 (bins18For 8) 135 982 = c_135 := runCountDp18_step (by decide) c_134_eq cstep_135
set_option maxRecDepth 16384 in
theorem c_136_eq : runCountDp18 (bins18For 8) 136 982 = c_136 := runCountDp18_step (by decide) c_135_eq cstep_136
set_option maxRecDepth 16384 in
theorem c_137_eq : runCountDp18 (bins18For 8) 137 982 = c_137 := runCountDp18_step (by decide) c_136_eq cstep_137
set_option maxRecDepth 16384 in
theorem c_138_eq : runCountDp18 (bins18For 8) 138 982 = c_138 := runCountDp18_step (by decide) c_137_eq cstep_138
set_option maxRecDepth 16384 in
theorem c_139_eq : runCountDp18 (bins18For 8) 139 982 = c_139 := runCountDp18_step (by decide) c_138_eq cstep_139
set_option maxRecDepth 16384 in
theorem c_140_eq : runCountDp18 (bins18For 8) 140 982 = c_140 := runCountDp18_step (by decide) c_139_eq cstep_140
set_option maxRecDepth 16384 in
theorem c_141_eq : runCountDp18 (bins18For 8) 141 982 = c_141 := runCountDp18_step (by decide) c_140_eq cstep_141
set_option maxRecDepth 16384 in
theorem c_142_eq : runCountDp18 (bins18For 8) 142 982 = c_142 := runCountDp18_step (by decide) c_141_eq cstep_142
set_option maxRecDepth 16384 in
theorem c_143_eq : runCountDp18 (bins18For 8) 143 982 = c_143 := runCountDp18_step (by decide) c_142_eq cstep_143
set_option maxRecDepth 16384 in
theorem c_144_eq : runCountDp18 (bins18For 8) 144 982 = c_144 := runCountDp18_step (by decide) c_143_eq cstep_144
set_option maxRecDepth 16384 in
theorem c_145_eq : runCountDp18 (bins18For 8) 145 982 = c_145 := runCountDp18_step (by decide) c_144_eq cstep_145
set_option maxRecDepth 16384 in
theorem c_146_eq : runCountDp18 (bins18For 8) 146 982 = c_146 := runCountDp18_step (by decide) c_145_eq cstep_146
set_option maxRecDepth 16384 in
theorem c_147_eq : runCountDp18 (bins18For 8) 147 982 = c_147 := runCountDp18_step (by decide) c_146_eq cstep_147
set_option maxRecDepth 16384 in
theorem c_148_eq : runCountDp18 (bins18For 8) 148 982 = c_148 := runCountDp18_step (by decide) c_147_eq cstep_148
set_option maxRecDepth 16384 in
theorem c_149_eq : runCountDp18 (bins18For 8) 149 982 = c_149 := runCountDp18_step (by decide) c_148_eq cstep_149
set_option maxRecDepth 16384 in
theorem c_150_eq : runCountDp18 (bins18For 8) 150 982 = c_150 := runCountDp18_step (by decide) c_149_eq cstep_150
set_option maxRecDepth 16384 in
theorem c_151_eq : runCountDp18 (bins18For 8) 151 982 = c_151 := runCountDp18_step (by decide) c_150_eq cstep_151
set_option maxRecDepth 16384 in
theorem c_152_eq : runCountDp18 (bins18For 8) 152 982 = c_152 := runCountDp18_step (by decide) c_151_eq cstep_152
set_option maxRecDepth 16384 in
theorem c_153_eq : runCountDp18 (bins18For 8) 153 982 = c_153 := runCountDp18_step (by decide) c_152_eq cstep_153
set_option maxRecDepth 16384 in
theorem c_154_eq : runCountDp18 (bins18For 8) 154 982 = c_154 := runCountDp18_step (by decide) c_153_eq cstep_154
set_option maxRecDepth 16384 in
theorem c_155_eq : runCountDp18 (bins18For 8) 155 982 = c_155 := runCountDp18_step (by decide) c_154_eq cstep_155
set_option maxRecDepth 16384 in
theorem c_156_eq : runCountDp18 (bins18For 8) 156 982 = c_156 := runCountDp18_step (by decide) c_155_eq cstep_156
set_option maxRecDepth 16384 in
theorem c_157_eq : runCountDp18 (bins18For 8) 157 982 = c_157 := runCountDp18_step (by decide) c_156_eq cstep_157
set_option maxRecDepth 16384 in
theorem c_158_eq : runCountDp18 (bins18For 8) 158 982 = c_158 := runCountDp18_step (by decide) c_157_eq cstep_158
set_option maxRecDepth 16384 in
theorem c_159_eq : runCountDp18 (bins18For 8) 159 982 = c_159 := runCountDp18_step (by decide) c_158_eq cstep_159

end TrajT8L
end BuchstabSwitchingK2.FiniteSlabs


namespace BuchstabSwitchingK2.FiniteSlabs
namespace TrajT8L

set_option maxRecDepth 16384 in
theorem c_160_eq : runCountDp18 (bins18For 8) 160 982 = c_160 := runCountDp18_step (by decide) c_159_eq cstep_160
set_option maxRecDepth 16384 in
theorem c_161_eq : runCountDp18 (bins18For 8) 161 982 = c_161 := runCountDp18_step (by decide) c_160_eq cstep_161
set_option maxRecDepth 16384 in
theorem c_162_eq : runCountDp18 (bins18For 8) 162 982 = c_162 := runCountDp18_step (by decide) c_161_eq cstep_162
set_option maxRecDepth 16384 in
theorem c_163_eq : runCountDp18 (bins18For 8) 163 982 = c_163 := runCountDp18_step (by decide) c_162_eq cstep_163
set_option maxRecDepth 16384 in
theorem c_164_eq : runCountDp18 (bins18For 8) 164 982 = c_164 := runCountDp18_step (by decide) c_163_eq cstep_164
set_option maxRecDepth 16384 in
theorem c_165_eq : runCountDp18 (bins18For 8) 165 982 = c_165 := runCountDp18_step (by decide) c_164_eq cstep_165
set_option maxRecDepth 16384 in
theorem c_166_eq : runCountDp18 (bins18For 8) 166 982 = c_166 := runCountDp18_step (by decide) c_165_eq cstep_166
set_option maxRecDepth 16384 in
theorem c_167_eq : runCountDp18 (bins18For 8) 167 982 = c_167 := runCountDp18_step (by decide) c_166_eq cstep_167
set_option maxRecDepth 16384 in
theorem c_168_eq : runCountDp18 (bins18For 8) 168 982 = c_168 := runCountDp18_step (by decide) c_167_eq cstep_168
set_option maxRecDepth 16384 in
theorem c_169_eq : runCountDp18 (bins18For 8) 169 982 = c_169 := runCountDp18_step (by decide) c_168_eq cstep_169
set_option maxRecDepth 16384 in
theorem c_170_eq : runCountDp18 (bins18For 8) 170 982 = c_170 := runCountDp18_step (by decide) c_169_eq cstep_170
set_option maxRecDepth 16384 in
theorem c_171_eq : runCountDp18 (bins18For 8) 171 982 = c_171 := runCountDp18_step (by decide) c_170_eq cstep_171
set_option maxRecDepth 16384 in
theorem c_172_eq : runCountDp18 (bins18For 8) 172 982 = c_172 := runCountDp18_step (by decide) c_171_eq cstep_172
set_option maxRecDepth 16384 in
theorem c_173_eq : runCountDp18 (bins18For 8) 173 982 = c_173 := runCountDp18_step (by decide) c_172_eq cstep_173
set_option maxRecDepth 16384 in
theorem c_174_eq : runCountDp18 (bins18For 8) 174 982 = c_174 := runCountDp18_step (by decide) c_173_eq cstep_174

end TrajT8L
end BuchstabSwitchingK2.FiniteSlabs
