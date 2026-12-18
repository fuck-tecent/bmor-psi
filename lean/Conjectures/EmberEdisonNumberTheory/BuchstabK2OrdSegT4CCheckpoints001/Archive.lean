import Conjectures.EmberEdisonNumberTheory.BuchstabK2FineOrdinaryDpFast.BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.LoopRSplit
import Conjectures.EmberEdisonNumberTheory.BuchstabK2FineOrdinaryDpFast.BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.StepHelpers
import Conjectures.EmberEdisonNumberTheory.BuchstabK2OrdSegT4CData002.Archive
import Conjectures.EmberEdisonNumberTheory.BuchstabK2OrdSegT4CSteps001.Archive
import Conjectures.EmberEdisonNumberTheory.BuchstabK2OrdSegT4CSteps002.Archive
import Conjectures.EmberEdisonNumberTheory.BuchstabK2OrdSegT4CSteps003.Archive


namespace BuchstabSwitchingK2.FiniteSlabs
namespace TrajT4

set_option maxRecDepth 16384 in
theorem c_0_eq : runCountDp18 (bins18For 4) 0 745 = c_0 := rfl

set_option maxRecDepth 16384 in
theorem c_13_eq : runCountDp18 (bins18For 4) 13 745 = c_13 := runCountDp18_step (by decide) c_0_eq cstep_13
set_option maxRecDepth 16384 in
theorem c_17_eq : runCountDp18 (bins18For 4) 17 745 = c_17 := runCountDp18_step (by decide) c_13_eq cstep_17
set_option maxRecDepth 16384 in
theorem c_18_eq : runCountDp18 (bins18For 4) 18 745 = c_18 := runCountDp18_step (by decide) c_17_eq cstep_18
set_option maxRecDepth 16384 in
theorem c_20_eq : runCountDp18 (bins18For 4) 20 745 = c_20 := runCountDp18_step (by decide) c_18_eq cstep_20
set_option maxRecDepth 16384 in
theorem c_21_eq : runCountDp18 (bins18For 4) 21 745 = c_21 := runCountDp18_step (by decide) c_20_eq cstep_21
set_option maxRecDepth 16384 in
theorem c_22_eq : runCountDp18 (bins18For 4) 22 745 = c_22 := runCountDp18_step (by decide) c_21_eq cstep_22
set_option maxRecDepth 16384 in
theorem c_23_eq : runCountDp18 (bins18For 4) 23 745 = c_23 := runCountDp18_step (by decide) c_22_eq cstep_23
set_option maxRecDepth 16384 in
theorem cr_24_0_eq : addCountBin18.loopR c_23 24 1 cpref_24_0 c_23 = cr_24_0 := crstep_24_0
set_option maxRecDepth 16384 in
theorem cr_24_1_eq : addCountBin18.loopR c_23 24 1 cpref_24_1 c_23 = c_24 := cnt_loopR_step cr_24_0_eq crstep_24_1
set_option maxRecDepth 16384 in
theorem c_24_eq : runCountDp18 (bins18For 4) 24 745 = c_24 := runCountDp18_oneBin_of_loopR c_23_eq cnonempty_24 crmax_24 ccoeffs_24 cr_24_1_eq
set_option maxRecDepth 16384 in
theorem cr_25_0_eq : addCountBin18.loopR c_24 25 1 cpref_25_0 c_24 = cr_25_0 := crstep_25_0
set_option maxRecDepth 16384 in
theorem cr_25_1_eq : addCountBin18.loopR c_24 25 1 cpref_25_1 c_24 = c_25 := cnt_loopR_step cr_25_0_eq crstep_25_1
set_option maxRecDepth 16384 in
theorem c_25_eq : runCountDp18 (bins18For 4) 25 745 = c_25 := runCountDp18_oneBin_of_loopR c_24_eq cnonempty_25 crmax_25 ccoeffs_25 cr_25_1_eq
set_option maxRecDepth 16384 in
theorem cr_26_0_eq : addCountBin18.loopR c_25 26 1 cpref_26_0 c_25 = cr_26_0 := crstep_26_0
set_option maxRecDepth 16384 in
theorem cr_26_1_eq : addCountBin18.loopR c_25 26 1 cpref_26_1 c_25 = c_26 := cnt_loopR_step cr_26_0_eq crstep_26_1
set_option maxRecDepth 16384 in
theorem c_26_eq : runCountDp18 (bins18For 4) 26 745 = c_26 := runCountDp18_oneBin_of_loopR c_25_eq cnonempty_26 crmax_26 ccoeffs_26 cr_26_1_eq
set_option maxRecDepth 16384 in
theorem cr_27_0_eq : addCountBin18.loopR c_26 27 1 cpref_27_0 c_26 = cr_27_0 := crstep_27_0
set_option maxRecDepth 16384 in
theorem cr_27_1_eq : addCountBin18.loopR c_26 27 1 cpref_27_1 c_26 = c_27 := cnt_loopR_step cr_27_0_eq crstep_27_1
set_option maxRecDepth 16384 in
theorem c_27_eq : runCountDp18 (bins18For 4) 27 745 = c_27 := runCountDp18_oneBin_of_loopR c_26_eq cnonempty_27 crmax_27 ccoeffs_27 cr_27_1_eq
set_option maxRecDepth 16384 in
theorem cr_28_0_eq : addCountBin18.loopR c_27 28 1 cpref_28_0 c_27 = cr_28_0 := crstep_28_0
set_option maxRecDepth 16384 in
theorem cr_28_1_eq : addCountBin18.loopR c_27 28 1 cpref_28_1 c_27 = c_28 := cnt_loopR_step cr_28_0_eq crstep_28_1
set_option maxRecDepth 16384 in
theorem c_28_eq : runCountDp18 (bins18For 4) 28 745 = c_28 := runCountDp18_oneBin_of_loopR c_27_eq cnonempty_28 crmax_28 ccoeffs_28 cr_28_1_eq
set_option maxRecDepth 16384 in
theorem cr_29_0_eq : addCountBin18.loopR c_28 29 1 cpref_29_0 c_28 = cr_29_0 := crstep_29_0
set_option maxRecDepth 16384 in
theorem cr_29_1_eq : addCountBin18.loopR c_28 29 1 cpref_29_1 c_28 = c_29 := cnt_loopR_step cr_29_0_eq crstep_29_1
set_option maxRecDepth 16384 in
theorem c_29_eq : runCountDp18 (bins18For 4) 29 745 = c_29 := runCountDp18_oneBin_of_loopR c_28_eq cnonempty_29 crmax_29 ccoeffs_29 cr_29_1_eq
set_option maxRecDepth 16384 in
theorem cr_30_0_eq : addCountBin18.loopR c_29 30 1 cpref_30_0 c_29 = cr_30_0 := crstep_30_0
set_option maxRecDepth 16384 in
theorem cr_30_1_eq : addCountBin18.loopR c_29 30 1 cpref_30_1 c_29 = c_30 := cnt_loopR_step cr_30_0_eq crstep_30_1
set_option maxRecDepth 16384 in
theorem c_30_eq : runCountDp18 (bins18For 4) 30 745 = c_30 := runCountDp18_oneBin_of_loopR c_29_eq cnonempty_30 crmax_30 ccoeffs_30 cr_30_1_eq
set_option maxRecDepth 16384 in
theorem cr_31_0_eq : addCountBin18.loopR c_30 31 1 cpref_31_0 c_30 = cr_31_0 := crstep_31_0
set_option maxRecDepth 16384 in
theorem cr_31_1_eq : addCountBin18.loopR c_30 31 1 cpref_31_1 c_30 = c_31 := cnt_loopR_step cr_31_0_eq crstep_31_1
set_option maxRecDepth 16384 in
theorem c_31_eq : runCountDp18 (bins18For 4) 31 745 = c_31 := runCountDp18_oneBin_of_loopR c_30_eq cnonempty_31 crmax_31 ccoeffs_31 cr_31_1_eq
set_option maxRecDepth 16384 in
theorem cr_32_0_eq : addCountBin18.loopR c_31 32 1 cpref_32_0 c_31 = cr_32_0 := crstep_32_0
set_option maxRecDepth 16384 in
theorem cr_32_1_eq : addCountBin18.loopR c_31 32 1 cpref_32_1 c_31 = c_32 := cnt_loopR_step cr_32_0_eq crstep_32_1
set_option maxRecDepth 16384 in
theorem c_32_eq : runCountDp18 (bins18For 4) 32 745 = c_32 := runCountDp18_oneBin_of_loopR c_31_eq cnonempty_32 crmax_32 ccoeffs_32 cr_32_1_eq
set_option maxRecDepth 16384 in
theorem cr_33_0_eq : addCountBin18.loopR c_32 33 1 cpref_33_0 c_32 = cr_33_0 := crstep_33_0
set_option maxRecDepth 16384 in
theorem cr_33_1_eq : addCountBin18.loopR c_32 33 1 cpref_33_1 c_32 = c_33 := cnt_loopR_step cr_33_0_eq crstep_33_1
set_option maxRecDepth 16384 in
theorem c_33_eq : runCountDp18 (bins18For 4) 33 745 = c_33 := runCountDp18_oneBin_of_loopR c_32_eq cnonempty_33 crmax_33 ccoeffs_33 cr_33_1_eq
set_option maxRecDepth 16384 in
theorem c_34_eq : runCountDp18 (bins18For 4) 34 745 = c_34 := runCountDp18_step (by decide) c_33_eq cstep_34
set_option maxRecDepth 16384 in
theorem c_35_eq : runCountDp18 (bins18For 4) 35 745 = c_35 := runCountDp18_step (by decide) c_34_eq cstep_35
set_option maxRecDepth 16384 in
theorem c_36_eq : runCountDp18 (bins18For 4) 36 745 = c_36 := runCountDp18_step (by decide) c_35_eq cstep_36
set_option maxRecDepth 16384 in
theorem c_37_eq : runCountDp18 (bins18For 4) 37 745 = c_37 := runCountDp18_step (by decide) c_36_eq cstep_37
set_option maxRecDepth 16384 in
theorem c_38_eq : runCountDp18 (bins18For 4) 38 745 = c_38 := runCountDp18_step (by decide) c_37_eq cstep_38
set_option maxRecDepth 16384 in
theorem c_39_eq : runCountDp18 (bins18For 4) 39 745 = c_39 := runCountDp18_step (by decide) c_38_eq cstep_39
set_option maxRecDepth 16384 in
theorem c_40_eq : runCountDp18 (bins18For 4) 40 745 = c_40 := runCountDp18_step (by decide) c_39_eq cstep_40
set_option maxRecDepth 16384 in
theorem c_41_eq : runCountDp18 (bins18For 4) 41 745 = c_41 := runCountDp18_step (by decide) c_40_eq cstep_41
set_option maxRecDepth 16384 in
theorem c_42_eq : runCountDp18 (bins18For 4) 42 745 = c_42 := runCountDp18_step (by decide) c_41_eq cstep_42
set_option maxRecDepth 16384 in
theorem c_43_eq : runCountDp18 (bins18For 4) 43 745 = c_43 := runCountDp18_step (by decide) c_42_eq cstep_43
set_option maxRecDepth 16384 in
theorem c_44_eq : runCountDp18 (bins18For 4) 44 745 = c_44 := runCountDp18_step (by decide) c_43_eq cstep_44
set_option maxRecDepth 16384 in
theorem c_45_eq : runCountDp18 (bins18For 4) 45 745 = c_45 := runCountDp18_step (by decide) c_44_eq cstep_45
set_option maxRecDepth 16384 in
theorem c_46_eq : runCountDp18 (bins18For 4) 46 745 = c_46 := runCountDp18_step (by decide) c_45_eq cstep_46
set_option maxRecDepth 16384 in
theorem c_47_eq : runCountDp18 (bins18For 4) 47 745 = c_47 := runCountDp18_step (by decide) c_46_eq cstep_47
set_option maxRecDepth 16384 in
theorem c_48_eq : runCountDp18 (bins18For 4) 48 745 = c_48 := runCountDp18_step (by decide) c_47_eq cstep_48
set_option maxRecDepth 16384 in
theorem c_49_eq : runCountDp18 (bins18For 4) 49 745 = c_49 := runCountDp18_step (by decide) c_48_eq cstep_49
set_option maxRecDepth 16384 in
theorem c_50_eq : runCountDp18 (bins18For 4) 50 745 = c_50 := runCountDp18_step (by decide) c_49_eq cstep_50
set_option maxRecDepth 16384 in
theorem c_51_eq : runCountDp18 (bins18For 4) 51 745 = c_51 := runCountDp18_step (by decide) c_50_eq cstep_51
set_option maxRecDepth 16384 in
theorem c_52_eq : runCountDp18 (bins18For 4) 52 745 = c_52 := runCountDp18_step (by decide) c_51_eq cstep_52
set_option maxRecDepth 16384 in
theorem c_53_eq : runCountDp18 (bins18For 4) 53 745 = c_53 := runCountDp18_step (by decide) c_52_eq cstep_53
set_option maxRecDepth 16384 in
theorem c_54_eq : runCountDp18 (bins18For 4) 54 745 = c_54 := runCountDp18_step (by decide) c_53_eq cstep_54
set_option maxRecDepth 16384 in
theorem c_55_eq : runCountDp18 (bins18For 4) 55 745 = c_55 := runCountDp18_step (by decide) c_54_eq cstep_55
set_option maxRecDepth 16384 in
theorem c_56_eq : runCountDp18 (bins18For 4) 56 745 = c_56 := runCountDp18_step (by decide) c_55_eq cstep_56
set_option maxRecDepth 16384 in
theorem c_58_eq : runCountDp18 (bins18For 4) 58 745 = c_58 := runCountDp18_step (by decide) c_56_eq cstep_58
set_option maxRecDepth 16384 in
theorem c_60_eq : runCountDp18 (bins18For 4) 60 745 = c_60 := runCountDp18_step (by decide) c_58_eq cstep_60
set_option maxRecDepth 16384 in
theorem c_62_eq : runCountDp18 (bins18For 4) 62 745 = c_62 := runCountDp18_step (by decide) c_60_eq cstep_62
set_option maxRecDepth 16384 in
theorem c_64_eq : runCountDp18 (bins18For 4) 64 745 = c_64 := runCountDp18_step (by decide) c_62_eq cstep_64
set_option maxRecDepth 16384 in
theorem c_66_eq : runCountDp18 (bins18For 4) 66 745 = c_66 := runCountDp18_step (by decide) c_64_eq cstep_66
set_option maxRecDepth 16384 in
theorem c_68_eq : runCountDp18 (bins18For 4) 68 745 = c_68 := runCountDp18_step (by decide) c_66_eq cstep_68
set_option maxRecDepth 16384 in
theorem c_70_eq : runCountDp18 (bins18For 4) 70 745 = c_70 := runCountDp18_step (by decide) c_68_eq cstep_70
set_option maxRecDepth 16384 in
theorem c_72_eq : runCountDp18 (bins18For 4) 72 745 = c_72 := runCountDp18_step (by decide) c_70_eq cstep_72
set_option maxRecDepth 16384 in
theorem c_74_eq : runCountDp18 (bins18For 4) 74 745 = c_74 := runCountDp18_step (by decide) c_72_eq cstep_74
set_option maxRecDepth 16384 in
theorem c_76_eq : runCountDp18 (bins18For 4) 76 745 = c_76 := runCountDp18_step (by decide) c_74_eq cstep_76

end TrajT4
end BuchstabSwitchingK2.FiniteSlabs


namespace BuchstabSwitchingK2.FiniteSlabs
namespace TrajT4

set_option maxRecDepth 16384 in
theorem c_79_eq : runCountDp18 (bins18For 4) 79 745 = c_79 := runCountDp18_step (by decide) c_76_eq cstep_79
set_option maxRecDepth 16384 in
theorem c_82_eq : runCountDp18 (bins18For 4) 82 745 = c_82 := runCountDp18_step (by decide) c_79_eq cstep_82
set_option maxRecDepth 16384 in
theorem c_85_eq : runCountDp18 (bins18For 4) 85 745 = c_85 := runCountDp18_step (by decide) c_82_eq cstep_85
set_option maxRecDepth 16384 in
theorem c_87_eq : runCountDp18 (bins18For 4) 87 745 = c_87 := runCountDp18_step (by decide) c_85_eq cstep_87
set_option maxRecDepth 16384 in
theorem c_88_eq : runCountDp18 (bins18For 4) 88 745 = c_88 := runCountDp18_step (by decide) c_87_eq cstep_88
set_option maxRecDepth 16384 in
theorem c_89_eq : runCountDp18 (bins18For 4) 89 745 = c_89 := runCountDp18_step (by decide) c_88_eq cstep_89
set_option maxRecDepth 16384 in
theorem c_90_eq : runCountDp18 (bins18For 4) 90 745 = c_90 := runCountDp18_step (by decide) c_89_eq cstep_90
set_option maxRecDepth 16384 in
theorem c_91_eq : runCountDp18 (bins18For 4) 91 745 = c_91 := runCountDp18_step (by decide) c_90_eq cstep_91
set_option maxRecDepth 16384 in
theorem c_92_eq : runCountDp18 (bins18For 4) 92 745 = c_92 := runCountDp18_step (by decide) c_91_eq cstep_92
set_option maxRecDepth 16384 in
theorem c_93_eq : runCountDp18 (bins18For 4) 93 745 = c_93 := runCountDp18_step (by decide) c_92_eq cstep_93
set_option maxRecDepth 16384 in
theorem c_94_eq : runCountDp18 (bins18For 4) 94 745 = c_94 := runCountDp18_step (by decide) c_93_eq cstep_94
set_option maxRecDepth 16384 in
theorem c_95_eq : runCountDp18 (bins18For 4) 95 745 = c_95 := runCountDp18_step (by decide) c_94_eq cstep_95
set_option maxRecDepth 16384 in
theorem c_96_eq : runCountDp18 (bins18For 4) 96 745 = c_96 := runCountDp18_step (by decide) c_95_eq cstep_96
set_option maxRecDepth 16384 in
theorem c_97_eq : runCountDp18 (bins18For 4) 97 745 = c_97 := runCountDp18_step (by decide) c_96_eq cstep_97
set_option maxRecDepth 16384 in
theorem c_98_eq : runCountDp18 (bins18For 4) 98 745 = c_98 := runCountDp18_step (by decide) c_97_eq cstep_98
set_option maxRecDepth 16384 in
theorem c_99_eq : runCountDp18 (bins18For 4) 99 745 = c_99 := runCountDp18_step (by decide) c_98_eq cstep_99
set_option maxRecDepth 16384 in
theorem c_100_eq : runCountDp18 (bins18For 4) 100 745 = c_100 := runCountDp18_step (by decide) c_99_eq cstep_100
set_option maxRecDepth 16384 in
theorem c_101_eq : runCountDp18 (bins18For 4) 101 745 = c_101 := runCountDp18_step (by decide) c_100_eq cstep_101
set_option maxRecDepth 16384 in
theorem c_102_eq : runCountDp18 (bins18For 4) 102 745 = c_102 := runCountDp18_step (by decide) c_101_eq cstep_102
set_option maxRecDepth 16384 in
theorem c_103_eq : runCountDp18 (bins18For 4) 103 745 = c_103 := runCountDp18_step (by decide) c_102_eq cstep_103
set_option maxRecDepth 16384 in
theorem c_104_eq : runCountDp18 (bins18For 4) 104 745 = c_104 := runCountDp18_step (by decide) c_103_eq cstep_104
set_option maxRecDepth 16384 in
theorem c_105_eq : runCountDp18 (bins18For 4) 105 745 = c_105 := runCountDp18_step (by decide) c_104_eq cstep_105
set_option maxRecDepth 16384 in
theorem c_106_eq : runCountDp18 (bins18For 4) 106 745 = c_106 := runCountDp18_step (by decide) c_105_eq cstep_106
set_option maxRecDepth 16384 in
theorem c_107_eq : runCountDp18 (bins18For 4) 107 745 = c_107 := runCountDp18_step (by decide) c_106_eq cstep_107
set_option maxRecDepth 16384 in
theorem c_108_eq : runCountDp18 (bins18For 4) 108 745 = c_108 := runCountDp18_step (by decide) c_107_eq cstep_108
set_option maxRecDepth 16384 in
theorem c_109_eq : runCountDp18 (bins18For 4) 109 745 = c_109 := runCountDp18_step (by decide) c_108_eq cstep_109
set_option maxRecDepth 16384 in
theorem c_110_eq : runCountDp18 (bins18For 4) 110 745 = c_110 := runCountDp18_step (by decide) c_109_eq cstep_110
set_option maxRecDepth 16384 in
theorem c_111_eq : runCountDp18 (bins18For 4) 111 745 = c_111 := runCountDp18_step (by decide) c_110_eq cstep_111
set_option maxRecDepth 16384 in
theorem c_112_eq : runCountDp18 (bins18For 4) 112 745 = c_112 := runCountDp18_step (by decide) c_111_eq cstep_112
set_option maxRecDepth 16384 in
theorem c_113_eq : runCountDp18 (bins18For 4) 113 745 = c_113 := runCountDp18_step (by decide) c_112_eq cstep_113
set_option maxRecDepth 16384 in
theorem c_114_eq : runCountDp18 (bins18For 4) 114 745 = c_114 := runCountDp18_step (by decide) c_113_eq cstep_114
set_option maxRecDepth 16384 in
theorem c_115_eq : runCountDp18 (bins18For 4) 115 745 = c_115 := runCountDp18_step (by decide) c_114_eq cstep_115
set_option maxRecDepth 16384 in
theorem c_116_eq : runCountDp18 (bins18For 4) 116 745 = c_116 := runCountDp18_step (by decide) c_115_eq cstep_116
set_option maxRecDepth 16384 in
theorem c_117_eq : runCountDp18 (bins18For 4) 117 745 = c_117 := runCountDp18_step (by decide) c_116_eq cstep_117
set_option maxRecDepth 16384 in
theorem c_118_eq : runCountDp18 (bins18For 4) 118 745 = c_118 := runCountDp18_step (by decide) c_117_eq cstep_118
set_option maxRecDepth 16384 in
theorem c_119_eq : runCountDp18 (bins18For 4) 119 745 = c_119 := runCountDp18_step (by decide) c_118_eq cstep_119
set_option maxRecDepth 16384 in
theorem c_120_eq : runCountDp18 (bins18For 4) 120 745 = c_120 := runCountDp18_step (by decide) c_119_eq cstep_120
set_option maxRecDepth 16384 in
theorem c_122_eq : runCountDp18 (bins18For 4) 122 745 = c_122 := runCountDp18_step (by decide) c_120_eq cstep_122
set_option maxRecDepth 16384 in
theorem c_124_eq : runCountDp18 (bins18For 4) 124 745 = c_124 := runCountDp18_step (by decide) c_122_eq cstep_124
set_option maxRecDepth 16384 in
theorem c_126_eq : runCountDp18 (bins18For 4) 126 745 = c_126 := runCountDp18_step (by decide) c_124_eq cstep_126
set_option maxRecDepth 16384 in
theorem c_128_eq : runCountDp18 (bins18For 4) 128 745 = c_128 := runCountDp18_step (by decide) c_126_eq cstep_128
set_option maxRecDepth 16384 in
theorem c_130_eq : runCountDp18 (bins18For 4) 130 745 = c_130 := runCountDp18_step (by decide) c_128_eq cstep_130
set_option maxRecDepth 16384 in
theorem c_132_eq : runCountDp18 (bins18For 4) 132 745 = c_132 := runCountDp18_step (by decide) c_130_eq cstep_132

end TrajT4
end BuchstabSwitchingK2.FiniteSlabs
