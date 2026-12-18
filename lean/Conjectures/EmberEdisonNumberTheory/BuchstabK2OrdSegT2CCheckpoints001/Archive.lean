import Conjectures.EmberEdisonNumberTheory.BuchstabK2FineOrdinaryDpFast.BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.LoopRSplit
import Conjectures.EmberEdisonNumberTheory.BuchstabK2FineOrdinaryDpFast.BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.StepHelpers
import Conjectures.EmberEdisonNumberTheory.BuchstabK2OrdSegT2CData006.Archive
import Conjectures.EmberEdisonNumberTheory.BuchstabK2OrdSegT2CSteps001.Archive
import Conjectures.EmberEdisonNumberTheory.BuchstabK2OrdSegT2CSteps002.Archive
import Conjectures.EmberEdisonNumberTheory.BuchstabK2OrdSegT2CSteps003.Archive
import Conjectures.EmberEdisonNumberTheory.BuchstabK2OrdSegT2CSteps004.Archive
import Conjectures.EmberEdisonNumberTheory.BuchstabK2OrdSegT2CSteps005.Archive
import Conjectures.EmberEdisonNumberTheory.BuchstabK2OrdSegT2CSteps006.Archive


namespace BuchstabSwitchingK2.FiniteSlabs
namespace TrajT2

set_option maxRecDepth 16384 in
theorem c_0_eq : runCountDp18 (bins18For 2) 0 961 = c_0 := rfl

set_option maxRecDepth 16384 in
theorem c_6_eq : runCountDp18 (bins18For 2) 6 961 = c_6 := runCountDp18_step (by decide) c_0_eq cstep_6
set_option maxRecDepth 16384 in
theorem c_7_eq : runCountDp18 (bins18For 2) 7 961 = c_7 := runCountDp18_step (by decide) c_6_eq cstep_7
set_option maxRecDepth 16384 in
theorem c_8_eq : runCountDp18 (bins18For 2) 8 961 = c_8 := runCountDp18_step (by decide) c_7_eq cstep_8
set_option maxRecDepth 16384 in
theorem cr_9_0_eq : addCountBin18.loopR c_8 9 1 cpref_9_0 c_8 = cr_9_0 := crstep_9_0
set_option maxRecDepth 16384 in
theorem cr_9_1_eq : addCountBin18.loopR c_8 9 1 cpref_9_1 c_8 = c_9 := cnt_loopR_step cr_9_0_eq crstep_9_1
set_option maxRecDepth 16384 in
theorem c_9_eq : runCountDp18 (bins18For 2) 9 961 = c_9 := runCountDp18_oneBin_of_loopR c_8_eq cnonempty_9 crmax_9 ccoeffs_9 cr_9_1_eq
set_option maxRecDepth 16384 in
theorem cr_10_0_eq : addCountBin18.loopR c_9 10 1 cpref_10_0 c_9 = cr_10_0 := crstep_10_0
set_option maxRecDepth 16384 in
theorem cr_10_1_eq : addCountBin18.loopR c_9 10 1 cpref_10_1 c_9 = c_10 := cnt_loopR_step cr_10_0_eq crstep_10_1
set_option maxRecDepth 16384 in
theorem c_10_eq : runCountDp18 (bins18For 2) 10 961 = c_10 := runCountDp18_oneBin_of_loopR c_9_eq cnonempty_10 crmax_10 ccoeffs_10 cr_10_1_eq
set_option maxRecDepth 16384 in
theorem cr_11_0_eq : addCountBin18.loopR c_10 11 1 cpref_11_0 c_10 = cr_11_0 := crstep_11_0
set_option maxRecDepth 16384 in
theorem cr_11_1_eq : addCountBin18.loopR c_10 11 1 cpref_11_1 c_10 = cr_11_1 := cnt_loopR_step cr_11_0_eq crstep_11_1
set_option maxRecDepth 16384 in
theorem cr_11_2_eq : addCountBin18.loopR c_10 11 1 cpref_11_2 c_10 = c_11 := cnt_loopR_step cr_11_1_eq crstep_11_2
set_option maxRecDepth 16384 in
theorem c_11_eq : runCountDp18 (bins18For 2) 11 961 = c_11 := runCountDp18_oneBin_of_loopR c_10_eq cnonempty_11 crmax_11 ccoeffs_11 cr_11_2_eq
set_option maxRecDepth 16384 in
theorem cr_12_0_eq : addCountBin18.loopR c_11 12 1 cpref_12_0 c_11 = cr_12_0 := crstep_12_0
set_option maxRecDepth 16384 in
theorem cr_12_1_eq : addCountBin18.loopR c_11 12 1 cpref_12_1 c_11 = cr_12_1 := cnt_loopR_step cr_12_0_eq crstep_12_1
set_option maxRecDepth 16384 in
theorem cr_12_2_eq : addCountBin18.loopR c_11 12 1 cpref_12_2 c_11 = cr_12_2 := cnt_loopR_step cr_12_1_eq crstep_12_2
set_option maxRecDepth 16384 in
theorem cr_12_3_eq : addCountBin18.loopR c_11 12 1 cpref_12_3 c_11 = c_12 := cnt_loopR_step cr_12_2_eq crstep_12_3
set_option maxRecDepth 16384 in
theorem c_12_eq : runCountDp18 (bins18For 2) 12 961 = c_12 := runCountDp18_oneBin_of_loopR c_11_eq cnonempty_12 crmax_12 ccoeffs_12 cr_12_3_eq
set_option maxRecDepth 16384 in
theorem cr_13_0_eq : addCountBin18.loopR c_12 13 1 cpref_13_0 c_12 = cr_13_0 := crstep_13_0
set_option maxRecDepth 16384 in
theorem cr_13_1_eq : addCountBin18.loopR c_12 13 1 cpref_13_1 c_12 = cr_13_1 := cnt_loopR_step cr_13_0_eq crstep_13_1
set_option maxRecDepth 16384 in
theorem cr_13_2_eq : addCountBin18.loopR c_12 13 1 cpref_13_2 c_12 = cr_13_2 := cnt_loopR_step cr_13_1_eq crstep_13_2
set_option maxRecDepth 16384 in
theorem cr_13_3_eq : addCountBin18.loopR c_12 13 1 cpref_13_3 c_12 = cr_13_3 := cnt_loopR_step cr_13_2_eq crstep_13_3
set_option maxRecDepth 16384 in
theorem cr_13_4_eq : addCountBin18.loopR c_12 13 1 cpref_13_4 c_12 = c_13 := cnt_loopR_step cr_13_3_eq crstep_13_4
set_option maxRecDepth 16384 in
theorem c_13_eq : runCountDp18 (bins18For 2) 13 961 = c_13 := runCountDp18_oneBin_of_loopR c_12_eq cnonempty_13 crmax_13 ccoeffs_13 cr_13_4_eq
set_option maxRecDepth 16384 in
theorem cr_14_0_eq : addCountBin18.loopR c_13 14 1 cpref_14_0 c_13 = cr_14_0 := crstep_14_0
set_option maxRecDepth 16384 in
theorem cr_14_1_eq : addCountBin18.loopR c_13 14 1 cpref_14_1 c_13 = cr_14_1 := cnt_loopR_step cr_14_0_eq crstep_14_1
set_option maxRecDepth 16384 in
theorem cr_14_2_eq : addCountBin18.loopR c_13 14 1 cpref_14_2 c_13 = cr_14_2 := cnt_loopR_step cr_14_1_eq crstep_14_2
set_option maxRecDepth 16384 in
theorem cr_14_3_eq : addCountBin18.loopR c_13 14 1 cpref_14_3 c_13 = cr_14_3 := cnt_loopR_step cr_14_2_eq crstep_14_3
set_option maxRecDepth 16384 in
theorem cr_14_4_eq : addCountBin18.loopR c_13 14 1 cpref_14_4 c_13 = c_14 := cnt_loopR_step cr_14_3_eq crstep_14_4
set_option maxRecDepth 16384 in
theorem c_14_eq : runCountDp18 (bins18For 2) 14 961 = c_14 := runCountDp18_oneBin_of_loopR c_13_eq cnonempty_14 crmax_14 ccoeffs_14 cr_14_4_eq
set_option maxRecDepth 16384 in
theorem cr_15_0_eq : addCountBin18.loopR c_14 15 1 cpref_15_0 c_14 = cr_15_0 := crstep_15_0
set_option maxRecDepth 16384 in
theorem cr_15_1_eq : addCountBin18.loopR c_14 15 1 cpref_15_1 c_14 = cr_15_1 := cnt_loopR_step cr_15_0_eq crstep_15_1
set_option maxRecDepth 16384 in
theorem cr_15_2_eq : addCountBin18.loopR c_14 15 1 cpref_15_2 c_14 = cr_15_2 := cnt_loopR_step cr_15_1_eq crstep_15_2
set_option maxRecDepth 16384 in
theorem cr_15_3_eq : addCountBin18.loopR c_14 15 1 cpref_15_3 c_14 = cr_15_3 := cnt_loopR_step cr_15_2_eq crstep_15_3
set_option maxRecDepth 16384 in
theorem cr_15_4_eq : addCountBin18.loopR c_14 15 1 cpref_15_4 c_14 = c_15 := cnt_loopR_step cr_15_3_eq crstep_15_4
set_option maxRecDepth 16384 in
theorem c_15_eq : runCountDp18 (bins18For 2) 15 961 = c_15 := runCountDp18_oneBin_of_loopR c_14_eq cnonempty_15 crmax_15 ccoeffs_15 cr_15_4_eq
set_option maxRecDepth 16384 in
theorem cr_16_0_eq : addCountBin18.loopR c_15 16 1 cpref_16_0 c_15 = cr_16_0 := crstep_16_0
set_option maxRecDepth 16384 in
theorem cr_16_1_eq : addCountBin18.loopR c_15 16 1 cpref_16_1 c_15 = cr_16_1 := cnt_loopR_step cr_16_0_eq crstep_16_1
set_option maxRecDepth 16384 in
theorem cr_16_2_eq : addCountBin18.loopR c_15 16 1 cpref_16_2 c_15 = cr_16_2 := cnt_loopR_step cr_16_1_eq crstep_16_2
set_option maxRecDepth 16384 in
theorem cr_16_3_eq : addCountBin18.loopR c_15 16 1 cpref_16_3 c_15 = c_16 := cnt_loopR_step cr_16_2_eq crstep_16_3
set_option maxRecDepth 16384 in
theorem c_16_eq : runCountDp18 (bins18For 2) 16 961 = c_16 := runCountDp18_oneBin_of_loopR c_15_eq cnonempty_16 crmax_16 ccoeffs_16 cr_16_3_eq
set_option maxRecDepth 16384 in
theorem cr_17_0_eq : addCountBin18.loopR c_16 17 1 cpref_17_0 c_16 = cr_17_0 := crstep_17_0
set_option maxRecDepth 16384 in
theorem cr_17_1_eq : addCountBin18.loopR c_16 17 1 cpref_17_1 c_16 = cr_17_1 := cnt_loopR_step cr_17_0_eq crstep_17_1
set_option maxRecDepth 16384 in
theorem cr_17_2_eq : addCountBin18.loopR c_16 17 1 cpref_17_2 c_16 = cr_17_2 := cnt_loopR_step cr_17_1_eq crstep_17_2
set_option maxRecDepth 16384 in
theorem cr_17_3_eq : addCountBin18.loopR c_16 17 1 cpref_17_3 c_16 = c_17 := cnt_loopR_step cr_17_2_eq crstep_17_3
set_option maxRecDepth 16384 in
theorem c_17_eq : runCountDp18 (bins18For 2) 17 961 = c_17 := runCountDp18_oneBin_of_loopR c_16_eq cnonempty_17 crmax_17 ccoeffs_17 cr_17_3_eq
set_option maxRecDepth 16384 in
theorem cr_18_0_eq : addCountBin18.loopR c_17 18 1 cpref_18_0 c_17 = cr_18_0 := crstep_18_0
set_option maxRecDepth 16384 in
theorem cr_18_1_eq : addCountBin18.loopR c_17 18 1 cpref_18_1 c_17 = cr_18_1 := cnt_loopR_step cr_18_0_eq crstep_18_1
set_option maxRecDepth 16384 in
theorem cr_18_2_eq : addCountBin18.loopR c_17 18 1 cpref_18_2 c_17 = cr_18_2 := cnt_loopR_step cr_18_1_eq crstep_18_2
set_option maxRecDepth 16384 in
theorem cr_18_3_eq : addCountBin18.loopR c_17 18 1 cpref_18_3 c_17 = c_18 := cnt_loopR_step cr_18_2_eq crstep_18_3
set_option maxRecDepth 16384 in
theorem c_18_eq : runCountDp18 (bins18For 2) 18 961 = c_18 := runCountDp18_oneBin_of_loopR c_17_eq cnonempty_18 crmax_18 ccoeffs_18 cr_18_3_eq
set_option maxRecDepth 16384 in
theorem cr_19_0_eq : addCountBin18.loopR c_18 19 1 cpref_19_0 c_18 = cr_19_0 := crstep_19_0
set_option maxRecDepth 16384 in
theorem cr_19_1_eq : addCountBin18.loopR c_18 19 1 cpref_19_1 c_18 = cr_19_1 := cnt_loopR_step cr_19_0_eq crstep_19_1
set_option maxRecDepth 16384 in
theorem cr_19_2_eq : addCountBin18.loopR c_18 19 1 cpref_19_2 c_18 = cr_19_2 := cnt_loopR_step cr_19_1_eq crstep_19_2
set_option maxRecDepth 16384 in
theorem cr_19_3_eq : addCountBin18.loopR c_18 19 1 cpref_19_3 c_18 = c_19 := cnt_loopR_step cr_19_2_eq crstep_19_3
set_option maxRecDepth 16384 in
theorem c_19_eq : runCountDp18 (bins18For 2) 19 961 = c_19 := runCountDp18_oneBin_of_loopR c_18_eq cnonempty_19 crmax_19 ccoeffs_19 cr_19_3_eq
set_option maxRecDepth 16384 in
theorem cr_20_0_eq : addCountBin18.loopR c_19 20 1 cpref_20_0 c_19 = cr_20_0 := crstep_20_0
set_option maxRecDepth 16384 in
theorem cr_20_1_eq : addCountBin18.loopR c_19 20 1 cpref_20_1 c_19 = cr_20_1 := cnt_loopR_step cr_20_0_eq crstep_20_1
set_option maxRecDepth 16384 in
theorem cr_20_2_eq : addCountBin18.loopR c_19 20 1 cpref_20_2 c_19 = cr_20_2 := cnt_loopR_step cr_20_1_eq crstep_20_2
set_option maxRecDepth 16384 in
theorem cr_20_3_eq : addCountBin18.loopR c_19 20 1 cpref_20_3 c_19 = c_20 := cnt_loopR_step cr_20_2_eq crstep_20_3
set_option maxRecDepth 16384 in
theorem c_20_eq : runCountDp18 (bins18For 2) 20 961 = c_20 := runCountDp18_oneBin_of_loopR c_19_eq cnonempty_20 crmax_20 ccoeffs_20 cr_20_3_eq
set_option maxRecDepth 16384 in
theorem cr_21_0_eq : addCountBin18.loopR c_20 21 1 cpref_21_0 c_20 = cr_21_0 := crstep_21_0
set_option maxRecDepth 16384 in
theorem cr_21_1_eq : addCountBin18.loopR c_20 21 1 cpref_21_1 c_20 = cr_21_1 := cnt_loopR_step cr_21_0_eq crstep_21_1
set_option maxRecDepth 16384 in
theorem cr_21_2_eq : addCountBin18.loopR c_20 21 1 cpref_21_2 c_20 = c_21 := cnt_loopR_step cr_21_1_eq crstep_21_2
set_option maxRecDepth 16384 in
theorem c_21_eq : runCountDp18 (bins18For 2) 21 961 = c_21 := runCountDp18_oneBin_of_loopR c_20_eq cnonempty_21 crmax_21 ccoeffs_21 cr_21_2_eq
set_option maxRecDepth 16384 in
theorem cr_22_0_eq : addCountBin18.loopR c_21 22 1 cpref_22_0 c_21 = cr_22_0 := crstep_22_0
set_option maxRecDepth 16384 in
theorem cr_22_1_eq : addCountBin18.loopR c_21 22 1 cpref_22_1 c_21 = cr_22_1 := cnt_loopR_step cr_22_0_eq crstep_22_1
set_option maxRecDepth 16384 in
theorem cr_22_2_eq : addCountBin18.loopR c_21 22 1 cpref_22_2 c_21 = c_22 := cnt_loopR_step cr_22_1_eq crstep_22_2
set_option maxRecDepth 16384 in
theorem c_22_eq : runCountDp18 (bins18For 2) 22 961 = c_22 := runCountDp18_oneBin_of_loopR c_21_eq cnonempty_22 crmax_22 ccoeffs_22 cr_22_2_eq
set_option maxRecDepth 16384 in
theorem cr_23_0_eq : addCountBin18.loopR c_22 23 1 cpref_23_0 c_22 = cr_23_0 := crstep_23_0
set_option maxRecDepth 16384 in
theorem cr_23_1_eq : addCountBin18.loopR c_22 23 1 cpref_23_1 c_22 = cr_23_1 := cnt_loopR_step cr_23_0_eq crstep_23_1
set_option maxRecDepth 16384 in
theorem cr_23_2_eq : addCountBin18.loopR c_22 23 1 cpref_23_2 c_22 = c_23 := cnt_loopR_step cr_23_1_eq crstep_23_2
set_option maxRecDepth 16384 in
theorem c_23_eq : runCountDp18 (bins18For 2) 23 961 = c_23 := runCountDp18_oneBin_of_loopR c_22_eq cnonempty_23 crmax_23 ccoeffs_23 cr_23_2_eq

end TrajT2
end BuchstabSwitchingK2.FiniteSlabs


namespace BuchstabSwitchingK2.FiniteSlabs
namespace TrajT2

set_option maxRecDepth 16384 in
theorem cr_24_0_eq : addCountBin18.loopR c_23 24 1 cpref_24_0 c_23 = cr_24_0 := crstep_24_0
set_option maxRecDepth 16384 in
theorem cr_24_1_eq : addCountBin18.loopR c_23 24 1 cpref_24_1 c_23 = cr_24_1 := cnt_loopR_step cr_24_0_eq crstep_24_1
set_option maxRecDepth 16384 in
theorem cr_24_2_eq : addCountBin18.loopR c_23 24 1 cpref_24_2 c_23 = c_24 := cnt_loopR_step cr_24_1_eq crstep_24_2
set_option maxRecDepth 16384 in
theorem c_24_eq : runCountDp18 (bins18For 2) 24 961 = c_24 := runCountDp18_oneBin_of_loopR c_23_eq cnonempty_24 crmax_24 ccoeffs_24 cr_24_2_eq
set_option maxRecDepth 16384 in
theorem cr_25_0_eq : addCountBin18.loopR c_24 25 1 cpref_25_0 c_24 = cr_25_0 := crstep_25_0
set_option maxRecDepth 16384 in
theorem cr_25_1_eq : addCountBin18.loopR c_24 25 1 cpref_25_1 c_24 = cr_25_1 := cnt_loopR_step cr_25_0_eq crstep_25_1
set_option maxRecDepth 16384 in
theorem cr_25_2_eq : addCountBin18.loopR c_24 25 1 cpref_25_2 c_24 = c_25 := cnt_loopR_step cr_25_1_eq crstep_25_2
set_option maxRecDepth 16384 in
theorem c_25_eq : runCountDp18 (bins18For 2) 25 961 = c_25 := runCountDp18_oneBin_of_loopR c_24_eq cnonempty_25 crmax_25 ccoeffs_25 cr_25_2_eq
set_option maxRecDepth 16384 in
theorem cr_26_0_eq : addCountBin18.loopR c_25 26 1 cpref_26_0 c_25 = cr_26_0 := crstep_26_0
set_option maxRecDepth 16384 in
theorem cr_26_1_eq : addCountBin18.loopR c_25 26 1 cpref_26_1 c_25 = cr_26_1 := cnt_loopR_step cr_26_0_eq crstep_26_1
set_option maxRecDepth 16384 in
theorem cr_26_2_eq : addCountBin18.loopR c_25 26 1 cpref_26_2 c_25 = c_26 := cnt_loopR_step cr_26_1_eq crstep_26_2
set_option maxRecDepth 16384 in
theorem c_26_eq : runCountDp18 (bins18For 2) 26 961 = c_26 := runCountDp18_oneBin_of_loopR c_25_eq cnonempty_26 crmax_26 ccoeffs_26 cr_26_2_eq
set_option maxRecDepth 16384 in
theorem cr_27_0_eq : addCountBin18.loopR c_26 27 1 cpref_27_0 c_26 = cr_27_0 := crstep_27_0
set_option maxRecDepth 16384 in
theorem cr_27_1_eq : addCountBin18.loopR c_26 27 1 cpref_27_1 c_26 = cr_27_1 := cnt_loopR_step cr_27_0_eq crstep_27_1
set_option maxRecDepth 16384 in
theorem cr_27_2_eq : addCountBin18.loopR c_26 27 1 cpref_27_2 c_26 = c_27 := cnt_loopR_step cr_27_1_eq crstep_27_2
set_option maxRecDepth 16384 in
theorem c_27_eq : runCountDp18 (bins18For 2) 27 961 = c_27 := runCountDp18_oneBin_of_loopR c_26_eq cnonempty_27 crmax_27 ccoeffs_27 cr_27_2_eq
set_option maxRecDepth 16384 in
theorem cr_28_0_eq : addCountBin18.loopR c_27 28 1 cpref_28_0 c_27 = cr_28_0 := crstep_28_0
set_option maxRecDepth 16384 in
theorem cr_28_1_eq : addCountBin18.loopR c_27 28 1 cpref_28_1 c_27 = cr_28_1 := cnt_loopR_step cr_28_0_eq crstep_28_1
set_option maxRecDepth 16384 in
theorem cr_28_2_eq : addCountBin18.loopR c_27 28 1 cpref_28_2 c_27 = c_28 := cnt_loopR_step cr_28_1_eq crstep_28_2
set_option maxRecDepth 16384 in
theorem c_28_eq : runCountDp18 (bins18For 2) 28 961 = c_28 := runCountDp18_oneBin_of_loopR c_27_eq cnonempty_28 crmax_28 ccoeffs_28 cr_28_2_eq
set_option maxRecDepth 16384 in
theorem cr_29_0_eq : addCountBin18.loopR c_28 29 1 cpref_29_0 c_28 = cr_29_0 := crstep_29_0
set_option maxRecDepth 16384 in
theorem cr_29_1_eq : addCountBin18.loopR c_28 29 1 cpref_29_1 c_28 = cr_29_1 := cnt_loopR_step cr_29_0_eq crstep_29_1
set_option maxRecDepth 16384 in
theorem cr_29_2_eq : addCountBin18.loopR c_28 29 1 cpref_29_2 c_28 = c_29 := cnt_loopR_step cr_29_1_eq crstep_29_2
set_option maxRecDepth 16384 in
theorem c_29_eq : runCountDp18 (bins18For 2) 29 961 = c_29 := runCountDp18_oneBin_of_loopR c_28_eq cnonempty_29 crmax_29 ccoeffs_29 cr_29_2_eq
set_option maxRecDepth 16384 in
theorem cr_30_0_eq : addCountBin18.loopR c_29 30 1 cpref_30_0 c_29 = cr_30_0 := crstep_30_0
set_option maxRecDepth 16384 in
theorem cr_30_1_eq : addCountBin18.loopR c_29 30 1 cpref_30_1 c_29 = c_30 := cnt_loopR_step cr_30_0_eq crstep_30_1
set_option maxRecDepth 16384 in
theorem c_30_eq : runCountDp18 (bins18For 2) 30 961 = c_30 := runCountDp18_oneBin_of_loopR c_29_eq cnonempty_30 crmax_30 ccoeffs_30 cr_30_1_eq
set_option maxRecDepth 16384 in
theorem cr_31_0_eq : addCountBin18.loopR c_30 31 1 cpref_31_0 c_30 = cr_31_0 := crstep_31_0
set_option maxRecDepth 16384 in
theorem cr_31_1_eq : addCountBin18.loopR c_30 31 1 cpref_31_1 c_30 = c_31 := cnt_loopR_step cr_31_0_eq crstep_31_1
set_option maxRecDepth 16384 in
theorem c_31_eq : runCountDp18 (bins18For 2) 31 961 = c_31 := runCountDp18_oneBin_of_loopR c_30_eq cnonempty_31 crmax_31 ccoeffs_31 cr_31_1_eq
set_option maxRecDepth 16384 in
theorem cr_32_0_eq : addCountBin18.loopR c_31 32 1 cpref_32_0 c_31 = cr_32_0 := crstep_32_0
set_option maxRecDepth 16384 in
theorem cr_32_1_eq : addCountBin18.loopR c_31 32 1 cpref_32_1 c_31 = c_32 := cnt_loopR_step cr_32_0_eq crstep_32_1
set_option maxRecDepth 16384 in
theorem c_32_eq : runCountDp18 (bins18For 2) 32 961 = c_32 := runCountDp18_oneBin_of_loopR c_31_eq cnonempty_32 crmax_32 ccoeffs_32 cr_32_1_eq
set_option maxRecDepth 16384 in
theorem cr_33_0_eq : addCountBin18.loopR c_32 33 1 cpref_33_0 c_32 = cr_33_0 := crstep_33_0
set_option maxRecDepth 16384 in
theorem cr_33_1_eq : addCountBin18.loopR c_32 33 1 cpref_33_1 c_32 = c_33 := cnt_loopR_step cr_33_0_eq crstep_33_1
set_option maxRecDepth 16384 in
theorem c_33_eq : runCountDp18 (bins18For 2) 33 961 = c_33 := runCountDp18_oneBin_of_loopR c_32_eq cnonempty_33 crmax_33 ccoeffs_33 cr_33_1_eq
set_option maxRecDepth 16384 in
theorem cr_34_0_eq : addCountBin18.loopR c_33 34 1 cpref_34_0 c_33 = cr_34_0 := crstep_34_0
set_option maxRecDepth 16384 in
theorem cr_34_1_eq : addCountBin18.loopR c_33 34 1 cpref_34_1 c_33 = c_34 := cnt_loopR_step cr_34_0_eq crstep_34_1
set_option maxRecDepth 16384 in
theorem c_34_eq : runCountDp18 (bins18For 2) 34 961 = c_34 := runCountDp18_oneBin_of_loopR c_33_eq cnonempty_34 crmax_34 ccoeffs_34 cr_34_1_eq
set_option maxRecDepth 16384 in
theorem cr_35_0_eq : addCountBin18.loopR c_34 35 1 cpref_35_0 c_34 = cr_35_0 := crstep_35_0
set_option maxRecDepth 16384 in
theorem cr_35_1_eq : addCountBin18.loopR c_34 35 1 cpref_35_1 c_34 = c_35 := cnt_loopR_step cr_35_0_eq crstep_35_1
set_option maxRecDepth 16384 in
theorem c_35_eq : runCountDp18 (bins18For 2) 35 961 = c_35 := runCountDp18_oneBin_of_loopR c_34_eq cnonempty_35 crmax_35 ccoeffs_35 cr_35_1_eq
set_option maxRecDepth 16384 in
theorem cr_36_0_eq : addCountBin18.loopR c_35 36 1 cpref_36_0 c_35 = cr_36_0 := crstep_36_0
set_option maxRecDepth 16384 in
theorem cr_36_1_eq : addCountBin18.loopR c_35 36 1 cpref_36_1 c_35 = c_36 := cnt_loopR_step cr_36_0_eq crstep_36_1
set_option maxRecDepth 16384 in
theorem c_36_eq : runCountDp18 (bins18For 2) 36 961 = c_36 := runCountDp18_oneBin_of_loopR c_35_eq cnonempty_36 crmax_36 ccoeffs_36 cr_36_1_eq
set_option maxRecDepth 16384 in
theorem cr_37_0_eq : addCountBin18.loopR c_36 37 1 cpref_37_0 c_36 = cr_37_0 := crstep_37_0
set_option maxRecDepth 16384 in
theorem cr_37_1_eq : addCountBin18.loopR c_36 37 1 cpref_37_1 c_36 = c_37 := cnt_loopR_step cr_37_0_eq crstep_37_1
set_option maxRecDepth 16384 in
theorem c_37_eq : runCountDp18 (bins18For 2) 37 961 = c_37 := runCountDp18_oneBin_of_loopR c_36_eq cnonempty_37 crmax_37 ccoeffs_37 cr_37_1_eq
set_option maxRecDepth 16384 in
theorem cr_38_0_eq : addCountBin18.loopR c_37 38 1 cpref_38_0 c_37 = cr_38_0 := crstep_38_0
set_option maxRecDepth 16384 in
theorem cr_38_1_eq : addCountBin18.loopR c_37 38 1 cpref_38_1 c_37 = c_38 := cnt_loopR_step cr_38_0_eq crstep_38_1
set_option maxRecDepth 16384 in
theorem c_38_eq : runCountDp18 (bins18For 2) 38 961 = c_38 := runCountDp18_oneBin_of_loopR c_37_eq cnonempty_38 crmax_38 ccoeffs_38 cr_38_1_eq
set_option maxRecDepth 16384 in
theorem cr_39_0_eq : addCountBin18.loopR c_38 39 1 cpref_39_0 c_38 = cr_39_0 := crstep_39_0
set_option maxRecDepth 16384 in
theorem cr_39_1_eq : addCountBin18.loopR c_38 39 1 cpref_39_1 c_38 = c_39 := cnt_loopR_step cr_39_0_eq crstep_39_1
set_option maxRecDepth 16384 in
theorem c_39_eq : runCountDp18 (bins18For 2) 39 961 = c_39 := runCountDp18_oneBin_of_loopR c_38_eq cnonempty_39 crmax_39 ccoeffs_39 cr_39_1_eq
set_option maxRecDepth 16384 in
theorem cr_40_0_eq : addCountBin18.loopR c_39 40 1 cpref_40_0 c_39 = cr_40_0 := crstep_40_0
set_option maxRecDepth 16384 in
theorem cr_40_1_eq : addCountBin18.loopR c_39 40 1 cpref_40_1 c_39 = c_40 := cnt_loopR_step cr_40_0_eq crstep_40_1
set_option maxRecDepth 16384 in
theorem c_40_eq : runCountDp18 (bins18For 2) 40 961 = c_40 := runCountDp18_oneBin_of_loopR c_39_eq cnonempty_40 crmax_40 ccoeffs_40 cr_40_1_eq
set_option maxRecDepth 16384 in
theorem cr_41_0_eq : addCountBin18.loopR c_40 41 1 cpref_41_0 c_40 = cr_41_0 := crstep_41_0
set_option maxRecDepth 16384 in
theorem cr_41_1_eq : addCountBin18.loopR c_40 41 1 cpref_41_1 c_40 = c_41 := cnt_loopR_step cr_41_0_eq crstep_41_1
set_option maxRecDepth 16384 in
theorem c_41_eq : runCountDp18 (bins18For 2) 41 961 = c_41 := runCountDp18_oneBin_of_loopR c_40_eq cnonempty_41 crmax_41 ccoeffs_41 cr_41_1_eq
set_option maxRecDepth 16384 in
theorem cr_42_0_eq : addCountBin18.loopR c_41 42 1 cpref_42_0 c_41 = cr_42_0 := crstep_42_0
set_option maxRecDepth 16384 in
theorem cr_42_1_eq : addCountBin18.loopR c_41 42 1 cpref_42_1 c_41 = c_42 := cnt_loopR_step cr_42_0_eq crstep_42_1
set_option maxRecDepth 16384 in
theorem c_42_eq : runCountDp18 (bins18For 2) 42 961 = c_42 := runCountDp18_oneBin_of_loopR c_41_eq cnonempty_42 crmax_42 ccoeffs_42 cr_42_1_eq
set_option maxRecDepth 16384 in
theorem cr_43_0_eq : addCountBin18.loopR c_42 43 1 cpref_43_0 c_42 = cr_43_0 := crstep_43_0
set_option maxRecDepth 16384 in
theorem cr_43_1_eq : addCountBin18.loopR c_42 43 1 cpref_43_1 c_42 = c_43 := cnt_loopR_step cr_43_0_eq crstep_43_1
set_option maxRecDepth 16384 in
theorem c_43_eq : runCountDp18 (bins18For 2) 43 961 = c_43 := runCountDp18_oneBin_of_loopR c_42_eq cnonempty_43 crmax_43 ccoeffs_43 cr_43_1_eq
set_option maxRecDepth 16384 in
theorem cr_44_0_eq : addCountBin18.loopR c_43 44 1 cpref_44_0 c_43 = cr_44_0 := crstep_44_0
set_option maxRecDepth 16384 in
theorem cr_44_1_eq : addCountBin18.loopR c_43 44 1 cpref_44_1 c_43 = c_44 := cnt_loopR_step cr_44_0_eq crstep_44_1
set_option maxRecDepth 16384 in
theorem c_44_eq : runCountDp18 (bins18For 2) 44 961 = c_44 := runCountDp18_oneBin_of_loopR c_43_eq cnonempty_44 crmax_44 ccoeffs_44 cr_44_1_eq
set_option maxRecDepth 16384 in
theorem cr_45_0_eq : addCountBin18.loopR c_44 45 1 cpref_45_0 c_44 = cr_45_0 := crstep_45_0
set_option maxRecDepth 16384 in
theorem cr_45_1_eq : addCountBin18.loopR c_44 45 1 cpref_45_1 c_44 = c_45 := cnt_loopR_step cr_45_0_eq crstep_45_1
set_option maxRecDepth 16384 in
theorem c_45_eq : runCountDp18 (bins18For 2) 45 961 = c_45 := runCountDp18_oneBin_of_loopR c_44_eq cnonempty_45 crmax_45 ccoeffs_45 cr_45_1_eq
set_option maxRecDepth 16384 in
theorem cr_46_0_eq : addCountBin18.loopR c_45 46 1 cpref_46_0 c_45 = cr_46_0 := crstep_46_0
set_option maxRecDepth 16384 in
theorem cr_46_1_eq : addCountBin18.loopR c_45 46 1 cpref_46_1 c_45 = c_46 := cnt_loopR_step cr_46_0_eq crstep_46_1
set_option maxRecDepth 16384 in
theorem c_46_eq : runCountDp18 (bins18For 2) 46 961 = c_46 := runCountDp18_oneBin_of_loopR c_45_eq cnonempty_46 crmax_46 ccoeffs_46 cr_46_1_eq
set_option maxRecDepth 16384 in
theorem cr_47_0_eq : addCountBin18.loopR c_46 47 1 cpref_47_0 c_46 = cr_47_0 := crstep_47_0
set_option maxRecDepth 16384 in
theorem cr_47_1_eq : addCountBin18.loopR c_46 47 1 cpref_47_1 c_46 = c_47 := cnt_loopR_step cr_47_0_eq crstep_47_1
set_option maxRecDepth 16384 in
theorem c_47_eq : runCountDp18 (bins18For 2) 47 961 = c_47 := runCountDp18_oneBin_of_loopR c_46_eq cnonempty_47 crmax_47 ccoeffs_47 cr_47_1_eq
set_option maxRecDepth 16384 in
theorem cr_48_0_eq : addCountBin18.loopR c_47 48 1 cpref_48_0 c_47 = cr_48_0 := crstep_48_0
set_option maxRecDepth 16384 in
theorem cr_48_1_eq : addCountBin18.loopR c_47 48 1 cpref_48_1 c_47 = c_48 := cnt_loopR_step cr_48_0_eq crstep_48_1
set_option maxRecDepth 16384 in
theorem c_48_eq : runCountDp18 (bins18For 2) 48 961 = c_48 := runCountDp18_oneBin_of_loopR c_47_eq cnonempty_48 crmax_48 ccoeffs_48 cr_48_1_eq
set_option maxRecDepth 16384 in
theorem cr_49_0_eq : addCountBin18.loopR c_48 49 1 cpref_49_0 c_48 = cr_49_0 := crstep_49_0
set_option maxRecDepth 16384 in
theorem cr_49_1_eq : addCountBin18.loopR c_48 49 1 cpref_49_1 c_48 = c_49 := cnt_loopR_step cr_49_0_eq crstep_49_1
set_option maxRecDepth 16384 in
theorem c_49_eq : runCountDp18 (bins18For 2) 49 961 = c_49 := runCountDp18_oneBin_of_loopR c_48_eq cnonempty_49 crmax_49 ccoeffs_49 cr_49_1_eq
set_option maxRecDepth 16384 in
theorem cr_50_0_eq : addCountBin18.loopR c_49 50 1 cpref_50_0 c_49 = cr_50_0 := crstep_50_0
set_option maxRecDepth 16384 in
theorem cr_50_1_eq : addCountBin18.loopR c_49 50 1 cpref_50_1 c_49 = c_50 := cnt_loopR_step cr_50_0_eq crstep_50_1
set_option maxRecDepth 16384 in
theorem c_50_eq : runCountDp18 (bins18For 2) 50 961 = c_50 := runCountDp18_oneBin_of_loopR c_49_eq cnonempty_50 crmax_50 ccoeffs_50 cr_50_1_eq

end TrajT2
end BuchstabSwitchingK2.FiniteSlabs


namespace BuchstabSwitchingK2.FiniteSlabs
namespace TrajT2

set_option maxRecDepth 16384 in
theorem cr_51_0_eq : addCountBin18.loopR c_50 51 1 cpref_51_0 c_50 = cr_51_0 := crstep_51_0
set_option maxRecDepth 16384 in
theorem cr_51_1_eq : addCountBin18.loopR c_50 51 1 cpref_51_1 c_50 = c_51 := cnt_loopR_step cr_51_0_eq crstep_51_1
set_option maxRecDepth 16384 in
theorem c_51_eq : runCountDp18 (bins18For 2) 51 961 = c_51 := runCountDp18_oneBin_of_loopR c_50_eq cnonempty_51 crmax_51 ccoeffs_51 cr_51_1_eq
set_option maxRecDepth 16384 in
theorem cr_52_0_eq : addCountBin18.loopR c_51 52 1 cpref_52_0 c_51 = cr_52_0 := crstep_52_0
set_option maxRecDepth 16384 in
theorem cr_52_1_eq : addCountBin18.loopR c_51 52 1 cpref_52_1 c_51 = c_52 := cnt_loopR_step cr_52_0_eq crstep_52_1
set_option maxRecDepth 16384 in
theorem c_52_eq : runCountDp18 (bins18For 2) 52 961 = c_52 := runCountDp18_oneBin_of_loopR c_51_eq cnonempty_52 crmax_52 ccoeffs_52 cr_52_1_eq
set_option maxRecDepth 16384 in
theorem c_53_eq : runCountDp18 (bins18For 2) 53 961 = c_53 := runCountDp18_step (by decide) c_52_eq cstep_53
set_option maxRecDepth 16384 in
theorem c_54_eq : runCountDp18 (bins18For 2) 54 961 = c_54 := runCountDp18_step (by decide) c_53_eq cstep_54
set_option maxRecDepth 16384 in
theorem c_55_eq : runCountDp18 (bins18For 2) 55 961 = c_55 := runCountDp18_step (by decide) c_54_eq cstep_55
set_option maxRecDepth 16384 in
theorem c_56_eq : runCountDp18 (bins18For 2) 56 961 = c_56 := runCountDp18_step (by decide) c_55_eq cstep_56
set_option maxRecDepth 16384 in
theorem c_57_eq : runCountDp18 (bins18For 2) 57 961 = c_57 := runCountDp18_step (by decide) c_56_eq cstep_57
set_option maxRecDepth 16384 in
theorem c_58_eq : runCountDp18 (bins18For 2) 58 961 = c_58 := runCountDp18_step (by decide) c_57_eq cstep_58
set_option maxRecDepth 16384 in
theorem c_59_eq : runCountDp18 (bins18For 2) 59 961 = c_59 := runCountDp18_step (by decide) c_58_eq cstep_59
set_option maxRecDepth 16384 in
theorem c_60_eq : runCountDp18 (bins18For 2) 60 961 = c_60 := runCountDp18_step (by decide) c_59_eq cstep_60
set_option maxRecDepth 16384 in
theorem c_61_eq : runCountDp18 (bins18For 2) 61 961 = c_61 := runCountDp18_step (by decide) c_60_eq cstep_61
set_option maxRecDepth 16384 in
theorem c_62_eq : runCountDp18 (bins18For 2) 62 961 = c_62 := runCountDp18_step (by decide) c_61_eq cstep_62
set_option maxRecDepth 16384 in
theorem c_63_eq : runCountDp18 (bins18For 2) 63 961 = c_63 := runCountDp18_step (by decide) c_62_eq cstep_63
set_option maxRecDepth 16384 in
theorem c_64_eq : runCountDp18 (bins18For 2) 64 961 = c_64 := runCountDp18_step (by decide) c_63_eq cstep_64
set_option maxRecDepth 16384 in
theorem c_65_eq : runCountDp18 (bins18For 2) 65 961 = c_65 := runCountDp18_step (by decide) c_64_eq cstep_65
set_option maxRecDepth 16384 in
theorem c_66_eq : runCountDp18 (bins18For 2) 66 961 = c_66 := runCountDp18_step (by decide) c_65_eq cstep_66
set_option maxRecDepth 16384 in
theorem c_67_eq : runCountDp18 (bins18For 2) 67 961 = c_67 := runCountDp18_step (by decide) c_66_eq cstep_67
set_option maxRecDepth 16384 in
theorem c_68_eq : runCountDp18 (bins18For 2) 68 961 = c_68 := runCountDp18_step (by decide) c_67_eq cstep_68
set_option maxRecDepth 16384 in
theorem c_69_eq : runCountDp18 (bins18For 2) 69 961 = c_69 := runCountDp18_step (by decide) c_68_eq cstep_69
set_option maxRecDepth 16384 in
theorem c_70_eq : runCountDp18 (bins18For 2) 70 961 = c_70 := runCountDp18_step (by decide) c_69_eq cstep_70
set_option maxRecDepth 16384 in
theorem c_71_eq : runCountDp18 (bins18For 2) 71 961 = c_71 := runCountDp18_step (by decide) c_70_eq cstep_71
set_option maxRecDepth 16384 in
theorem c_72_eq : runCountDp18 (bins18For 2) 72 961 = c_72 := runCountDp18_step (by decide) c_71_eq cstep_72
set_option maxRecDepth 16384 in
theorem c_73_eq : runCountDp18 (bins18For 2) 73 961 = c_73 := runCountDp18_step (by decide) c_72_eq cstep_73
set_option maxRecDepth 16384 in
theorem c_74_eq : runCountDp18 (bins18For 2) 74 961 = c_74 := runCountDp18_step (by decide) c_73_eq cstep_74
set_option maxRecDepth 16384 in
theorem c_75_eq : runCountDp18 (bins18For 2) 75 961 = c_75 := runCountDp18_step (by decide) c_74_eq cstep_75
set_option maxRecDepth 16384 in
theorem c_76_eq : runCountDp18 (bins18For 2) 76 961 = c_76 := runCountDp18_step (by decide) c_75_eq cstep_76
set_option maxRecDepth 16384 in
theorem c_77_eq : runCountDp18 (bins18For 2) 77 961 = c_77 := runCountDp18_step (by decide) c_76_eq cstep_77
set_option maxRecDepth 16384 in
theorem c_78_eq : runCountDp18 (bins18For 2) 78 961 = c_78 := runCountDp18_step (by decide) c_77_eq cstep_78
set_option maxRecDepth 16384 in
theorem c_79_eq : runCountDp18 (bins18For 2) 79 961 = c_79 := runCountDp18_step (by decide) c_78_eq cstep_79
set_option maxRecDepth 16384 in
theorem c_80_eq : runCountDp18 (bins18For 2) 80 961 = c_80 := runCountDp18_step (by decide) c_79_eq cstep_80
set_option maxRecDepth 16384 in
theorem c_81_eq : runCountDp18 (bins18For 2) 81 961 = c_81 := runCountDp18_step (by decide) c_80_eq cstep_81
set_option maxRecDepth 16384 in
theorem c_82_eq : runCountDp18 (bins18For 2) 82 961 = c_82 := runCountDp18_step (by decide) c_81_eq cstep_82
set_option maxRecDepth 16384 in
theorem c_83_eq : runCountDp18 (bins18For 2) 83 961 = c_83 := runCountDp18_step (by decide) c_82_eq cstep_83
set_option maxRecDepth 16384 in
theorem c_84_eq : runCountDp18 (bins18For 2) 84 961 = c_84 := runCountDp18_step (by decide) c_83_eq cstep_84
set_option maxRecDepth 16384 in
theorem c_85_eq : runCountDp18 (bins18For 2) 85 961 = c_85 := runCountDp18_step (by decide) c_84_eq cstep_85
set_option maxRecDepth 16384 in
theorem c_86_eq : runCountDp18 (bins18For 2) 86 961 = c_86 := runCountDp18_step (by decide) c_85_eq cstep_86
set_option maxRecDepth 16384 in
theorem c_87_eq : runCountDp18 (bins18For 2) 87 961 = c_87 := runCountDp18_step (by decide) c_86_eq cstep_87
set_option maxRecDepth 16384 in
theorem c_88_eq : runCountDp18 (bins18For 2) 88 961 = c_88 := runCountDp18_step (by decide) c_87_eq cstep_88
set_option maxRecDepth 16384 in
theorem c_90_eq : runCountDp18 (bins18For 2) 90 961 = c_90 := runCountDp18_step (by decide) c_88_eq cstep_90
set_option maxRecDepth 16384 in
theorem c_91_eq : runCountDp18 (bins18For 2) 91 961 = c_91 := runCountDp18_step (by decide) c_90_eq cstep_91
set_option maxRecDepth 16384 in
theorem c_93_eq : runCountDp18 (bins18For 2) 93 961 = c_93 := runCountDp18_step (by decide) c_91_eq cstep_93
set_option maxRecDepth 16384 in
theorem c_94_eq : runCountDp18 (bins18For 2) 94 961 = c_94 := runCountDp18_step (by decide) c_93_eq cstep_94
set_option maxRecDepth 16384 in
theorem c_96_eq : runCountDp18 (bins18For 2) 96 961 = c_96 := runCountDp18_step (by decide) c_94_eq cstep_96
set_option maxRecDepth 16384 in
theorem c_97_eq : runCountDp18 (bins18For 2) 97 961 = c_97 := runCountDp18_step (by decide) c_96_eq cstep_97
set_option maxRecDepth 16384 in
theorem c_99_eq : runCountDp18 (bins18For 2) 99 961 = c_99 := runCountDp18_step (by decide) c_97_eq cstep_99
set_option maxRecDepth 16384 in
theorem c_100_eq : runCountDp18 (bins18For 2) 100 961 = c_100 := runCountDp18_step (by decide) c_99_eq cstep_100
set_option maxRecDepth 16384 in
theorem c_102_eq : runCountDp18 (bins18For 2) 102 961 = c_102 := runCountDp18_step (by decide) c_100_eq cstep_102
set_option maxRecDepth 16384 in
theorem c_104_eq : runCountDp18 (bins18For 2) 104 961 = c_104 := runCountDp18_step (by decide) c_102_eq cstep_104
set_option maxRecDepth 16384 in
theorem c_105_eq : runCountDp18 (bins18For 2) 105 961 = c_105 := runCountDp18_step (by decide) c_104_eq cstep_105
set_option maxRecDepth 16384 in
theorem c_107_eq : runCountDp18 (bins18For 2) 107 961 = c_107 := runCountDp18_step (by decide) c_105_eq cstep_107
set_option maxRecDepth 16384 in
theorem c_109_eq : runCountDp18 (bins18For 2) 109 961 = c_109 := runCountDp18_step (by decide) c_107_eq cstep_109
set_option maxRecDepth 16384 in
theorem c_111_eq : runCountDp18 (bins18For 2) 111 961 = c_111 := runCountDp18_step (by decide) c_109_eq cstep_111
set_option maxRecDepth 16384 in
theorem c_113_eq : runCountDp18 (bins18For 2) 113 961 = c_113 := runCountDp18_step (by decide) c_111_eq cstep_113
set_option maxRecDepth 16384 in
theorem c_115_eq : runCountDp18 (bins18For 2) 115 961 = c_115 := runCountDp18_step (by decide) c_113_eq cstep_115
set_option maxRecDepth 16384 in
theorem c_117_eq : runCountDp18 (bins18For 2) 117 961 = c_117 := runCountDp18_step (by decide) c_115_eq cstep_117
set_option maxRecDepth 16384 in
theorem c_119_eq : runCountDp18 (bins18For 2) 119 961 = c_119 := runCountDp18_step (by decide) c_117_eq cstep_119
set_option maxRecDepth 16384 in
theorem c_120_eq : runCountDp18 (bins18For 2) 120 961 = c_120 := runCountDp18_step (by decide) c_119_eq cstep_120
set_option maxRecDepth 16384 in
theorem c_122_eq : runCountDp18 (bins18For 2) 122 961 = c_122 := runCountDp18_step (by decide) c_120_eq cstep_122

end TrajT2
end BuchstabSwitchingK2.FiniteSlabs


namespace BuchstabSwitchingK2.FiniteSlabs
namespace TrajT2

set_option maxRecDepth 16384 in
theorem c_124_eq : runCountDp18 (bins18For 2) 124 961 = c_124 := runCountDp18_step (by decide) c_122_eq cstep_124
set_option maxRecDepth 16384 in
theorem c_126_eq : runCountDp18 (bins18For 2) 126 961 = c_126 := runCountDp18_step (by decide) c_124_eq cstep_126
set_option maxRecDepth 16384 in
theorem c_128_eq : runCountDp18 (bins18For 2) 128 961 = c_128 := runCountDp18_step (by decide) c_126_eq cstep_128
set_option maxRecDepth 16384 in
theorem c_130_eq : runCountDp18 (bins18For 2) 130 961 = c_130 := runCountDp18_step (by decide) c_128_eq cstep_130
set_option maxRecDepth 16384 in
theorem c_132_eq : runCountDp18 (bins18For 2) 132 961 = c_132 := runCountDp18_step (by decide) c_130_eq cstep_132
set_option maxRecDepth 16384 in
theorem c_134_eq : runCountDp18 (bins18For 2) 134 961 = c_134 := runCountDp18_step (by decide) c_132_eq cstep_134
set_option maxRecDepth 16384 in
theorem c_136_eq : runCountDp18 (bins18For 2) 136 961 = c_136 := runCountDp18_step (by decide) c_134_eq cstep_136
set_option maxRecDepth 16384 in
theorem c_138_eq : runCountDp18 (bins18For 2) 138 961 = c_138 := runCountDp18_step (by decide) c_136_eq cstep_138
set_option maxRecDepth 16384 in
theorem c_140_eq : runCountDp18 (bins18For 2) 140 961 = c_140 := runCountDp18_step (by decide) c_138_eq cstep_140
set_option maxRecDepth 16384 in
theorem c_142_eq : runCountDp18 (bins18For 2) 142 961 = c_142 := runCountDp18_step (by decide) c_140_eq cstep_142
set_option maxRecDepth 16384 in
theorem c_144_eq : runCountDp18 (bins18For 2) 144 961 = c_144 := runCountDp18_step (by decide) c_142_eq cstep_144
set_option maxRecDepth 16384 in
theorem c_145_eq : runCountDp18 (bins18For 2) 145 961 = c_145 := runCountDp18_step (by decide) c_144_eq cstep_145
set_option maxRecDepth 16384 in
theorem c_147_eq : runCountDp18 (bins18For 2) 147 961 = c_147 := runCountDp18_step (by decide) c_145_eq cstep_147
set_option maxRecDepth 16384 in
theorem c_149_eq : runCountDp18 (bins18For 2) 149 961 = c_149 := runCountDp18_step (by decide) c_147_eq cstep_149
set_option maxRecDepth 16384 in
theorem c_151_eq : runCountDp18 (bins18For 2) 151 961 = c_151 := runCountDp18_step (by decide) c_149_eq cstep_151
set_option maxRecDepth 16384 in
theorem c_153_eq : runCountDp18 (bins18For 2) 153 961 = c_153 := runCountDp18_step (by decide) c_151_eq cstep_153
set_option maxRecDepth 16384 in
theorem c_155_eq : runCountDp18 (bins18For 2) 155 961 = c_155 := runCountDp18_step (by decide) c_153_eq cstep_155
set_option maxRecDepth 16384 in
theorem c_157_eq : runCountDp18 (bins18For 2) 157 961 = c_157 := runCountDp18_step (by decide) c_155_eq cstep_157
set_option maxRecDepth 16384 in
theorem c_159_eq : runCountDp18 (bins18For 2) 159 961 = c_159 := runCountDp18_step (by decide) c_157_eq cstep_159
set_option maxRecDepth 16384 in
theorem c_161_eq : runCountDp18 (bins18For 2) 161 961 = c_161 := runCountDp18_step (by decide) c_159_eq cstep_161
set_option maxRecDepth 16384 in
theorem c_163_eq : runCountDp18 (bins18For 2) 163 961 = c_163 := runCountDp18_step (by decide) c_161_eq cstep_163
set_option maxRecDepth 16384 in
theorem c_165_eq : runCountDp18 (bins18For 2) 165 961 = c_165 := runCountDp18_step (by decide) c_163_eq cstep_165
set_option maxRecDepth 16384 in
theorem c_167_eq : runCountDp18 (bins18For 2) 167 961 = c_167 := runCountDp18_step (by decide) c_165_eq cstep_167
set_option maxRecDepth 16384 in
theorem c_168_eq : runCountDp18 (bins18For 2) 168 961 = c_168 := runCountDp18_step (by decide) c_167_eq cstep_168
set_option maxRecDepth 16384 in
theorem c_170_eq : runCountDp18 (bins18For 2) 170 961 = c_170 := runCountDp18_step (by decide) c_168_eq cstep_170

end TrajT2
end BuchstabSwitchingK2.FiniteSlabs
