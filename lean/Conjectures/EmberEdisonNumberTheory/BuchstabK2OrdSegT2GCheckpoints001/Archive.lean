import Conjectures.EmberEdisonNumberTheory.BuchstabK2FineOrdinaryDpFast.BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.LoopRSplit
import Conjectures.EmberEdisonNumberTheory.BuchstabK2FineOrdinaryDpFast.BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.StepHelpers
import Conjectures.EmberEdisonNumberTheory.BuchstabK2OrdSegT2GData003.Archive
import Conjectures.EmberEdisonNumberTheory.BuchstabK2OrdSegT2GSteps001.Archive
import Conjectures.EmberEdisonNumberTheory.BuchstabK2OrdSegT2GSteps002.Archive
import Conjectures.EmberEdisonNumberTheory.BuchstabK2OrdSegT2GSteps003.Archive
import Conjectures.EmberEdisonNumberTheory.BuchstabK2OrdSegT2GSteps004.Archive
import Conjectures.EmberEdisonNumberTheory.BuchstabK2OrdSegT2GSteps005.Archive
import Conjectures.EmberEdisonNumberTheory.BuchstabK2OrdSegT2GSteps006.Archive
import Conjectures.EmberEdisonNumberTheory.BuchstabK2OrdSegT2GSteps007.Archive
import Conjectures.EmberEdisonNumberTheory.BuchstabK2OrdSegT2GSteps008.Archive
import Conjectures.EmberEdisonNumberTheory.BuchstabK2OrdSegT2GSteps009.Archive


namespace BuchstabSwitchingK2.FiniteSlabs
namespace TrajT2

set_option maxRecDepth 16384 in
theorem g_0_eq : runGapDp18 (bins18For 2) 0 961 = g_0 := rfl

set_option maxRecDepth 16384 in
theorem g_5_eq : runGapDp18 (bins18For 2) 5 961 = g_5 := runGapDp18_step (by decide) g_0_eq gstep_5
set_option maxRecDepth 16384 in
theorem g_6_eq : runGapDp18 (bins18For 2) 6 961 = g_6 := runGapDp18_step (by decide) g_5_eq gstep_6
set_option maxRecDepth 16384 in
theorem g_7_eq : runGapDp18 (bins18For 2) 7 961 = g_7 := runGapDp18_step (by decide) g_6_eq gstep_7
set_option maxRecDepth 16384 in
theorem g_8_eq : runGapDp18 (bins18For 2) 8 961 = g_8 := runGapDp18_step (by decide) g_7_eq gstep_8
set_option maxRecDepth 16384 in
theorem gr_9_0_eq : addGapBin18.loopR g_8 9 1 gpref_9_0 g_8 = gr_9_0 := grstep_9_0
set_option maxRecDepth 16384 in
theorem gr_9_1_eq : addGapBin18.loopR g_8 9 1 gpref_9_1 g_8 = gr_9_1 := gap_loopR_step gr_9_0_eq grstep_9_1
set_option maxRecDepth 16384 in
theorem g_9_eq : runGapDp18 (bins18For 2) 9 961 = g_9 := runGapDp18_oneBin_of_loopR g_8_eq gnonempty_9 gactive_9 gsurv_9 gcoeffs_9 gr_9_1_eq gfin_9
set_option maxRecDepth 16384 in
theorem gr_10_0_eq : addGapBin18.loopR g_9 10 1 gpref_10_0 g_9 = gr_10_0 := grstep_10_0
set_option maxRecDepth 16384 in
theorem gr_10_1_eq : addGapBin18.loopR g_9 10 1 gpref_10_1 g_9 = gr_10_1 := gap_loopR_step gr_10_0_eq grstep_10_1
set_option maxRecDepth 16384 in
theorem g_10_eq : runGapDp18 (bins18For 2) 10 961 = g_10 := runGapDp18_oneBin_of_loopR g_9_eq gnonempty_10 gactive_10 gsurv_10 gcoeffs_10 gr_10_1_eq gfin_10
set_option maxRecDepth 16384 in
theorem gr_11_0_eq : addGapBin18.loopR g_10 11 1 gpref_11_0 g_10 = gr_11_0 := grstep_11_0
set_option maxRecDepth 16384 in
theorem gr_11_1_eq : addGapBin18.loopR g_10 11 1 gpref_11_1 g_10 = gr_11_1 := gap_loopR_step gr_11_0_eq grstep_11_1
set_option maxRecDepth 16384 in
theorem gr_11_2_eq : addGapBin18.loopR g_10 11 1 gpref_11_2 g_10 = gr_11_2 := gap_loopR_step gr_11_1_eq grstep_11_2
set_option maxRecDepth 16384 in
theorem gr_11_3_eq : addGapBin18.loopR g_10 11 1 gpref_11_3 g_10 = gr_11_3 := gap_loopR_step gr_11_2_eq grstep_11_3
set_option maxRecDepth 16384 in
theorem g_11_eq : runGapDp18 (bins18For 2) 11 961 = g_11 := runGapDp18_oneBin_of_loopR g_10_eq gnonempty_11 gactive_11 gsurv_11 gcoeffs_11 gr_11_3_eq gfin_11
set_option maxRecDepth 16384 in
theorem gr_12_0_eq : addGapBin18.loopR g_11 12 1 gpref_12_0 g_11 = gr_12_0 := grstep_12_0
set_option maxRecDepth 16384 in
theorem gr_12_1_eq : addGapBin18.loopR g_11 12 1 gpref_12_1 g_11 = gr_12_1 := gap_loopR_step gr_12_0_eq grstep_12_1
set_option maxRecDepth 16384 in
theorem gr_12_2_eq : addGapBin18.loopR g_11 12 1 gpref_12_2 g_11 = gr_12_2 := gap_loopR_step gr_12_1_eq grstep_12_2
set_option maxRecDepth 16384 in
theorem gr_12_3_eq : addGapBin18.loopR g_11 12 1 gpref_12_3 g_11 = gr_12_3 := gap_loopR_step gr_12_2_eq grstep_12_3
set_option maxRecDepth 16384 in
theorem gr_12_4_eq : addGapBin18.loopR g_11 12 1 gpref_12_4 g_11 = gr_12_4 := gap_loopR_step gr_12_3_eq grstep_12_4
set_option maxRecDepth 16384 in
theorem g_12_eq : runGapDp18 (bins18For 2) 12 961 = g_12 := runGapDp18_oneBin_of_loopR g_11_eq gnonempty_12 gactive_12 gsurv_12 gcoeffs_12 gr_12_4_eq gfin_12
set_option maxRecDepth 16384 in
theorem gr_13_0_eq : addGapBin18.loopR g_12 13 1 gpref_13_0 g_12 = gr_13_0 := grstep_13_0
set_option maxRecDepth 16384 in
theorem gr_13_1_eq : addGapBin18.loopR g_12 13 1 gpref_13_1 g_12 = gr_13_1 := gap_loopR_step gr_13_0_eq grstep_13_1
set_option maxRecDepth 16384 in
theorem gr_13_2_eq : addGapBin18.loopR g_12 13 1 gpref_13_2 g_12 = gr_13_2 := gap_loopR_step gr_13_1_eq grstep_13_2
set_option maxRecDepth 16384 in
theorem gr_13_3_eq : addGapBin18.loopR g_12 13 1 gpref_13_3 g_12 = gr_13_3 := gap_loopR_step gr_13_2_eq grstep_13_3
set_option maxRecDepth 16384 in
theorem gr_13_4_eq : addGapBin18.loopR g_12 13 1 gpref_13_4 g_12 = gr_13_4 := gap_loopR_step gr_13_3_eq grstep_13_4
set_option maxRecDepth 16384 in
theorem gr_13_5_eq : addGapBin18.loopR g_12 13 1 gpref_13_5 g_12 = gr_13_5 := gap_loopR_step gr_13_4_eq grstep_13_5
set_option maxRecDepth 16384 in
theorem g_13_eq : runGapDp18 (bins18For 2) 13 961 = g_13 := runGapDp18_oneBin_of_loopR g_12_eq gnonempty_13 gactive_13 gsurv_13 gcoeffs_13 gr_13_5_eq gfin_13
set_option maxRecDepth 16384 in
theorem gr_14_0_eq : addGapBin18.loopR g_13 14 1 gpref_14_0 g_13 = gr_14_0 := grstep_14_0
set_option maxRecDepth 16384 in
theorem gr_14_1_eq : addGapBin18.loopR g_13 14 1 gpref_14_1 g_13 = gr_14_1 := gap_loopR_step gr_14_0_eq grstep_14_1
set_option maxRecDepth 16384 in
theorem gr_14_2_eq : addGapBin18.loopR g_13 14 1 gpref_14_2 g_13 = gr_14_2 := gap_loopR_step gr_14_1_eq grstep_14_2
set_option maxRecDepth 16384 in
theorem gr_14_3_eq : addGapBin18.loopR g_13 14 1 gpref_14_3 g_13 = gr_14_3 := gap_loopR_step gr_14_2_eq grstep_14_3
set_option maxRecDepth 16384 in
theorem gr_14_4_eq : addGapBin18.loopR g_13 14 1 gpref_14_4 g_13 = gr_14_4 := gap_loopR_step gr_14_3_eq grstep_14_4
set_option maxRecDepth 16384 in
theorem gr_14_5_eq : addGapBin18.loopR g_13 14 1 gpref_14_5 g_13 = gr_14_5 := gap_loopR_step gr_14_4_eq grstep_14_5
set_option maxRecDepth 16384 in
theorem gr_14_6_eq : addGapBin18.loopR g_13 14 1 gpref_14_6 g_13 = gr_14_6 := gap_loopR_step gr_14_5_eq grstep_14_6
set_option maxRecDepth 16384 in
theorem g_14_eq : runGapDp18 (bins18For 2) 14 961 = g_14 := runGapDp18_oneBin_of_loopR g_13_eq gnonempty_14 gactive_14 gsurv_14 gcoeffs_14 gr_14_6_eq gfin_14
set_option maxRecDepth 16384 in
theorem gr_15_0_eq : addGapBin18.loopR g_14 15 1 gpref_15_0 g_14 = gr_15_0 := grstep_15_0
set_option maxRecDepth 16384 in
theorem gr_15_1_eq : addGapBin18.loopR g_14 15 1 gpref_15_1 g_14 = gr_15_1 := gap_loopR_step gr_15_0_eq grstep_15_1
set_option maxRecDepth 16384 in
theorem gr_15_2_eq : addGapBin18.loopR g_14 15 1 gpref_15_2 g_14 = gr_15_2 := gap_loopR_step gr_15_1_eq grstep_15_2
set_option maxRecDepth 16384 in
theorem gr_15_3_eq : addGapBin18.loopR g_14 15 1 gpref_15_3 g_14 = gr_15_3 := gap_loopR_step gr_15_2_eq grstep_15_3
set_option maxRecDepth 16384 in
theorem gr_15_4_eq : addGapBin18.loopR g_14 15 1 gpref_15_4 g_14 = gr_15_4 := gap_loopR_step gr_15_3_eq grstep_15_4
set_option maxRecDepth 16384 in
theorem gr_15_5_eq : addGapBin18.loopR g_14 15 1 gpref_15_5 g_14 = gr_15_5 := gap_loopR_step gr_15_4_eq grstep_15_5
set_option maxRecDepth 16384 in
theorem gr_15_6_eq : addGapBin18.loopR g_14 15 1 gpref_15_6 g_14 = gr_15_6 := gap_loopR_step gr_15_5_eq grstep_15_6
set_option maxRecDepth 16384 in
theorem g_15_eq : runGapDp18 (bins18For 2) 15 961 = g_15 := runGapDp18_oneBin_of_loopR g_14_eq gnonempty_15 gactive_15 gsurv_15 gcoeffs_15 gr_15_6_eq gfin_15
set_option maxRecDepth 16384 in
theorem gr_16_0_eq : addGapBin18.loopR g_15 16 1 gpref_16_0 g_15 = gr_16_0 := grstep_16_0
set_option maxRecDepth 16384 in
theorem gr_16_1_eq : addGapBin18.loopR g_15 16 1 gpref_16_1 g_15 = gr_16_1 := gap_loopR_step gr_16_0_eq grstep_16_1
set_option maxRecDepth 16384 in
theorem gr_16_2_eq : addGapBin18.loopR g_15 16 1 gpref_16_2 g_15 = gr_16_2 := gap_loopR_step gr_16_1_eq grstep_16_2
set_option maxRecDepth 16384 in
theorem gr_16_3_eq : addGapBin18.loopR g_15 16 1 gpref_16_3 g_15 = gr_16_3 := gap_loopR_step gr_16_2_eq grstep_16_3
set_option maxRecDepth 16384 in
theorem gr_16_4_eq : addGapBin18.loopR g_15 16 1 gpref_16_4 g_15 = gr_16_4 := gap_loopR_step gr_16_3_eq grstep_16_4
set_option maxRecDepth 16384 in
theorem gr_16_5_eq : addGapBin18.loopR g_15 16 1 gpref_16_5 g_15 = gr_16_5 := gap_loopR_step gr_16_4_eq grstep_16_5
set_option maxRecDepth 16384 in
theorem g_16_eq : runGapDp18 (bins18For 2) 16 961 = g_16 := runGapDp18_oneBin_of_loopR g_15_eq gnonempty_16 gactive_16 gsurv_16 gcoeffs_16 gr_16_5_eq gfin_16
set_option maxRecDepth 16384 in
theorem gr_17_0_eq : addGapBin18.loopR g_16 17 1 gpref_17_0 g_16 = gr_17_0 := grstep_17_0
set_option maxRecDepth 16384 in
theorem gr_17_1_eq : addGapBin18.loopR g_16 17 1 gpref_17_1 g_16 = gr_17_1 := gap_loopR_step gr_17_0_eq grstep_17_1
set_option maxRecDepth 16384 in
theorem gr_17_2_eq : addGapBin18.loopR g_16 17 1 gpref_17_2 g_16 = gr_17_2 := gap_loopR_step gr_17_1_eq grstep_17_2
set_option maxRecDepth 16384 in
theorem gr_17_3_eq : addGapBin18.loopR g_16 17 1 gpref_17_3 g_16 = gr_17_3 := gap_loopR_step gr_17_2_eq grstep_17_3
set_option maxRecDepth 16384 in
theorem gr_17_4_eq : addGapBin18.loopR g_16 17 1 gpref_17_4 g_16 = gr_17_4 := gap_loopR_step gr_17_3_eq grstep_17_4
set_option maxRecDepth 16384 in
theorem gr_17_5_eq : addGapBin18.loopR g_16 17 1 gpref_17_5 g_16 = gr_17_5 := gap_loopR_step gr_17_4_eq grstep_17_5
set_option maxRecDepth 16384 in
theorem g_17_eq : runGapDp18 (bins18For 2) 17 961 = g_17 := runGapDp18_oneBin_of_loopR g_16_eq gnonempty_17 gactive_17 gsurv_17 gcoeffs_17 gr_17_5_eq gfin_17
set_option maxRecDepth 16384 in
theorem gr_18_0_eq : addGapBin18.loopR g_17 18 1 gpref_18_0 g_17 = gr_18_0 := grstep_18_0
set_option maxRecDepth 16384 in
theorem gr_18_1_eq : addGapBin18.loopR g_17 18 1 gpref_18_1 g_17 = gr_18_1 := gap_loopR_step gr_18_0_eq grstep_18_1
set_option maxRecDepth 16384 in
theorem gr_18_2_eq : addGapBin18.loopR g_17 18 1 gpref_18_2 g_17 = gr_18_2 := gap_loopR_step gr_18_1_eq grstep_18_2
set_option maxRecDepth 16384 in
theorem gr_18_3_eq : addGapBin18.loopR g_17 18 1 gpref_18_3 g_17 = gr_18_3 := gap_loopR_step gr_18_2_eq grstep_18_3
set_option maxRecDepth 16384 in
theorem gr_18_4_eq : addGapBin18.loopR g_17 18 1 gpref_18_4 g_17 = gr_18_4 := gap_loopR_step gr_18_3_eq grstep_18_4
set_option maxRecDepth 16384 in
theorem gr_18_5_eq : addGapBin18.loopR g_17 18 1 gpref_18_5 g_17 = gr_18_5 := gap_loopR_step gr_18_4_eq grstep_18_5
set_option maxRecDepth 16384 in
theorem g_18_eq : runGapDp18 (bins18For 2) 18 961 = g_18 := runGapDp18_oneBin_of_loopR g_17_eq gnonempty_18 gactive_18 gsurv_18 gcoeffs_18 gr_18_5_eq gfin_18

end TrajT2
end BuchstabSwitchingK2.FiniteSlabs


namespace BuchstabSwitchingK2.FiniteSlabs
namespace TrajT2

set_option maxRecDepth 16384 in
theorem gr_19_0_eq : addGapBin18.loopR g_18 19 1 gpref_19_0 g_18 = gr_19_0 := grstep_19_0
set_option maxRecDepth 16384 in
theorem gr_19_1_eq : addGapBin18.loopR g_18 19 1 gpref_19_1 g_18 = gr_19_1 := gap_loopR_step gr_19_0_eq grstep_19_1
set_option maxRecDepth 16384 in
theorem gr_19_2_eq : addGapBin18.loopR g_18 19 1 gpref_19_2 g_18 = gr_19_2 := gap_loopR_step gr_19_1_eq grstep_19_2
set_option maxRecDepth 16384 in
theorem gr_19_3_eq : addGapBin18.loopR g_18 19 1 gpref_19_3 g_18 = gr_19_3 := gap_loopR_step gr_19_2_eq grstep_19_3
set_option maxRecDepth 16384 in
theorem gr_19_4_eq : addGapBin18.loopR g_18 19 1 gpref_19_4 g_18 = gr_19_4 := gap_loopR_step gr_19_3_eq grstep_19_4
set_option maxRecDepth 16384 in
theorem g_19_eq : runGapDp18 (bins18For 2) 19 961 = g_19 := runGapDp18_oneBin_of_loopR g_18_eq gnonempty_19 gactive_19 gsurv_19 gcoeffs_19 gr_19_4_eq gfin_19
set_option maxRecDepth 16384 in
theorem gr_20_0_eq : addGapBin18.loopR g_19 20 1 gpref_20_0 g_19 = gr_20_0 := grstep_20_0
set_option maxRecDepth 16384 in
theorem gr_20_1_eq : addGapBin18.loopR g_19 20 1 gpref_20_1 g_19 = gr_20_1 := gap_loopR_step gr_20_0_eq grstep_20_1
set_option maxRecDepth 16384 in
theorem gr_20_2_eq : addGapBin18.loopR g_19 20 1 gpref_20_2 g_19 = gr_20_2 := gap_loopR_step gr_20_1_eq grstep_20_2
set_option maxRecDepth 16384 in
theorem gr_20_3_eq : addGapBin18.loopR g_19 20 1 gpref_20_3 g_19 = gr_20_3 := gap_loopR_step gr_20_2_eq grstep_20_3
set_option maxRecDepth 16384 in
theorem gr_20_4_eq : addGapBin18.loopR g_19 20 1 gpref_20_4 g_19 = gr_20_4 := gap_loopR_step gr_20_3_eq grstep_20_4
set_option maxRecDepth 16384 in
theorem g_20_eq : runGapDp18 (bins18For 2) 20 961 = g_20 := runGapDp18_oneBin_of_loopR g_19_eq gnonempty_20 gactive_20 gsurv_20 gcoeffs_20 gr_20_4_eq gfin_20
set_option maxRecDepth 16384 in
theorem gr_21_0_eq : addGapBin18.loopR g_20 21 1 gpref_21_0 g_20 = gr_21_0 := grstep_21_0
set_option maxRecDepth 16384 in
theorem gr_21_1_eq : addGapBin18.loopR g_20 21 1 gpref_21_1 g_20 = gr_21_1 := gap_loopR_step gr_21_0_eq grstep_21_1
set_option maxRecDepth 16384 in
theorem gr_21_2_eq : addGapBin18.loopR g_20 21 1 gpref_21_2 g_20 = gr_21_2 := gap_loopR_step gr_21_1_eq grstep_21_2
set_option maxRecDepth 16384 in
theorem gr_21_3_eq : addGapBin18.loopR g_20 21 1 gpref_21_3 g_20 = gr_21_3 := gap_loopR_step gr_21_2_eq grstep_21_3
set_option maxRecDepth 16384 in
theorem gr_21_4_eq : addGapBin18.loopR g_20 21 1 gpref_21_4 g_20 = gr_21_4 := gap_loopR_step gr_21_3_eq grstep_21_4
set_option maxRecDepth 16384 in
theorem g_21_eq : runGapDp18 (bins18For 2) 21 961 = g_21 := runGapDp18_oneBin_of_loopR g_20_eq gnonempty_21 gactive_21 gsurv_21 gcoeffs_21 gr_21_4_eq gfin_21
set_option maxRecDepth 16384 in
theorem gr_22_0_eq : addGapBin18.loopR g_21 22 1 gpref_22_0 g_21 = gr_22_0 := grstep_22_0
set_option maxRecDepth 16384 in
theorem gr_22_1_eq : addGapBin18.loopR g_21 22 1 gpref_22_1 g_21 = gr_22_1 := gap_loopR_step gr_22_0_eq grstep_22_1
set_option maxRecDepth 16384 in
theorem gr_22_2_eq : addGapBin18.loopR g_21 22 1 gpref_22_2 g_21 = gr_22_2 := gap_loopR_step gr_22_1_eq grstep_22_2
set_option maxRecDepth 16384 in
theorem gr_22_3_eq : addGapBin18.loopR g_21 22 1 gpref_22_3 g_21 = gr_22_3 := gap_loopR_step gr_22_2_eq grstep_22_3
set_option maxRecDepth 16384 in
theorem gr_22_4_eq : addGapBin18.loopR g_21 22 1 gpref_22_4 g_21 = gr_22_4 := gap_loopR_step gr_22_3_eq grstep_22_4
set_option maxRecDepth 16384 in
theorem g_22_eq : runGapDp18 (bins18For 2) 22 961 = g_22 := runGapDp18_oneBin_of_loopR g_21_eq gnonempty_22 gactive_22 gsurv_22 gcoeffs_22 gr_22_4_eq gfin_22
set_option maxRecDepth 16384 in
theorem gr_23_0_eq : addGapBin18.loopR g_22 23 1 gpref_23_0 g_22 = gr_23_0 := grstep_23_0
set_option maxRecDepth 16384 in
theorem gr_23_1_eq : addGapBin18.loopR g_22 23 1 gpref_23_1 g_22 = gr_23_1 := gap_loopR_step gr_23_0_eq grstep_23_1
set_option maxRecDepth 16384 in
theorem gr_23_2_eq : addGapBin18.loopR g_22 23 1 gpref_23_2 g_22 = gr_23_2 := gap_loopR_step gr_23_1_eq grstep_23_2
set_option maxRecDepth 16384 in
theorem gr_23_3_eq : addGapBin18.loopR g_22 23 1 gpref_23_3 g_22 = gr_23_3 := gap_loopR_step gr_23_2_eq grstep_23_3
set_option maxRecDepth 16384 in
theorem g_23_eq : runGapDp18 (bins18For 2) 23 961 = g_23 := runGapDp18_oneBin_of_loopR g_22_eq gnonempty_23 gactive_23 gsurv_23 gcoeffs_23 gr_23_3_eq gfin_23
set_option maxRecDepth 16384 in
theorem gr_24_0_eq : addGapBin18.loopR g_23 24 1 gpref_24_0 g_23 = gr_24_0 := grstep_24_0
set_option maxRecDepth 16384 in
theorem gr_24_1_eq : addGapBin18.loopR g_23 24 1 gpref_24_1 g_23 = gr_24_1 := gap_loopR_step gr_24_0_eq grstep_24_1
set_option maxRecDepth 16384 in
theorem gr_24_2_eq : addGapBin18.loopR g_23 24 1 gpref_24_2 g_23 = gr_24_2 := gap_loopR_step gr_24_1_eq grstep_24_2
set_option maxRecDepth 16384 in
theorem gr_24_3_eq : addGapBin18.loopR g_23 24 1 gpref_24_3 g_23 = gr_24_3 := gap_loopR_step gr_24_2_eq grstep_24_3
set_option maxRecDepth 16384 in
theorem g_24_eq : runGapDp18 (bins18For 2) 24 961 = g_24 := runGapDp18_oneBin_of_loopR g_23_eq gnonempty_24 gactive_24 gsurv_24 gcoeffs_24 gr_24_3_eq gfin_24
set_option maxRecDepth 16384 in
theorem gr_25_0_eq : addGapBin18.loopR g_24 25 1 gpref_25_0 g_24 = gr_25_0 := grstep_25_0
set_option maxRecDepth 16384 in
theorem gr_25_1_eq : addGapBin18.loopR g_24 25 1 gpref_25_1 g_24 = gr_25_1 := gap_loopR_step gr_25_0_eq grstep_25_1
set_option maxRecDepth 16384 in
theorem gr_25_2_eq : addGapBin18.loopR g_24 25 1 gpref_25_2 g_24 = gr_25_2 := gap_loopR_step gr_25_1_eq grstep_25_2
set_option maxRecDepth 16384 in
theorem gr_25_3_eq : addGapBin18.loopR g_24 25 1 gpref_25_3 g_24 = gr_25_3 := gap_loopR_step gr_25_2_eq grstep_25_3
set_option maxRecDepth 16384 in
theorem g_25_eq : runGapDp18 (bins18For 2) 25 961 = g_25 := runGapDp18_oneBin_of_loopR g_24_eq gnonempty_25 gactive_25 gsurv_25 gcoeffs_25 gr_25_3_eq gfin_25
set_option maxRecDepth 16384 in
theorem gr_26_0_eq : addGapBin18.loopR g_25 26 1 gpref_26_0 g_25 = gr_26_0 := grstep_26_0
set_option maxRecDepth 16384 in
theorem gr_26_1_eq : addGapBin18.loopR g_25 26 1 gpref_26_1 g_25 = gr_26_1 := gap_loopR_step gr_26_0_eq grstep_26_1
set_option maxRecDepth 16384 in
theorem gr_26_2_eq : addGapBin18.loopR g_25 26 1 gpref_26_2 g_25 = gr_26_2 := gap_loopR_step gr_26_1_eq grstep_26_2
set_option maxRecDepth 16384 in
theorem gr_26_3_eq : addGapBin18.loopR g_25 26 1 gpref_26_3 g_25 = gr_26_3 := gap_loopR_step gr_26_2_eq grstep_26_3
set_option maxRecDepth 16384 in
theorem g_26_eq : runGapDp18 (bins18For 2) 26 961 = g_26 := runGapDp18_oneBin_of_loopR g_25_eq gnonempty_26 gactive_26 gsurv_26 gcoeffs_26 gr_26_3_eq gfin_26
set_option maxRecDepth 16384 in
theorem gr_27_0_eq : addGapBin18.loopR g_26 27 1 gpref_27_0 g_26 = gr_27_0 := grstep_27_0
set_option maxRecDepth 16384 in
theorem gr_27_1_eq : addGapBin18.loopR g_26 27 1 gpref_27_1 g_26 = gr_27_1 := gap_loopR_step gr_27_0_eq grstep_27_1
set_option maxRecDepth 16384 in
theorem gr_27_2_eq : addGapBin18.loopR g_26 27 1 gpref_27_2 g_26 = gr_27_2 := gap_loopR_step gr_27_1_eq grstep_27_2
set_option maxRecDepth 16384 in
theorem gr_27_3_eq : addGapBin18.loopR g_26 27 1 gpref_27_3 g_26 = gr_27_3 := gap_loopR_step gr_27_2_eq grstep_27_3
set_option maxRecDepth 16384 in
theorem g_27_eq : runGapDp18 (bins18For 2) 27 961 = g_27 := runGapDp18_oneBin_of_loopR g_26_eq gnonempty_27 gactive_27 gsurv_27 gcoeffs_27 gr_27_3_eq gfin_27
set_option maxRecDepth 16384 in
theorem gr_28_0_eq : addGapBin18.loopR g_27 28 1 gpref_28_0 g_27 = gr_28_0 := grstep_28_0
set_option maxRecDepth 16384 in
theorem gr_28_1_eq : addGapBin18.loopR g_27 28 1 gpref_28_1 g_27 = gr_28_1 := gap_loopR_step gr_28_0_eq grstep_28_1
set_option maxRecDepth 16384 in
theorem gr_28_2_eq : addGapBin18.loopR g_27 28 1 gpref_28_2 g_27 = gr_28_2 := gap_loopR_step gr_28_1_eq grstep_28_2
set_option maxRecDepth 16384 in
theorem g_28_eq : runGapDp18 (bins18For 2) 28 961 = g_28 := runGapDp18_oneBin_of_loopR g_27_eq gnonempty_28 gactive_28 gsurv_28 gcoeffs_28 gr_28_2_eq gfin_28
set_option maxRecDepth 16384 in
theorem gr_29_0_eq : addGapBin18.loopR g_28 29 1 gpref_29_0 g_28 = gr_29_0 := grstep_29_0
set_option maxRecDepth 16384 in
theorem gr_29_1_eq : addGapBin18.loopR g_28 29 1 gpref_29_1 g_28 = gr_29_1 := gap_loopR_step gr_29_0_eq grstep_29_1
set_option maxRecDepth 16384 in
theorem gr_29_2_eq : addGapBin18.loopR g_28 29 1 gpref_29_2 g_28 = gr_29_2 := gap_loopR_step gr_29_1_eq grstep_29_2
set_option maxRecDepth 16384 in
theorem g_29_eq : runGapDp18 (bins18For 2) 29 961 = g_29 := runGapDp18_oneBin_of_loopR g_28_eq gnonempty_29 gactive_29 gsurv_29 gcoeffs_29 gr_29_2_eq gfin_29
set_option maxRecDepth 16384 in
theorem gr_30_0_eq : addGapBin18.loopR g_29 30 1 gpref_30_0 g_29 = gr_30_0 := grstep_30_0
set_option maxRecDepth 16384 in
theorem gr_30_1_eq : addGapBin18.loopR g_29 30 1 gpref_30_1 g_29 = gr_30_1 := gap_loopR_step gr_30_0_eq grstep_30_1
set_option maxRecDepth 16384 in
theorem gr_30_2_eq : addGapBin18.loopR g_29 30 1 gpref_30_2 g_29 = gr_30_2 := gap_loopR_step gr_30_1_eq grstep_30_2
set_option maxRecDepth 16384 in
theorem g_30_eq : runGapDp18 (bins18For 2) 30 961 = g_30 := runGapDp18_oneBin_of_loopR g_29_eq gnonempty_30 gactive_30 gsurv_30 gcoeffs_30 gr_30_2_eq gfin_30
set_option maxRecDepth 16384 in
theorem gr_31_0_eq : addGapBin18.loopR g_30 31 1 gpref_31_0 g_30 = gr_31_0 := grstep_31_0
set_option maxRecDepth 16384 in
theorem gr_31_1_eq : addGapBin18.loopR g_30 31 1 gpref_31_1 g_30 = gr_31_1 := gap_loopR_step gr_31_0_eq grstep_31_1
set_option maxRecDepth 16384 in
theorem gr_31_2_eq : addGapBin18.loopR g_30 31 1 gpref_31_2 g_30 = gr_31_2 := gap_loopR_step gr_31_1_eq grstep_31_2
set_option maxRecDepth 16384 in
theorem g_31_eq : runGapDp18 (bins18For 2) 31 961 = g_31 := runGapDp18_oneBin_of_loopR g_30_eq gnonempty_31 gactive_31 gsurv_31 gcoeffs_31 gr_31_2_eq gfin_31
set_option maxRecDepth 16384 in
theorem gr_32_0_eq : addGapBin18.loopR g_31 32 1 gpref_32_0 g_31 = gr_32_0 := grstep_32_0
set_option maxRecDepth 16384 in
theorem gr_32_1_eq : addGapBin18.loopR g_31 32 1 gpref_32_1 g_31 = gr_32_1 := gap_loopR_step gr_32_0_eq grstep_32_1
set_option maxRecDepth 16384 in
theorem gr_32_2_eq : addGapBin18.loopR g_31 32 1 gpref_32_2 g_31 = gr_32_2 := gap_loopR_step gr_32_1_eq grstep_32_2
set_option maxRecDepth 16384 in
theorem g_32_eq : runGapDp18 (bins18For 2) 32 961 = g_32 := runGapDp18_oneBin_of_loopR g_31_eq gnonempty_32 gactive_32 gsurv_32 gcoeffs_32 gr_32_2_eq gfin_32

end TrajT2
end BuchstabSwitchingK2.FiniteSlabs


namespace BuchstabSwitchingK2.FiniteSlabs
namespace TrajT2

set_option maxRecDepth 16384 in
theorem gr_33_0_eq : addGapBin18.loopR g_32 33 1 gpref_33_0 g_32 = gr_33_0 := grstep_33_0
set_option maxRecDepth 16384 in
theorem gr_33_1_eq : addGapBin18.loopR g_32 33 1 gpref_33_1 g_32 = gr_33_1 := gap_loopR_step gr_33_0_eq grstep_33_1
set_option maxRecDepth 16384 in
theorem gr_33_2_eq : addGapBin18.loopR g_32 33 1 gpref_33_2 g_32 = gr_33_2 := gap_loopR_step gr_33_1_eq grstep_33_2
set_option maxRecDepth 16384 in
theorem g_33_eq : runGapDp18 (bins18For 2) 33 961 = g_33 := runGapDp18_oneBin_of_loopR g_32_eq gnonempty_33 gactive_33 gsurv_33 gcoeffs_33 gr_33_2_eq gfin_33
set_option maxRecDepth 16384 in
theorem gr_34_0_eq : addGapBin18.loopR g_33 34 1 gpref_34_0 g_33 = gr_34_0 := grstep_34_0
set_option maxRecDepth 16384 in
theorem gr_34_1_eq : addGapBin18.loopR g_33 34 1 gpref_34_1 g_33 = gr_34_1 := gap_loopR_step gr_34_0_eq grstep_34_1
set_option maxRecDepth 16384 in
theorem gr_34_2_eq : addGapBin18.loopR g_33 34 1 gpref_34_2 g_33 = gr_34_2 := gap_loopR_step gr_34_1_eq grstep_34_2
set_option maxRecDepth 16384 in
theorem g_34_eq : runGapDp18 (bins18For 2) 34 961 = g_34 := runGapDp18_oneBin_of_loopR g_33_eq gnonempty_34 gactive_34 gsurv_34 gcoeffs_34 gr_34_2_eq gfin_34
set_option maxRecDepth 16384 in
theorem gr_35_0_eq : addGapBin18.loopR g_34 35 1 gpref_35_0 g_34 = gr_35_0 := grstep_35_0
set_option maxRecDepth 16384 in
theorem gr_35_1_eq : addGapBin18.loopR g_34 35 1 gpref_35_1 g_34 = gr_35_1 := gap_loopR_step gr_35_0_eq grstep_35_1
set_option maxRecDepth 16384 in
theorem gr_35_2_eq : addGapBin18.loopR g_34 35 1 gpref_35_2 g_34 = gr_35_2 := gap_loopR_step gr_35_1_eq grstep_35_2
set_option maxRecDepth 16384 in
theorem g_35_eq : runGapDp18 (bins18For 2) 35 961 = g_35 := runGapDp18_oneBin_of_loopR g_34_eq gnonempty_35 gactive_35 gsurv_35 gcoeffs_35 gr_35_2_eq gfin_35
set_option maxRecDepth 16384 in
theorem gr_36_0_eq : addGapBin18.loopR g_35 36 1 gpref_36_0 g_35 = gr_36_0 := grstep_36_0
set_option maxRecDepth 16384 in
theorem gr_36_1_eq : addGapBin18.loopR g_35 36 1 gpref_36_1 g_35 = gr_36_1 := gap_loopR_step gr_36_0_eq grstep_36_1
set_option maxRecDepth 16384 in
theorem gr_36_2_eq : addGapBin18.loopR g_35 36 1 gpref_36_2 g_35 = gr_36_2 := gap_loopR_step gr_36_1_eq grstep_36_2
set_option maxRecDepth 16384 in
theorem g_36_eq : runGapDp18 (bins18For 2) 36 961 = g_36 := runGapDp18_oneBin_of_loopR g_35_eq gnonempty_36 gactive_36 gsurv_36 gcoeffs_36 gr_36_2_eq gfin_36
set_option maxRecDepth 16384 in
theorem gr_37_0_eq : addGapBin18.loopR g_36 37 1 gpref_37_0 g_36 = gr_37_0 := grstep_37_0
set_option maxRecDepth 16384 in
theorem gr_37_1_eq : addGapBin18.loopR g_36 37 1 gpref_37_1 g_36 = gr_37_1 := gap_loopR_step gr_37_0_eq grstep_37_1
set_option maxRecDepth 16384 in
theorem gr_37_2_eq : addGapBin18.loopR g_36 37 1 gpref_37_2 g_36 = gr_37_2 := gap_loopR_step gr_37_1_eq grstep_37_2
set_option maxRecDepth 16384 in
theorem g_37_eq : runGapDp18 (bins18For 2) 37 961 = g_37 := runGapDp18_oneBin_of_loopR g_36_eq gnonempty_37 gactive_37 gsurv_37 gcoeffs_37 gr_37_2_eq gfin_37
set_option maxRecDepth 16384 in
theorem gr_38_0_eq : addGapBin18.loopR g_37 38 1 gpref_38_0 g_37 = gr_38_0 := grstep_38_0
set_option maxRecDepth 16384 in
theorem gr_38_1_eq : addGapBin18.loopR g_37 38 1 gpref_38_1 g_37 = gr_38_1 := gap_loopR_step gr_38_0_eq grstep_38_1
set_option maxRecDepth 16384 in
theorem gr_38_2_eq : addGapBin18.loopR g_37 38 1 gpref_38_2 g_37 = gr_38_2 := gap_loopR_step gr_38_1_eq grstep_38_2
set_option maxRecDepth 16384 in
theorem g_38_eq : runGapDp18 (bins18For 2) 38 961 = g_38 := runGapDp18_oneBin_of_loopR g_37_eq gnonempty_38 gactive_38 gsurv_38 gcoeffs_38 gr_38_2_eq gfin_38
set_option maxRecDepth 16384 in
theorem gr_39_0_eq : addGapBin18.loopR g_38 39 1 gpref_39_0 g_38 = gr_39_0 := grstep_39_0
set_option maxRecDepth 16384 in
theorem gr_39_1_eq : addGapBin18.loopR g_38 39 1 gpref_39_1 g_38 = gr_39_1 := gap_loopR_step gr_39_0_eq grstep_39_1
set_option maxRecDepth 16384 in
theorem gr_39_2_eq : addGapBin18.loopR g_38 39 1 gpref_39_2 g_38 = gr_39_2 := gap_loopR_step gr_39_1_eq grstep_39_2
set_option maxRecDepth 16384 in
theorem g_39_eq : runGapDp18 (bins18For 2) 39 961 = g_39 := runGapDp18_oneBin_of_loopR g_38_eq gnonempty_39 gactive_39 gsurv_39 gcoeffs_39 gr_39_2_eq gfin_39
set_option maxRecDepth 16384 in
theorem gr_40_0_eq : addGapBin18.loopR g_39 40 1 gpref_40_0 g_39 = gr_40_0 := grstep_40_0
set_option maxRecDepth 16384 in
theorem gr_40_1_eq : addGapBin18.loopR g_39 40 1 gpref_40_1 g_39 = gr_40_1 := gap_loopR_step gr_40_0_eq grstep_40_1
set_option maxRecDepth 16384 in
theorem gr_40_2_eq : addGapBin18.loopR g_39 40 1 gpref_40_2 g_39 = gr_40_2 := gap_loopR_step gr_40_1_eq grstep_40_2
set_option maxRecDepth 16384 in
theorem g_40_eq : runGapDp18 (bins18For 2) 40 961 = g_40 := runGapDp18_oneBin_of_loopR g_39_eq gnonempty_40 gactive_40 gsurv_40 gcoeffs_40 gr_40_2_eq gfin_40
set_option maxRecDepth 16384 in
theorem gr_41_0_eq : addGapBin18.loopR g_40 41 1 gpref_41_0 g_40 = gr_41_0 := grstep_41_0
set_option maxRecDepth 16384 in
theorem gr_41_1_eq : addGapBin18.loopR g_40 41 1 gpref_41_1 g_40 = gr_41_1 := gap_loopR_step gr_41_0_eq grstep_41_1
set_option maxRecDepth 16384 in
theorem g_41_eq : runGapDp18 (bins18For 2) 41 961 = g_41 := runGapDp18_oneBin_of_loopR g_40_eq gnonempty_41 gactive_41 gsurv_41 gcoeffs_41 gr_41_1_eq gfin_41
set_option maxRecDepth 16384 in
theorem gr_42_0_eq : addGapBin18.loopR g_41 42 1 gpref_42_0 g_41 = gr_42_0 := grstep_42_0
set_option maxRecDepth 16384 in
theorem gr_42_1_eq : addGapBin18.loopR g_41 42 1 gpref_42_1 g_41 = gr_42_1 := gap_loopR_step gr_42_0_eq grstep_42_1
set_option maxRecDepth 16384 in
theorem g_42_eq : runGapDp18 (bins18For 2) 42 961 = g_42 := runGapDp18_oneBin_of_loopR g_41_eq gnonempty_42 gactive_42 gsurv_42 gcoeffs_42 gr_42_1_eq gfin_42
set_option maxRecDepth 16384 in
theorem gr_43_0_eq : addGapBin18.loopR g_42 43 1 gpref_43_0 g_42 = gr_43_0 := grstep_43_0
set_option maxRecDepth 16384 in
theorem gr_43_1_eq : addGapBin18.loopR g_42 43 1 gpref_43_1 g_42 = gr_43_1 := gap_loopR_step gr_43_0_eq grstep_43_1
set_option maxRecDepth 16384 in
theorem g_43_eq : runGapDp18 (bins18For 2) 43 961 = g_43 := runGapDp18_oneBin_of_loopR g_42_eq gnonempty_43 gactive_43 gsurv_43 gcoeffs_43 gr_43_1_eq gfin_43
set_option maxRecDepth 16384 in
theorem gr_44_0_eq : addGapBin18.loopR g_43 44 1 gpref_44_0 g_43 = gr_44_0 := grstep_44_0
set_option maxRecDepth 16384 in
theorem gr_44_1_eq : addGapBin18.loopR g_43 44 1 gpref_44_1 g_43 = gr_44_1 := gap_loopR_step gr_44_0_eq grstep_44_1
set_option maxRecDepth 16384 in
theorem g_44_eq : runGapDp18 (bins18For 2) 44 961 = g_44 := runGapDp18_oneBin_of_loopR g_43_eq gnonempty_44 gactive_44 gsurv_44 gcoeffs_44 gr_44_1_eq gfin_44
set_option maxRecDepth 16384 in
theorem gr_45_0_eq : addGapBin18.loopR g_44 45 1 gpref_45_0 g_44 = gr_45_0 := grstep_45_0
set_option maxRecDepth 16384 in
theorem gr_45_1_eq : addGapBin18.loopR g_44 45 1 gpref_45_1 g_44 = gr_45_1 := gap_loopR_step gr_45_0_eq grstep_45_1
set_option maxRecDepth 16384 in
theorem g_45_eq : runGapDp18 (bins18For 2) 45 961 = g_45 := runGapDp18_oneBin_of_loopR g_44_eq gnonempty_45 gactive_45 gsurv_45 gcoeffs_45 gr_45_1_eq gfin_45
set_option maxRecDepth 16384 in
theorem gr_46_0_eq : addGapBin18.loopR g_45 46 1 gpref_46_0 g_45 = gr_46_0 := grstep_46_0
set_option maxRecDepth 16384 in
theorem gr_46_1_eq : addGapBin18.loopR g_45 46 1 gpref_46_1 g_45 = gr_46_1 := gap_loopR_step gr_46_0_eq grstep_46_1
set_option maxRecDepth 16384 in
theorem g_46_eq : runGapDp18 (bins18For 2) 46 961 = g_46 := runGapDp18_oneBin_of_loopR g_45_eq gnonempty_46 gactive_46 gsurv_46 gcoeffs_46 gr_46_1_eq gfin_46
set_option maxRecDepth 16384 in
theorem gr_47_0_eq : addGapBin18.loopR g_46 47 1 gpref_47_0 g_46 = gr_47_0 := grstep_47_0
set_option maxRecDepth 16384 in
theorem gr_47_1_eq : addGapBin18.loopR g_46 47 1 gpref_47_1 g_46 = gr_47_1 := gap_loopR_step gr_47_0_eq grstep_47_1
set_option maxRecDepth 16384 in
theorem g_47_eq : runGapDp18 (bins18For 2) 47 961 = g_47 := runGapDp18_oneBin_of_loopR g_46_eq gnonempty_47 gactive_47 gsurv_47 gcoeffs_47 gr_47_1_eq gfin_47
set_option maxRecDepth 16384 in
theorem gr_48_0_eq : addGapBin18.loopR g_47 48 1 gpref_48_0 g_47 = gr_48_0 := grstep_48_0
set_option maxRecDepth 16384 in
theorem gr_48_1_eq : addGapBin18.loopR g_47 48 1 gpref_48_1 g_47 = gr_48_1 := gap_loopR_step gr_48_0_eq grstep_48_1
set_option maxRecDepth 16384 in
theorem g_48_eq : runGapDp18 (bins18For 2) 48 961 = g_48 := runGapDp18_oneBin_of_loopR g_47_eq gnonempty_48 gactive_48 gsurv_48 gcoeffs_48 gr_48_1_eq gfin_48
set_option maxRecDepth 16384 in
theorem gr_49_0_eq : addGapBin18.loopR g_48 49 1 gpref_49_0 g_48 = gr_49_0 := grstep_49_0
set_option maxRecDepth 16384 in
theorem gr_49_1_eq : addGapBin18.loopR g_48 49 1 gpref_49_1 g_48 = gr_49_1 := gap_loopR_step gr_49_0_eq grstep_49_1
set_option maxRecDepth 16384 in
theorem g_49_eq : runGapDp18 (bins18For 2) 49 961 = g_49 := runGapDp18_oneBin_of_loopR g_48_eq gnonempty_49 gactive_49 gsurv_49 gcoeffs_49 gr_49_1_eq gfin_49
set_option maxRecDepth 16384 in
theorem gr_50_0_eq : addGapBin18.loopR g_49 50 1 gpref_50_0 g_49 = gr_50_0 := grstep_50_0
set_option maxRecDepth 16384 in
theorem gr_50_1_eq : addGapBin18.loopR g_49 50 1 gpref_50_1 g_49 = gr_50_1 := gap_loopR_step gr_50_0_eq grstep_50_1
set_option maxRecDepth 16384 in
theorem g_50_eq : runGapDp18 (bins18For 2) 50 961 = g_50 := runGapDp18_oneBin_of_loopR g_49_eq gnonempty_50 gactive_50 gsurv_50 gcoeffs_50 gr_50_1_eq gfin_50
set_option maxRecDepth 16384 in
theorem gr_51_0_eq : addGapBin18.loopR g_50 51 1 gpref_51_0 g_50 = gr_51_0 := grstep_51_0
set_option maxRecDepth 16384 in
theorem gr_51_1_eq : addGapBin18.loopR g_50 51 1 gpref_51_1 g_50 = gr_51_1 := gap_loopR_step gr_51_0_eq grstep_51_1
set_option maxRecDepth 16384 in
theorem g_51_eq : runGapDp18 (bins18For 2) 51 961 = g_51 := runGapDp18_oneBin_of_loopR g_50_eq gnonempty_51 gactive_51 gsurv_51 gcoeffs_51 gr_51_1_eq gfin_51
set_option maxRecDepth 16384 in
theorem gr_52_0_eq : addGapBin18.loopR g_51 52 1 gpref_52_0 g_51 = gr_52_0 := grstep_52_0
set_option maxRecDepth 16384 in
theorem gr_52_1_eq : addGapBin18.loopR g_51 52 1 gpref_52_1 g_51 = gr_52_1 := gap_loopR_step gr_52_0_eq grstep_52_1
set_option maxRecDepth 16384 in
theorem g_52_eq : runGapDp18 (bins18For 2) 52 961 = g_52 := runGapDp18_oneBin_of_loopR g_51_eq gnonempty_52 gactive_52 gsurv_52 gcoeffs_52 gr_52_1_eq gfin_52
set_option maxRecDepth 16384 in
theorem gr_53_0_eq : addGapBin18.loopR g_52 53 1 gpref_53_0 g_52 = gr_53_0 := grstep_53_0
set_option maxRecDepth 16384 in
theorem gr_53_1_eq : addGapBin18.loopR g_52 53 1 gpref_53_1 g_52 = gr_53_1 := gap_loopR_step gr_53_0_eq grstep_53_1
set_option maxRecDepth 16384 in
theorem g_53_eq : runGapDp18 (bins18For 2) 53 961 = g_53 := runGapDp18_oneBin_of_loopR g_52_eq gnonempty_53 gactive_53 gsurv_53 gcoeffs_53 gr_53_1_eq gfin_53
set_option maxRecDepth 16384 in
theorem gr_54_0_eq : addGapBin18.loopR g_53 54 1 gpref_54_0 g_53 = gr_54_0 := grstep_54_0
set_option maxRecDepth 16384 in
theorem gr_54_1_eq : addGapBin18.loopR g_53 54 1 gpref_54_1 g_53 = gr_54_1 := gap_loopR_step gr_54_0_eq grstep_54_1
set_option maxRecDepth 16384 in
theorem g_54_eq : runGapDp18 (bins18For 2) 54 961 = g_54 := runGapDp18_oneBin_of_loopR g_53_eq gnonempty_54 gactive_54 gsurv_54 gcoeffs_54 gr_54_1_eq gfin_54
set_option maxRecDepth 16384 in
theorem gr_55_0_eq : addGapBin18.loopR g_54 55 1 gpref_55_0 g_54 = gr_55_0 := grstep_55_0
set_option maxRecDepth 16384 in
theorem gr_55_1_eq : addGapBin18.loopR g_54 55 1 gpref_55_1 g_54 = gr_55_1 := gap_loopR_step gr_55_0_eq grstep_55_1
set_option maxRecDepth 16384 in
theorem g_55_eq : runGapDp18 (bins18For 2) 55 961 = g_55 := runGapDp18_oneBin_of_loopR g_54_eq gnonempty_55 gactive_55 gsurv_55 gcoeffs_55 gr_55_1_eq gfin_55

end TrajT2
end BuchstabSwitchingK2.FiniteSlabs


namespace BuchstabSwitchingK2.FiniteSlabs
namespace TrajT2

set_option maxRecDepth 16384 in
theorem gr_56_0_eq : addGapBin18.loopR g_55 56 1 gpref_56_0 g_55 = gr_56_0 := grstep_56_0
set_option maxRecDepth 16384 in
theorem gr_56_1_eq : addGapBin18.loopR g_55 56 1 gpref_56_1 g_55 = gr_56_1 := gap_loopR_step gr_56_0_eq grstep_56_1
set_option maxRecDepth 16384 in
theorem g_56_eq : runGapDp18 (bins18For 2) 56 961 = g_56 := runGapDp18_oneBin_of_loopR g_55_eq gnonempty_56 gactive_56 gsurv_56 gcoeffs_56 gr_56_1_eq gfin_56
set_option maxRecDepth 16384 in
theorem gr_57_0_eq : addGapBin18.loopR g_56 57 1 gpref_57_0 g_56 = gr_57_0 := grstep_57_0
set_option maxRecDepth 16384 in
theorem gr_57_1_eq : addGapBin18.loopR g_56 57 1 gpref_57_1 g_56 = gr_57_1 := gap_loopR_step gr_57_0_eq grstep_57_1
set_option maxRecDepth 16384 in
theorem g_57_eq : runGapDp18 (bins18For 2) 57 961 = g_57 := runGapDp18_oneBin_of_loopR g_56_eq gnonempty_57 gactive_57 gsurv_57 gcoeffs_57 gr_57_1_eq gfin_57
set_option maxRecDepth 16384 in
theorem gr_58_0_eq : addGapBin18.loopR g_57 58 1 gpref_58_0 g_57 = gr_58_0 := grstep_58_0
set_option maxRecDepth 16384 in
theorem gr_58_1_eq : addGapBin18.loopR g_57 58 1 gpref_58_1 g_57 = gr_58_1 := gap_loopR_step gr_58_0_eq grstep_58_1
set_option maxRecDepth 16384 in
theorem g_58_eq : runGapDp18 (bins18For 2) 58 961 = g_58 := runGapDp18_oneBin_of_loopR g_57_eq gnonempty_58 gactive_58 gsurv_58 gcoeffs_58 gr_58_1_eq gfin_58
set_option maxRecDepth 16384 in
theorem gr_59_0_eq : addGapBin18.loopR g_58 59 1 gpref_59_0 g_58 = gr_59_0 := grstep_59_0
set_option maxRecDepth 16384 in
theorem gr_59_1_eq : addGapBin18.loopR g_58 59 1 gpref_59_1 g_58 = gr_59_1 := gap_loopR_step gr_59_0_eq grstep_59_1
set_option maxRecDepth 16384 in
theorem g_59_eq : runGapDp18 (bins18For 2) 59 961 = g_59 := runGapDp18_oneBin_of_loopR g_58_eq gnonempty_59 gactive_59 gsurv_59 gcoeffs_59 gr_59_1_eq gfin_59
set_option maxRecDepth 16384 in
theorem gr_60_0_eq : addGapBin18.loopR g_59 60 1 gpref_60_0 g_59 = gr_60_0 := grstep_60_0
set_option maxRecDepth 16384 in
theorem gr_60_1_eq : addGapBin18.loopR g_59 60 1 gpref_60_1 g_59 = gr_60_1 := gap_loopR_step gr_60_0_eq grstep_60_1
set_option maxRecDepth 16384 in
theorem g_60_eq : runGapDp18 (bins18For 2) 60 961 = g_60 := runGapDp18_oneBin_of_loopR g_59_eq gnonempty_60 gactive_60 gsurv_60 gcoeffs_60 gr_60_1_eq gfin_60
set_option maxRecDepth 16384 in
theorem gr_61_0_eq : addGapBin18.loopR g_60 61 1 gpref_61_0 g_60 = gr_61_0 := grstep_61_0
set_option maxRecDepth 16384 in
theorem gr_61_1_eq : addGapBin18.loopR g_60 61 1 gpref_61_1 g_60 = gr_61_1 := gap_loopR_step gr_61_0_eq grstep_61_1
set_option maxRecDepth 16384 in
theorem g_61_eq : runGapDp18 (bins18For 2) 61 961 = g_61 := runGapDp18_oneBin_of_loopR g_60_eq gnonempty_61 gactive_61 gsurv_61 gcoeffs_61 gr_61_1_eq gfin_61
set_option maxRecDepth 16384 in
theorem gr_62_0_eq : addGapBin18.loopR g_61 62 1 gpref_62_0 g_61 = gr_62_0 := grstep_62_0
set_option maxRecDepth 16384 in
theorem gr_62_1_eq : addGapBin18.loopR g_61 62 1 gpref_62_1 g_61 = gr_62_1 := gap_loopR_step gr_62_0_eq grstep_62_1
set_option maxRecDepth 16384 in
theorem g_62_eq : runGapDp18 (bins18For 2) 62 961 = g_62 := runGapDp18_oneBin_of_loopR g_61_eq gnonempty_62 gactive_62 gsurv_62 gcoeffs_62 gr_62_1_eq gfin_62
set_option maxRecDepth 16384 in
theorem gr_63_0_eq : addGapBin18.loopR g_62 63 1 gpref_63_0 g_62 = gr_63_0 := grstep_63_0
set_option maxRecDepth 16384 in
theorem gr_63_1_eq : addGapBin18.loopR g_62 63 1 gpref_63_1 g_62 = gr_63_1 := gap_loopR_step gr_63_0_eq grstep_63_1
set_option maxRecDepth 16384 in
theorem g_63_eq : runGapDp18 (bins18For 2) 63 961 = g_63 := runGapDp18_oneBin_of_loopR g_62_eq gnonempty_63 gactive_63 gsurv_63 gcoeffs_63 gr_63_1_eq gfin_63
set_option maxRecDepth 16384 in
theorem gr_64_0_eq : addGapBin18.loopR g_63 64 1 gpref_64_0 g_63 = gr_64_0 := grstep_64_0
set_option maxRecDepth 16384 in
theorem gr_64_1_eq : addGapBin18.loopR g_63 64 1 gpref_64_1 g_63 = gr_64_1 := gap_loopR_step gr_64_0_eq grstep_64_1
set_option maxRecDepth 16384 in
theorem g_64_eq : runGapDp18 (bins18For 2) 64 961 = g_64 := runGapDp18_oneBin_of_loopR g_63_eq gnonempty_64 gactive_64 gsurv_64 gcoeffs_64 gr_64_1_eq gfin_64
set_option maxRecDepth 16384 in
theorem gr_65_0_eq : addGapBin18.loopR g_64 65 1 gpref_65_0 g_64 = gr_65_0 := grstep_65_0
set_option maxRecDepth 16384 in
theorem gr_65_1_eq : addGapBin18.loopR g_64 65 1 gpref_65_1 g_64 = gr_65_1 := gap_loopR_step gr_65_0_eq grstep_65_1
set_option maxRecDepth 16384 in
theorem g_65_eq : runGapDp18 (bins18For 2) 65 961 = g_65 := runGapDp18_oneBin_of_loopR g_64_eq gnonempty_65 gactive_65 gsurv_65 gcoeffs_65 gr_65_1_eq gfin_65
set_option maxRecDepth 16384 in
theorem gr_66_0_eq : addGapBin18.loopR g_65 66 1 gpref_66_0 g_65 = gr_66_0 := grstep_66_0
set_option maxRecDepth 16384 in
theorem gr_66_1_eq : addGapBin18.loopR g_65 66 1 gpref_66_1 g_65 = gr_66_1 := gap_loopR_step gr_66_0_eq grstep_66_1
set_option maxRecDepth 16384 in
theorem g_66_eq : runGapDp18 (bins18For 2) 66 961 = g_66 := runGapDp18_oneBin_of_loopR g_65_eq gnonempty_66 gactive_66 gsurv_66 gcoeffs_66 gr_66_1_eq gfin_66
set_option maxRecDepth 16384 in
theorem gr_67_0_eq : addGapBin18.loopR g_66 67 1 gpref_67_0 g_66 = gr_67_0 := grstep_67_0
set_option maxRecDepth 16384 in
theorem gr_67_1_eq : addGapBin18.loopR g_66 67 1 gpref_67_1 g_66 = gr_67_1 := gap_loopR_step gr_67_0_eq grstep_67_1
set_option maxRecDepth 16384 in
theorem g_67_eq : runGapDp18 (bins18For 2) 67 961 = g_67 := runGapDp18_oneBin_of_loopR g_66_eq gnonempty_67 gactive_67 gsurv_67 gcoeffs_67 gr_67_1_eq gfin_67
set_option maxRecDepth 16384 in
theorem gr_68_0_eq : addGapBin18.loopR g_67 68 1 gpref_68_0 g_67 = gr_68_0 := grstep_68_0
set_option maxRecDepth 16384 in
theorem gr_68_1_eq : addGapBin18.loopR g_67 68 1 gpref_68_1 g_67 = gr_68_1 := gap_loopR_step gr_68_0_eq grstep_68_1
set_option maxRecDepth 16384 in
theorem g_68_eq : runGapDp18 (bins18For 2) 68 961 = g_68 := runGapDp18_oneBin_of_loopR g_67_eq gnonempty_68 gactive_68 gsurv_68 gcoeffs_68 gr_68_1_eq gfin_68
set_option maxRecDepth 16384 in
theorem g_69_eq : runGapDp18 (bins18For 2) 69 961 = g_69 := runGapDp18_step (by decide) g_68_eq gstep_69
set_option maxRecDepth 16384 in
theorem g_70_eq : runGapDp18 (bins18For 2) 70 961 = g_70 := runGapDp18_step (by decide) g_69_eq gstep_70
set_option maxRecDepth 16384 in
theorem g_71_eq : runGapDp18 (bins18For 2) 71 961 = g_71 := runGapDp18_step (by decide) g_70_eq gstep_71
set_option maxRecDepth 16384 in
theorem g_72_eq : runGapDp18 (bins18For 2) 72 961 = g_72 := runGapDp18_step (by decide) g_71_eq gstep_72
set_option maxRecDepth 16384 in
theorem g_73_eq : runGapDp18 (bins18For 2) 73 961 = g_73 := runGapDp18_step (by decide) g_72_eq gstep_73
set_option maxRecDepth 16384 in
theorem g_74_eq : runGapDp18 (bins18For 2) 74 961 = g_74 := runGapDp18_step (by decide) g_73_eq gstep_74
set_option maxRecDepth 16384 in
theorem g_75_eq : runGapDp18 (bins18For 2) 75 961 = g_75 := runGapDp18_step (by decide) g_74_eq gstep_75
set_option maxRecDepth 16384 in
theorem g_76_eq : runGapDp18 (bins18For 2) 76 961 = g_76 := runGapDp18_step (by decide) g_75_eq gstep_76
set_option maxRecDepth 16384 in
theorem g_77_eq : runGapDp18 (bins18For 2) 77 961 = g_77 := runGapDp18_step (by decide) g_76_eq gstep_77
set_option maxRecDepth 16384 in
theorem g_78_eq : runGapDp18 (bins18For 2) 78 961 = g_78 := runGapDp18_step (by decide) g_77_eq gstep_78
set_option maxRecDepth 16384 in
theorem g_79_eq : runGapDp18 (bins18For 2) 79 961 = g_79 := runGapDp18_step (by decide) g_78_eq gstep_79
set_option maxRecDepth 16384 in
theorem g_80_eq : runGapDp18 (bins18For 2) 80 961 = g_80 := runGapDp18_step (by decide) g_79_eq gstep_80
set_option maxRecDepth 16384 in
theorem g_81_eq : runGapDp18 (bins18For 2) 81 961 = g_81 := runGapDp18_step (by decide) g_80_eq gstep_81
set_option maxRecDepth 16384 in
theorem g_82_eq : runGapDp18 (bins18For 2) 82 961 = g_82 := runGapDp18_step (by decide) g_81_eq gstep_82
set_option maxRecDepth 16384 in
theorem g_83_eq : runGapDp18 (bins18For 2) 83 961 = g_83 := runGapDp18_step (by decide) g_82_eq gstep_83
set_option maxRecDepth 16384 in
theorem g_84_eq : runGapDp18 (bins18For 2) 84 961 = g_84 := runGapDp18_step (by decide) g_83_eq gstep_84
set_option maxRecDepth 16384 in
theorem g_85_eq : runGapDp18 (bins18For 2) 85 961 = g_85 := runGapDp18_step (by decide) g_84_eq gstep_85
set_option maxRecDepth 16384 in
theorem g_86_eq : runGapDp18 (bins18For 2) 86 961 = g_86 := runGapDp18_step (by decide) g_85_eq gstep_86
set_option maxRecDepth 16384 in
theorem g_87_eq : runGapDp18 (bins18For 2) 87 961 = g_87 := runGapDp18_step (by decide) g_86_eq gstep_87
set_option maxRecDepth 16384 in
theorem g_88_eq : runGapDp18 (bins18For 2) 88 961 = g_88 := runGapDp18_step (by decide) g_87_eq gstep_88
set_option maxRecDepth 16384 in
theorem g_89_eq : runGapDp18 (bins18For 2) 89 961 = g_89 := runGapDp18_step (by decide) g_88_eq gstep_89
set_option maxRecDepth 16384 in
theorem g_90_eq : runGapDp18 (bins18For 2) 90 961 = g_90 := runGapDp18_step (by decide) g_89_eq gstep_90
set_option maxRecDepth 16384 in
theorem g_91_eq : runGapDp18 (bins18For 2) 91 961 = g_91 := runGapDp18_step (by decide) g_90_eq gstep_91
set_option maxRecDepth 16384 in
theorem g_92_eq : runGapDp18 (bins18For 2) 92 961 = g_92 := runGapDp18_step (by decide) g_91_eq gstep_92
set_option maxRecDepth 16384 in
theorem g_93_eq : runGapDp18 (bins18For 2) 93 961 = g_93 := runGapDp18_step (by decide) g_92_eq gstep_93
set_option maxRecDepth 16384 in
theorem g_94_eq : runGapDp18 (bins18For 2) 94 961 = g_94 := runGapDp18_step (by decide) g_93_eq gstep_94
set_option maxRecDepth 16384 in
theorem g_95_eq : runGapDp18 (bins18For 2) 95 961 = g_95 := runGapDp18_step (by decide) g_94_eq gstep_95
set_option maxRecDepth 16384 in
theorem g_96_eq : runGapDp18 (bins18For 2) 96 961 = g_96 := runGapDp18_step (by decide) g_95_eq gstep_96
set_option maxRecDepth 16384 in
theorem g_97_eq : runGapDp18 (bins18For 2) 97 961 = g_97 := runGapDp18_step (by decide) g_96_eq gstep_97

end TrajT2
end BuchstabSwitchingK2.FiniteSlabs


namespace BuchstabSwitchingK2.FiniteSlabs
namespace TrajT2

set_option maxRecDepth 16384 in
theorem g_98_eq : runGapDp18 (bins18For 2) 98 961 = g_98 := runGapDp18_step (by decide) g_97_eq gstep_98
set_option maxRecDepth 16384 in
theorem g_99_eq : runGapDp18 (bins18For 2) 99 961 = g_99 := runGapDp18_step (by decide) g_98_eq gstep_99
set_option maxRecDepth 16384 in
theorem g_100_eq : runGapDp18 (bins18For 2) 100 961 = g_100 := runGapDp18_step (by decide) g_99_eq gstep_100
set_option maxRecDepth 16384 in
theorem g_101_eq : runGapDp18 (bins18For 2) 101 961 = g_101 := runGapDp18_step (by decide) g_100_eq gstep_101
set_option maxRecDepth 16384 in
theorem g_102_eq : runGapDp18 (bins18For 2) 102 961 = g_102 := runGapDp18_step (by decide) g_101_eq gstep_102
set_option maxRecDepth 16384 in
theorem g_103_eq : runGapDp18 (bins18For 2) 103 961 = g_103 := runGapDp18_step (by decide) g_102_eq gstep_103
set_option maxRecDepth 16384 in
theorem g_104_eq : runGapDp18 (bins18For 2) 104 961 = g_104 := runGapDp18_step (by decide) g_103_eq gstep_104
set_option maxRecDepth 16384 in
theorem g_105_eq : runGapDp18 (bins18For 2) 105 961 = g_105 := runGapDp18_step (by decide) g_104_eq gstep_105
set_option maxRecDepth 16384 in
theorem g_106_eq : runGapDp18 (bins18For 2) 106 961 = g_106 := runGapDp18_step (by decide) g_105_eq gstep_106
set_option maxRecDepth 16384 in
theorem g_107_eq : runGapDp18 (bins18For 2) 107 961 = g_107 := runGapDp18_step (by decide) g_106_eq gstep_107
set_option maxRecDepth 16384 in
theorem g_108_eq : runGapDp18 (bins18For 2) 108 961 = g_108 := runGapDp18_step (by decide) g_107_eq gstep_108
set_option maxRecDepth 16384 in
theorem g_109_eq : runGapDp18 (bins18For 2) 109 961 = g_109 := runGapDp18_step (by decide) g_108_eq gstep_109
set_option maxRecDepth 16384 in
theorem g_110_eq : runGapDp18 (bins18For 2) 110 961 = g_110 := runGapDp18_step (by decide) g_109_eq gstep_110
set_option maxRecDepth 16384 in
theorem g_111_eq : runGapDp18 (bins18For 2) 111 961 = g_111 := runGapDp18_step (by decide) g_110_eq gstep_111
set_option maxRecDepth 16384 in
theorem g_113_eq : runGapDp18 (bins18For 2) 113 961 = g_113 := runGapDp18_step (by decide) g_111_eq gstep_113
set_option maxRecDepth 16384 in
theorem g_115_eq : runGapDp18 (bins18For 2) 115 961 = g_115 := runGapDp18_step (by decide) g_113_eq gstep_115
set_option maxRecDepth 16384 in
theorem g_117_eq : runGapDp18 (bins18For 2) 117 961 = g_117 := runGapDp18_step (by decide) g_115_eq gstep_117
set_option maxRecDepth 16384 in
theorem g_119_eq : runGapDp18 (bins18For 2) 119 961 = g_119 := runGapDp18_step (by decide) g_117_eq gstep_119
set_option maxRecDepth 16384 in
theorem g_120_eq : runGapDp18 (bins18For 2) 120 961 = g_120 := runGapDp18_step (by decide) g_119_eq gstep_120
set_option maxRecDepth 16384 in
theorem g_122_eq : runGapDp18 (bins18For 2) 122 961 = g_122 := runGapDp18_step (by decide) g_120_eq gstep_122
set_option maxRecDepth 16384 in
theorem g_124_eq : runGapDp18 (bins18For 2) 124 961 = g_124 := runGapDp18_step (by decide) g_122_eq gstep_124
set_option maxRecDepth 16384 in
theorem g_126_eq : runGapDp18 (bins18For 2) 126 961 = g_126 := runGapDp18_step (by decide) g_124_eq gstep_126
set_option maxRecDepth 16384 in
theorem g_128_eq : runGapDp18 (bins18For 2) 128 961 = g_128 := runGapDp18_step (by decide) g_126_eq gstep_128
set_option maxRecDepth 16384 in
theorem g_130_eq : runGapDp18 (bins18For 2) 130 961 = g_130 := runGapDp18_step (by decide) g_128_eq gstep_130
set_option maxRecDepth 16384 in
theorem g_132_eq : runGapDp18 (bins18For 2) 132 961 = g_132 := runGapDp18_step (by decide) g_130_eq gstep_132
set_option maxRecDepth 16384 in
theorem g_134_eq : runGapDp18 (bins18For 2) 134 961 = g_134 := runGapDp18_step (by decide) g_132_eq gstep_134
set_option maxRecDepth 16384 in
theorem g_136_eq : runGapDp18 (bins18For 2) 136 961 = g_136 := runGapDp18_step (by decide) g_134_eq gstep_136
set_option maxRecDepth 16384 in
theorem g_138_eq : runGapDp18 (bins18For 2) 138 961 = g_138 := runGapDp18_step (by decide) g_136_eq gstep_138
set_option maxRecDepth 16384 in
theorem g_140_eq : runGapDp18 (bins18For 2) 140 961 = g_140 := runGapDp18_step (by decide) g_138_eq gstep_140
set_option maxRecDepth 16384 in
theorem g_142_eq : runGapDp18 (bins18For 2) 142 961 = g_142 := runGapDp18_step (by decide) g_140_eq gstep_142
set_option maxRecDepth 16384 in
theorem g_144_eq : runGapDp18 (bins18For 2) 144 961 = g_144 := runGapDp18_step (by decide) g_142_eq gstep_144
set_option maxRecDepth 16384 in
theorem g_145_eq : runGapDp18 (bins18For 2) 145 961 = g_145 := runGapDp18_step (by decide) g_144_eq gstep_145
set_option maxRecDepth 16384 in
theorem g_147_eq : runGapDp18 (bins18For 2) 147 961 = g_147 := runGapDp18_step (by decide) g_145_eq gstep_147
set_option maxRecDepth 16384 in
theorem g_149_eq : runGapDp18 (bins18For 2) 149 961 = g_149 := runGapDp18_step (by decide) g_147_eq gstep_149
set_option maxRecDepth 16384 in
theorem g_151_eq : runGapDp18 (bins18For 2) 151 961 = g_151 := runGapDp18_step (by decide) g_149_eq gstep_151
set_option maxRecDepth 16384 in
theorem g_153_eq : runGapDp18 (bins18For 2) 153 961 = g_153 := runGapDp18_step (by decide) g_151_eq gstep_153
set_option maxRecDepth 16384 in
theorem g_155_eq : runGapDp18 (bins18For 2) 155 961 = g_155 := runGapDp18_step (by decide) g_153_eq gstep_155
set_option maxRecDepth 16384 in
theorem g_157_eq : runGapDp18 (bins18For 2) 157 961 = g_157 := runGapDp18_step (by decide) g_155_eq gstep_157
set_option maxRecDepth 16384 in
theorem g_159_eq : runGapDp18 (bins18For 2) 159 961 = g_159 := runGapDp18_step (by decide) g_157_eq gstep_159
set_option maxRecDepth 16384 in
theorem g_161_eq : runGapDp18 (bins18For 2) 161 961 = g_161 := runGapDp18_step (by decide) g_159_eq gstep_161
set_option maxRecDepth 16384 in
theorem g_163_eq : runGapDp18 (bins18For 2) 163 961 = g_163 := runGapDp18_step (by decide) g_161_eq gstep_163
set_option maxRecDepth 16384 in
theorem g_165_eq : runGapDp18 (bins18For 2) 165 961 = g_165 := runGapDp18_step (by decide) g_163_eq gstep_165
set_option maxRecDepth 16384 in
theorem g_167_eq : runGapDp18 (bins18For 2) 167 961 = g_167 := runGapDp18_step (by decide) g_165_eq gstep_167
set_option maxRecDepth 16384 in
theorem g_168_eq : runGapDp18 (bins18For 2) 168 961 = g_168 := runGapDp18_step (by decide) g_167_eq gstep_168
set_option maxRecDepth 16384 in
theorem g_170_eq : runGapDp18 (bins18For 2) 170 961 = g_170 := runGapDp18_step (by decide) g_168_eq gstep_170

end TrajT2
end BuchstabSwitchingK2.FiniteSlabs
