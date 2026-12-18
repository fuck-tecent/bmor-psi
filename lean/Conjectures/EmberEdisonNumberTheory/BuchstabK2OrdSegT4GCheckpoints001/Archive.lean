import Conjectures.EmberEdisonNumberTheory.BuchstabK2FineOrdinaryDpFast.BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.LoopRSplit
import Conjectures.EmberEdisonNumberTheory.BuchstabK2FineOrdinaryDpFast.BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.StepHelpers
import Conjectures.EmberEdisonNumberTheory.BuchstabK2OrdSegT4GData003.Archive
import Conjectures.EmberEdisonNumberTheory.BuchstabK2OrdSegT4GSteps001.Archive
import Conjectures.EmberEdisonNumberTheory.BuchstabK2OrdSegT4GSteps002.Archive
import Conjectures.EmberEdisonNumberTheory.BuchstabK2OrdSegT4GSteps003.Archive
import Conjectures.EmberEdisonNumberTheory.BuchstabK2OrdSegT4GSteps004.Archive


namespace BuchstabSwitchingK2.FiniteSlabs
namespace TrajT4

set_option maxRecDepth 16384 in
theorem g_0_eq : runGapDp18 (bins18For 4) 0 745 = g_0 := rfl

set_option maxRecDepth 16384 in
theorem g_11_eq : runGapDp18 (bins18For 4) 11 745 = g_11 := runGapDp18_step (by decide) g_0_eq gstep_11
set_option maxRecDepth 16384 in
theorem g_15_eq : runGapDp18 (bins18For 4) 15 745 = g_15 := runGapDp18_step (by decide) g_11_eq gstep_15
set_option maxRecDepth 16384 in
theorem g_17_eq : runGapDp18 (bins18For 4) 17 745 = g_17 := runGapDp18_step (by decide) g_15_eq gstep_17
set_option maxRecDepth 16384 in
theorem g_18_eq : runGapDp18 (bins18For 4) 18 745 = g_18 := runGapDp18_step (by decide) g_17_eq gstep_18
set_option maxRecDepth 16384 in
theorem g_19_eq : runGapDp18 (bins18For 4) 19 745 = g_19 := runGapDp18_step (by decide) g_18_eq gstep_19
set_option maxRecDepth 16384 in
theorem g_20_eq : runGapDp18 (bins18For 4) 20 745 = g_20 := runGapDp18_step (by decide) g_19_eq gstep_20
set_option maxRecDepth 16384 in
theorem g_21_eq : runGapDp18 (bins18For 4) 21 745 = g_21 := runGapDp18_step (by decide) g_20_eq gstep_21
set_option maxRecDepth 16384 in
theorem gr_22_0_eq : addGapBin18.loopR g_21 22 1 gpref_22_0 g_21 = gr_22_0 := grstep_22_0
set_option maxRecDepth 16384 in
theorem gr_22_1_eq : addGapBin18.loopR g_21 22 1 gpref_22_1 g_21 = gr_22_1 := gap_loopR_step gr_22_0_eq grstep_22_1
set_option maxRecDepth 16384 in
theorem g_22_eq : runGapDp18 (bins18For 4) 22 745 = g_22 := runGapDp18_oneBin_of_loopR g_21_eq gnonempty_22 gactive_22 gsurv_22 gcoeffs_22 gr_22_1_eq gfin_22
set_option maxRecDepth 16384 in
theorem gr_23_0_eq : addGapBin18.loopR g_22 23 1 gpref_23_0 g_22 = gr_23_0 := grstep_23_0
set_option maxRecDepth 16384 in
theorem gr_23_1_eq : addGapBin18.loopR g_22 23 1 gpref_23_1 g_22 = gr_23_1 := gap_loopR_step gr_23_0_eq grstep_23_1
set_option maxRecDepth 16384 in
theorem g_23_eq : runGapDp18 (bins18For 4) 23 745 = g_23 := runGapDp18_oneBin_of_loopR g_22_eq gnonempty_23 gactive_23 gsurv_23 gcoeffs_23 gr_23_1_eq gfin_23
set_option maxRecDepth 16384 in
theorem gr_24_0_eq : addGapBin18.loopR g_23 24 1 gpref_24_0 g_23 = gr_24_0 := grstep_24_0
set_option maxRecDepth 16384 in
theorem gr_24_1_eq : addGapBin18.loopR g_23 24 1 gpref_24_1 g_23 = gr_24_1 := gap_loopR_step gr_24_0_eq grstep_24_1
set_option maxRecDepth 16384 in
theorem g_24_eq : runGapDp18 (bins18For 4) 24 745 = g_24 := runGapDp18_oneBin_of_loopR g_23_eq gnonempty_24 gactive_24 gsurv_24 gcoeffs_24 gr_24_1_eq gfin_24
set_option maxRecDepth 16384 in
theorem gr_25_0_eq : addGapBin18.loopR g_24 25 1 gpref_25_0 g_24 = gr_25_0 := grstep_25_0
set_option maxRecDepth 16384 in
theorem gr_25_1_eq : addGapBin18.loopR g_24 25 1 gpref_25_1 g_24 = gr_25_1 := gap_loopR_step gr_25_0_eq grstep_25_1
set_option maxRecDepth 16384 in
theorem g_25_eq : runGapDp18 (bins18For 4) 25 745 = g_25 := runGapDp18_oneBin_of_loopR g_24_eq gnonempty_25 gactive_25 gsurv_25 gcoeffs_25 gr_25_1_eq gfin_25
set_option maxRecDepth 16384 in
theorem gr_26_0_eq : addGapBin18.loopR g_25 26 1 gpref_26_0 g_25 = gr_26_0 := grstep_26_0
set_option maxRecDepth 16384 in
theorem gr_26_1_eq : addGapBin18.loopR g_25 26 1 gpref_26_1 g_25 = gr_26_1 := gap_loopR_step gr_26_0_eq grstep_26_1
set_option maxRecDepth 16384 in
theorem g_26_eq : runGapDp18 (bins18For 4) 26 745 = g_26 := runGapDp18_oneBin_of_loopR g_25_eq gnonempty_26 gactive_26 gsurv_26 gcoeffs_26 gr_26_1_eq gfin_26
set_option maxRecDepth 16384 in
theorem gr_27_0_eq : addGapBin18.loopR g_26 27 1 gpref_27_0 g_26 = gr_27_0 := grstep_27_0
set_option maxRecDepth 16384 in
theorem gr_27_1_eq : addGapBin18.loopR g_26 27 1 gpref_27_1 g_26 = gr_27_1 := gap_loopR_step gr_27_0_eq grstep_27_1
set_option maxRecDepth 16384 in
theorem g_27_eq : runGapDp18 (bins18For 4) 27 745 = g_27 := runGapDp18_oneBin_of_loopR g_26_eq gnonempty_27 gactive_27 gsurv_27 gcoeffs_27 gr_27_1_eq gfin_27
set_option maxRecDepth 16384 in
theorem gr_28_0_eq : addGapBin18.loopR g_27 28 1 gpref_28_0 g_27 = gr_28_0 := grstep_28_0
set_option maxRecDepth 16384 in
theorem gr_28_1_eq : addGapBin18.loopR g_27 28 1 gpref_28_1 g_27 = gr_28_1 := gap_loopR_step gr_28_0_eq grstep_28_1
set_option maxRecDepth 16384 in
theorem g_28_eq : runGapDp18 (bins18For 4) 28 745 = g_28 := runGapDp18_oneBin_of_loopR g_27_eq gnonempty_28 gactive_28 gsurv_28 gcoeffs_28 gr_28_1_eq gfin_28
set_option maxRecDepth 16384 in
theorem gr_29_0_eq : addGapBin18.loopR g_28 29 1 gpref_29_0 g_28 = gr_29_0 := grstep_29_0
set_option maxRecDepth 16384 in
theorem gr_29_1_eq : addGapBin18.loopR g_28 29 1 gpref_29_1 g_28 = gr_29_1 := gap_loopR_step gr_29_0_eq grstep_29_1
set_option maxRecDepth 16384 in
theorem g_29_eq : runGapDp18 (bins18For 4) 29 745 = g_29 := runGapDp18_oneBin_of_loopR g_28_eq gnonempty_29 gactive_29 gsurv_29 gcoeffs_29 gr_29_1_eq gfin_29
set_option maxRecDepth 16384 in
theorem gr_30_0_eq : addGapBin18.loopR g_29 30 1 gpref_30_0 g_29 = gr_30_0 := grstep_30_0
set_option maxRecDepth 16384 in
theorem gr_30_1_eq : addGapBin18.loopR g_29 30 1 gpref_30_1 g_29 = gr_30_1 := gap_loopR_step gr_30_0_eq grstep_30_1
set_option maxRecDepth 16384 in
theorem g_30_eq : runGapDp18 (bins18For 4) 30 745 = g_30 := runGapDp18_oneBin_of_loopR g_29_eq gnonempty_30 gactive_30 gsurv_30 gcoeffs_30 gr_30_1_eq gfin_30
set_option maxRecDepth 16384 in
theorem gr_31_0_eq : addGapBin18.loopR g_30 31 1 gpref_31_0 g_30 = gr_31_0 := grstep_31_0
set_option maxRecDepth 16384 in
theorem gr_31_1_eq : addGapBin18.loopR g_30 31 1 gpref_31_1 g_30 = gr_31_1 := gap_loopR_step gr_31_0_eq grstep_31_1
set_option maxRecDepth 16384 in
theorem g_31_eq : runGapDp18 (bins18For 4) 31 745 = g_31 := runGapDp18_oneBin_of_loopR g_30_eq gnonempty_31 gactive_31 gsurv_31 gcoeffs_31 gr_31_1_eq gfin_31
set_option maxRecDepth 16384 in
theorem gr_32_0_eq : addGapBin18.loopR g_31 32 1 gpref_32_0 g_31 = gr_32_0 := grstep_32_0
set_option maxRecDepth 16384 in
theorem gr_32_1_eq : addGapBin18.loopR g_31 32 1 gpref_32_1 g_31 = gr_32_1 := gap_loopR_step gr_32_0_eq grstep_32_1
set_option maxRecDepth 16384 in
theorem g_32_eq : runGapDp18 (bins18For 4) 32 745 = g_32 := runGapDp18_oneBin_of_loopR g_31_eq gnonempty_32 gactive_32 gsurv_32 gcoeffs_32 gr_32_1_eq gfin_32
set_option maxRecDepth 16384 in
theorem gr_33_0_eq : addGapBin18.loopR g_32 33 1 gpref_33_0 g_32 = gr_33_0 := grstep_33_0
set_option maxRecDepth 16384 in
theorem gr_33_1_eq : addGapBin18.loopR g_32 33 1 gpref_33_1 g_32 = gr_33_1 := gap_loopR_step gr_33_0_eq grstep_33_1
set_option maxRecDepth 16384 in
theorem g_33_eq : runGapDp18 (bins18For 4) 33 745 = g_33 := runGapDp18_oneBin_of_loopR g_32_eq gnonempty_33 gactive_33 gsurv_33 gcoeffs_33 gr_33_1_eq gfin_33
set_option maxRecDepth 16384 in
theorem gr_34_0_eq : addGapBin18.loopR g_33 34 1 gpref_34_0 g_33 = gr_34_0 := grstep_34_0
set_option maxRecDepth 16384 in
theorem gr_34_1_eq : addGapBin18.loopR g_33 34 1 gpref_34_1 g_33 = gr_34_1 := gap_loopR_step gr_34_0_eq grstep_34_1
set_option maxRecDepth 16384 in
theorem g_34_eq : runGapDp18 (bins18For 4) 34 745 = g_34 := runGapDp18_oneBin_of_loopR g_33_eq gnonempty_34 gactive_34 gsurv_34 gcoeffs_34 gr_34_1_eq gfin_34
set_option maxRecDepth 16384 in
theorem gr_35_0_eq : addGapBin18.loopR g_34 35 1 gpref_35_0 g_34 = gr_35_0 := grstep_35_0
set_option maxRecDepth 16384 in
theorem gr_35_1_eq : addGapBin18.loopR g_34 35 1 gpref_35_1 g_34 = gr_35_1 := gap_loopR_step gr_35_0_eq grstep_35_1
set_option maxRecDepth 16384 in
theorem g_35_eq : runGapDp18 (bins18For 4) 35 745 = g_35 := runGapDp18_oneBin_of_loopR g_34_eq gnonempty_35 gactive_35 gsurv_35 gcoeffs_35 gr_35_1_eq gfin_35
set_option maxRecDepth 16384 in
theorem gr_36_0_eq : addGapBin18.loopR g_35 36 1 gpref_36_0 g_35 = gr_36_0 := grstep_36_0
set_option maxRecDepth 16384 in
theorem gr_36_1_eq : addGapBin18.loopR g_35 36 1 gpref_36_1 g_35 = gr_36_1 := gap_loopR_step gr_36_0_eq grstep_36_1
set_option maxRecDepth 16384 in
theorem g_36_eq : runGapDp18 (bins18For 4) 36 745 = g_36 := runGapDp18_oneBin_of_loopR g_35_eq gnonempty_36 gactive_36 gsurv_36 gcoeffs_36 gr_36_1_eq gfin_36
set_option maxRecDepth 16384 in
theorem gr_37_0_eq : addGapBin18.loopR g_36 37 1 gpref_37_0 g_36 = gr_37_0 := grstep_37_0
set_option maxRecDepth 16384 in
theorem gr_37_1_eq : addGapBin18.loopR g_36 37 1 gpref_37_1 g_36 = gr_37_1 := gap_loopR_step gr_37_0_eq grstep_37_1
set_option maxRecDepth 16384 in
theorem g_37_eq : runGapDp18 (bins18For 4) 37 745 = g_37 := runGapDp18_oneBin_of_loopR g_36_eq gnonempty_37 gactive_37 gsurv_37 gcoeffs_37 gr_37_1_eq gfin_37
set_option maxRecDepth 16384 in
theorem gr_38_0_eq : addGapBin18.loopR g_37 38 1 gpref_38_0 g_37 = gr_38_0 := grstep_38_0
set_option maxRecDepth 16384 in
theorem gr_38_1_eq : addGapBin18.loopR g_37 38 1 gpref_38_1 g_37 = gr_38_1 := gap_loopR_step gr_38_0_eq grstep_38_1
set_option maxRecDepth 16384 in
theorem g_38_eq : runGapDp18 (bins18For 4) 38 745 = g_38 := runGapDp18_oneBin_of_loopR g_37_eq gnonempty_38 gactive_38 gsurv_38 gcoeffs_38 gr_38_1_eq gfin_38
set_option maxRecDepth 16384 in
theorem gr_39_0_eq : addGapBin18.loopR g_38 39 1 gpref_39_0 g_38 = gr_39_0 := grstep_39_0
set_option maxRecDepth 16384 in
theorem gr_39_1_eq : addGapBin18.loopR g_38 39 1 gpref_39_1 g_38 = gr_39_1 := gap_loopR_step gr_39_0_eq grstep_39_1
set_option maxRecDepth 16384 in
theorem g_39_eq : runGapDp18 (bins18For 4) 39 745 = g_39 := runGapDp18_oneBin_of_loopR g_38_eq gnonempty_39 gactive_39 gsurv_39 gcoeffs_39 gr_39_1_eq gfin_39
set_option maxRecDepth 16384 in
theorem gr_40_0_eq : addGapBin18.loopR g_39 40 1 gpref_40_0 g_39 = gr_40_0 := grstep_40_0
set_option maxRecDepth 16384 in
theorem gr_40_1_eq : addGapBin18.loopR g_39 40 1 gpref_40_1 g_39 = gr_40_1 := gap_loopR_step gr_40_0_eq grstep_40_1
set_option maxRecDepth 16384 in
theorem g_40_eq : runGapDp18 (bins18For 4) 40 745 = g_40 := runGapDp18_oneBin_of_loopR g_39_eq gnonempty_40 gactive_40 gsurv_40 gcoeffs_40 gr_40_1_eq gfin_40
set_option maxRecDepth 16384 in
theorem gr_41_0_eq : addGapBin18.loopR g_40 41 1 gpref_41_0 g_40 = gr_41_0 := grstep_41_0
set_option maxRecDepth 16384 in
theorem gr_41_1_eq : addGapBin18.loopR g_40 41 1 gpref_41_1 g_40 = gr_41_1 := gap_loopR_step gr_41_0_eq grstep_41_1
set_option maxRecDepth 16384 in
theorem g_41_eq : runGapDp18 (bins18For 4) 41 745 = g_41 := runGapDp18_oneBin_of_loopR g_40_eq gnonempty_41 gactive_41 gsurv_41 gcoeffs_41 gr_41_1_eq gfin_41
set_option maxRecDepth 16384 in
theorem gr_42_0_eq : addGapBin18.loopR g_41 42 1 gpref_42_0 g_41 = gr_42_0 := grstep_42_0
set_option maxRecDepth 16384 in
theorem gr_42_1_eq : addGapBin18.loopR g_41 42 1 gpref_42_1 g_41 = gr_42_1 := gap_loopR_step gr_42_0_eq grstep_42_1
set_option maxRecDepth 16384 in
theorem g_42_eq : runGapDp18 (bins18For 4) 42 745 = g_42 := runGapDp18_oneBin_of_loopR g_41_eq gnonempty_42 gactive_42 gsurv_42 gcoeffs_42 gr_42_1_eq gfin_42
set_option maxRecDepth 16384 in
theorem gr_43_0_eq : addGapBin18.loopR g_42 43 1 gpref_43_0 g_42 = gr_43_0 := grstep_43_0
set_option maxRecDepth 16384 in
theorem gr_43_1_eq : addGapBin18.loopR g_42 43 1 gpref_43_1 g_42 = gr_43_1 := gap_loopR_step gr_43_0_eq grstep_43_1
set_option maxRecDepth 16384 in
theorem g_43_eq : runGapDp18 (bins18For 4) 43 745 = g_43 := runGapDp18_oneBin_of_loopR g_42_eq gnonempty_43 gactive_43 gsurv_43 gcoeffs_43 gr_43_1_eq gfin_43
set_option maxRecDepth 16384 in
theorem g_44_eq : runGapDp18 (bins18For 4) 44 745 = g_44 := runGapDp18_step (by decide) g_43_eq gstep_44
set_option maxRecDepth 16384 in
theorem g_45_eq : runGapDp18 (bins18For 4) 45 745 = g_45 := runGapDp18_step (by decide) g_44_eq gstep_45
set_option maxRecDepth 16384 in
theorem g_46_eq : runGapDp18 (bins18For 4) 46 745 = g_46 := runGapDp18_step (by decide) g_45_eq gstep_46
set_option maxRecDepth 16384 in
theorem g_47_eq : runGapDp18 (bins18For 4) 47 745 = g_47 := runGapDp18_step (by decide) g_46_eq gstep_47

end TrajT4
end BuchstabSwitchingK2.FiniteSlabs


namespace BuchstabSwitchingK2.FiniteSlabs
namespace TrajT4

set_option maxRecDepth 16384 in
theorem g_48_eq : runGapDp18 (bins18For 4) 48 745 = g_48 := runGapDp18_step (by decide) g_47_eq gstep_48
set_option maxRecDepth 16384 in
theorem g_49_eq : runGapDp18 (bins18For 4) 49 745 = g_49 := runGapDp18_step (by decide) g_48_eq gstep_49
set_option maxRecDepth 16384 in
theorem g_50_eq : runGapDp18 (bins18For 4) 50 745 = g_50 := runGapDp18_step (by decide) g_49_eq gstep_50
set_option maxRecDepth 16384 in
theorem g_51_eq : runGapDp18 (bins18For 4) 51 745 = g_51 := runGapDp18_step (by decide) g_50_eq gstep_51
set_option maxRecDepth 16384 in
theorem g_52_eq : runGapDp18 (bins18For 4) 52 745 = g_52 := runGapDp18_step (by decide) g_51_eq gstep_52
set_option maxRecDepth 16384 in
theorem g_53_eq : runGapDp18 (bins18For 4) 53 745 = g_53 := runGapDp18_step (by decide) g_52_eq gstep_53
set_option maxRecDepth 16384 in
theorem g_54_eq : runGapDp18 (bins18For 4) 54 745 = g_54 := runGapDp18_step (by decide) g_53_eq gstep_54
set_option maxRecDepth 16384 in
theorem g_55_eq : runGapDp18 (bins18For 4) 55 745 = g_55 := runGapDp18_step (by decide) g_54_eq gstep_55
set_option maxRecDepth 16384 in
theorem g_56_eq : runGapDp18 (bins18For 4) 56 745 = g_56 := runGapDp18_step (by decide) g_55_eq gstep_56
set_option maxRecDepth 16384 in
theorem g_57_eq : runGapDp18 (bins18For 4) 57 745 = g_57 := runGapDp18_step (by decide) g_56_eq gstep_57
set_option maxRecDepth 16384 in
theorem g_58_eq : runGapDp18 (bins18For 4) 58 745 = g_58 := runGapDp18_step (by decide) g_57_eq gstep_58
set_option maxRecDepth 16384 in
theorem g_59_eq : runGapDp18 (bins18For 4) 59 745 = g_59 := runGapDp18_step (by decide) g_58_eq gstep_59
set_option maxRecDepth 16384 in
theorem g_60_eq : runGapDp18 (bins18For 4) 60 745 = g_60 := runGapDp18_step (by decide) g_59_eq gstep_60
set_option maxRecDepth 16384 in
theorem g_61_eq : runGapDp18 (bins18For 4) 61 745 = g_61 := runGapDp18_step (by decide) g_60_eq gstep_61
set_option maxRecDepth 16384 in
theorem g_62_eq : runGapDp18 (bins18For 4) 62 745 = g_62 := runGapDp18_step (by decide) g_61_eq gstep_62
set_option maxRecDepth 16384 in
theorem g_63_eq : runGapDp18 (bins18For 4) 63 745 = g_63 := runGapDp18_step (by decide) g_62_eq gstep_63
set_option maxRecDepth 16384 in
theorem g_64_eq : runGapDp18 (bins18For 4) 64 745 = g_64 := runGapDp18_step (by decide) g_63_eq gstep_64
set_option maxRecDepth 16384 in
theorem g_65_eq : runGapDp18 (bins18For 4) 65 745 = g_65 := runGapDp18_step (by decide) g_64_eq gstep_65
set_option maxRecDepth 16384 in
theorem g_66_eq : runGapDp18 (bins18For 4) 66 745 = g_66 := runGapDp18_step (by decide) g_65_eq gstep_66
set_option maxRecDepth 16384 in
theorem g_67_eq : runGapDp18 (bins18For 4) 67 745 = g_67 := runGapDp18_step (by decide) g_66_eq gstep_67
set_option maxRecDepth 16384 in
theorem g_68_eq : runGapDp18 (bins18For 4) 68 745 = g_68 := runGapDp18_step (by decide) g_67_eq gstep_68
set_option maxRecDepth 16384 in
theorem g_69_eq : runGapDp18 (bins18For 4) 69 745 = g_69 := runGapDp18_step (by decide) g_68_eq gstep_69
set_option maxRecDepth 16384 in
theorem g_70_eq : runGapDp18 (bins18For 4) 70 745 = g_70 := runGapDp18_step (by decide) g_69_eq gstep_70
set_option maxRecDepth 16384 in
theorem g_71_eq : runGapDp18 (bins18For 4) 71 745 = g_71 := runGapDp18_step (by decide) g_70_eq gstep_71
set_option maxRecDepth 16384 in
theorem g_72_eq : runGapDp18 (bins18For 4) 72 745 = g_72 := runGapDp18_step (by decide) g_71_eq gstep_72
set_option maxRecDepth 16384 in
theorem g_74_eq : runGapDp18 (bins18For 4) 74 745 = g_74 := runGapDp18_step (by decide) g_72_eq gstep_74
set_option maxRecDepth 16384 in
theorem g_76_eq : runGapDp18 (bins18For 4) 76 745 = g_76 := runGapDp18_step (by decide) g_74_eq gstep_76
set_option maxRecDepth 16384 in
theorem g_78_eq : runGapDp18 (bins18For 4) 78 745 = g_78 := runGapDp18_step (by decide) g_76_eq gstep_78
set_option maxRecDepth 16384 in
theorem g_80_eq : runGapDp18 (bins18For 4) 80 745 = g_80 := runGapDp18_step (by decide) g_78_eq gstep_80
set_option maxRecDepth 16384 in
theorem g_82_eq : runGapDp18 (bins18For 4) 82 745 = g_82 := runGapDp18_step (by decide) g_80_eq gstep_82
set_option maxRecDepth 16384 in
theorem g_84_eq : runGapDp18 (bins18For 4) 84 745 = g_84 := runGapDp18_step (by decide) g_82_eq gstep_84
set_option maxRecDepth 16384 in
theorem g_86_eq : runGapDp18 (bins18For 4) 86 745 = g_86 := runGapDp18_step (by decide) g_84_eq gstep_86
set_option maxRecDepth 16384 in
theorem g_87_eq : runGapDp18 (bins18For 4) 87 745 = g_87 := runGapDp18_step (by decide) g_86_eq gstep_87
set_option maxRecDepth 16384 in
theorem g_88_eq : runGapDp18 (bins18For 4) 88 745 = g_88 := runGapDp18_step (by decide) g_87_eq gstep_88
set_option maxRecDepth 16384 in
theorem g_89_eq : runGapDp18 (bins18For 4) 89 745 = g_89 := runGapDp18_step (by decide) g_88_eq gstep_89
set_option maxRecDepth 16384 in
theorem g_90_eq : runGapDp18 (bins18For 4) 90 745 = g_90 := runGapDp18_step (by decide) g_89_eq gstep_90
set_option maxRecDepth 16384 in
theorem g_91_eq : runGapDp18 (bins18For 4) 91 745 = g_91 := runGapDp18_step (by decide) g_90_eq gstep_91
set_option maxRecDepth 16384 in
theorem g_92_eq : runGapDp18 (bins18For 4) 92 745 = g_92 := runGapDp18_step (by decide) g_91_eq gstep_92
set_option maxRecDepth 16384 in
theorem g_93_eq : runGapDp18 (bins18For 4) 93 745 = g_93 := runGapDp18_step (by decide) g_92_eq gstep_93
set_option maxRecDepth 16384 in
theorem g_94_eq : runGapDp18 (bins18For 4) 94 745 = g_94 := runGapDp18_step (by decide) g_93_eq gstep_94
set_option maxRecDepth 16384 in
theorem g_95_eq : runGapDp18 (bins18For 4) 95 745 = g_95 := runGapDp18_step (by decide) g_94_eq gstep_95
set_option maxRecDepth 16384 in
theorem g_96_eq : runGapDp18 (bins18For 4) 96 745 = g_96 := runGapDp18_step (by decide) g_95_eq gstep_96
set_option maxRecDepth 16384 in
theorem g_97_eq : runGapDp18 (bins18For 4) 97 745 = g_97 := runGapDp18_step (by decide) g_96_eq gstep_97
set_option maxRecDepth 16384 in
theorem g_98_eq : runGapDp18 (bins18For 4) 98 745 = g_98 := runGapDp18_step (by decide) g_97_eq gstep_98
set_option maxRecDepth 16384 in
theorem g_99_eq : runGapDp18 (bins18For 4) 99 745 = g_99 := runGapDp18_step (by decide) g_98_eq gstep_99
set_option maxRecDepth 16384 in
theorem g_100_eq : runGapDp18 (bins18For 4) 100 745 = g_100 := runGapDp18_step (by decide) g_99_eq gstep_100
set_option maxRecDepth 16384 in
theorem g_101_eq : runGapDp18 (bins18For 4) 101 745 = g_101 := runGapDp18_step (by decide) g_100_eq gstep_101
set_option maxRecDepth 16384 in
theorem g_102_eq : runGapDp18 (bins18For 4) 102 745 = g_102 := runGapDp18_step (by decide) g_101_eq gstep_102
set_option maxRecDepth 16384 in
theorem g_103_eq : runGapDp18 (bins18For 4) 103 745 = g_103 := runGapDp18_step (by decide) g_102_eq gstep_103
set_option maxRecDepth 16384 in
theorem g_104_eq : runGapDp18 (bins18For 4) 104 745 = g_104 := runGapDp18_step (by decide) g_103_eq gstep_104
set_option maxRecDepth 16384 in
theorem g_105_eq : runGapDp18 (bins18For 4) 105 745 = g_105 := runGapDp18_step (by decide) g_104_eq gstep_105
set_option maxRecDepth 16384 in
theorem g_106_eq : runGapDp18 (bins18For 4) 106 745 = g_106 := runGapDp18_step (by decide) g_105_eq gstep_106
set_option maxRecDepth 16384 in
theorem g_107_eq : runGapDp18 (bins18For 4) 107 745 = g_107 := runGapDp18_step (by decide) g_106_eq gstep_107
set_option maxRecDepth 16384 in
theorem g_108_eq : runGapDp18 (bins18For 4) 108 745 = g_108 := runGapDp18_step (by decide) g_107_eq gstep_108
set_option maxRecDepth 16384 in
theorem g_109_eq : runGapDp18 (bins18For 4) 109 745 = g_109 := runGapDp18_step (by decide) g_108_eq gstep_109

end TrajT4
end BuchstabSwitchingK2.FiniteSlabs


namespace BuchstabSwitchingK2.FiniteSlabs
namespace TrajT4

set_option maxRecDepth 16384 in
theorem g_110_eq : runGapDp18 (bins18For 4) 110 745 = g_110 := runGapDp18_step (by decide) g_109_eq gstep_110
set_option maxRecDepth 16384 in
theorem g_111_eq : runGapDp18 (bins18For 4) 111 745 = g_111 := runGapDp18_step (by decide) g_110_eq gstep_111
set_option maxRecDepth 16384 in
theorem g_112_eq : runGapDp18 (bins18For 4) 112 745 = g_112 := runGapDp18_step (by decide) g_111_eq gstep_112
set_option maxRecDepth 16384 in
theorem g_113_eq : runGapDp18 (bins18For 4) 113 745 = g_113 := runGapDp18_step (by decide) g_112_eq gstep_113
set_option maxRecDepth 16384 in
theorem g_114_eq : runGapDp18 (bins18For 4) 114 745 = g_114 := runGapDp18_step (by decide) g_113_eq gstep_114
set_option maxRecDepth 16384 in
theorem g_115_eq : runGapDp18 (bins18For 4) 115 745 = g_115 := runGapDp18_step (by decide) g_114_eq gstep_115
set_option maxRecDepth 16384 in
theorem g_116_eq : runGapDp18 (bins18For 4) 116 745 = g_116 := runGapDp18_step (by decide) g_115_eq gstep_116
set_option maxRecDepth 16384 in
theorem g_117_eq : runGapDp18 (bins18For 4) 117 745 = g_117 := runGapDp18_step (by decide) g_116_eq gstep_117
set_option maxRecDepth 16384 in
theorem g_118_eq : runGapDp18 (bins18For 4) 118 745 = g_118 := runGapDp18_step (by decide) g_117_eq gstep_118
set_option maxRecDepth 16384 in
theorem g_119_eq : runGapDp18 (bins18For 4) 119 745 = g_119 := runGapDp18_step (by decide) g_118_eq gstep_119
set_option maxRecDepth 16384 in
theorem g_120_eq : runGapDp18 (bins18For 4) 120 745 = g_120 := runGapDp18_step (by decide) g_119_eq gstep_120
set_option maxRecDepth 16384 in
theorem g_122_eq : runGapDp18 (bins18For 4) 122 745 = g_122 := runGapDp18_step (by decide) g_120_eq gstep_122
set_option maxRecDepth 16384 in
theorem g_124_eq : runGapDp18 (bins18For 4) 124 745 = g_124 := runGapDp18_step (by decide) g_122_eq gstep_124
set_option maxRecDepth 16384 in
theorem g_126_eq : runGapDp18 (bins18For 4) 126 745 = g_126 := runGapDp18_step (by decide) g_124_eq gstep_126
set_option maxRecDepth 16384 in
theorem g_128_eq : runGapDp18 (bins18For 4) 128 745 = g_128 := runGapDp18_step (by decide) g_126_eq gstep_128
set_option maxRecDepth 16384 in
theorem g_130_eq : runGapDp18 (bins18For 4) 130 745 = g_130 := runGapDp18_step (by decide) g_128_eq gstep_130
set_option maxRecDepth 16384 in
theorem g_132_eq : runGapDp18 (bins18For 4) 132 745 = g_132 := runGapDp18_step (by decide) g_130_eq gstep_132

end TrajT4
end BuchstabSwitchingK2.FiniteSlabs
