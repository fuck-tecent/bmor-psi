import Conjectures.EmberEdisonNumberTheory.BuchstabK2FineOrdinaryDpFast.BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.LoopRSplit
import Conjectures.EmberEdisonNumberTheory.BuchstabK2FineOrdinaryDpFast.BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.StepHelpers
import Conjectures.EmberEdisonNumberTheory.BuchstabK2OrdSegT8LGData006.Archive
import Conjectures.EmberEdisonNumberTheory.BuchstabK2OrdSegT8LGSteps001.Archive
import Conjectures.EmberEdisonNumberTheory.BuchstabK2OrdSegT8LGSteps002.Archive
import Conjectures.EmberEdisonNumberTheory.BuchstabK2OrdSegT8LGSteps003.Archive
import Conjectures.EmberEdisonNumberTheory.BuchstabK2OrdSegT8LGSteps004.Archive
import Conjectures.EmberEdisonNumberTheory.BuchstabK2OrdSegT8LGSteps005.Archive


namespace BuchstabSwitchingK2.FiniteSlabs
namespace TrajT8L

set_option maxRecDepth 16384 in
theorem g_0_eq : runGapDp18 (bins18For 8) 0 982 = g_0 := rfl

set_option maxRecDepth 16384 in
theorem g_22_eq : runGapDp18 (bins18For 8) 22 982 = g_22 := runGapDp18_step (by decide) g_0_eq gstep_22
set_option maxRecDepth 16384 in
theorem g_28_eq : runGapDp18 (bins18For 8) 28 982 = g_28 := runGapDp18_step (by decide) g_22_eq gstep_28
set_option maxRecDepth 16384 in
theorem g_32_eq : runGapDp18 (bins18For 8) 32 982 = g_32 := runGapDp18_step (by decide) g_28_eq gstep_32
set_option maxRecDepth 16384 in
theorem g_34_eq : runGapDp18 (bins18For 8) 34 982 = g_34 := runGapDp18_step (by decide) g_32_eq gstep_34
set_option maxRecDepth 16384 in
theorem g_36_eq : runGapDp18 (bins18For 8) 36 982 = g_36 := runGapDp18_step (by decide) g_34_eq gstep_36
set_option maxRecDepth 16384 in
theorem g_37_eq : runGapDp18 (bins18For 8) 37 982 = g_37 := runGapDp18_step (by decide) g_36_eq gstep_37
set_option maxRecDepth 16384 in
theorem g_39_eq : runGapDp18 (bins18For 8) 39 982 = g_39 := runGapDp18_step (by decide) g_37_eq gstep_39
set_option maxRecDepth 16384 in
theorem g_40_eq : runGapDp18 (bins18For 8) 40 982 = g_40 := runGapDp18_step (by decide) g_39_eq gstep_40
set_option maxRecDepth 16384 in
theorem g_41_eq : runGapDp18 (bins18For 8) 41 982 = g_41 := runGapDp18_step (by decide) g_40_eq gstep_41
set_option maxRecDepth 16384 in
theorem g_42_eq : runGapDp18 (bins18For 8) 42 982 = g_42 := runGapDp18_step (by decide) g_41_eq gstep_42
set_option maxRecDepth 16384 in
theorem g_43_eq : runGapDp18 (bins18For 8) 43 982 = g_43 := runGapDp18_step (by decide) g_42_eq gstep_43
set_option maxRecDepth 16384 in
theorem g_44_eq : runGapDp18 (bins18For 8) 44 982 = g_44 := runGapDp18_step (by decide) g_43_eq gstep_44
set_option maxRecDepth 16384 in
theorem g_45_eq : runGapDp18 (bins18For 8) 45 982 = g_45 := runGapDp18_step (by decide) g_44_eq gstep_45
set_option maxRecDepth 16384 in
theorem g_46_eq : runGapDp18 (bins18For 8) 46 982 = g_46 := runGapDp18_step (by decide) g_45_eq gstep_46
set_option maxRecDepth 16384 in
theorem g_47_eq : runGapDp18 (bins18For 8) 47 982 = g_47 := runGapDp18_step (by decide) g_46_eq gstep_47
set_option maxRecDepth 16384 in
theorem gr_48_0_eq : addGapBin18.loopR g_47 48 1 gpref_48_0 g_47 = gr_48_0 := grstep_48_0
set_option maxRecDepth 16384 in
theorem gr_48_1_eq : addGapBin18.loopR g_47 48 1 gpref_48_1 g_47 = gr_48_1 := gap_loopR_step gr_48_0_eq grstep_48_1
set_option maxRecDepth 16384 in
theorem g_48_eq : runGapDp18 (bins18For 8) 48 982 = g_48 := runGapDp18_oneBin_of_loopR g_47_eq gnonempty_48 gactive_48 gsurv_48 gcoeffs_48 gr_48_1_eq gfin_48
set_option maxRecDepth 16384 in
theorem gr_49_0_eq : addGapBin18.loopR g_48 49 1 gpref_49_0 g_48 = gr_49_0 := grstep_49_0
set_option maxRecDepth 16384 in
theorem gr_49_1_eq : addGapBin18.loopR g_48 49 1 gpref_49_1 g_48 = gr_49_1 := gap_loopR_step gr_49_0_eq grstep_49_1
set_option maxRecDepth 16384 in
theorem g_49_eq : runGapDp18 (bins18For 8) 49 982 = g_49 := runGapDp18_oneBin_of_loopR g_48_eq gnonempty_49 gactive_49 gsurv_49 gcoeffs_49 gr_49_1_eq gfin_49
set_option maxRecDepth 16384 in
theorem gr_50_0_eq : addGapBin18.loopR g_49 50 1 gpref_50_0 g_49 = gr_50_0 := grstep_50_0
set_option maxRecDepth 16384 in
theorem gr_50_1_eq : addGapBin18.loopR g_49 50 1 gpref_50_1 g_49 = gr_50_1 := gap_loopR_step gr_50_0_eq grstep_50_1
set_option maxRecDepth 16384 in
theorem g_50_eq : runGapDp18 (bins18For 8) 50 982 = g_50 := runGapDp18_oneBin_of_loopR g_49_eq gnonempty_50 gactive_50 gsurv_50 gcoeffs_50 gr_50_1_eq gfin_50
set_option maxRecDepth 16384 in
theorem gr_51_0_eq : addGapBin18.loopR g_50 51 1 gpref_51_0 g_50 = gr_51_0 := grstep_51_0
set_option maxRecDepth 16384 in
theorem gr_51_1_eq : addGapBin18.loopR g_50 51 1 gpref_51_1 g_50 = gr_51_1 := gap_loopR_step gr_51_0_eq grstep_51_1
set_option maxRecDepth 16384 in
theorem g_51_eq : runGapDp18 (bins18For 8) 51 982 = g_51 := runGapDp18_oneBin_of_loopR g_50_eq gnonempty_51 gactive_51 gsurv_51 gcoeffs_51 gr_51_1_eq gfin_51
set_option maxRecDepth 16384 in
theorem gr_52_0_eq : addGapBin18.loopR g_51 52 1 gpref_52_0 g_51 = gr_52_0 := grstep_52_0
set_option maxRecDepth 16384 in
theorem gr_52_1_eq : addGapBin18.loopR g_51 52 1 gpref_52_1 g_51 = gr_52_1 := gap_loopR_step gr_52_0_eq grstep_52_1
set_option maxRecDepth 16384 in
theorem g_52_eq : runGapDp18 (bins18For 8) 52 982 = g_52 := runGapDp18_oneBin_of_loopR g_51_eq gnonempty_52 gactive_52 gsurv_52 gcoeffs_52 gr_52_1_eq gfin_52
set_option maxRecDepth 16384 in
theorem gr_53_0_eq : addGapBin18.loopR g_52 53 1 gpref_53_0 g_52 = gr_53_0 := grstep_53_0
set_option maxRecDepth 16384 in
theorem gr_53_1_eq : addGapBin18.loopR g_52 53 1 gpref_53_1 g_52 = gr_53_1 := gap_loopR_step gr_53_0_eq grstep_53_1
set_option maxRecDepth 16384 in
theorem g_53_eq : runGapDp18 (bins18For 8) 53 982 = g_53 := runGapDp18_oneBin_of_loopR g_52_eq gnonempty_53 gactive_53 gsurv_53 gcoeffs_53 gr_53_1_eq gfin_53
set_option maxRecDepth 16384 in
theorem gr_54_0_eq : addGapBin18.loopR g_53 54 1 gpref_54_0 g_53 = gr_54_0 := grstep_54_0
set_option maxRecDepth 16384 in
theorem gr_54_1_eq : addGapBin18.loopR g_53 54 1 gpref_54_1 g_53 = gr_54_1 := gap_loopR_step gr_54_0_eq grstep_54_1
set_option maxRecDepth 16384 in
theorem g_54_eq : runGapDp18 (bins18For 8) 54 982 = g_54 := runGapDp18_oneBin_of_loopR g_53_eq gnonempty_54 gactive_54 gsurv_54 gcoeffs_54 gr_54_1_eq gfin_54
set_option maxRecDepth 16384 in
theorem gr_55_0_eq : addGapBin18.loopR g_54 55 1 gpref_55_0 g_54 = gr_55_0 := grstep_55_0
set_option maxRecDepth 16384 in
theorem gr_55_1_eq : addGapBin18.loopR g_54 55 1 gpref_55_1 g_54 = gr_55_1 := gap_loopR_step gr_55_0_eq grstep_55_1
set_option maxRecDepth 16384 in
theorem g_55_eq : runGapDp18 (bins18For 8) 55 982 = g_55 := runGapDp18_oneBin_of_loopR g_54_eq gnonempty_55 gactive_55 gsurv_55 gcoeffs_55 gr_55_1_eq gfin_55
set_option maxRecDepth 16384 in
theorem gr_56_0_eq : addGapBin18.loopR g_55 56 1 gpref_56_0 g_55 = gr_56_0 := grstep_56_0
set_option maxRecDepth 16384 in
theorem gr_56_1_eq : addGapBin18.loopR g_55 56 1 gpref_56_1 g_55 = gr_56_1 := gap_loopR_step gr_56_0_eq grstep_56_1
set_option maxRecDepth 16384 in
theorem g_56_eq : runGapDp18 (bins18For 8) 56 982 = g_56 := runGapDp18_oneBin_of_loopR g_55_eq gnonempty_56 gactive_56 gsurv_56 gcoeffs_56 gr_56_1_eq gfin_56
set_option maxRecDepth 16384 in
theorem gr_57_0_eq : addGapBin18.loopR g_56 57 1 gpref_57_0 g_56 = gr_57_0 := grstep_57_0
set_option maxRecDepth 16384 in
theorem gr_57_1_eq : addGapBin18.loopR g_56 57 1 gpref_57_1 g_56 = gr_57_1 := gap_loopR_step gr_57_0_eq grstep_57_1
set_option maxRecDepth 16384 in
theorem g_57_eq : runGapDp18 (bins18For 8) 57 982 = g_57 := runGapDp18_oneBin_of_loopR g_56_eq gnonempty_57 gactive_57 gsurv_57 gcoeffs_57 gr_57_1_eq gfin_57
set_option maxRecDepth 16384 in
theorem gr_58_0_eq : addGapBin18.loopR g_57 58 1 gpref_58_0 g_57 = gr_58_0 := grstep_58_0
set_option maxRecDepth 16384 in
theorem gr_58_1_eq : addGapBin18.loopR g_57 58 1 gpref_58_1 g_57 = gr_58_1 := gap_loopR_step gr_58_0_eq grstep_58_1
set_option maxRecDepth 16384 in
theorem g_58_eq : runGapDp18 (bins18For 8) 58 982 = g_58 := runGapDp18_oneBin_of_loopR g_57_eq gnonempty_58 gactive_58 gsurv_58 gcoeffs_58 gr_58_1_eq gfin_58
set_option maxRecDepth 16384 in
theorem gr_59_0_eq : addGapBin18.loopR g_58 59 1 gpref_59_0 g_58 = gr_59_0 := grstep_59_0
set_option maxRecDepth 16384 in
theorem gr_59_1_eq : addGapBin18.loopR g_58 59 1 gpref_59_1 g_58 = gr_59_1 := gap_loopR_step gr_59_0_eq grstep_59_1
set_option maxRecDepth 16384 in
theorem g_59_eq : runGapDp18 (bins18For 8) 59 982 = g_59 := runGapDp18_oneBin_of_loopR g_58_eq gnonempty_59 gactive_59 gsurv_59 gcoeffs_59 gr_59_1_eq gfin_59
set_option maxRecDepth 16384 in
theorem gr_60_0_eq : addGapBin18.loopR g_59 60 1 gpref_60_0 g_59 = gr_60_0 := grstep_60_0
set_option maxRecDepth 16384 in
theorem gr_60_1_eq : addGapBin18.loopR g_59 60 1 gpref_60_1 g_59 = gr_60_1 := gap_loopR_step gr_60_0_eq grstep_60_1
set_option maxRecDepth 16384 in
theorem g_60_eq : runGapDp18 (bins18For 8) 60 982 = g_60 := runGapDp18_oneBin_of_loopR g_59_eq gnonempty_60 gactive_60 gsurv_60 gcoeffs_60 gr_60_1_eq gfin_60
set_option maxRecDepth 16384 in
theorem gr_61_0_eq : addGapBin18.loopR g_60 61 1 gpref_61_0 g_60 = gr_61_0 := grstep_61_0
set_option maxRecDepth 16384 in
theorem gr_61_1_eq : addGapBin18.loopR g_60 61 1 gpref_61_1 g_60 = gr_61_1 := gap_loopR_step gr_61_0_eq grstep_61_1
set_option maxRecDepth 16384 in
theorem g_61_eq : runGapDp18 (bins18For 8) 61 982 = g_61 := runGapDp18_oneBin_of_loopR g_60_eq gnonempty_61 gactive_61 gsurv_61 gcoeffs_61 gr_61_1_eq gfin_61
set_option maxRecDepth 16384 in
theorem gr_62_0_eq : addGapBin18.loopR g_61 62 1 gpref_62_0 g_61 = gr_62_0 := grstep_62_0
set_option maxRecDepth 16384 in
theorem gr_62_1_eq : addGapBin18.loopR g_61 62 1 gpref_62_1 g_61 = gr_62_1 := gap_loopR_step gr_62_0_eq grstep_62_1
set_option maxRecDepth 16384 in
theorem g_62_eq : runGapDp18 (bins18For 8) 62 982 = g_62 := runGapDp18_oneBin_of_loopR g_61_eq gnonempty_62 gactive_62 gsurv_62 gcoeffs_62 gr_62_1_eq gfin_62
set_option maxRecDepth 16384 in
theorem gr_63_0_eq : addGapBin18.loopR g_62 63 1 gpref_63_0 g_62 = gr_63_0 := grstep_63_0
set_option maxRecDepth 16384 in
theorem gr_63_1_eq : addGapBin18.loopR g_62 63 1 gpref_63_1 g_62 = gr_63_1 := gap_loopR_step gr_63_0_eq grstep_63_1
set_option maxRecDepth 16384 in
theorem g_63_eq : runGapDp18 (bins18For 8) 63 982 = g_63 := runGapDp18_oneBin_of_loopR g_62_eq gnonempty_63 gactive_63 gsurv_63 gcoeffs_63 gr_63_1_eq gfin_63
set_option maxRecDepth 16384 in
theorem gr_64_0_eq : addGapBin18.loopR g_63 64 1 gpref_64_0 g_63 = gr_64_0 := grstep_64_0
set_option maxRecDepth 16384 in
theorem gr_64_1_eq : addGapBin18.loopR g_63 64 1 gpref_64_1 g_63 = gr_64_1 := gap_loopR_step gr_64_0_eq grstep_64_1
set_option maxRecDepth 16384 in
theorem g_64_eq : runGapDp18 (bins18For 8) 64 982 = g_64 := runGapDp18_oneBin_of_loopR g_63_eq gnonempty_64 gactive_64 gsurv_64 gcoeffs_64 gr_64_1_eq gfin_64
set_option maxRecDepth 16384 in
theorem gr_65_0_eq : addGapBin18.loopR g_64 65 1 gpref_65_0 g_64 = gr_65_0 := grstep_65_0
set_option maxRecDepth 16384 in
theorem gr_65_1_eq : addGapBin18.loopR g_64 65 1 gpref_65_1 g_64 = gr_65_1 := gap_loopR_step gr_65_0_eq grstep_65_1
set_option maxRecDepth 16384 in
theorem g_65_eq : runGapDp18 (bins18For 8) 65 982 = g_65 := runGapDp18_oneBin_of_loopR g_64_eq gnonempty_65 gactive_65 gsurv_65 gcoeffs_65 gr_65_1_eq gfin_65
set_option maxRecDepth 16384 in
theorem gr_66_0_eq : addGapBin18.loopR g_65 66 1 gpref_66_0 g_65 = gr_66_0 := grstep_66_0
set_option maxRecDepth 16384 in
theorem gr_66_1_eq : addGapBin18.loopR g_65 66 1 gpref_66_1 g_65 = gr_66_1 := gap_loopR_step gr_66_0_eq grstep_66_1
set_option maxRecDepth 16384 in
theorem g_66_eq : runGapDp18 (bins18For 8) 66 982 = g_66 := runGapDp18_oneBin_of_loopR g_65_eq gnonempty_66 gactive_66 gsurv_66 gcoeffs_66 gr_66_1_eq gfin_66
set_option maxRecDepth 16384 in
theorem gr_67_0_eq : addGapBin18.loopR g_66 67 1 gpref_67_0 g_66 = gr_67_0 := grstep_67_0
set_option maxRecDepth 16384 in
theorem gr_67_1_eq : addGapBin18.loopR g_66 67 1 gpref_67_1 g_66 = gr_67_1 := gap_loopR_step gr_67_0_eq grstep_67_1
set_option maxRecDepth 16384 in
theorem g_67_eq : runGapDp18 (bins18For 8) 67 982 = g_67 := runGapDp18_oneBin_of_loopR g_66_eq gnonempty_67 gactive_67 gsurv_67 gcoeffs_67 gr_67_1_eq gfin_67

end TrajT8L
end BuchstabSwitchingK2.FiniteSlabs


namespace BuchstabSwitchingK2.FiniteSlabs
namespace TrajT8L

set_option maxRecDepth 16384 in
theorem gr_68_0_eq : addGapBin18.loopR g_67 68 1 gpref_68_0 g_67 = gr_68_0 := grstep_68_0
set_option maxRecDepth 16384 in
theorem gr_68_1_eq : addGapBin18.loopR g_67 68 1 gpref_68_1 g_67 = gr_68_1 := gap_loopR_step gr_68_0_eq grstep_68_1
set_option maxRecDepth 16384 in
theorem g_68_eq : runGapDp18 (bins18For 8) 68 982 = g_68 := runGapDp18_oneBin_of_loopR g_67_eq gnonempty_68 gactive_68 gsurv_68 gcoeffs_68 gr_68_1_eq gfin_68
set_option maxRecDepth 16384 in
theorem gr_69_0_eq : addGapBin18.loopR g_68 69 1 gpref_69_0 g_68 = gr_69_0 := grstep_69_0
set_option maxRecDepth 16384 in
theorem gr_69_1_eq : addGapBin18.loopR g_68 69 1 gpref_69_1 g_68 = gr_69_1 := gap_loopR_step gr_69_0_eq grstep_69_1
set_option maxRecDepth 16384 in
theorem g_69_eq : runGapDp18 (bins18For 8) 69 982 = g_69 := runGapDp18_oneBin_of_loopR g_68_eq gnonempty_69 gactive_69 gsurv_69 gcoeffs_69 gr_69_1_eq gfin_69
set_option maxRecDepth 16384 in
theorem gr_70_0_eq : addGapBin18.loopR g_69 70 1 gpref_70_0 g_69 = gr_70_0 := grstep_70_0
set_option maxRecDepth 16384 in
theorem gr_70_1_eq : addGapBin18.loopR g_69 70 1 gpref_70_1 g_69 = gr_70_1 := gap_loopR_step gr_70_0_eq grstep_70_1
set_option maxRecDepth 16384 in
theorem g_70_eq : runGapDp18 (bins18For 8) 70 982 = g_70 := runGapDp18_oneBin_of_loopR g_69_eq gnonempty_70 gactive_70 gsurv_70 gcoeffs_70 gr_70_1_eq gfin_70
set_option maxRecDepth 16384 in
theorem gr_71_0_eq : addGapBin18.loopR g_70 71 1 gpref_71_0 g_70 = gr_71_0 := grstep_71_0
set_option maxRecDepth 16384 in
theorem gr_71_1_eq : addGapBin18.loopR g_70 71 1 gpref_71_1 g_70 = gr_71_1 := gap_loopR_step gr_71_0_eq grstep_71_1
set_option maxRecDepth 16384 in
theorem g_71_eq : runGapDp18 (bins18For 8) 71 982 = g_71 := runGapDp18_oneBin_of_loopR g_70_eq gnonempty_71 gactive_71 gsurv_71 gcoeffs_71 gr_71_1_eq gfin_71
set_option maxRecDepth 16384 in
theorem g_72_eq : runGapDp18 (bins18For 8) 72 982 = g_72 := runGapDp18_step (by decide) g_71_eq gstep_72
set_option maxRecDepth 16384 in
theorem g_73_eq : runGapDp18 (bins18For 8) 73 982 = g_73 := runGapDp18_step (by decide) g_72_eq gstep_73
set_option maxRecDepth 16384 in
theorem g_74_eq : runGapDp18 (bins18For 8) 74 982 = g_74 := runGapDp18_step (by decide) g_73_eq gstep_74
set_option maxRecDepth 16384 in
theorem g_75_eq : runGapDp18 (bins18For 8) 75 982 = g_75 := runGapDp18_step (by decide) g_74_eq gstep_75
set_option maxRecDepth 16384 in
theorem g_76_eq : runGapDp18 (bins18For 8) 76 982 = g_76 := runGapDp18_step (by decide) g_75_eq gstep_76
set_option maxRecDepth 16384 in
theorem g_77_eq : runGapDp18 (bins18For 8) 77 982 = g_77 := runGapDp18_step (by decide) g_76_eq gstep_77
set_option maxRecDepth 16384 in
theorem g_78_eq : runGapDp18 (bins18For 8) 78 982 = g_78 := runGapDp18_step (by decide) g_77_eq gstep_78
set_option maxRecDepth 16384 in
theorem g_79_eq : runGapDp18 (bins18For 8) 79 982 = g_79 := runGapDp18_step (by decide) g_78_eq gstep_79
set_option maxRecDepth 16384 in
theorem g_80_eq : runGapDp18 (bins18For 8) 80 982 = g_80 := runGapDp18_step (by decide) g_79_eq gstep_80
set_option maxRecDepth 16384 in
theorem g_81_eq : runGapDp18 (bins18For 8) 81 982 = g_81 := runGapDp18_step (by decide) g_80_eq gstep_81
set_option maxRecDepth 16384 in
theorem g_82_eq : runGapDp18 (bins18For 8) 82 982 = g_82 := runGapDp18_step (by decide) g_81_eq gstep_82
set_option maxRecDepth 16384 in
theorem g_83_eq : runGapDp18 (bins18For 8) 83 982 = g_83 := runGapDp18_step (by decide) g_82_eq gstep_83
set_option maxRecDepth 16384 in
theorem g_84_eq : runGapDp18 (bins18For 8) 84 982 = g_84 := runGapDp18_step (by decide) g_83_eq gstep_84
set_option maxRecDepth 16384 in
theorem g_85_eq : runGapDp18 (bins18For 8) 85 982 = g_85 := runGapDp18_step (by decide) g_84_eq gstep_85
set_option maxRecDepth 16384 in
theorem g_86_eq : runGapDp18 (bins18For 8) 86 982 = g_86 := runGapDp18_step (by decide) g_85_eq gstep_86
set_option maxRecDepth 16384 in
theorem g_87_eq : runGapDp18 (bins18For 8) 87 982 = g_87 := runGapDp18_step (by decide) g_86_eq gstep_87
set_option maxRecDepth 16384 in
theorem g_88_eq : runGapDp18 (bins18For 8) 88 982 = g_88 := runGapDp18_step (by decide) g_87_eq gstep_88
set_option maxRecDepth 16384 in
theorem g_89_eq : runGapDp18 (bins18For 8) 89 982 = g_89 := runGapDp18_step (by decide) g_88_eq gstep_89
set_option maxRecDepth 16384 in
theorem g_90_eq : runGapDp18 (bins18For 8) 90 982 = g_90 := runGapDp18_step (by decide) g_89_eq gstep_90
set_option maxRecDepth 16384 in
theorem g_91_eq : runGapDp18 (bins18For 8) 91 982 = g_91 := runGapDp18_step (by decide) g_90_eq gstep_91
set_option maxRecDepth 16384 in
theorem g_92_eq : runGapDp18 (bins18For 8) 92 982 = g_92 := runGapDp18_step (by decide) g_91_eq gstep_92
set_option maxRecDepth 16384 in
theorem g_93_eq : runGapDp18 (bins18For 8) 93 982 = g_93 := runGapDp18_step (by decide) g_92_eq gstep_93
set_option maxRecDepth 16384 in
theorem g_94_eq : runGapDp18 (bins18For 8) 94 982 = g_94 := runGapDp18_step (by decide) g_93_eq gstep_94
set_option maxRecDepth 16384 in
theorem g_95_eq : runGapDp18 (bins18For 8) 95 982 = g_95 := runGapDp18_step (by decide) g_94_eq gstep_95
set_option maxRecDepth 16384 in
theorem g_96_eq : runGapDp18 (bins18For 8) 96 982 = g_96 := runGapDp18_step (by decide) g_95_eq gstep_96
set_option maxRecDepth 16384 in
theorem g_97_eq : runGapDp18 (bins18For 8) 97 982 = g_97 := runGapDp18_step (by decide) g_96_eq gstep_97
set_option maxRecDepth 16384 in
theorem g_98_eq : runGapDp18 (bins18For 8) 98 982 = g_98 := runGapDp18_step (by decide) g_97_eq gstep_98
set_option maxRecDepth 16384 in
theorem g_99_eq : runGapDp18 (bins18For 8) 99 982 = g_99 := runGapDp18_step (by decide) g_98_eq gstep_99
set_option maxRecDepth 16384 in
theorem g_100_eq : runGapDp18 (bins18For 8) 100 982 = g_100 := runGapDp18_step (by decide) g_99_eq gstep_100
set_option maxRecDepth 16384 in
theorem g_101_eq : runGapDp18 (bins18For 8) 101 982 = g_101 := runGapDp18_step (by decide) g_100_eq gstep_101
set_option maxRecDepth 16384 in
theorem g_102_eq : runGapDp18 (bins18For 8) 102 982 = g_102 := runGapDp18_step (by decide) g_101_eq gstep_102
set_option maxRecDepth 16384 in
theorem g_103_eq : runGapDp18 (bins18For 8) 103 982 = g_103 := runGapDp18_step (by decide) g_102_eq gstep_103
set_option maxRecDepth 16384 in
theorem g_104_eq : runGapDp18 (bins18For 8) 104 982 = g_104 := runGapDp18_step (by decide) g_103_eq gstep_104
set_option maxRecDepth 16384 in
theorem g_105_eq : runGapDp18 (bins18For 8) 105 982 = g_105 := runGapDp18_step (by decide) g_104_eq gstep_105
set_option maxRecDepth 16384 in
theorem g_106_eq : runGapDp18 (bins18For 8) 106 982 = g_106 := runGapDp18_step (by decide) g_105_eq gstep_106
set_option maxRecDepth 16384 in
theorem g_107_eq : runGapDp18 (bins18For 8) 107 982 = g_107 := runGapDp18_step (by decide) g_106_eq gstep_107
set_option maxRecDepth 16384 in
theorem g_108_eq : runGapDp18 (bins18For 8) 108 982 = g_108 := runGapDp18_step (by decide) g_107_eq gstep_108
set_option maxRecDepth 16384 in
theorem g_109_eq : runGapDp18 (bins18For 8) 109 982 = g_109 := runGapDp18_step (by decide) g_108_eq gstep_109
set_option maxRecDepth 16384 in
theorem g_110_eq : runGapDp18 (bins18For 8) 110 982 = g_110 := runGapDp18_step (by decide) g_109_eq gstep_110
set_option maxRecDepth 16384 in
theorem g_111_eq : runGapDp18 (bins18For 8) 111 982 = g_111 := runGapDp18_step (by decide) g_110_eq gstep_111
set_option maxRecDepth 16384 in
theorem g_112_eq : runGapDp18 (bins18For 8) 112 982 = g_112 := runGapDp18_step (by decide) g_111_eq gstep_112
set_option maxRecDepth 16384 in
theorem g_113_eq : runGapDp18 (bins18For 8) 113 982 = g_113 := runGapDp18_step (by decide) g_112_eq gstep_113
set_option maxRecDepth 16384 in
theorem g_114_eq : runGapDp18 (bins18For 8) 114 982 = g_114 := runGapDp18_step (by decide) g_113_eq gstep_114
set_option maxRecDepth 16384 in
theorem g_115_eq : runGapDp18 (bins18For 8) 115 982 = g_115 := runGapDp18_step (by decide) g_114_eq gstep_115
set_option maxRecDepth 16384 in
theorem g_116_eq : runGapDp18 (bins18For 8) 116 982 = g_116 := runGapDp18_step (by decide) g_115_eq gstep_116
set_option maxRecDepth 16384 in
theorem g_117_eq : runGapDp18 (bins18For 8) 117 982 = g_117 := runGapDp18_step (by decide) g_116_eq gstep_117
set_option maxRecDepth 16384 in
theorem g_118_eq : runGapDp18 (bins18For 8) 118 982 = g_118 := runGapDp18_step (by decide) g_117_eq gstep_118

end TrajT8L
end BuchstabSwitchingK2.FiniteSlabs


namespace BuchstabSwitchingK2.FiniteSlabs
namespace TrajT8L

set_option maxRecDepth 16384 in
theorem g_119_eq : runGapDp18 (bins18For 8) 119 982 = g_119 := runGapDp18_step (by decide) g_118_eq gstep_119
set_option maxRecDepth 16384 in
theorem g_120_eq : runGapDp18 (bins18For 8) 120 982 = g_120 := runGapDp18_step (by decide) g_119_eq gstep_120
set_option maxRecDepth 16384 in
theorem g_121_eq : runGapDp18 (bins18For 8) 121 982 = g_121 := runGapDp18_step (by decide) g_120_eq gstep_121
set_option maxRecDepth 16384 in
theorem g_122_eq : runGapDp18 (bins18For 8) 122 982 = g_122 := runGapDp18_step (by decide) g_121_eq gstep_122
set_option maxRecDepth 16384 in
theorem g_123_eq : runGapDp18 (bins18For 8) 123 982 = g_123 := runGapDp18_step (by decide) g_122_eq gstep_123
set_option maxRecDepth 16384 in
theorem g_124_eq : runGapDp18 (bins18For 8) 124 982 = g_124 := runGapDp18_step (by decide) g_123_eq gstep_124
set_option maxRecDepth 16384 in
theorem g_125_eq : runGapDp18 (bins18For 8) 125 982 = g_125 := runGapDp18_step (by decide) g_124_eq gstep_125
set_option maxRecDepth 16384 in
theorem g_126_eq : runGapDp18 (bins18For 8) 126 982 = g_126 := runGapDp18_step (by decide) g_125_eq gstep_126
set_option maxRecDepth 16384 in
theorem g_127_eq : runGapDp18 (bins18For 8) 127 982 = g_127 := runGapDp18_step (by decide) g_126_eq gstep_127
set_option maxRecDepth 16384 in
theorem g_128_eq : runGapDp18 (bins18For 8) 128 982 = g_128 := runGapDp18_step (by decide) g_127_eq gstep_128
set_option maxRecDepth 16384 in
theorem g_129_eq : runGapDp18 (bins18For 8) 129 982 = g_129 := runGapDp18_step (by decide) g_128_eq gstep_129
set_option maxRecDepth 16384 in
theorem g_130_eq : runGapDp18 (bins18For 8) 130 982 = g_130 := runGapDp18_step (by decide) g_129_eq gstep_130
set_option maxRecDepth 16384 in
theorem g_131_eq : runGapDp18 (bins18For 8) 131 982 = g_131 := runGapDp18_step (by decide) g_130_eq gstep_131
set_option maxRecDepth 16384 in
theorem g_132_eq : runGapDp18 (bins18For 8) 132 982 = g_132 := runGapDp18_step (by decide) g_131_eq gstep_132
set_option maxRecDepth 16384 in
theorem g_133_eq : runGapDp18 (bins18For 8) 133 982 = g_133 := runGapDp18_step (by decide) g_132_eq gstep_133
set_option maxRecDepth 16384 in
theorem g_134_eq : runGapDp18 (bins18For 8) 134 982 = g_134 := runGapDp18_step (by decide) g_133_eq gstep_134
set_option maxRecDepth 16384 in
theorem g_135_eq : runGapDp18 (bins18For 8) 135 982 = g_135 := runGapDp18_step (by decide) g_134_eq gstep_135
set_option maxRecDepth 16384 in
theorem g_136_eq : runGapDp18 (bins18For 8) 136 982 = g_136 := runGapDp18_step (by decide) g_135_eq gstep_136
set_option maxRecDepth 16384 in
theorem g_137_eq : runGapDp18 (bins18For 8) 137 982 = g_137 := runGapDp18_step (by decide) g_136_eq gstep_137
set_option maxRecDepth 16384 in
theorem g_138_eq : runGapDp18 (bins18For 8) 138 982 = g_138 := runGapDp18_step (by decide) g_137_eq gstep_138
set_option maxRecDepth 16384 in
theorem g_139_eq : runGapDp18 (bins18For 8) 139 982 = g_139 := runGapDp18_step (by decide) g_138_eq gstep_139
set_option maxRecDepth 16384 in
theorem g_140_eq : runGapDp18 (bins18For 8) 140 982 = g_140 := runGapDp18_step (by decide) g_139_eq gstep_140
set_option maxRecDepth 16384 in
theorem g_141_eq : runGapDp18 (bins18For 8) 141 982 = g_141 := runGapDp18_step (by decide) g_140_eq gstep_141
set_option maxRecDepth 16384 in
theorem g_142_eq : runGapDp18 (bins18For 8) 142 982 = g_142 := runGapDp18_step (by decide) g_141_eq gstep_142
set_option maxRecDepth 16384 in
theorem g_143_eq : runGapDp18 (bins18For 8) 143 982 = g_143 := runGapDp18_step (by decide) g_142_eq gstep_143
set_option maxRecDepth 16384 in
theorem g_144_eq : runGapDp18 (bins18For 8) 144 982 = g_144 := runGapDp18_step (by decide) g_143_eq gstep_144
set_option maxRecDepth 16384 in
theorem g_145_eq : runGapDp18 (bins18For 8) 145 982 = g_145 := runGapDp18_step (by decide) g_144_eq gstep_145
set_option maxRecDepth 16384 in
theorem g_146_eq : runGapDp18 (bins18For 8) 146 982 = g_146 := runGapDp18_step (by decide) g_145_eq gstep_146
set_option maxRecDepth 16384 in
theorem g_147_eq : runGapDp18 (bins18For 8) 147 982 = g_147 := runGapDp18_step (by decide) g_146_eq gstep_147
set_option maxRecDepth 16384 in
theorem g_148_eq : runGapDp18 (bins18For 8) 148 982 = g_148 := runGapDp18_step (by decide) g_147_eq gstep_148
set_option maxRecDepth 16384 in
theorem g_149_eq : runGapDp18 (bins18For 8) 149 982 = g_149 := runGapDp18_step (by decide) g_148_eq gstep_149
set_option maxRecDepth 16384 in
theorem g_150_eq : runGapDp18 (bins18For 8) 150 982 = g_150 := runGapDp18_step (by decide) g_149_eq gstep_150
set_option maxRecDepth 16384 in
theorem g_151_eq : runGapDp18 (bins18For 8) 151 982 = g_151 := runGapDp18_step (by decide) g_150_eq gstep_151
set_option maxRecDepth 16384 in
theorem g_152_eq : runGapDp18 (bins18For 8) 152 982 = g_152 := runGapDp18_step (by decide) g_151_eq gstep_152
set_option maxRecDepth 16384 in
theorem g_153_eq : runGapDp18 (bins18For 8) 153 982 = g_153 := runGapDp18_step (by decide) g_152_eq gstep_153
set_option maxRecDepth 16384 in
theorem g_154_eq : runGapDp18 (bins18For 8) 154 982 = g_154 := runGapDp18_step (by decide) g_153_eq gstep_154
set_option maxRecDepth 16384 in
theorem g_155_eq : runGapDp18 (bins18For 8) 155 982 = g_155 := runGapDp18_step (by decide) g_154_eq gstep_155
set_option maxRecDepth 16384 in
theorem g_156_eq : runGapDp18 (bins18For 8) 156 982 = g_156 := runGapDp18_step (by decide) g_155_eq gstep_156
set_option maxRecDepth 16384 in
theorem g_157_eq : runGapDp18 (bins18For 8) 157 982 = g_157 := runGapDp18_step (by decide) g_156_eq gstep_157
set_option maxRecDepth 16384 in
theorem g_158_eq : runGapDp18 (bins18For 8) 158 982 = g_158 := runGapDp18_step (by decide) g_157_eq gstep_158
set_option maxRecDepth 16384 in
theorem g_159_eq : runGapDp18 (bins18For 8) 159 982 = g_159 := runGapDp18_step (by decide) g_158_eq gstep_159
set_option maxRecDepth 16384 in
theorem g_160_eq : runGapDp18 (bins18For 8) 160 982 = g_160 := runGapDp18_step (by decide) g_159_eq gstep_160
set_option maxRecDepth 16384 in
theorem g_161_eq : runGapDp18 (bins18For 8) 161 982 = g_161 := runGapDp18_step (by decide) g_160_eq gstep_161
set_option maxRecDepth 16384 in
theorem g_162_eq : runGapDp18 (bins18For 8) 162 982 = g_162 := runGapDp18_step (by decide) g_161_eq gstep_162
set_option maxRecDepth 16384 in
theorem g_163_eq : runGapDp18 (bins18For 8) 163 982 = g_163 := runGapDp18_step (by decide) g_162_eq gstep_163
set_option maxRecDepth 16384 in
theorem g_164_eq : runGapDp18 (bins18For 8) 164 982 = g_164 := runGapDp18_step (by decide) g_163_eq gstep_164
set_option maxRecDepth 16384 in
theorem g_165_eq : runGapDp18 (bins18For 8) 165 982 = g_165 := runGapDp18_step (by decide) g_164_eq gstep_165
set_option maxRecDepth 16384 in
theorem g_166_eq : runGapDp18 (bins18For 8) 166 982 = g_166 := runGapDp18_step (by decide) g_165_eq gstep_166
set_option maxRecDepth 16384 in
theorem g_167_eq : runGapDp18 (bins18For 8) 167 982 = g_167 := runGapDp18_step (by decide) g_166_eq gstep_167
set_option maxRecDepth 16384 in
theorem g_168_eq : runGapDp18 (bins18For 8) 168 982 = g_168 := runGapDp18_step (by decide) g_167_eq gstep_168
set_option maxRecDepth 16384 in
theorem g_169_eq : runGapDp18 (bins18For 8) 169 982 = g_169 := runGapDp18_step (by decide) g_168_eq gstep_169
set_option maxRecDepth 16384 in
theorem g_170_eq : runGapDp18 (bins18For 8) 170 982 = g_170 := runGapDp18_step (by decide) g_169_eq gstep_170
set_option maxRecDepth 16384 in
theorem g_171_eq : runGapDp18 (bins18For 8) 171 982 = g_171 := runGapDp18_step (by decide) g_170_eq gstep_171
set_option maxRecDepth 16384 in
theorem g_172_eq : runGapDp18 (bins18For 8) 172 982 = g_172 := runGapDp18_step (by decide) g_171_eq gstep_172
set_option maxRecDepth 16384 in
theorem g_173_eq : runGapDp18 (bins18For 8) 173 982 = g_173 := runGapDp18_step (by decide) g_172_eq gstep_173

end TrajT8L
end BuchstabSwitchingK2.FiniteSlabs


namespace BuchstabSwitchingK2.FiniteSlabs
namespace TrajT8L

set_option maxRecDepth 16384 in
theorem g_174_eq : runGapDp18 (bins18For 8) 174 982 = g_174 := runGapDp18_step (by decide) g_173_eq gstep_174

end TrajT8L
end BuchstabSwitchingK2.FiniteSlabs
