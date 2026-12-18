import Conjectures.EmberEdisonNumberTheory.BuchstabK2FineOrdinaryDpFast.BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.LoopRSplit
import Conjectures.EmberEdisonNumberTheory.BuchstabK2FineOrdinaryDpFast.BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.StepHelpers
import Conjectures.EmberEdisonNumberTheory.BuchstabK2OrdSegT4CData001.Archive
import Conjectures.EmberEdisonNumberTheory.BuchstabK2OrdSegT4CData002.Archive


namespace BuchstabSwitchingK2.FiniteSlabs
namespace TrajT4

set_option maxRecDepth 16384 in
theorem cstep_13 : runCountDp18.go (bins18For 4) (13 - 0) (0 + 1) c_0 = c_13 := by decide +kernel

end TrajT4
end BuchstabSwitchingK2.FiniteSlabs


namespace BuchstabSwitchingK2.FiniteSlabs
namespace TrajT4

set_option maxRecDepth 16384 in
theorem cstep_17 : runCountDp18.go (bins18For 4) (17 - 13) (13 + 1) c_13 = c_17 := by decide +kernel

end TrajT4
end BuchstabSwitchingK2.FiniteSlabs


namespace BuchstabSwitchingK2.FiniteSlabs
namespace TrajT4

set_option maxRecDepth 16384 in
theorem cstep_18 : runCountDp18.go (bins18For 4) (18 - 17) (17 + 1) c_17 = c_18 := by decide +kernel

end TrajT4
end BuchstabSwitchingK2.FiniteSlabs


namespace BuchstabSwitchingK2.FiniteSlabs
namespace TrajT4

set_option maxRecDepth 16384 in
theorem cstep_20 : runCountDp18.go (bins18For 4) (20 - 18) (18 + 1) c_18 = c_20 := by decide +kernel

end TrajT4
end BuchstabSwitchingK2.FiniteSlabs


namespace BuchstabSwitchingK2.FiniteSlabs
namespace TrajT4

set_option maxRecDepth 16384 in
theorem cstep_21 : runCountDp18.go (bins18For 4) (21 - 20) (20 + 1) c_20 = c_21 := by decide +kernel

end TrajT4
end BuchstabSwitchingK2.FiniteSlabs


namespace BuchstabSwitchingK2.FiniteSlabs
namespace TrajT4

set_option maxRecDepth 16384 in
theorem cstep_22 : runCountDp18.go (bins18For 4) (22 - 21) (21 + 1) c_21 = c_22 := by decide +kernel

end TrajT4
end BuchstabSwitchingK2.FiniteSlabs


namespace BuchstabSwitchingK2.FiniteSlabs
namespace TrajT4

set_option maxRecDepth 16384 in
theorem cstep_23 : runCountDp18.go (bins18For 4) (23 - 22) (22 + 1) c_22 = c_23 := by decide +kernel

end TrajT4
end BuchstabSwitchingK2.FiniteSlabs


namespace BuchstabSwitchingK2.FiniteSlabs
namespace TrajT4

set_option maxRecDepth 16384 in
theorem crstep_24_0 : addCountBin18.loopR c_23 24 1 cpref_24_0 c_23 = cr_24_0 := by decide +kernel

end TrajT4
end BuchstabSwitchingK2.FiniteSlabs


namespace BuchstabSwitchingK2.FiniteSlabs
namespace TrajT4

set_option maxRecDepth 16384 in
theorem crstep_24_1 : addCountBin18.loopR c_23 24 (1 + cpref_24_0.length) cseg_24_1 cr_24_0 = c_24 := by decide +kernel
set_option maxRecDepth 16384 in
theorem cnonempty_24 : c_23.1.isEmpty = false := by decide
set_option maxRecDepth 16384 in
theorem crmax_24 : ((c_23.1.length - 1) / 24 == 0) = false := by decide
set_option maxRecDepth 16384 in
theorem ccoeffs_24 : binCountCoeffs18 (bins18For 4 24) ((c_23.1.length - 1) / 24) = cpref_24_1 := by decide +kernel

end TrajT4
end BuchstabSwitchingK2.FiniteSlabs


namespace BuchstabSwitchingK2.FiniteSlabs
namespace TrajT4

set_option maxRecDepth 16384 in
theorem crstep_25_0 : addCountBin18.loopR c_24 25 1 cpref_25_0 c_24 = cr_25_0 := by decide +kernel

end TrajT4
end BuchstabSwitchingK2.FiniteSlabs


namespace BuchstabSwitchingK2.FiniteSlabs
namespace TrajT4

set_option maxRecDepth 16384 in
theorem crstep_25_1 : addCountBin18.loopR c_24 25 (1 + cpref_25_0.length) cseg_25_1 cr_25_0 = c_25 := by decide +kernel
set_option maxRecDepth 16384 in
theorem cnonempty_25 : c_24.1.isEmpty = false := by decide
set_option maxRecDepth 16384 in
theorem crmax_25 : ((c_24.1.length - 1) / 25 == 0) = false := by decide
set_option maxRecDepth 16384 in
theorem ccoeffs_25 : binCountCoeffs18 (bins18For 4 25) ((c_24.1.length - 1) / 25) = cpref_25_1 := by decide +kernel

end TrajT4
end BuchstabSwitchingK2.FiniteSlabs


namespace BuchstabSwitchingK2.FiniteSlabs
namespace TrajT4

set_option maxRecDepth 16384 in
theorem crstep_26_0 : addCountBin18.loopR c_25 26 1 cpref_26_0 c_25 = cr_26_0 := by decide +kernel

end TrajT4
end BuchstabSwitchingK2.FiniteSlabs


namespace BuchstabSwitchingK2.FiniteSlabs
namespace TrajT4

set_option maxRecDepth 16384 in
theorem crstep_26_1 : addCountBin18.loopR c_25 26 (1 + cpref_26_0.length) cseg_26_1 cr_26_0 = c_26 := by decide +kernel
set_option maxRecDepth 16384 in
theorem cnonempty_26 : c_25.1.isEmpty = false := by decide
set_option maxRecDepth 16384 in
theorem crmax_26 : ((c_25.1.length - 1) / 26 == 0) = false := by decide
set_option maxRecDepth 16384 in
theorem ccoeffs_26 : binCountCoeffs18 (bins18For 4 26) ((c_25.1.length - 1) / 26) = cpref_26_1 := by decide +kernel

end TrajT4
end BuchstabSwitchingK2.FiniteSlabs


namespace BuchstabSwitchingK2.FiniteSlabs
namespace TrajT4

set_option maxRecDepth 16384 in
theorem crstep_27_0 : addCountBin18.loopR c_26 27 1 cpref_27_0 c_26 = cr_27_0 := by decide +kernel

end TrajT4
end BuchstabSwitchingK2.FiniteSlabs


namespace BuchstabSwitchingK2.FiniteSlabs
namespace TrajT4

set_option maxRecDepth 16384 in
theorem crstep_27_1 : addCountBin18.loopR c_26 27 (1 + cpref_27_0.length) cseg_27_1 cr_27_0 = c_27 := by decide +kernel
set_option maxRecDepth 16384 in
theorem cnonempty_27 : c_26.1.isEmpty = false := by decide
set_option maxRecDepth 16384 in
theorem crmax_27 : ((c_26.1.length - 1) / 27 == 0) = false := by decide
set_option maxRecDepth 16384 in
theorem ccoeffs_27 : binCountCoeffs18 (bins18For 4 27) ((c_26.1.length - 1) / 27) = cpref_27_1 := by decide +kernel

end TrajT4
end BuchstabSwitchingK2.FiniteSlabs


namespace BuchstabSwitchingK2.FiniteSlabs
namespace TrajT4

set_option maxRecDepth 16384 in
theorem crstep_28_0 : addCountBin18.loopR c_27 28 1 cpref_28_0 c_27 = cr_28_0 := by decide +kernel

end TrajT4
end BuchstabSwitchingK2.FiniteSlabs


namespace BuchstabSwitchingK2.FiniteSlabs
namespace TrajT4

set_option maxRecDepth 16384 in
theorem crstep_28_1 : addCountBin18.loopR c_27 28 (1 + cpref_28_0.length) cseg_28_1 cr_28_0 = c_28 := by decide +kernel
set_option maxRecDepth 16384 in
theorem cnonempty_28 : c_27.1.isEmpty = false := by decide
set_option maxRecDepth 16384 in
theorem crmax_28 : ((c_27.1.length - 1) / 28 == 0) = false := by decide
set_option maxRecDepth 16384 in
theorem ccoeffs_28 : binCountCoeffs18 (bins18For 4 28) ((c_27.1.length - 1) / 28) = cpref_28_1 := by decide +kernel

end TrajT4
end BuchstabSwitchingK2.FiniteSlabs


namespace BuchstabSwitchingK2.FiniteSlabs
namespace TrajT4

set_option maxRecDepth 16384 in
theorem crstep_29_0 : addCountBin18.loopR c_28 29 1 cpref_29_0 c_28 = cr_29_0 := by decide +kernel

end TrajT4
end BuchstabSwitchingK2.FiniteSlabs


namespace BuchstabSwitchingK2.FiniteSlabs
namespace TrajT4

set_option maxRecDepth 16384 in
theorem crstep_29_1 : addCountBin18.loopR c_28 29 (1 + cpref_29_0.length) cseg_29_1 cr_29_0 = c_29 := by decide +kernel
set_option maxRecDepth 16384 in
theorem cnonempty_29 : c_28.1.isEmpty = false := by decide
set_option maxRecDepth 16384 in
theorem crmax_29 : ((c_28.1.length - 1) / 29 == 0) = false := by decide
set_option maxRecDepth 16384 in
theorem ccoeffs_29 : binCountCoeffs18 (bins18For 4 29) ((c_28.1.length - 1) / 29) = cpref_29_1 := by decide +kernel

end TrajT4
end BuchstabSwitchingK2.FiniteSlabs


namespace BuchstabSwitchingK2.FiniteSlabs
namespace TrajT4

set_option maxRecDepth 16384 in
theorem crstep_30_0 : addCountBin18.loopR c_29 30 1 cpref_30_0 c_29 = cr_30_0 := by decide +kernel

end TrajT4
end BuchstabSwitchingK2.FiniteSlabs


namespace BuchstabSwitchingK2.FiniteSlabs
namespace TrajT4

set_option maxRecDepth 16384 in
theorem crstep_30_1 : addCountBin18.loopR c_29 30 (1 + cpref_30_0.length) cseg_30_1 cr_30_0 = c_30 := by decide +kernel
set_option maxRecDepth 16384 in
theorem cnonempty_30 : c_29.1.isEmpty = false := by decide
set_option maxRecDepth 16384 in
theorem crmax_30 : ((c_29.1.length - 1) / 30 == 0) = false := by decide
set_option maxRecDepth 16384 in
theorem ccoeffs_30 : binCountCoeffs18 (bins18For 4 30) ((c_29.1.length - 1) / 30) = cpref_30_1 := by decide +kernel

end TrajT4
end BuchstabSwitchingK2.FiniteSlabs


namespace BuchstabSwitchingK2.FiniteSlabs
namespace TrajT4

set_option maxRecDepth 16384 in
theorem crstep_31_0 : addCountBin18.loopR c_30 31 1 cpref_31_0 c_30 = cr_31_0 := by decide +kernel

end TrajT4
end BuchstabSwitchingK2.FiniteSlabs


namespace BuchstabSwitchingK2.FiniteSlabs
namespace TrajT4

set_option maxRecDepth 16384 in
theorem crstep_31_1 : addCountBin18.loopR c_30 31 (1 + cpref_31_0.length) cseg_31_1 cr_31_0 = c_31 := by decide +kernel
set_option maxRecDepth 16384 in
theorem cnonempty_31 : c_30.1.isEmpty = false := by decide
set_option maxRecDepth 16384 in
theorem crmax_31 : ((c_30.1.length - 1) / 31 == 0) = false := by decide
set_option maxRecDepth 16384 in
theorem ccoeffs_31 : binCountCoeffs18 (bins18For 4 31) ((c_30.1.length - 1) / 31) = cpref_31_1 := by decide +kernel

end TrajT4
end BuchstabSwitchingK2.FiniteSlabs


namespace BuchstabSwitchingK2.FiniteSlabs
namespace TrajT4

set_option maxRecDepth 16384 in
theorem crstep_32_0 : addCountBin18.loopR c_31 32 1 cpref_32_0 c_31 = cr_32_0 := by decide +kernel

end TrajT4
end BuchstabSwitchingK2.FiniteSlabs


namespace BuchstabSwitchingK2.FiniteSlabs
namespace TrajT4

set_option maxRecDepth 16384 in
theorem crstep_32_1 : addCountBin18.loopR c_31 32 (1 + cpref_32_0.length) cseg_32_1 cr_32_0 = c_32 := by decide +kernel
set_option maxRecDepth 16384 in
theorem cnonempty_32 : c_31.1.isEmpty = false := by decide
set_option maxRecDepth 16384 in
theorem crmax_32 : ((c_31.1.length - 1) / 32 == 0) = false := by decide
set_option maxRecDepth 16384 in
theorem ccoeffs_32 : binCountCoeffs18 (bins18For 4 32) ((c_31.1.length - 1) / 32) = cpref_32_1 := by decide +kernel

end TrajT4
end BuchstabSwitchingK2.FiniteSlabs


namespace BuchstabSwitchingK2.FiniteSlabs
namespace TrajT4

set_option maxRecDepth 16384 in
theorem crstep_33_0 : addCountBin18.loopR c_32 33 1 cpref_33_0 c_32 = cr_33_0 := by decide +kernel

end TrajT4
end BuchstabSwitchingK2.FiniteSlabs


namespace BuchstabSwitchingK2.FiniteSlabs
namespace TrajT4

set_option maxRecDepth 16384 in
theorem crstep_33_1 : addCountBin18.loopR c_32 33 (1 + cpref_33_0.length) cseg_33_1 cr_33_0 = c_33 := by decide +kernel
set_option maxRecDepth 16384 in
theorem cnonempty_33 : c_32.1.isEmpty = false := by decide
set_option maxRecDepth 16384 in
theorem crmax_33 : ((c_32.1.length - 1) / 33 == 0) = false := by decide
set_option maxRecDepth 16384 in
theorem ccoeffs_33 : binCountCoeffs18 (bins18For 4 33) ((c_32.1.length - 1) / 33) = cpref_33_1 := by decide +kernel

end TrajT4
end BuchstabSwitchingK2.FiniteSlabs


namespace BuchstabSwitchingK2.FiniteSlabs
namespace TrajT4

set_option maxRecDepth 16384 in
theorem cstep_34 : runCountDp18.go (bins18For 4) (34 - 33) (33 + 1) c_33 = c_34 := by decide +kernel

end TrajT4
end BuchstabSwitchingK2.FiniteSlabs


namespace BuchstabSwitchingK2.FiniteSlabs
namespace TrajT4

set_option maxRecDepth 16384 in
theorem cstep_35 : runCountDp18.go (bins18For 4) (35 - 34) (34 + 1) c_34 = c_35 := by decide +kernel

end TrajT4
end BuchstabSwitchingK2.FiniteSlabs


namespace BuchstabSwitchingK2.FiniteSlabs
namespace TrajT4

set_option maxRecDepth 16384 in
theorem cstep_36 : runCountDp18.go (bins18For 4) (36 - 35) (35 + 1) c_35 = c_36 := by decide +kernel

end TrajT4
end BuchstabSwitchingK2.FiniteSlabs


namespace BuchstabSwitchingK2.FiniteSlabs
namespace TrajT4

set_option maxRecDepth 16384 in
theorem cstep_37 : runCountDp18.go (bins18For 4) (37 - 36) (36 + 1) c_36 = c_37 := by decide +kernel

end TrajT4
end BuchstabSwitchingK2.FiniteSlabs


namespace BuchstabSwitchingK2.FiniteSlabs
namespace TrajT4

set_option maxRecDepth 16384 in
theorem cstep_38 : runCountDp18.go (bins18For 4) (38 - 37) (37 + 1) c_37 = c_38 := by decide +kernel

end TrajT4
end BuchstabSwitchingK2.FiniteSlabs


namespace BuchstabSwitchingK2.FiniteSlabs
namespace TrajT4

set_option maxRecDepth 16384 in
theorem cstep_39 : runCountDp18.go (bins18For 4) (39 - 38) (38 + 1) c_38 = c_39 := by decide +kernel

end TrajT4
end BuchstabSwitchingK2.FiniteSlabs


namespace BuchstabSwitchingK2.FiniteSlabs
namespace TrajT4

set_option maxRecDepth 16384 in
theorem cstep_40 : runCountDp18.go (bins18For 4) (40 - 39) (39 + 1) c_39 = c_40 := by decide +kernel

end TrajT4
end BuchstabSwitchingK2.FiniteSlabs


namespace BuchstabSwitchingK2.FiniteSlabs
namespace TrajT4

set_option maxRecDepth 16384 in
theorem cstep_41 : runCountDp18.go (bins18For 4) (41 - 40) (40 + 1) c_40 = c_41 := by decide +kernel

end TrajT4
end BuchstabSwitchingK2.FiniteSlabs


namespace BuchstabSwitchingK2.FiniteSlabs
namespace TrajT4

set_option maxRecDepth 16384 in
theorem cstep_42 : runCountDp18.go (bins18For 4) (42 - 41) (41 + 1) c_41 = c_42 := by decide +kernel

end TrajT4
end BuchstabSwitchingK2.FiniteSlabs


namespace BuchstabSwitchingK2.FiniteSlabs
namespace TrajT4

set_option maxRecDepth 16384 in
theorem cstep_43 : runCountDp18.go (bins18For 4) (43 - 42) (42 + 1) c_42 = c_43 := by decide +kernel

end TrajT4
end BuchstabSwitchingK2.FiniteSlabs


namespace BuchstabSwitchingK2.FiniteSlabs
namespace TrajT4

set_option maxRecDepth 16384 in
theorem cstep_44 : runCountDp18.go (bins18For 4) (44 - 43) (43 + 1) c_43 = c_44 := by decide +kernel

end TrajT4
end BuchstabSwitchingK2.FiniteSlabs
