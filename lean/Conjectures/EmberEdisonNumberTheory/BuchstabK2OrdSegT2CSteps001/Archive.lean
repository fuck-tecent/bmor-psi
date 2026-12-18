import Conjectures.EmberEdisonNumberTheory.BuchstabK2FineOrdinaryDpFast.BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.LoopRSplit
import Conjectures.EmberEdisonNumberTheory.BuchstabK2FineOrdinaryDpFast.BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.StepHelpers
import Conjectures.EmberEdisonNumberTheory.BuchstabK2OrdSegT2CData003.Archive
import Conjectures.EmberEdisonNumberTheory.BuchstabK2OrdSegT2CData005.Archive
import Conjectures.EmberEdisonNumberTheory.BuchstabK2OrdSegT2CData006.Archive


namespace BuchstabSwitchingK2.FiniteSlabs
namespace TrajT2

set_option maxRecDepth 16384 in
theorem cstep_6 : runCountDp18.go (bins18For 2) (6 - 0) (0 + 1) c_0 = c_6 := by decide +kernel

end TrajT2
end BuchstabSwitchingK2.FiniteSlabs


namespace BuchstabSwitchingK2.FiniteSlabs
namespace TrajT2

set_option maxRecDepth 16384 in
theorem cstep_7 : runCountDp18.go (bins18For 2) (7 - 6) (6 + 1) c_6 = c_7 := by decide +kernel

end TrajT2
end BuchstabSwitchingK2.FiniteSlabs


namespace BuchstabSwitchingK2.FiniteSlabs
namespace TrajT2

set_option maxRecDepth 16384 in
theorem cstep_8 : runCountDp18.go (bins18For 2) (8 - 7) (7 + 1) c_7 = c_8 := by decide +kernel

end TrajT2
end BuchstabSwitchingK2.FiniteSlabs


namespace BuchstabSwitchingK2.FiniteSlabs
namespace TrajT2

set_option maxRecDepth 16384 in
theorem crstep_9_0 : addCountBin18.loopR c_8 9 1 cpref_9_0 c_8 = cr_9_0 := by decide +kernel

end TrajT2
end BuchstabSwitchingK2.FiniteSlabs


namespace BuchstabSwitchingK2.FiniteSlabs
namespace TrajT2

set_option maxRecDepth 16384 in
theorem crstep_9_1 : addCountBin18.loopR c_8 9 (1 + cpref_9_0.length) cseg_9_1 cr_9_0 = c_9 := by decide +kernel
set_option maxRecDepth 16384 in
theorem cnonempty_9 : c_8.1.isEmpty = false := by decide
set_option maxRecDepth 16384 in
theorem crmax_9 : ((c_8.1.length - 1) / 9 == 0) = false := by decide
set_option maxRecDepth 16384 in
theorem ccoeffs_9 : binCountCoeffs18 (bins18For 2 9) ((c_8.1.length - 1) / 9) = cpref_9_1 := by decide +kernel

end TrajT2
end BuchstabSwitchingK2.FiniteSlabs


namespace BuchstabSwitchingK2.FiniteSlabs
namespace TrajT2

set_option maxRecDepth 16384 in
theorem crstep_10_0 : addCountBin18.loopR c_9 10 1 cpref_10_0 c_9 = cr_10_0 := by decide +kernel

end TrajT2
end BuchstabSwitchingK2.FiniteSlabs


namespace BuchstabSwitchingK2.FiniteSlabs
namespace TrajT2

set_option maxRecDepth 16384 in
theorem crstep_10_1 : addCountBin18.loopR c_9 10 (1 + cpref_10_0.length) cseg_10_1 cr_10_0 = c_10 := by decide +kernel
set_option maxRecDepth 16384 in
theorem cnonempty_10 : c_9.1.isEmpty = false := by decide
set_option maxRecDepth 16384 in
theorem crmax_10 : ((c_9.1.length - 1) / 10 == 0) = false := by decide
set_option maxRecDepth 16384 in
theorem ccoeffs_10 : binCountCoeffs18 (bins18For 2 10) ((c_9.1.length - 1) / 10) = cpref_10_1 := by decide +kernel

end TrajT2
end BuchstabSwitchingK2.FiniteSlabs


namespace BuchstabSwitchingK2.FiniteSlabs
namespace TrajT2

set_option maxRecDepth 16384 in
theorem crstep_11_0 : addCountBin18.loopR c_10 11 1 cpref_11_0 c_10 = cr_11_0 := by decide +kernel

end TrajT2
end BuchstabSwitchingK2.FiniteSlabs


namespace BuchstabSwitchingK2.FiniteSlabs
namespace TrajT2

set_option maxRecDepth 16384 in
theorem crstep_11_1 : addCountBin18.loopR c_10 11 (1 + cpref_11_0.length) cseg_11_1 cr_11_0 = cr_11_1 := by decide +kernel

end TrajT2
end BuchstabSwitchingK2.FiniteSlabs


namespace BuchstabSwitchingK2.FiniteSlabs
namespace TrajT2

set_option maxRecDepth 16384 in
theorem crstep_11_2 : addCountBin18.loopR c_10 11 (1 + cpref_11_1.length) cseg_11_2 cr_11_1 = c_11 := by decide +kernel
set_option maxRecDepth 16384 in
theorem cnonempty_11 : c_10.1.isEmpty = false := by decide
set_option maxRecDepth 16384 in
theorem crmax_11 : ((c_10.1.length - 1) / 11 == 0) = false := by decide
set_option maxRecDepth 16384 in
theorem ccoeffs_11 : binCountCoeffs18 (bins18For 2 11) ((c_10.1.length - 1) / 11) = cpref_11_2 := by decide +kernel

end TrajT2
end BuchstabSwitchingK2.FiniteSlabs


namespace BuchstabSwitchingK2.FiniteSlabs
namespace TrajT2

set_option maxRecDepth 16384 in
theorem crstep_12_0 : addCountBin18.loopR c_11 12 1 cpref_12_0 c_11 = cr_12_0 := by decide +kernel

end TrajT2
end BuchstabSwitchingK2.FiniteSlabs


namespace BuchstabSwitchingK2.FiniteSlabs
namespace TrajT2

set_option maxRecDepth 16384 in
theorem crstep_12_1 : addCountBin18.loopR c_11 12 (1 + cpref_12_0.length) cseg_12_1 cr_12_0 = cr_12_1 := by decide +kernel

end TrajT2
end BuchstabSwitchingK2.FiniteSlabs


namespace BuchstabSwitchingK2.FiniteSlabs
namespace TrajT2

set_option maxRecDepth 16384 in
theorem crstep_12_2 : addCountBin18.loopR c_11 12 (1 + cpref_12_1.length) cseg_12_2 cr_12_1 = cr_12_2 := by decide +kernel

end TrajT2
end BuchstabSwitchingK2.FiniteSlabs


namespace BuchstabSwitchingK2.FiniteSlabs
namespace TrajT2

set_option maxRecDepth 16384 in
theorem crstep_12_3 : addCountBin18.loopR c_11 12 (1 + cpref_12_2.length) cseg_12_3 cr_12_2 = c_12 := by decide +kernel
set_option maxRecDepth 16384 in
theorem cnonempty_12 : c_11.1.isEmpty = false := by decide
set_option maxRecDepth 16384 in
theorem crmax_12 : ((c_11.1.length - 1) / 12 == 0) = false := by decide
set_option maxRecDepth 16384 in
theorem ccoeffs_12 : binCountCoeffs18 (bins18For 2 12) ((c_11.1.length - 1) / 12) = cpref_12_3 := by decide +kernel

end TrajT2
end BuchstabSwitchingK2.FiniteSlabs


namespace BuchstabSwitchingK2.FiniteSlabs
namespace TrajT2

set_option maxRecDepth 16384 in
theorem crstep_13_0 : addCountBin18.loopR c_12 13 1 cpref_13_0 c_12 = cr_13_0 := by decide +kernel

end TrajT2
end BuchstabSwitchingK2.FiniteSlabs


namespace BuchstabSwitchingK2.FiniteSlabs
namespace TrajT2

set_option maxRecDepth 16384 in
theorem crstep_13_1 : addCountBin18.loopR c_12 13 (1 + cpref_13_0.length) cseg_13_1 cr_13_0 = cr_13_1 := by decide +kernel

end TrajT2
end BuchstabSwitchingK2.FiniteSlabs


namespace BuchstabSwitchingK2.FiniteSlabs
namespace TrajT2

set_option maxRecDepth 16384 in
theorem crstep_13_2 : addCountBin18.loopR c_12 13 (1 + cpref_13_1.length) cseg_13_2 cr_13_1 = cr_13_2 := by decide +kernel

end TrajT2
end BuchstabSwitchingK2.FiniteSlabs


namespace BuchstabSwitchingK2.FiniteSlabs
namespace TrajT2

set_option maxRecDepth 16384 in
theorem crstep_13_3 : addCountBin18.loopR c_12 13 (1 + cpref_13_2.length) cseg_13_3 cr_13_2 = cr_13_3 := by decide +kernel

end TrajT2
end BuchstabSwitchingK2.FiniteSlabs


namespace BuchstabSwitchingK2.FiniteSlabs
namespace TrajT2

set_option maxRecDepth 16384 in
theorem crstep_13_4 : addCountBin18.loopR c_12 13 (1 + cpref_13_3.length) cseg_13_4 cr_13_3 = c_13 := by decide +kernel
set_option maxRecDepth 16384 in
theorem cnonempty_13 : c_12.1.isEmpty = false := by decide
set_option maxRecDepth 16384 in
theorem crmax_13 : ((c_12.1.length - 1) / 13 == 0) = false := by decide
set_option maxRecDepth 16384 in
theorem ccoeffs_13 : binCountCoeffs18 (bins18For 2 13) ((c_12.1.length - 1) / 13) = cpref_13_4 := by decide +kernel

end TrajT2
end BuchstabSwitchingK2.FiniteSlabs


namespace BuchstabSwitchingK2.FiniteSlabs
namespace TrajT2

set_option maxRecDepth 16384 in
theorem crstep_14_0 : addCountBin18.loopR c_13 14 1 cpref_14_0 c_13 = cr_14_0 := by decide +kernel

end TrajT2
end BuchstabSwitchingK2.FiniteSlabs


namespace BuchstabSwitchingK2.FiniteSlabs
namespace TrajT2

set_option maxRecDepth 16384 in
theorem crstep_14_1 : addCountBin18.loopR c_13 14 (1 + cpref_14_0.length) cseg_14_1 cr_14_0 = cr_14_1 := by decide +kernel

end TrajT2
end BuchstabSwitchingK2.FiniteSlabs


namespace BuchstabSwitchingK2.FiniteSlabs
namespace TrajT2

set_option maxRecDepth 16384 in
theorem crstep_14_2 : addCountBin18.loopR c_13 14 (1 + cpref_14_1.length) cseg_14_2 cr_14_1 = cr_14_2 := by decide +kernel

end TrajT2
end BuchstabSwitchingK2.FiniteSlabs


namespace BuchstabSwitchingK2.FiniteSlabs
namespace TrajT2

set_option maxRecDepth 16384 in
theorem crstep_14_3 : addCountBin18.loopR c_13 14 (1 + cpref_14_2.length) cseg_14_3 cr_14_2 = cr_14_3 := by decide +kernel

end TrajT2
end BuchstabSwitchingK2.FiniteSlabs


namespace BuchstabSwitchingK2.FiniteSlabs
namespace TrajT2

set_option maxRecDepth 16384 in
theorem crstep_14_4 : addCountBin18.loopR c_13 14 (1 + cpref_14_3.length) cseg_14_4 cr_14_3 = c_14 := by decide +kernel
set_option maxRecDepth 16384 in
theorem cnonempty_14 : c_13.1.isEmpty = false := by decide
set_option maxRecDepth 16384 in
theorem crmax_14 : ((c_13.1.length - 1) / 14 == 0) = false := by decide
set_option maxRecDepth 16384 in
theorem ccoeffs_14 : binCountCoeffs18 (bins18For 2 14) ((c_13.1.length - 1) / 14) = cpref_14_4 := by decide +kernel

end TrajT2
end BuchstabSwitchingK2.FiniteSlabs


namespace BuchstabSwitchingK2.FiniteSlabs
namespace TrajT2

set_option maxRecDepth 16384 in
theorem crstep_15_0 : addCountBin18.loopR c_14 15 1 cpref_15_0 c_14 = cr_15_0 := by decide +kernel

end TrajT2
end BuchstabSwitchingK2.FiniteSlabs


namespace BuchstabSwitchingK2.FiniteSlabs
namespace TrajT2

set_option maxRecDepth 16384 in
theorem crstep_15_1 : addCountBin18.loopR c_14 15 (1 + cpref_15_0.length) cseg_15_1 cr_15_0 = cr_15_1 := by decide +kernel

end TrajT2
end BuchstabSwitchingK2.FiniteSlabs


namespace BuchstabSwitchingK2.FiniteSlabs
namespace TrajT2

set_option maxRecDepth 16384 in
theorem crstep_15_2 : addCountBin18.loopR c_14 15 (1 + cpref_15_1.length) cseg_15_2 cr_15_1 = cr_15_2 := by decide +kernel

end TrajT2
end BuchstabSwitchingK2.FiniteSlabs


namespace BuchstabSwitchingK2.FiniteSlabs
namespace TrajT2

set_option maxRecDepth 16384 in
theorem crstep_15_3 : addCountBin18.loopR c_14 15 (1 + cpref_15_2.length) cseg_15_3 cr_15_2 = cr_15_3 := by decide +kernel

end TrajT2
end BuchstabSwitchingK2.FiniteSlabs


namespace BuchstabSwitchingK2.FiniteSlabs
namespace TrajT2

set_option maxRecDepth 16384 in
theorem crstep_15_4 : addCountBin18.loopR c_14 15 (1 + cpref_15_3.length) cseg_15_4 cr_15_3 = c_15 := by decide +kernel
set_option maxRecDepth 16384 in
theorem cnonempty_15 : c_14.1.isEmpty = false := by decide
set_option maxRecDepth 16384 in
theorem crmax_15 : ((c_14.1.length - 1) / 15 == 0) = false := by decide
set_option maxRecDepth 16384 in
theorem ccoeffs_15 : binCountCoeffs18 (bins18For 2 15) ((c_14.1.length - 1) / 15) = cpref_15_4 := by decide +kernel

end TrajT2
end BuchstabSwitchingK2.FiniteSlabs


namespace BuchstabSwitchingK2.FiniteSlabs
namespace TrajT2

set_option maxRecDepth 16384 in
theorem crstep_16_0 : addCountBin18.loopR c_15 16 1 cpref_16_0 c_15 = cr_16_0 := by decide +kernel

end TrajT2
end BuchstabSwitchingK2.FiniteSlabs


namespace BuchstabSwitchingK2.FiniteSlabs
namespace TrajT2

set_option maxRecDepth 16384 in
theorem crstep_16_1 : addCountBin18.loopR c_15 16 (1 + cpref_16_0.length) cseg_16_1 cr_16_0 = cr_16_1 := by decide +kernel

end TrajT2
end BuchstabSwitchingK2.FiniteSlabs


namespace BuchstabSwitchingK2.FiniteSlabs
namespace TrajT2

set_option maxRecDepth 16384 in
theorem crstep_16_2 : addCountBin18.loopR c_15 16 (1 + cpref_16_1.length) cseg_16_2 cr_16_1 = cr_16_2 := by decide +kernel

end TrajT2
end BuchstabSwitchingK2.FiniteSlabs


namespace BuchstabSwitchingK2.FiniteSlabs
namespace TrajT2

set_option maxRecDepth 16384 in
theorem crstep_16_3 : addCountBin18.loopR c_15 16 (1 + cpref_16_2.length) cseg_16_3 cr_16_2 = c_16 := by decide +kernel
set_option maxRecDepth 16384 in
theorem cnonempty_16 : c_15.1.isEmpty = false := by decide
set_option maxRecDepth 16384 in
theorem crmax_16 : ((c_15.1.length - 1) / 16 == 0) = false := by decide
set_option maxRecDepth 16384 in
theorem ccoeffs_16 : binCountCoeffs18 (bins18For 2 16) ((c_15.1.length - 1) / 16) = cpref_16_3 := by decide +kernel

end TrajT2
end BuchstabSwitchingK2.FiniteSlabs


namespace BuchstabSwitchingK2.FiniteSlabs
namespace TrajT2

set_option maxRecDepth 16384 in
theorem crstep_17_0 : addCountBin18.loopR c_16 17 1 cpref_17_0 c_16 = cr_17_0 := by decide +kernel

end TrajT2
end BuchstabSwitchingK2.FiniteSlabs


namespace BuchstabSwitchingK2.FiniteSlabs
namespace TrajT2

set_option maxRecDepth 16384 in
theorem crstep_17_1 : addCountBin18.loopR c_16 17 (1 + cpref_17_0.length) cseg_17_1 cr_17_0 = cr_17_1 := by decide +kernel

end TrajT2
end BuchstabSwitchingK2.FiniteSlabs


namespace BuchstabSwitchingK2.FiniteSlabs
namespace TrajT2

set_option maxRecDepth 16384 in
theorem crstep_17_2 : addCountBin18.loopR c_16 17 (1 + cpref_17_1.length) cseg_17_2 cr_17_1 = cr_17_2 := by decide +kernel

end TrajT2
end BuchstabSwitchingK2.FiniteSlabs


namespace BuchstabSwitchingK2.FiniteSlabs
namespace TrajT2

set_option maxRecDepth 16384 in
theorem crstep_17_3 : addCountBin18.loopR c_16 17 (1 + cpref_17_2.length) cseg_17_3 cr_17_2 = c_17 := by decide +kernel
set_option maxRecDepth 16384 in
theorem cnonempty_17 : c_16.1.isEmpty = false := by decide
set_option maxRecDepth 16384 in
theorem crmax_17 : ((c_16.1.length - 1) / 17 == 0) = false := by decide
set_option maxRecDepth 16384 in
theorem ccoeffs_17 : binCountCoeffs18 (bins18For 2 17) ((c_16.1.length - 1) / 17) = cpref_17_3 := by decide +kernel

end TrajT2
end BuchstabSwitchingK2.FiniteSlabs


namespace BuchstabSwitchingK2.FiniteSlabs
namespace TrajT2

set_option maxRecDepth 16384 in
theorem crstep_18_0 : addCountBin18.loopR c_17 18 1 cpref_18_0 c_17 = cr_18_0 := by decide +kernel

end TrajT2
end BuchstabSwitchingK2.FiniteSlabs


namespace BuchstabSwitchingK2.FiniteSlabs
namespace TrajT2

set_option maxRecDepth 16384 in
theorem crstep_18_1 : addCountBin18.loopR c_17 18 (1 + cpref_18_0.length) cseg_18_1 cr_18_0 = cr_18_1 := by decide +kernel

end TrajT2
end BuchstabSwitchingK2.FiniteSlabs
