import Conjectures.EmberEdisonNumberTheory.BuchstabK2FineOrdinaryDpFast.BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.LoopRSplit
import Conjectures.EmberEdisonNumberTheory.BuchstabK2FineOrdinaryDpFast.BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.StepHelpers
import Conjectures.EmberEdisonNumberTheory.BuchstabK2OrdSegT1LoCData001.Archive
import Conjectures.EmberEdisonNumberTheory.BuchstabK2OrdSegT1LoCData003.Archive
import Conjectures.EmberEdisonNumberTheory.BuchstabK2OrdSegT1LoCData005.Archive
import Conjectures.EmberEdisonNumberTheory.BuchstabK2OrdSegT1LoCData006.Archive


namespace BuchstabSwitchingK2.FiniteSlabs
namespace TrajT1Lo

set_option maxRecDepth 16384 in
theorem cstep_3 : runCountDp18.go (bins18For 1) (3 - 0) (0 + 1) c_0 = c_3 := by decide +kernel

end TrajT1Lo
end BuchstabSwitchingK2.FiniteSlabs


namespace BuchstabSwitchingK2.FiniteSlabs
namespace TrajT1Lo

set_option maxRecDepth 16384 in
theorem crstep_4_0 : addCountBin18.loopR c_3 4 1 cpref_4_0 c_3 = cr_4_0 := by decide +kernel

end TrajT1Lo
end BuchstabSwitchingK2.FiniteSlabs


namespace BuchstabSwitchingK2.FiniteSlabs
namespace TrajT1Lo

set_option maxRecDepth 16384 in
theorem crstep_4_1 : addCountBin18.loopR c_3 4 (1 + cpref_4_0.length) cseg_4_1 cr_4_0 = c_4 := by decide +kernel
set_option maxRecDepth 16384 in
theorem cnonempty_4 : c_3.1.isEmpty = false := by decide
set_option maxRecDepth 16384 in
theorem crmax_4 : ((c_3.1.length - 1) / 4 == 0) = false := by decide
set_option maxRecDepth 16384 in
theorem ccoeffs_4 : binCountCoeffs18 (bins18For 1 4) ((c_3.1.length - 1) / 4) = cpref_4_1 := by decide +kernel

end TrajT1Lo
end BuchstabSwitchingK2.FiniteSlabs


namespace BuchstabSwitchingK2.FiniteSlabs
namespace TrajT1Lo

set_option maxRecDepth 16384 in
theorem crstep_5_0 : addCountBin18.loopR c_4 5 1 cpref_5_0 c_4 = cr_5_0 := by decide +kernel

end TrajT1Lo
end BuchstabSwitchingK2.FiniteSlabs


namespace BuchstabSwitchingK2.FiniteSlabs
namespace TrajT1Lo

set_option maxRecDepth 16384 in
theorem crstep_5_1 : addCountBin18.loopR c_4 5 (1 + cpref_5_0.length) cseg_5_1 cr_5_0 = cr_5_1 := by decide +kernel

end TrajT1Lo
end BuchstabSwitchingK2.FiniteSlabs


namespace BuchstabSwitchingK2.FiniteSlabs
namespace TrajT1Lo

set_option maxRecDepth 16384 in
theorem crstep_5_2 : addCountBin18.loopR c_4 5 (1 + cpref_5_1.length) cseg_5_2 cr_5_1 = c_5 := by decide +kernel
set_option maxRecDepth 16384 in
theorem cnonempty_5 : c_4.1.isEmpty = false := by decide
set_option maxRecDepth 16384 in
theorem crmax_5 : ((c_4.1.length - 1) / 5 == 0) = false := by decide
set_option maxRecDepth 16384 in
theorem ccoeffs_5 : binCountCoeffs18 (bins18For 1 5) ((c_4.1.length - 1) / 5) = cpref_5_2 := by decide +kernel

end TrajT1Lo
end BuchstabSwitchingK2.FiniteSlabs


namespace BuchstabSwitchingK2.FiniteSlabs
namespace TrajT1Lo

set_option maxRecDepth 16384 in
theorem crstep_6_0 : addCountBin18.loopR c_5 6 1 cpref_6_0 c_5 = cr_6_0 := by decide +kernel

end TrajT1Lo
end BuchstabSwitchingK2.FiniteSlabs


namespace BuchstabSwitchingK2.FiniteSlabs
namespace TrajT1Lo

set_option maxRecDepth 16384 in
theorem crstep_6_1 : addCountBin18.loopR c_5 6 (1 + cpref_6_0.length) cseg_6_1 cr_6_0 = cr_6_1 := by decide +kernel

end TrajT1Lo
end BuchstabSwitchingK2.FiniteSlabs


namespace BuchstabSwitchingK2.FiniteSlabs
namespace TrajT1Lo

set_option maxRecDepth 16384 in
theorem crstep_6_2 : addCountBin18.loopR c_5 6 (1 + cpref_6_1.length) cseg_6_2 cr_6_1 = cr_6_2 := by decide +kernel

end TrajT1Lo
end BuchstabSwitchingK2.FiniteSlabs


namespace BuchstabSwitchingK2.FiniteSlabs
namespace TrajT1Lo

set_option maxRecDepth 16384 in
theorem crstep_6_3 : addCountBin18.loopR c_5 6 (1 + cpref_6_2.length) cseg_6_3 cr_6_2 = cr_6_3 := by decide +kernel

end TrajT1Lo
end BuchstabSwitchingK2.FiniteSlabs


namespace BuchstabSwitchingK2.FiniteSlabs
namespace TrajT1Lo

set_option maxRecDepth 16384 in
theorem crstep_6_4 : addCountBin18.loopR c_5 6 (1 + cpref_6_3.length) cseg_6_4 cr_6_3 = cr_6_4 := by decide +kernel

end TrajT1Lo
end BuchstabSwitchingK2.FiniteSlabs


namespace BuchstabSwitchingK2.FiniteSlabs
namespace TrajT1Lo

set_option maxRecDepth 16384 in
theorem crstep_6_5 : addCountBin18.loopR c_5 6 (1 + cpref_6_4.length) cseg_6_5 cr_6_4 = c_6 := by decide +kernel
set_option maxRecDepth 16384 in
theorem cnonempty_6 : c_5.1.isEmpty = false := by decide
set_option maxRecDepth 16384 in
theorem crmax_6 : ((c_5.1.length - 1) / 6 == 0) = false := by decide
set_option maxRecDepth 16384 in
theorem ccoeffs_6 : binCountCoeffs18 (bins18For 1 6) ((c_5.1.length - 1) / 6) = cpref_6_5 := by decide +kernel

end TrajT1Lo
end BuchstabSwitchingK2.FiniteSlabs


namespace BuchstabSwitchingK2.FiniteSlabs
namespace TrajT1Lo

set_option maxRecDepth 16384 in
theorem crstep_7_0 : addCountBin18.loopR c_6 7 1 cpref_7_0 c_6 = cr_7_0 := by decide +kernel

end TrajT1Lo
end BuchstabSwitchingK2.FiniteSlabs


namespace BuchstabSwitchingK2.FiniteSlabs
namespace TrajT1Lo

set_option maxRecDepth 16384 in
theorem crstep_7_1 : addCountBin18.loopR c_6 7 (1 + cpref_7_0.length) cseg_7_1 cr_7_0 = cr_7_1 := by decide +kernel

end TrajT1Lo
end BuchstabSwitchingK2.FiniteSlabs


namespace BuchstabSwitchingK2.FiniteSlabs
namespace TrajT1Lo

set_option maxRecDepth 16384 in
theorem crstep_7_2 : addCountBin18.loopR c_6 7 (1 + cpref_7_1.length) cseg_7_2 cr_7_1 = cr_7_2 := by decide +kernel

end TrajT1Lo
end BuchstabSwitchingK2.FiniteSlabs


namespace BuchstabSwitchingK2.FiniteSlabs
namespace TrajT1Lo

set_option maxRecDepth 16384 in
theorem crstep_7_3 : addCountBin18.loopR c_6 7 (1 + cpref_7_2.length) cseg_7_3 cr_7_2 = cr_7_3 := by decide +kernel

end TrajT1Lo
end BuchstabSwitchingK2.FiniteSlabs


namespace BuchstabSwitchingK2.FiniteSlabs
namespace TrajT1Lo

set_option maxRecDepth 16384 in
theorem crstep_7_4 : addCountBin18.loopR c_6 7 (1 + cpref_7_3.length) cseg_7_4 cr_7_3 = cr_7_4 := by decide +kernel

end TrajT1Lo
end BuchstabSwitchingK2.FiniteSlabs


namespace BuchstabSwitchingK2.FiniteSlabs
namespace TrajT1Lo

set_option maxRecDepth 16384 in
theorem crstep_7_5 : addCountBin18.loopR c_6 7 (1 + cpref_7_4.length) cseg_7_5 cr_7_4 = cr_7_5 := by decide +kernel

end TrajT1Lo
end BuchstabSwitchingK2.FiniteSlabs


namespace BuchstabSwitchingK2.FiniteSlabs
namespace TrajT1Lo

set_option maxRecDepth 16384 in
theorem crstep_7_6 : addCountBin18.loopR c_6 7 (1 + cpref_7_5.length) cseg_7_6 cr_7_5 = cr_7_6 := by decide +kernel

end TrajT1Lo
end BuchstabSwitchingK2.FiniteSlabs


namespace BuchstabSwitchingK2.FiniteSlabs
namespace TrajT1Lo

set_option maxRecDepth 16384 in
theorem crstep_7_7 : addCountBin18.loopR c_6 7 (1 + cpref_7_6.length) cseg_7_7 cr_7_6 = cr_7_7 := by decide +kernel

end TrajT1Lo
end BuchstabSwitchingK2.FiniteSlabs


namespace BuchstabSwitchingK2.FiniteSlabs
namespace TrajT1Lo

set_option maxRecDepth 16384 in
theorem crstep_7_8 : addCountBin18.loopR c_6 7 (1 + cpref_7_7.length) cseg_7_8 cr_7_7 = c_7 := by decide +kernel
set_option maxRecDepth 16384 in
theorem cnonempty_7 : c_6.1.isEmpty = false := by decide
set_option maxRecDepth 16384 in
theorem crmax_7 : ((c_6.1.length - 1) / 7 == 0) = false := by decide
set_option maxRecDepth 16384 in
theorem ccoeffs_7 : binCountCoeffs18 (bins18For 1 7) ((c_6.1.length - 1) / 7) = cpref_7_8 := by decide +kernel

end TrajT1Lo
end BuchstabSwitchingK2.FiniteSlabs


namespace BuchstabSwitchingK2.FiniteSlabs
namespace TrajT1Lo

set_option maxRecDepth 16384 in
theorem crstep_8_0 : addCountBin18.loopR c_7 8 1 cpref_8_0 c_7 = cr_8_0 := by decide +kernel

end TrajT1Lo
end BuchstabSwitchingK2.FiniteSlabs


namespace BuchstabSwitchingK2.FiniteSlabs
namespace TrajT1Lo

set_option maxRecDepth 16384 in
theorem crstep_8_1 : addCountBin18.loopR c_7 8 (1 + cpref_8_0.length) cseg_8_1 cr_8_0 = cr_8_1 := by decide +kernel

end TrajT1Lo
end BuchstabSwitchingK2.FiniteSlabs


namespace BuchstabSwitchingK2.FiniteSlabs
namespace TrajT1Lo

set_option maxRecDepth 16384 in
theorem crstep_8_2 : addCountBin18.loopR c_7 8 (1 + cpref_8_1.length) cseg_8_2 cr_8_1 = cr_8_2 := by decide +kernel

end TrajT1Lo
end BuchstabSwitchingK2.FiniteSlabs


namespace BuchstabSwitchingK2.FiniteSlabs
namespace TrajT1Lo

set_option maxRecDepth 16384 in
theorem crstep_8_3 : addCountBin18.loopR c_7 8 (1 + cpref_8_2.length) cseg_8_3 cr_8_2 = cr_8_3 := by decide +kernel

end TrajT1Lo
end BuchstabSwitchingK2.FiniteSlabs


namespace BuchstabSwitchingK2.FiniteSlabs
namespace TrajT1Lo

set_option maxRecDepth 16384 in
theorem crstep_8_4 : addCountBin18.loopR c_7 8 (1 + cpref_8_3.length) cseg_8_4 cr_8_3 = cr_8_4 := by decide +kernel

end TrajT1Lo
end BuchstabSwitchingK2.FiniteSlabs


namespace BuchstabSwitchingK2.FiniteSlabs
namespace TrajT1Lo

set_option maxRecDepth 16384 in
theorem crstep_8_5 : addCountBin18.loopR c_7 8 (1 + cpref_8_4.length) cseg_8_5 cr_8_4 = cr_8_5 := by decide +kernel

end TrajT1Lo
end BuchstabSwitchingK2.FiniteSlabs


namespace BuchstabSwitchingK2.FiniteSlabs
namespace TrajT1Lo

set_option maxRecDepth 16384 in
theorem crstep_8_6 : addCountBin18.loopR c_7 8 (1 + cpref_8_5.length) cseg_8_6 cr_8_5 = cr_8_6 := by decide +kernel

end TrajT1Lo
end BuchstabSwitchingK2.FiniteSlabs


namespace BuchstabSwitchingK2.FiniteSlabs
namespace TrajT1Lo

set_option maxRecDepth 16384 in
theorem crstep_8_7 : addCountBin18.loopR c_7 8 (1 + cpref_8_6.length) cseg_8_7 cr_8_6 = c_8 := by decide +kernel
set_option maxRecDepth 16384 in
theorem cnonempty_8 : c_7.1.isEmpty = false := by decide
set_option maxRecDepth 16384 in
theorem crmax_8 : ((c_7.1.length - 1) / 8 == 0) = false := by decide
set_option maxRecDepth 16384 in
theorem ccoeffs_8 : binCountCoeffs18 (bins18For 1 8) ((c_7.1.length - 1) / 8) = cpref_8_7 := by decide +kernel

end TrajT1Lo
end BuchstabSwitchingK2.FiniteSlabs


namespace BuchstabSwitchingK2.FiniteSlabs
namespace TrajT1Lo

set_option maxRecDepth 16384 in
theorem crstep_9_0 : addCountBin18.loopR c_8 9 1 cpref_9_0 c_8 = cr_9_0 := by decide +kernel

end TrajT1Lo
end BuchstabSwitchingK2.FiniteSlabs


namespace BuchstabSwitchingK2.FiniteSlabs
namespace TrajT1Lo

set_option maxRecDepth 16384 in
theorem crstep_9_1 : addCountBin18.loopR c_8 9 (1 + cpref_9_0.length) cseg_9_1 cr_9_0 = cr_9_1 := by decide +kernel

end TrajT1Lo
end BuchstabSwitchingK2.FiniteSlabs


namespace BuchstabSwitchingK2.FiniteSlabs
namespace TrajT1Lo

set_option maxRecDepth 16384 in
theorem crstep_9_2 : addCountBin18.loopR c_8 9 (1 + cpref_9_1.length) cseg_9_2 cr_9_1 = cr_9_2 := by decide +kernel

end TrajT1Lo
end BuchstabSwitchingK2.FiniteSlabs


namespace BuchstabSwitchingK2.FiniteSlabs
namespace TrajT1Lo

set_option maxRecDepth 16384 in
theorem crstep_9_3 : addCountBin18.loopR c_8 9 (1 + cpref_9_2.length) cseg_9_3 cr_9_2 = cr_9_3 := by decide +kernel

end TrajT1Lo
end BuchstabSwitchingK2.FiniteSlabs


namespace BuchstabSwitchingK2.FiniteSlabs
namespace TrajT1Lo

set_option maxRecDepth 16384 in
theorem crstep_9_4 : addCountBin18.loopR c_8 9 (1 + cpref_9_3.length) cseg_9_4 cr_9_3 = cr_9_4 := by decide +kernel

end TrajT1Lo
end BuchstabSwitchingK2.FiniteSlabs


namespace BuchstabSwitchingK2.FiniteSlabs
namespace TrajT1Lo

set_option maxRecDepth 16384 in
theorem crstep_9_5 : addCountBin18.loopR c_8 9 (1 + cpref_9_4.length) cseg_9_5 cr_9_4 = cr_9_5 := by decide +kernel

end TrajT1Lo
end BuchstabSwitchingK2.FiniteSlabs


namespace BuchstabSwitchingK2.FiniteSlabs
namespace TrajT1Lo

set_option maxRecDepth 16384 in
theorem crstep_9_6 : addCountBin18.loopR c_8 9 (1 + cpref_9_5.length) cseg_9_6 cr_9_5 = c_9 := by decide +kernel
set_option maxRecDepth 16384 in
theorem cnonempty_9 : c_8.1.isEmpty = false := by decide
set_option maxRecDepth 16384 in
theorem crmax_9 : ((c_8.1.length - 1) / 9 == 0) = false := by decide
set_option maxRecDepth 16384 in
theorem ccoeffs_9 : binCountCoeffs18 (bins18For 1 9) ((c_8.1.length - 1) / 9) = cpref_9_6 := by decide +kernel

end TrajT1Lo
end BuchstabSwitchingK2.FiniteSlabs


namespace BuchstabSwitchingK2.FiniteSlabs
namespace TrajT1Lo

set_option maxRecDepth 16384 in
theorem crstep_10_0 : addCountBin18.loopR c_9 10 1 cpref_10_0 c_9 = cr_10_0 := by decide +kernel

end TrajT1Lo
end BuchstabSwitchingK2.FiniteSlabs


namespace BuchstabSwitchingK2.FiniteSlabs
namespace TrajT1Lo

set_option maxRecDepth 16384 in
theorem crstep_10_1 : addCountBin18.loopR c_9 10 (1 + cpref_10_0.length) cseg_10_1 cr_10_0 = cr_10_1 := by decide +kernel

end TrajT1Lo
end BuchstabSwitchingK2.FiniteSlabs


namespace BuchstabSwitchingK2.FiniteSlabs
namespace TrajT1Lo

set_option maxRecDepth 16384 in
theorem crstep_10_2 : addCountBin18.loopR c_9 10 (1 + cpref_10_1.length) cseg_10_2 cr_10_1 = cr_10_2 := by decide +kernel

end TrajT1Lo
end BuchstabSwitchingK2.FiniteSlabs


namespace BuchstabSwitchingK2.FiniteSlabs
namespace TrajT1Lo

set_option maxRecDepth 16384 in
theorem crstep_10_3 : addCountBin18.loopR c_9 10 (1 + cpref_10_2.length) cseg_10_3 cr_10_2 = cr_10_3 := by decide +kernel

end TrajT1Lo
end BuchstabSwitchingK2.FiniteSlabs


namespace BuchstabSwitchingK2.FiniteSlabs
namespace TrajT1Lo

set_option maxRecDepth 16384 in
theorem crstep_10_4 : addCountBin18.loopR c_9 10 (1 + cpref_10_3.length) cseg_10_4 cr_10_3 = cr_10_4 := by decide +kernel

end TrajT1Lo
end BuchstabSwitchingK2.FiniteSlabs
