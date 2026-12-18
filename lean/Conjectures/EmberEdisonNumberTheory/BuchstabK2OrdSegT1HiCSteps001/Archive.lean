import Conjectures.EmberEdisonNumberTheory.BuchstabK2FineOrdinaryDpFast.BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.LoopRSplit
import Conjectures.EmberEdisonNumberTheory.BuchstabK2FineOrdinaryDpFast.BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.StepHelpers
import Conjectures.EmberEdisonNumberTheory.BuchstabK2OrdSegT1HiCData001.Archive
import Conjectures.EmberEdisonNumberTheory.BuchstabK2OrdSegT1HiCData040.Archive
import Conjectures.EmberEdisonNumberTheory.BuchstabK2OrdSegT1HiCData043.Archive
import Conjectures.EmberEdisonNumberTheory.BuchstabK2OrdSegT1HiCData046.Archive
import Conjectures.EmberEdisonNumberTheory.BuchstabK2OrdSegT1HiCData047.Archive
import Conjectures.EmberEdisonNumberTheory.BuchstabK2OrdSegT1HiCData051.Archive
import Conjectures.EmberEdisonNumberTheory.BuchstabK2OrdSegT1HiCData053.Archive
import Conjectures.EmberEdisonNumberTheory.BuchstabK2OrdSegT1HiCData054.Archive
import Conjectures.EmberEdisonNumberTheory.BuchstabK2OrdSegT1HiCData055.Archive


namespace BuchstabSwitchingK2.FiniteSlabs
namespace TrajT1Hi

set_option maxRecDepth 16384 in
theorem cstep_2 : runCountDp18.go (bins18For 1) (2 - 0) (0 + 1) c_0 = c_2 := by decide +kernel

end TrajT1Hi
end BuchstabSwitchingK2.FiniteSlabs


namespace BuchstabSwitchingK2.FiniteSlabs
namespace TrajT1Hi

set_option maxRecDepth 16384 in
theorem crstep_3_0 : addCountBin18.loopR c_2 3 1 cpref_3_0 c_2 = cr_3_0 := by decide +kernel

end TrajT1Hi
end BuchstabSwitchingK2.FiniteSlabs


namespace BuchstabSwitchingK2.FiniteSlabs
namespace TrajT1Hi

set_option maxRecDepth 16384 in
theorem crstep_3_1 : addCountBin18.loopR c_2 3 (1 + cpref_3_0.length) cseg_3_1 cr_3_0 = c_3 := by decide +kernel
set_option maxRecDepth 16384 in
theorem cnonempty_3 : c_2.1.isEmpty = false := by decide
set_option maxRecDepth 16384 in
theorem crmax_3 : ((c_2.1.length - 1) / 3 == 0) = false := by decide
set_option maxRecDepth 16384 in
theorem ccoeffs_3 : binCountCoeffs18 (bins18For 1 3) ((c_2.1.length - 1) / 3) = cpref_3_1 := by decide +kernel

end TrajT1Hi
end BuchstabSwitchingK2.FiniteSlabs


namespace BuchstabSwitchingK2.FiniteSlabs
namespace TrajT1Hi

set_option maxRecDepth 16384 in
theorem crstep_4_0 : addCountBin18.loopR c_3 4 1 cpref_4_0 c_3 = cr_4_0 := by decide +kernel

end TrajT1Hi
end BuchstabSwitchingK2.FiniteSlabs


namespace BuchstabSwitchingK2.FiniteSlabs
namespace TrajT1Hi

set_option maxRecDepth 16384 in
theorem crstep_4_1 : addCountBin18.loopR c_3 4 (1 + cpref_4_0.length) cseg_4_1 cr_4_0 = cr_4_1 := by decide +kernel

end TrajT1Hi
end BuchstabSwitchingK2.FiniteSlabs


namespace BuchstabSwitchingK2.FiniteSlabs
namespace TrajT1Hi

set_option maxRecDepth 16384 in
theorem crstep_4_2 : addCountBin18.loopR c_3 4 (1 + cpref_4_1.length) cseg_4_2 cr_4_1 = c_4 := by decide +kernel
set_option maxRecDepth 16384 in
theorem cnonempty_4 : c_3.1.isEmpty = false := by decide
set_option maxRecDepth 16384 in
theorem crmax_4 : ((c_3.1.length - 1) / 4 == 0) = false := by decide
set_option maxRecDepth 16384 in
theorem ccoeffs_4 : binCountCoeffs18 (bins18For 1 4) ((c_3.1.length - 1) / 4) = cpref_4_2 := by decide +kernel

end TrajT1Hi
end BuchstabSwitchingK2.FiniteSlabs


namespace BuchstabSwitchingK2.FiniteSlabs
namespace TrajT1Hi

set_option maxRecDepth 16384 in
theorem crstep_5_0 : addCountBin18.loopR c_4 5 1 cpref_5_0 c_4 = cr_5_0 := by decide +kernel

end TrajT1Hi
end BuchstabSwitchingK2.FiniteSlabs


namespace BuchstabSwitchingK2.FiniteSlabs
namespace TrajT1Hi

set_option maxRecDepth 16384 in
theorem crstep_5_1 : addCountBin18.loopR c_4 5 (1 + cpref_5_0.length) cseg_5_1 cr_5_0 = cr_5_1 := by decide +kernel

end TrajT1Hi
end BuchstabSwitchingK2.FiniteSlabs


namespace BuchstabSwitchingK2.FiniteSlabs
namespace TrajT1Hi

set_option maxRecDepth 16384 in
theorem crstep_5_2 : addCountBin18.loopR c_4 5 (1 + cpref_5_1.length) cseg_5_2 cr_5_1 = cr_5_2 := by decide +kernel

end TrajT1Hi
end BuchstabSwitchingK2.FiniteSlabs


namespace BuchstabSwitchingK2.FiniteSlabs
namespace TrajT1Hi

set_option maxRecDepth 16384 in
theorem crstep_5_3 : addCountBin18.loopR c_4 5 (1 + cpref_5_2.length) cseg_5_3 cr_5_2 = cr_5_3 := by decide +kernel

end TrajT1Hi
end BuchstabSwitchingK2.FiniteSlabs


namespace BuchstabSwitchingK2.FiniteSlabs
namespace TrajT1Hi

set_option maxRecDepth 16384 in
theorem crstep_5_4 : addCountBin18.loopR c_4 5 (1 + cpref_5_3.length) cseg_5_4 cr_5_3 = cr_5_4 := by decide +kernel

end TrajT1Hi
end BuchstabSwitchingK2.FiniteSlabs


namespace BuchstabSwitchingK2.FiniteSlabs
namespace TrajT1Hi

set_option maxRecDepth 16384 in
theorem crstep_5_5 : addCountBin18.loopR c_4 5 (1 + cpref_5_4.length) cseg_5_5 cr_5_4 = c_5 := by decide +kernel
set_option maxRecDepth 16384 in
theorem cnonempty_5 : c_4.1.isEmpty = false := by decide
set_option maxRecDepth 16384 in
theorem crmax_5 : ((c_4.1.length - 1) / 5 == 0) = false := by decide
set_option maxRecDepth 16384 in
theorem ccoeffs_5 : binCountCoeffs18 (bins18For 1 5) ((c_4.1.length - 1) / 5) = cpref_5_5 := by decide +kernel

end TrajT1Hi
end BuchstabSwitchingK2.FiniteSlabs


namespace BuchstabSwitchingK2.FiniteSlabs
namespace TrajT1Hi

set_option maxRecDepth 16384 in
theorem crstep_6_0 : addCountBin18.loopR c_5 6 1 cpref_6_0 c_5 = cr_6_0 := by decide +kernel

end TrajT1Hi
end BuchstabSwitchingK2.FiniteSlabs


namespace BuchstabSwitchingK2.FiniteSlabs
namespace TrajT1Hi

set_option maxRecDepth 16384 in
theorem crstep_6_1 : addCountBin18.loopR c_5 6 (1 + cpref_6_0.length) cseg_6_1 cr_6_0 = cr_6_1 := by decide +kernel

end TrajT1Hi
end BuchstabSwitchingK2.FiniteSlabs


namespace BuchstabSwitchingK2.FiniteSlabs
namespace TrajT1Hi

set_option maxRecDepth 16384 in
theorem crstep_6_2 : addCountBin18.loopR c_5 6 (1 + cpref_6_1.length) cseg_6_2 cr_6_1 = cr_6_2 := by decide +kernel

end TrajT1Hi
end BuchstabSwitchingK2.FiniteSlabs


namespace BuchstabSwitchingK2.FiniteSlabs
namespace TrajT1Hi

set_option maxRecDepth 16384 in
theorem crstep_6_3 : addCountBin18.loopR c_5 6 (1 + cpref_6_2.length) cseg_6_3 cr_6_2 = cr_6_3 := by decide +kernel

end TrajT1Hi
end BuchstabSwitchingK2.FiniteSlabs


namespace BuchstabSwitchingK2.FiniteSlabs
namespace TrajT1Hi

set_option maxRecDepth 16384 in
theorem crstep_6_4 : addCountBin18.loopR c_5 6 (1 + cpref_6_3.length) cseg_6_4 cr_6_3 = cr_6_4 := by decide +kernel

end TrajT1Hi
end BuchstabSwitchingK2.FiniteSlabs


namespace BuchstabSwitchingK2.FiniteSlabs
namespace TrajT1Hi

set_option maxRecDepth 16384 in
theorem crstep_6_5 : addCountBin18.loopR c_5 6 (1 + cpref_6_4.length) cseg_6_5 cr_6_4 = cr_6_5 := by decide +kernel

end TrajT1Hi
end BuchstabSwitchingK2.FiniteSlabs


namespace BuchstabSwitchingK2.FiniteSlabs
namespace TrajT1Hi

set_option maxRecDepth 16384 in
theorem crstep_6_6 : addCountBin18.loopR c_5 6 (1 + cpref_6_5.length) cseg_6_6 cr_6_5 = cr_6_6 := by decide +kernel

end TrajT1Hi
end BuchstabSwitchingK2.FiniteSlabs


namespace BuchstabSwitchingK2.FiniteSlabs
namespace TrajT1Hi

set_option maxRecDepth 16384 in
theorem crstep_6_7 : addCountBin18.loopR c_5 6 (1 + cpref_6_6.length) cseg_6_7 cr_6_6 = cr_6_7 := by decide +kernel

end TrajT1Hi
end BuchstabSwitchingK2.FiniteSlabs


namespace BuchstabSwitchingK2.FiniteSlabs
namespace TrajT1Hi

set_option maxRecDepth 16384 in
theorem crstep_6_8 : addCountBin18.loopR c_5 6 (1 + cpref_6_7.length) cseg_6_8 cr_6_7 = cr_6_8 := by decide +kernel

end TrajT1Hi
end BuchstabSwitchingK2.FiniteSlabs


namespace BuchstabSwitchingK2.FiniteSlabs
namespace TrajT1Hi

set_option maxRecDepth 16384 in
theorem crstep_6_9 : addCountBin18.loopR c_5 6 (1 + cpref_6_8.length) cseg_6_9 cr_6_8 = cr_6_9 := by decide +kernel

end TrajT1Hi
end BuchstabSwitchingK2.FiniteSlabs


namespace BuchstabSwitchingK2.FiniteSlabs
namespace TrajT1Hi

set_option maxRecDepth 16384 in
theorem crstep_6_10 : addCountBin18.loopR c_5 6 (1 + cpref_6_9.length) cseg_6_10 cr_6_9 = cr_6_10 := by decide +kernel

end TrajT1Hi
end BuchstabSwitchingK2.FiniteSlabs


namespace BuchstabSwitchingK2.FiniteSlabs
namespace TrajT1Hi

set_option maxRecDepth 16384 in
theorem crstep_6_11 : addCountBin18.loopR c_5 6 (1 + cpref_6_10.length) cseg_6_11 cr_6_10 = cr_6_11 := by decide +kernel

end TrajT1Hi
end BuchstabSwitchingK2.FiniteSlabs


namespace BuchstabSwitchingK2.FiniteSlabs
namespace TrajT1Hi

set_option maxRecDepth 16384 in
theorem crstep_6_12 : addCountBin18.loopR c_5 6 (1 + cpref_6_11.length) cseg_6_12 cr_6_11 = cr_6_12 := by decide +kernel

end TrajT1Hi
end BuchstabSwitchingK2.FiniteSlabs


namespace BuchstabSwitchingK2.FiniteSlabs
namespace TrajT1Hi

set_option maxRecDepth 16384 in
theorem crstep_6_13 : addCountBin18.loopR c_5 6 (1 + cpref_6_12.length) cseg_6_13 cr_6_12 = c_6 := by decide +kernel
set_option maxRecDepth 16384 in
theorem cnonempty_6 : c_5.1.isEmpty = false := by decide
set_option maxRecDepth 16384 in
theorem crmax_6 : ((c_5.1.length - 1) / 6 == 0) = false := by decide
set_option maxRecDepth 16384 in
theorem ccoeffs_6 : binCountCoeffs18 (bins18For 1 6) ((c_5.1.length - 1) / 6) = cpref_6_13 := by decide +kernel

end TrajT1Hi
end BuchstabSwitchingK2.FiniteSlabs


namespace BuchstabSwitchingK2.FiniteSlabs
namespace TrajT1Hi

set_option maxRecDepth 16384 in
theorem crstep_7_0 : addCountBin18.loopR c_6 7 1 cpref_7_0 c_6 = cr_7_0 := by decide +kernel

end TrajT1Hi
end BuchstabSwitchingK2.FiniteSlabs


namespace BuchstabSwitchingK2.FiniteSlabs
namespace TrajT1Hi

set_option maxRecDepth 16384 in
theorem crstep_7_1 : addCountBin18.loopR c_6 7 (1 + cpref_7_0.length) cseg_7_1 cr_7_0 = cr_7_1 := by decide +kernel

end TrajT1Hi
end BuchstabSwitchingK2.FiniteSlabs


namespace BuchstabSwitchingK2.FiniteSlabs
namespace TrajT1Hi

set_option maxRecDepth 16384 in
theorem crstep_7_2 : addCountBin18.loopR c_6 7 (1 + cpref_7_1.length) cseg_7_2 cr_7_1 = cr_7_2 := by decide +kernel

end TrajT1Hi
end BuchstabSwitchingK2.FiniteSlabs


namespace BuchstabSwitchingK2.FiniteSlabs
namespace TrajT1Hi

set_option maxRecDepth 16384 in
theorem crstep_7_3 : addCountBin18.loopR c_6 7 (1 + cpref_7_2.length) cseg_7_3 cr_7_2 = cr_7_3 := by decide +kernel

end TrajT1Hi
end BuchstabSwitchingK2.FiniteSlabs


namespace BuchstabSwitchingK2.FiniteSlabs
namespace TrajT1Hi

set_option maxRecDepth 16384 in
theorem crstep_7_4 : addCountBin18.loopR c_6 7 (1 + cpref_7_3.length) cseg_7_4 cr_7_3 = cr_7_4 := by decide +kernel

end TrajT1Hi
end BuchstabSwitchingK2.FiniteSlabs


namespace BuchstabSwitchingK2.FiniteSlabs
namespace TrajT1Hi

set_option maxRecDepth 16384 in
theorem crstep_7_5 : addCountBin18.loopR c_6 7 (1 + cpref_7_4.length) cseg_7_5 cr_7_4 = cr_7_5 := by decide +kernel

end TrajT1Hi
end BuchstabSwitchingK2.FiniteSlabs


namespace BuchstabSwitchingK2.FiniteSlabs
namespace TrajT1Hi

set_option maxRecDepth 16384 in
theorem crstep_7_6 : addCountBin18.loopR c_6 7 (1 + cpref_7_5.length) cseg_7_6 cr_7_5 = cr_7_6 := by decide +kernel

end TrajT1Hi
end BuchstabSwitchingK2.FiniteSlabs


namespace BuchstabSwitchingK2.FiniteSlabs
namespace TrajT1Hi

set_option maxRecDepth 16384 in
theorem crstep_7_7 : addCountBin18.loopR c_6 7 (1 + cpref_7_6.length) cseg_7_7 cr_7_6 = cr_7_7 := by decide +kernel

end TrajT1Hi
end BuchstabSwitchingK2.FiniteSlabs


namespace BuchstabSwitchingK2.FiniteSlabs
namespace TrajT1Hi

set_option maxRecDepth 16384 in
theorem crstep_7_8 : addCountBin18.loopR c_6 7 (1 + cpref_7_7.length) cseg_7_8 cr_7_7 = cr_7_8 := by decide +kernel

end TrajT1Hi
end BuchstabSwitchingK2.FiniteSlabs


namespace BuchstabSwitchingK2.FiniteSlabs
namespace TrajT1Hi

set_option maxRecDepth 16384 in
theorem crstep_7_9 : addCountBin18.loopR c_6 7 (1 + cpref_7_8.length) cseg_7_9 cr_7_8 = cr_7_9 := by decide +kernel

end TrajT1Hi
end BuchstabSwitchingK2.FiniteSlabs


namespace BuchstabSwitchingK2.FiniteSlabs
namespace TrajT1Hi

set_option maxRecDepth 16384 in
theorem crstep_7_10 : addCountBin18.loopR c_6 7 (1 + cpref_7_9.length) cseg_7_10 cr_7_9 = cr_7_10 := by decide +kernel

end TrajT1Hi
end BuchstabSwitchingK2.FiniteSlabs


namespace BuchstabSwitchingK2.FiniteSlabs
namespace TrajT1Hi

set_option maxRecDepth 16384 in
theorem crstep_7_11 : addCountBin18.loopR c_6 7 (1 + cpref_7_10.length) cseg_7_11 cr_7_10 = cr_7_11 := by decide +kernel

end TrajT1Hi
end BuchstabSwitchingK2.FiniteSlabs


namespace BuchstabSwitchingK2.FiniteSlabs
namespace TrajT1Hi

set_option maxRecDepth 16384 in
theorem crstep_7_12 : addCountBin18.loopR c_6 7 (1 + cpref_7_11.length) cseg_7_12 cr_7_11 = cr_7_12 := by decide +kernel

end TrajT1Hi
end BuchstabSwitchingK2.FiniteSlabs


namespace BuchstabSwitchingK2.FiniteSlabs
namespace TrajT1Hi

set_option maxRecDepth 16384 in
theorem crstep_7_13 : addCountBin18.loopR c_6 7 (1 + cpref_7_12.length) cseg_7_13 cr_7_12 = cr_7_13 := by decide +kernel

end TrajT1Hi
end BuchstabSwitchingK2.FiniteSlabs


namespace BuchstabSwitchingK2.FiniteSlabs
namespace TrajT1Hi

set_option maxRecDepth 16384 in
theorem crstep_7_14 : addCountBin18.loopR c_6 7 (1 + cpref_7_13.length) cseg_7_14 cr_7_13 = cr_7_14 := by decide +kernel

end TrajT1Hi
end BuchstabSwitchingK2.FiniteSlabs


namespace BuchstabSwitchingK2.FiniteSlabs
namespace TrajT1Hi

set_option maxRecDepth 16384 in
theorem crstep_7_15 : addCountBin18.loopR c_6 7 (1 + cpref_7_14.length) cseg_7_15 cr_7_14 = cr_7_15 := by decide +kernel

end TrajT1Hi
end BuchstabSwitchingK2.FiniteSlabs


namespace BuchstabSwitchingK2.FiniteSlabs
namespace TrajT1Hi

set_option maxRecDepth 16384 in
theorem crstep_7_16 : addCountBin18.loopR c_6 7 (1 + cpref_7_15.length) cseg_7_16 cr_7_15 = cr_7_16 := by decide +kernel

end TrajT1Hi
end BuchstabSwitchingK2.FiniteSlabs


namespace BuchstabSwitchingK2.FiniteSlabs
namespace TrajT1Hi

set_option maxRecDepth 16384 in
theorem crstep_7_17 : addCountBin18.loopR c_6 7 (1 + cpref_7_16.length) cseg_7_17 cr_7_16 = cr_7_17 := by decide +kernel

end TrajT1Hi
end BuchstabSwitchingK2.FiniteSlabs
