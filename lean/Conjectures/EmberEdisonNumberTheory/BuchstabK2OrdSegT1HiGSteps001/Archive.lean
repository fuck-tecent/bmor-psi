import Conjectures.EmberEdisonNumberTheory.BuchstabK2FineOrdinaryDpFast.BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.LoopRSplit
import Conjectures.EmberEdisonNumberTheory.BuchstabK2FineOrdinaryDpFast.BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.StepHelpers
import Conjectures.EmberEdisonNumberTheory.BuchstabK2OrdSegT1HiGData019.Archive
import Conjectures.EmberEdisonNumberTheory.BuchstabK2OrdSegT1HiGData026.Archive
import Conjectures.EmberEdisonNumberTheory.BuchstabK2OrdSegT1HiGData040.Archive
import Conjectures.EmberEdisonNumberTheory.BuchstabK2OrdSegT1HiGData042.Archive
import Conjectures.EmberEdisonNumberTheory.BuchstabK2OrdSegT1HiGData057.Archive


namespace BuchstabSwitchingK2.FiniteSlabs
namespace TrajT1Hi

set_option maxRecDepth 16384 in
theorem gstep_1 : runGapDp18.go (bins18For 1) 1962 (1 - 0) (0 + 1) g_0 = g_1 := by decide +kernel

end TrajT1Hi
end BuchstabSwitchingK2.FiniteSlabs


namespace BuchstabSwitchingK2.FiniteSlabs
namespace TrajT1Hi

set_option maxRecDepth 16384 in
theorem grstep_2_0 : addGapBin18.loopR g_1 2 1 gpref_2_0 g_1 = gr_2_0 := by decide +kernel

end TrajT1Hi
end BuchstabSwitchingK2.FiniteSlabs


namespace BuchstabSwitchingK2.FiniteSlabs
namespace TrajT1Hi

set_option maxRecDepth 16384 in
theorem grstep_2_1 : addGapBin18.loopR g_1 2 (1 + gpref_2_0.length) gseg_2_1 gr_2_0 = gr_2_1 := by decide +kernel
set_option maxRecDepth 16384 in
theorem gnonempty_2 : g_1.1.isEmpty = false := by decide
set_option maxRecDepth 16384 in
theorem gactive_2 : (1962 / 2 == 0 || ((bins18For 1 2).smallPrimes.isEmpty && bleInt (bins18For 1 2).restMassHi 0)) = false := by decide
set_option maxRecDepth 16384 in
theorem gsurv_2 : bleInt (bins18For 1 2).survLo18 0 = false := by decide
set_option maxRecDepth 16384 in
theorem gcoeffs_2 : (binElemCoeffs18 (bins18For 1 2) (1962 / 2)).tail = gpref_2_1 := by decide +kernel
set_option maxRecDepth 16384 in
theorem gfin_2 : (gr_2_1.1.map fun v => ceilDiv (v * S28) (bins18For 1 2).survLo18, gr_2_1.2.map fun v => ceilDiv (v * S28) (bins18For 1 2).survLo18) = g_2 := by decide +kernel

end TrajT1Hi
end BuchstabSwitchingK2.FiniteSlabs


namespace BuchstabSwitchingK2.FiniteSlabs
namespace TrajT1Hi

set_option maxRecDepth 16384 in
theorem grstep_3_0 : addGapBin18.loopR g_2 3 1 gpref_3_0 g_2 = gr_3_0 := by decide +kernel

end TrajT1Hi
end BuchstabSwitchingK2.FiniteSlabs


namespace BuchstabSwitchingK2.FiniteSlabs
namespace TrajT1Hi

set_option maxRecDepth 16384 in
theorem grstep_3_1 : addGapBin18.loopR g_2 3 (1 + gpref_3_0.length) gseg_3_1 gr_3_0 = gr_3_1 := by decide +kernel
set_option maxRecDepth 16384 in
theorem gnonempty_3 : g_2.1.isEmpty = false := by decide
set_option maxRecDepth 16384 in
theorem gactive_3 : (1962 / 3 == 0 || ((bins18For 1 3).smallPrimes.isEmpty && bleInt (bins18For 1 3).restMassHi 0)) = false := by decide
set_option maxRecDepth 16384 in
theorem gsurv_3 : bleInt (bins18For 1 3).survLo18 0 = false := by decide
set_option maxRecDepth 16384 in
theorem gcoeffs_3 : (binElemCoeffs18 (bins18For 1 3) (1962 / 3)).tail = gpref_3_1 := by decide +kernel
set_option maxRecDepth 16384 in
theorem gfin_3 : (gr_3_1.1.map fun v => ceilDiv (v * S28) (bins18For 1 3).survLo18, gr_3_1.2.map fun v => ceilDiv (v * S28) (bins18For 1 3).survLo18) = g_3 := by decide +kernel

end TrajT1Hi
end BuchstabSwitchingK2.FiniteSlabs


namespace BuchstabSwitchingK2.FiniteSlabs
namespace TrajT1Hi

set_option maxRecDepth 16384 in
theorem grstep_4_0 : addGapBin18.loopR g_3 4 1 gpref_4_0 g_3 = gr_4_0 := by decide +kernel

end TrajT1Hi
end BuchstabSwitchingK2.FiniteSlabs


namespace BuchstabSwitchingK2.FiniteSlabs
namespace TrajT1Hi

set_option maxRecDepth 16384 in
theorem grstep_4_1 : addGapBin18.loopR g_3 4 (1 + gpref_4_0.length) gseg_4_1 gr_4_0 = gr_4_1 := by decide +kernel

end TrajT1Hi
end BuchstabSwitchingK2.FiniteSlabs


namespace BuchstabSwitchingK2.FiniteSlabs
namespace TrajT1Hi

set_option maxRecDepth 16384 in
theorem grstep_4_2 : addGapBin18.loopR g_3 4 (1 + gpref_4_1.length) gseg_4_2 gr_4_1 = gr_4_2 := by decide +kernel

end TrajT1Hi
end BuchstabSwitchingK2.FiniteSlabs


namespace BuchstabSwitchingK2.FiniteSlabs
namespace TrajT1Hi

set_option maxRecDepth 16384 in
theorem grstep_4_3 : addGapBin18.loopR g_3 4 (1 + gpref_4_2.length) gseg_4_3 gr_4_2 = gr_4_3 := by decide +kernel
set_option maxRecDepth 16384 in
theorem gnonempty_4 : g_3.1.isEmpty = false := by decide
set_option maxRecDepth 16384 in
theorem gactive_4 : (1962 / 4 == 0 || ((bins18For 1 4).smallPrimes.isEmpty && bleInt (bins18For 1 4).restMassHi 0)) = false := by decide
set_option maxRecDepth 16384 in
theorem gsurv_4 : bleInt (bins18For 1 4).survLo18 0 = false := by decide
set_option maxRecDepth 16384 in
theorem gcoeffs_4 : (binElemCoeffs18 (bins18For 1 4) (1962 / 4)).tail = gpref_4_3 := by decide +kernel
set_option maxRecDepth 16384 in
theorem gfin_4 : (gr_4_3.1.map fun v => ceilDiv (v * S28) (bins18For 1 4).survLo18, gr_4_3.2.map fun v => ceilDiv (v * S28) (bins18For 1 4).survLo18) = g_4 := by decide +kernel

end TrajT1Hi
end BuchstabSwitchingK2.FiniteSlabs


namespace BuchstabSwitchingK2.FiniteSlabs
namespace TrajT1Hi

set_option maxRecDepth 16384 in
theorem grstep_5_0 : addGapBin18.loopR g_4 5 1 gpref_5_0 g_4 = gr_5_0 := by decide +kernel

end TrajT1Hi
end BuchstabSwitchingK2.FiniteSlabs


namespace BuchstabSwitchingK2.FiniteSlabs
namespace TrajT1Hi

set_option maxRecDepth 16384 in
theorem grstep_5_1 : addGapBin18.loopR g_4 5 (1 + gpref_5_0.length) gseg_5_1 gr_5_0 = gr_5_1 := by decide +kernel

end TrajT1Hi
end BuchstabSwitchingK2.FiniteSlabs


namespace BuchstabSwitchingK2.FiniteSlabs
namespace TrajT1Hi

set_option maxRecDepth 16384 in
theorem grstep_5_2 : addGapBin18.loopR g_4 5 (1 + gpref_5_1.length) gseg_5_2 gr_5_1 = gr_5_2 := by decide +kernel

end TrajT1Hi
end BuchstabSwitchingK2.FiniteSlabs


namespace BuchstabSwitchingK2.FiniteSlabs
namespace TrajT1Hi

set_option maxRecDepth 16384 in
theorem grstep_5_3 : addGapBin18.loopR g_4 5 (1 + gpref_5_2.length) gseg_5_3 gr_5_2 = gr_5_3 := by decide +kernel

end TrajT1Hi
end BuchstabSwitchingK2.FiniteSlabs


namespace BuchstabSwitchingK2.FiniteSlabs
namespace TrajT1Hi

set_option maxRecDepth 16384 in
theorem grstep_5_4 : addGapBin18.loopR g_4 5 (1 + gpref_5_3.length) gseg_5_4 gr_5_3 = gr_5_4 := by decide +kernel

end TrajT1Hi
end BuchstabSwitchingK2.FiniteSlabs


namespace BuchstabSwitchingK2.FiniteSlabs
namespace TrajT1Hi

set_option maxRecDepth 16384 in
theorem grstep_5_5 : addGapBin18.loopR g_4 5 (1 + gpref_5_4.length) gseg_5_5 gr_5_4 = gr_5_5 := by decide +kernel

end TrajT1Hi
end BuchstabSwitchingK2.FiniteSlabs


namespace BuchstabSwitchingK2.FiniteSlabs
namespace TrajT1Hi

set_option maxRecDepth 16384 in
theorem grstep_5_6 : addGapBin18.loopR g_4 5 (1 + gpref_5_5.length) gseg_5_6 gr_5_5 = gr_5_6 := by decide +kernel

end TrajT1Hi
end BuchstabSwitchingK2.FiniteSlabs


namespace BuchstabSwitchingK2.FiniteSlabs
namespace TrajT1Hi

set_option maxRecDepth 16384 in
theorem grstep_5_7 : addGapBin18.loopR g_4 5 (1 + gpref_5_6.length) gseg_5_7 gr_5_6 = gr_5_7 := by decide +kernel

end TrajT1Hi
end BuchstabSwitchingK2.FiniteSlabs


namespace BuchstabSwitchingK2.FiniteSlabs
namespace TrajT1Hi

set_option maxRecDepth 16384 in
theorem grstep_5_8 : addGapBin18.loopR g_4 5 (1 + gpref_5_7.length) gseg_5_8 gr_5_7 = gr_5_8 := by decide +kernel
set_option maxRecDepth 16384 in
theorem gnonempty_5 : g_4.1.isEmpty = false := by decide
set_option maxRecDepth 16384 in
theorem gactive_5 : (1962 / 5 == 0 || ((bins18For 1 5).smallPrimes.isEmpty && bleInt (bins18For 1 5).restMassHi 0)) = false := by decide
set_option maxRecDepth 16384 in
theorem gsurv_5 : bleInt (bins18For 1 5).survLo18 0 = false := by decide
set_option maxRecDepth 16384 in
theorem gcoeffs_5 : (binElemCoeffs18 (bins18For 1 5) (1962 / 5)).tail = gpref_5_8 := by decide +kernel
set_option maxRecDepth 16384 in
theorem gfin_5 : (gr_5_8.1.map fun v => ceilDiv (v * S28) (bins18For 1 5).survLo18, gr_5_8.2.map fun v => ceilDiv (v * S28) (bins18For 1 5).survLo18) = g_5 := by decide +kernel

end TrajT1Hi
end BuchstabSwitchingK2.FiniteSlabs


namespace BuchstabSwitchingK2.FiniteSlabs
namespace TrajT1Hi

set_option maxRecDepth 16384 in
theorem grstep_6_0 : addGapBin18.loopR g_5 6 1 gpref_6_0 g_5 = gr_6_0 := by decide +kernel

end TrajT1Hi
end BuchstabSwitchingK2.FiniteSlabs


namespace BuchstabSwitchingK2.FiniteSlabs
namespace TrajT1Hi

set_option maxRecDepth 16384 in
theorem grstep_6_1 : addGapBin18.loopR g_5 6 (1 + gpref_6_0.length) gseg_6_1 gr_6_0 = gr_6_1 := by decide +kernel

end TrajT1Hi
end BuchstabSwitchingK2.FiniteSlabs


namespace BuchstabSwitchingK2.FiniteSlabs
namespace TrajT1Hi

set_option maxRecDepth 16384 in
theorem grstep_6_2 : addGapBin18.loopR g_5 6 (1 + gpref_6_1.length) gseg_6_2 gr_6_1 = gr_6_2 := by decide +kernel

end TrajT1Hi
end BuchstabSwitchingK2.FiniteSlabs


namespace BuchstabSwitchingK2.FiniteSlabs
namespace TrajT1Hi

set_option maxRecDepth 16384 in
theorem grstep_6_3 : addGapBin18.loopR g_5 6 (1 + gpref_6_2.length) gseg_6_3 gr_6_2 = gr_6_3 := by decide +kernel

end TrajT1Hi
end BuchstabSwitchingK2.FiniteSlabs


namespace BuchstabSwitchingK2.FiniteSlabs
namespace TrajT1Hi

set_option maxRecDepth 16384 in
theorem grstep_6_4 : addGapBin18.loopR g_5 6 (1 + gpref_6_3.length) gseg_6_4 gr_6_3 = gr_6_4 := by decide +kernel

end TrajT1Hi
end BuchstabSwitchingK2.FiniteSlabs


namespace BuchstabSwitchingK2.FiniteSlabs
namespace TrajT1Hi

set_option maxRecDepth 16384 in
theorem grstep_6_5 : addGapBin18.loopR g_5 6 (1 + gpref_6_4.length) gseg_6_5 gr_6_4 = gr_6_5 := by decide +kernel

end TrajT1Hi
end BuchstabSwitchingK2.FiniteSlabs


namespace BuchstabSwitchingK2.FiniteSlabs
namespace TrajT1Hi

set_option maxRecDepth 16384 in
theorem grstep_6_6 : addGapBin18.loopR g_5 6 (1 + gpref_6_5.length) gseg_6_6 gr_6_5 = gr_6_6 := by decide +kernel

end TrajT1Hi
end BuchstabSwitchingK2.FiniteSlabs


namespace BuchstabSwitchingK2.FiniteSlabs
namespace TrajT1Hi

set_option maxRecDepth 16384 in
theorem grstep_6_7 : addGapBin18.loopR g_5 6 (1 + gpref_6_6.length) gseg_6_7 gr_6_6 = gr_6_7 := by decide +kernel

end TrajT1Hi
end BuchstabSwitchingK2.FiniteSlabs


namespace BuchstabSwitchingK2.FiniteSlabs
namespace TrajT1Hi

set_option maxRecDepth 16384 in
theorem grstep_6_8 : addGapBin18.loopR g_5 6 (1 + gpref_6_7.length) gseg_6_8 gr_6_7 = gr_6_8 := by decide +kernel

end TrajT1Hi
end BuchstabSwitchingK2.FiniteSlabs


namespace BuchstabSwitchingK2.FiniteSlabs
namespace TrajT1Hi

set_option maxRecDepth 16384 in
theorem grstep_6_9 : addGapBin18.loopR g_5 6 (1 + gpref_6_8.length) gseg_6_9 gr_6_8 = gr_6_9 := by decide +kernel

end TrajT1Hi
end BuchstabSwitchingK2.FiniteSlabs


namespace BuchstabSwitchingK2.FiniteSlabs
namespace TrajT1Hi

set_option maxRecDepth 16384 in
theorem grstep_6_10 : addGapBin18.loopR g_5 6 (1 + gpref_6_9.length) gseg_6_10 gr_6_9 = gr_6_10 := by decide +kernel

end TrajT1Hi
end BuchstabSwitchingK2.FiniteSlabs


namespace BuchstabSwitchingK2.FiniteSlabs
namespace TrajT1Hi

set_option maxRecDepth 16384 in
theorem grstep_6_11 : addGapBin18.loopR g_5 6 (1 + gpref_6_10.length) gseg_6_11 gr_6_10 = gr_6_11 := by decide +kernel

end TrajT1Hi
end BuchstabSwitchingK2.FiniteSlabs


namespace BuchstabSwitchingK2.FiniteSlabs
namespace TrajT1Hi

set_option maxRecDepth 16384 in
theorem grstep_6_12 : addGapBin18.loopR g_5 6 (1 + gpref_6_11.length) gseg_6_12 gr_6_11 = gr_6_12 := by decide +kernel

end TrajT1Hi
end BuchstabSwitchingK2.FiniteSlabs


namespace BuchstabSwitchingK2.FiniteSlabs
namespace TrajT1Hi

set_option maxRecDepth 16384 in
theorem grstep_6_13 : addGapBin18.loopR g_5 6 (1 + gpref_6_12.length) gseg_6_13 gr_6_12 = gr_6_13 := by decide +kernel

end TrajT1Hi
end BuchstabSwitchingK2.FiniteSlabs


namespace BuchstabSwitchingK2.FiniteSlabs
namespace TrajT1Hi

set_option maxRecDepth 16384 in
theorem grstep_6_14 : addGapBin18.loopR g_5 6 (1 + gpref_6_13.length) gseg_6_14 gr_6_13 = gr_6_14 := by decide +kernel

end TrajT1Hi
end BuchstabSwitchingK2.FiniteSlabs


namespace BuchstabSwitchingK2.FiniteSlabs
namespace TrajT1Hi

set_option maxRecDepth 16384 in
theorem grstep_6_15 : addGapBin18.loopR g_5 6 (1 + gpref_6_14.length) gseg_6_15 gr_6_14 = gr_6_15 := by decide +kernel

end TrajT1Hi
end BuchstabSwitchingK2.FiniteSlabs


namespace BuchstabSwitchingK2.FiniteSlabs
namespace TrajT1Hi

set_option maxRecDepth 16384 in
theorem grstep_6_16 : addGapBin18.loopR g_5 6 (1 + gpref_6_15.length) gseg_6_16 gr_6_15 = gr_6_16 := by decide +kernel

end TrajT1Hi
end BuchstabSwitchingK2.FiniteSlabs


namespace BuchstabSwitchingK2.FiniteSlabs
namespace TrajT1Hi

set_option maxRecDepth 16384 in
theorem grstep_6_17 : addGapBin18.loopR g_5 6 (1 + gpref_6_16.length) gseg_6_17 gr_6_16 = gr_6_17 := by decide +kernel

end TrajT1Hi
end BuchstabSwitchingK2.FiniteSlabs


namespace BuchstabSwitchingK2.FiniteSlabs
namespace TrajT1Hi

set_option maxRecDepth 16384 in
theorem grstep_6_18 : addGapBin18.loopR g_5 6 (1 + gpref_6_17.length) gseg_6_18 gr_6_17 = gr_6_18 := by decide +kernel

end TrajT1Hi
end BuchstabSwitchingK2.FiniteSlabs


namespace BuchstabSwitchingK2.FiniteSlabs
namespace TrajT1Hi

set_option maxRecDepth 16384 in
theorem grstep_6_19 : addGapBin18.loopR g_5 6 (1 + gpref_6_18.length) gseg_6_19 gr_6_18 = gr_6_19 := by decide +kernel

end TrajT1Hi
end BuchstabSwitchingK2.FiniteSlabs


namespace BuchstabSwitchingK2.FiniteSlabs
namespace TrajT1Hi

set_option maxRecDepth 16384 in
theorem grstep_6_20 : addGapBin18.loopR g_5 6 (1 + gpref_6_19.length) gseg_6_20 gr_6_19 = gr_6_20 := by decide +kernel

end TrajT1Hi
end BuchstabSwitchingK2.FiniteSlabs


namespace BuchstabSwitchingK2.FiniteSlabs
namespace TrajT1Hi

set_option maxRecDepth 16384 in
theorem grstep_6_21 : addGapBin18.loopR g_5 6 (1 + gpref_6_20.length) gseg_6_21 gr_6_20 = gr_6_21 := by decide +kernel

end TrajT1Hi
end BuchstabSwitchingK2.FiniteSlabs
