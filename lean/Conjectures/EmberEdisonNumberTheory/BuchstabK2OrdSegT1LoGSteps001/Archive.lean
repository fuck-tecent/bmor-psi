import Conjectures.EmberEdisonNumberTheory.BuchstabK2FineOrdinaryDpFast.BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.LoopRSplit
import Conjectures.EmberEdisonNumberTheory.BuchstabK2FineOrdinaryDpFast.BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.StepHelpers
import Conjectures.EmberEdisonNumberTheory.BuchstabK2OrdSegT1LoGData001.Archive
import Conjectures.EmberEdisonNumberTheory.BuchstabK2OrdSegT1LoGData002.Archive
import Conjectures.EmberEdisonNumberTheory.BuchstabK2OrdSegT1LoGData007.Archive
import Conjectures.EmberEdisonNumberTheory.BuchstabK2OrdSegT1LoGData008.Archive


namespace BuchstabSwitchingK2.FiniteSlabs
namespace TrajT1Lo

set_option maxRecDepth 16384 in
theorem gstep_2 : runGapDp18.go (bins18For 1) 919 (2 - 0) (0 + 1) g_0 = g_2 := by decide +kernel

end TrajT1Lo
end BuchstabSwitchingK2.FiniteSlabs


namespace BuchstabSwitchingK2.FiniteSlabs
namespace TrajT1Lo

set_option maxRecDepth 16384 in
theorem gstep_3 : runGapDp18.go (bins18For 1) 919 (3 - 2) (2 + 1) g_2 = g_3 := by decide +kernel

end TrajT1Lo
end BuchstabSwitchingK2.FiniteSlabs


namespace BuchstabSwitchingK2.FiniteSlabs
namespace TrajT1Lo

set_option maxRecDepth 16384 in
theorem grstep_4_0 : addGapBin18.loopR g_3 4 1 gpref_4_0 g_3 = gr_4_0 := by decide +kernel

end TrajT1Lo
end BuchstabSwitchingK2.FiniteSlabs


namespace BuchstabSwitchingK2.FiniteSlabs
namespace TrajT1Lo

set_option maxRecDepth 16384 in
theorem grstep_4_1 : addGapBin18.loopR g_3 4 (1 + gpref_4_0.length) gseg_4_1 gr_4_0 = gr_4_1 := by decide +kernel
set_option maxRecDepth 16384 in
theorem gnonempty_4 : g_3.1.isEmpty = false := by decide
set_option maxRecDepth 16384 in
theorem gactive_4 : (919 / 4 == 0 || ((bins18For 1 4).smallPrimes.isEmpty && bleInt (bins18For 1 4).restMassHi 0)) = false := by decide
set_option maxRecDepth 16384 in
theorem gsurv_4 : bleInt (bins18For 1 4).survLo18 0 = false := by decide
set_option maxRecDepth 16384 in
theorem gcoeffs_4 : (binElemCoeffs18 (bins18For 1 4) (919 / 4)).tail = gpref_4_1 := by decide +kernel
set_option maxRecDepth 16384 in
theorem gfin_4 : (gr_4_1.1.map fun v => ceilDiv (v * S28) (bins18For 1 4).survLo18, gr_4_1.2.map fun v => ceilDiv (v * S28) (bins18For 1 4).survLo18) = g_4 := by decide +kernel

end TrajT1Lo
end BuchstabSwitchingK2.FiniteSlabs


namespace BuchstabSwitchingK2.FiniteSlabs
namespace TrajT1Lo

set_option maxRecDepth 16384 in
theorem grstep_5_0 : addGapBin18.loopR g_4 5 1 gpref_5_0 g_4 = gr_5_0 := by decide +kernel

end TrajT1Lo
end BuchstabSwitchingK2.FiniteSlabs


namespace BuchstabSwitchingK2.FiniteSlabs
namespace TrajT1Lo

set_option maxRecDepth 16384 in
theorem grstep_5_1 : addGapBin18.loopR g_4 5 (1 + gpref_5_0.length) gseg_5_1 gr_5_0 = gr_5_1 := by decide +kernel

end TrajT1Lo
end BuchstabSwitchingK2.FiniteSlabs


namespace BuchstabSwitchingK2.FiniteSlabs
namespace TrajT1Lo

set_option maxRecDepth 16384 in
theorem grstep_5_2 : addGapBin18.loopR g_4 5 (1 + gpref_5_1.length) gseg_5_2 gr_5_1 = gr_5_2 := by decide +kernel

end TrajT1Lo
end BuchstabSwitchingK2.FiniteSlabs


namespace BuchstabSwitchingK2.FiniteSlabs
namespace TrajT1Lo

set_option maxRecDepth 16384 in
theorem grstep_5_3 : addGapBin18.loopR g_4 5 (1 + gpref_5_2.length) gseg_5_3 gr_5_2 = gr_5_3 := by decide +kernel
set_option maxRecDepth 16384 in
theorem gnonempty_5 : g_4.1.isEmpty = false := by decide
set_option maxRecDepth 16384 in
theorem gactive_5 : (919 / 5 == 0 || ((bins18For 1 5).smallPrimes.isEmpty && bleInt (bins18For 1 5).restMassHi 0)) = false := by decide
set_option maxRecDepth 16384 in
theorem gsurv_5 : bleInt (bins18For 1 5).survLo18 0 = false := by decide
set_option maxRecDepth 16384 in
theorem gcoeffs_5 : (binElemCoeffs18 (bins18For 1 5) (919 / 5)).tail = gpref_5_3 := by decide +kernel
set_option maxRecDepth 16384 in
theorem gfin_5 : (gr_5_3.1.map fun v => ceilDiv (v * S28) (bins18For 1 5).survLo18, gr_5_3.2.map fun v => ceilDiv (v * S28) (bins18For 1 5).survLo18) = g_5 := by decide +kernel

end TrajT1Lo
end BuchstabSwitchingK2.FiniteSlabs


namespace BuchstabSwitchingK2.FiniteSlabs
namespace TrajT1Lo

set_option maxRecDepth 16384 in
theorem grstep_6_0 : addGapBin18.loopR g_5 6 1 gpref_6_0 g_5 = gr_6_0 := by decide +kernel

end TrajT1Lo
end BuchstabSwitchingK2.FiniteSlabs


namespace BuchstabSwitchingK2.FiniteSlabs
namespace TrajT1Lo

set_option maxRecDepth 16384 in
theorem grstep_6_1 : addGapBin18.loopR g_5 6 (1 + gpref_6_0.length) gseg_6_1 gr_6_0 = gr_6_1 := by decide +kernel

end TrajT1Lo
end BuchstabSwitchingK2.FiniteSlabs


namespace BuchstabSwitchingK2.FiniteSlabs
namespace TrajT1Lo

set_option maxRecDepth 16384 in
theorem grstep_6_2 : addGapBin18.loopR g_5 6 (1 + gpref_6_1.length) gseg_6_2 gr_6_1 = gr_6_2 := by decide +kernel

end TrajT1Lo
end BuchstabSwitchingK2.FiniteSlabs


namespace BuchstabSwitchingK2.FiniteSlabs
namespace TrajT1Lo

set_option maxRecDepth 16384 in
theorem grstep_6_3 : addGapBin18.loopR g_5 6 (1 + gpref_6_2.length) gseg_6_3 gr_6_2 = gr_6_3 := by decide +kernel

end TrajT1Lo
end BuchstabSwitchingK2.FiniteSlabs


namespace BuchstabSwitchingK2.FiniteSlabs
namespace TrajT1Lo

set_option maxRecDepth 16384 in
theorem grstep_6_4 : addGapBin18.loopR g_5 6 (1 + gpref_6_3.length) gseg_6_4 gr_6_3 = gr_6_4 := by decide +kernel

end TrajT1Lo
end BuchstabSwitchingK2.FiniteSlabs


namespace BuchstabSwitchingK2.FiniteSlabs
namespace TrajT1Lo

set_option maxRecDepth 16384 in
theorem grstep_6_5 : addGapBin18.loopR g_5 6 (1 + gpref_6_4.length) gseg_6_5 gr_6_4 = gr_6_5 := by decide +kernel

end TrajT1Lo
end BuchstabSwitchingK2.FiniteSlabs


namespace BuchstabSwitchingK2.FiniteSlabs
namespace TrajT1Lo

set_option maxRecDepth 16384 in
theorem grstep_6_6 : addGapBin18.loopR g_5 6 (1 + gpref_6_5.length) gseg_6_6 gr_6_5 = gr_6_6 := by decide +kernel

end TrajT1Lo
end BuchstabSwitchingK2.FiniteSlabs


namespace BuchstabSwitchingK2.FiniteSlabs
namespace TrajT1Lo

set_option maxRecDepth 16384 in
theorem grstep_6_7 : addGapBin18.loopR g_5 6 (1 + gpref_6_6.length) gseg_6_7 gr_6_6 = gr_6_7 := by decide +kernel
set_option maxRecDepth 16384 in
theorem gnonempty_6 : g_5.1.isEmpty = false := by decide
set_option maxRecDepth 16384 in
theorem gactive_6 : (919 / 6 == 0 || ((bins18For 1 6).smallPrimes.isEmpty && bleInt (bins18For 1 6).restMassHi 0)) = false := by decide
set_option maxRecDepth 16384 in
theorem gsurv_6 : bleInt (bins18For 1 6).survLo18 0 = false := by decide
set_option maxRecDepth 16384 in
theorem gcoeffs_6 : (binElemCoeffs18 (bins18For 1 6) (919 / 6)).tail = gpref_6_7 := by decide +kernel
set_option maxRecDepth 16384 in
theorem gfin_6 : (gr_6_7.1.map fun v => ceilDiv (v * S28) (bins18For 1 6).survLo18, gr_6_7.2.map fun v => ceilDiv (v * S28) (bins18For 1 6).survLo18) = g_6 := by decide +kernel

end TrajT1Lo
end BuchstabSwitchingK2.FiniteSlabs


namespace BuchstabSwitchingK2.FiniteSlabs
namespace TrajT1Lo

set_option maxRecDepth 16384 in
theorem grstep_7_0 : addGapBin18.loopR g_6 7 1 gpref_7_0 g_6 = gr_7_0 := by decide +kernel

end TrajT1Lo
end BuchstabSwitchingK2.FiniteSlabs


namespace BuchstabSwitchingK2.FiniteSlabs
namespace TrajT1Lo

set_option maxRecDepth 16384 in
theorem grstep_7_1 : addGapBin18.loopR g_6 7 (1 + gpref_7_0.length) gseg_7_1 gr_7_0 = gr_7_1 := by decide +kernel

end TrajT1Lo
end BuchstabSwitchingK2.FiniteSlabs


namespace BuchstabSwitchingK2.FiniteSlabs
namespace TrajT1Lo

set_option maxRecDepth 16384 in
theorem grstep_7_2 : addGapBin18.loopR g_6 7 (1 + gpref_7_1.length) gseg_7_2 gr_7_1 = gr_7_2 := by decide +kernel

end TrajT1Lo
end BuchstabSwitchingK2.FiniteSlabs


namespace BuchstabSwitchingK2.FiniteSlabs
namespace TrajT1Lo

set_option maxRecDepth 16384 in
theorem grstep_7_3 : addGapBin18.loopR g_6 7 (1 + gpref_7_2.length) gseg_7_3 gr_7_2 = gr_7_3 := by decide +kernel

end TrajT1Lo
end BuchstabSwitchingK2.FiniteSlabs


namespace BuchstabSwitchingK2.FiniteSlabs
namespace TrajT1Lo

set_option maxRecDepth 16384 in
theorem grstep_7_4 : addGapBin18.loopR g_6 7 (1 + gpref_7_3.length) gseg_7_4 gr_7_3 = gr_7_4 := by decide +kernel

end TrajT1Lo
end BuchstabSwitchingK2.FiniteSlabs


namespace BuchstabSwitchingK2.FiniteSlabs
namespace TrajT1Lo

set_option maxRecDepth 16384 in
theorem grstep_7_5 : addGapBin18.loopR g_6 7 (1 + gpref_7_4.length) gseg_7_5 gr_7_4 = gr_7_5 := by decide +kernel

end TrajT1Lo
end BuchstabSwitchingK2.FiniteSlabs


namespace BuchstabSwitchingK2.FiniteSlabs
namespace TrajT1Lo

set_option maxRecDepth 16384 in
theorem grstep_7_6 : addGapBin18.loopR g_6 7 (1 + gpref_7_5.length) gseg_7_6 gr_7_5 = gr_7_6 := by decide +kernel

end TrajT1Lo
end BuchstabSwitchingK2.FiniteSlabs


namespace BuchstabSwitchingK2.FiniteSlabs
namespace TrajT1Lo

set_option maxRecDepth 16384 in
theorem grstep_7_7 : addGapBin18.loopR g_6 7 (1 + gpref_7_6.length) gseg_7_7 gr_7_6 = gr_7_7 := by decide +kernel

end TrajT1Lo
end BuchstabSwitchingK2.FiniteSlabs


namespace BuchstabSwitchingK2.FiniteSlabs
namespace TrajT1Lo

set_option maxRecDepth 16384 in
theorem grstep_7_8 : addGapBin18.loopR g_6 7 (1 + gpref_7_7.length) gseg_7_8 gr_7_7 = gr_7_8 := by decide +kernel

end TrajT1Lo
end BuchstabSwitchingK2.FiniteSlabs


namespace BuchstabSwitchingK2.FiniteSlabs
namespace TrajT1Lo

set_option maxRecDepth 16384 in
theorem grstep_7_9 : addGapBin18.loopR g_6 7 (1 + gpref_7_8.length) gseg_7_9 gr_7_8 = gr_7_9 := by decide +kernel

end TrajT1Lo
end BuchstabSwitchingK2.FiniteSlabs


namespace BuchstabSwitchingK2.FiniteSlabs
namespace TrajT1Lo

set_option maxRecDepth 16384 in
theorem grstep_7_10 : addGapBin18.loopR g_6 7 (1 + gpref_7_9.length) gseg_7_10 gr_7_9 = gr_7_10 := by decide +kernel

end TrajT1Lo
end BuchstabSwitchingK2.FiniteSlabs


namespace BuchstabSwitchingK2.FiniteSlabs
namespace TrajT1Lo

set_option maxRecDepth 16384 in
theorem grstep_7_11 : addGapBin18.loopR g_6 7 (1 + gpref_7_10.length) gseg_7_11 gr_7_10 = gr_7_11 := by decide +kernel

end TrajT1Lo
end BuchstabSwitchingK2.FiniteSlabs


namespace BuchstabSwitchingK2.FiniteSlabs
namespace TrajT1Lo

set_option maxRecDepth 16384 in
theorem grstep_7_12 : addGapBin18.loopR g_6 7 (1 + gpref_7_11.length) gseg_7_12 gr_7_11 = gr_7_12 := by decide +kernel
set_option maxRecDepth 16384 in
theorem gnonempty_7 : g_6.1.isEmpty = false := by decide
set_option maxRecDepth 16384 in
theorem gactive_7 : (919 / 7 == 0 || ((bins18For 1 7).smallPrimes.isEmpty && bleInt (bins18For 1 7).restMassHi 0)) = false := by decide
set_option maxRecDepth 16384 in
theorem gsurv_7 : bleInt (bins18For 1 7).survLo18 0 = false := by decide
set_option maxRecDepth 16384 in
theorem gcoeffs_7 : (binElemCoeffs18 (bins18For 1 7) (919 / 7)).tail = gpref_7_12 := by decide +kernel
set_option maxRecDepth 16384 in
theorem gfin_7 : (gr_7_12.1.map fun v => ceilDiv (v * S28) (bins18For 1 7).survLo18, gr_7_12.2.map fun v => ceilDiv (v * S28) (bins18For 1 7).survLo18) = g_7 := by decide +kernel

end TrajT1Lo
end BuchstabSwitchingK2.FiniteSlabs


namespace BuchstabSwitchingK2.FiniteSlabs
namespace TrajT1Lo

set_option maxRecDepth 16384 in
theorem grstep_8_0 : addGapBin18.loopR g_7 8 1 gpref_8_0 g_7 = gr_8_0 := by decide +kernel

end TrajT1Lo
end BuchstabSwitchingK2.FiniteSlabs


namespace BuchstabSwitchingK2.FiniteSlabs
namespace TrajT1Lo

set_option maxRecDepth 16384 in
theorem grstep_8_1 : addGapBin18.loopR g_7 8 (1 + gpref_8_0.length) gseg_8_1 gr_8_0 = gr_8_1 := by decide +kernel

end TrajT1Lo
end BuchstabSwitchingK2.FiniteSlabs


namespace BuchstabSwitchingK2.FiniteSlabs
namespace TrajT1Lo

set_option maxRecDepth 16384 in
theorem grstep_8_2 : addGapBin18.loopR g_7 8 (1 + gpref_8_1.length) gseg_8_2 gr_8_1 = gr_8_2 := by decide +kernel

end TrajT1Lo
end BuchstabSwitchingK2.FiniteSlabs


namespace BuchstabSwitchingK2.FiniteSlabs
namespace TrajT1Lo

set_option maxRecDepth 16384 in
theorem grstep_8_3 : addGapBin18.loopR g_7 8 (1 + gpref_8_2.length) gseg_8_3 gr_8_2 = gr_8_3 := by decide +kernel

end TrajT1Lo
end BuchstabSwitchingK2.FiniteSlabs


namespace BuchstabSwitchingK2.FiniteSlabs
namespace TrajT1Lo

set_option maxRecDepth 16384 in
theorem grstep_8_4 : addGapBin18.loopR g_7 8 (1 + gpref_8_3.length) gseg_8_4 gr_8_3 = gr_8_4 := by decide +kernel

end TrajT1Lo
end BuchstabSwitchingK2.FiniteSlabs


namespace BuchstabSwitchingK2.FiniteSlabs
namespace TrajT1Lo

set_option maxRecDepth 16384 in
theorem grstep_8_5 : addGapBin18.loopR g_7 8 (1 + gpref_8_4.length) gseg_8_5 gr_8_4 = gr_8_5 := by decide +kernel

end TrajT1Lo
end BuchstabSwitchingK2.FiniteSlabs


namespace BuchstabSwitchingK2.FiniteSlabs
namespace TrajT1Lo

set_option maxRecDepth 16384 in
theorem grstep_8_6 : addGapBin18.loopR g_7 8 (1 + gpref_8_5.length) gseg_8_6 gr_8_5 = gr_8_6 := by decide +kernel

end TrajT1Lo
end BuchstabSwitchingK2.FiniteSlabs


namespace BuchstabSwitchingK2.FiniteSlabs
namespace TrajT1Lo

set_option maxRecDepth 16384 in
theorem grstep_8_7 : addGapBin18.loopR g_7 8 (1 + gpref_8_6.length) gseg_8_7 gr_8_6 = gr_8_7 := by decide +kernel

end TrajT1Lo
end BuchstabSwitchingK2.FiniteSlabs


namespace BuchstabSwitchingK2.FiniteSlabs
namespace TrajT1Lo

set_option maxRecDepth 16384 in
theorem grstep_8_8 : addGapBin18.loopR g_7 8 (1 + gpref_8_7.length) gseg_8_8 gr_8_7 = gr_8_8 := by decide +kernel

end TrajT1Lo
end BuchstabSwitchingK2.FiniteSlabs


namespace BuchstabSwitchingK2.FiniteSlabs
namespace TrajT1Lo

set_option maxRecDepth 16384 in
theorem grstep_8_9 : addGapBin18.loopR g_7 8 (1 + gpref_8_8.length) gseg_8_9 gr_8_8 = gr_8_9 := by decide +kernel

end TrajT1Lo
end BuchstabSwitchingK2.FiniteSlabs
