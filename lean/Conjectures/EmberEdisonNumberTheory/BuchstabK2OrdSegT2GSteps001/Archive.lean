import Conjectures.EmberEdisonNumberTheory.BuchstabK2FineOrdinaryDpFast.BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.LoopRSplit
import Conjectures.EmberEdisonNumberTheory.BuchstabK2FineOrdinaryDpFast.BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.StepHelpers
import Conjectures.EmberEdisonNumberTheory.BuchstabK2OrdSegT2GData003.Archive
import Conjectures.EmberEdisonNumberTheory.BuchstabK2OrdSegT2GData004.Archive
import Conjectures.EmberEdisonNumberTheory.BuchstabK2OrdSegT2GData007.Archive
import Conjectures.EmberEdisonNumberTheory.BuchstabK2OrdSegT2GData008.Archive


namespace BuchstabSwitchingK2.FiniteSlabs
namespace TrajT2

set_option maxRecDepth 16384 in
theorem gstep_5 : runGapDp18.go (bins18For 2) 961 (5 - 0) (0 + 1) g_0 = g_5 := by decide +kernel

end TrajT2
end BuchstabSwitchingK2.FiniteSlabs


namespace BuchstabSwitchingK2.FiniteSlabs
namespace TrajT2

set_option maxRecDepth 16384 in
theorem gstep_6 : runGapDp18.go (bins18For 2) 961 (6 - 5) (5 + 1) g_5 = g_6 := by decide +kernel

end TrajT2
end BuchstabSwitchingK2.FiniteSlabs


namespace BuchstabSwitchingK2.FiniteSlabs
namespace TrajT2

set_option maxRecDepth 16384 in
theorem gstep_7 : runGapDp18.go (bins18For 2) 961 (7 - 6) (6 + 1) g_6 = g_7 := by decide +kernel

end TrajT2
end BuchstabSwitchingK2.FiniteSlabs


namespace BuchstabSwitchingK2.FiniteSlabs
namespace TrajT2

set_option maxRecDepth 16384 in
theorem gstep_8 : runGapDp18.go (bins18For 2) 961 (8 - 7) (7 + 1) g_7 = g_8 := by decide +kernel

end TrajT2
end BuchstabSwitchingK2.FiniteSlabs


namespace BuchstabSwitchingK2.FiniteSlabs
namespace TrajT2

set_option maxRecDepth 16384 in
theorem grstep_9_0 : addGapBin18.loopR g_8 9 1 gpref_9_0 g_8 = gr_9_0 := by decide +kernel

end TrajT2
end BuchstabSwitchingK2.FiniteSlabs


namespace BuchstabSwitchingK2.FiniteSlabs
namespace TrajT2

set_option maxRecDepth 16384 in
theorem grstep_9_1 : addGapBin18.loopR g_8 9 (1 + gpref_9_0.length) gseg_9_1 gr_9_0 = gr_9_1 := by decide +kernel
set_option maxRecDepth 16384 in
theorem gnonempty_9 : g_8.1.isEmpty = false := by decide
set_option maxRecDepth 16384 in
theorem gactive_9 : (961 / 9 == 0 || ((bins18For 2 9).smallPrimes.isEmpty && bleInt (bins18For 2 9).restMassHi 0)) = false := by decide
set_option maxRecDepth 16384 in
theorem gsurv_9 : bleInt (bins18For 2 9).survLo18 0 = false := by decide
set_option maxRecDepth 16384 in
theorem gcoeffs_9 : (binElemCoeffs18 (bins18For 2 9) (961 / 9)).tail = gpref_9_1 := by decide +kernel
set_option maxRecDepth 16384 in
theorem gfin_9 : (gr_9_1.1.map fun v => ceilDiv (v * S28) (bins18For 2 9).survLo18, gr_9_1.2.map fun v => ceilDiv (v * S28) (bins18For 2 9).survLo18) = g_9 := by decide +kernel

end TrajT2
end BuchstabSwitchingK2.FiniteSlabs


namespace BuchstabSwitchingK2.FiniteSlabs
namespace TrajT2

set_option maxRecDepth 16384 in
theorem grstep_10_0 : addGapBin18.loopR g_9 10 1 gpref_10_0 g_9 = gr_10_0 := by decide +kernel

end TrajT2
end BuchstabSwitchingK2.FiniteSlabs


namespace BuchstabSwitchingK2.FiniteSlabs
namespace TrajT2

set_option maxRecDepth 16384 in
theorem grstep_10_1 : addGapBin18.loopR g_9 10 (1 + gpref_10_0.length) gseg_10_1 gr_10_0 = gr_10_1 := by decide +kernel
set_option maxRecDepth 16384 in
theorem gnonempty_10 : g_9.1.isEmpty = false := by decide
set_option maxRecDepth 16384 in
theorem gactive_10 : (961 / 10 == 0 || ((bins18For 2 10).smallPrimes.isEmpty && bleInt (bins18For 2 10).restMassHi 0)) = false := by decide
set_option maxRecDepth 16384 in
theorem gsurv_10 : bleInt (bins18For 2 10).survLo18 0 = false := by decide
set_option maxRecDepth 16384 in
theorem gcoeffs_10 : (binElemCoeffs18 (bins18For 2 10) (961 / 10)).tail = gpref_10_1 := by decide +kernel
set_option maxRecDepth 16384 in
theorem gfin_10 : (gr_10_1.1.map fun v => ceilDiv (v * S28) (bins18For 2 10).survLo18, gr_10_1.2.map fun v => ceilDiv (v * S28) (bins18For 2 10).survLo18) = g_10 := by decide +kernel

end TrajT2
end BuchstabSwitchingK2.FiniteSlabs


namespace BuchstabSwitchingK2.FiniteSlabs
namespace TrajT2

set_option maxRecDepth 16384 in
theorem grstep_11_0 : addGapBin18.loopR g_10 11 1 gpref_11_0 g_10 = gr_11_0 := by decide +kernel

end TrajT2
end BuchstabSwitchingK2.FiniteSlabs


namespace BuchstabSwitchingK2.FiniteSlabs
namespace TrajT2

set_option maxRecDepth 16384 in
theorem grstep_11_1 : addGapBin18.loopR g_10 11 (1 + gpref_11_0.length) gseg_11_1 gr_11_0 = gr_11_1 := by decide +kernel

end TrajT2
end BuchstabSwitchingK2.FiniteSlabs


namespace BuchstabSwitchingK2.FiniteSlabs
namespace TrajT2

set_option maxRecDepth 16384 in
theorem grstep_11_2 : addGapBin18.loopR g_10 11 (1 + gpref_11_1.length) gseg_11_2 gr_11_1 = gr_11_2 := by decide +kernel

end TrajT2
end BuchstabSwitchingK2.FiniteSlabs


namespace BuchstabSwitchingK2.FiniteSlabs
namespace TrajT2

set_option maxRecDepth 16384 in
theorem grstep_11_3 : addGapBin18.loopR g_10 11 (1 + gpref_11_2.length) gseg_11_3 gr_11_2 = gr_11_3 := by decide +kernel
set_option maxRecDepth 16384 in
theorem gnonempty_11 : g_10.1.isEmpty = false := by decide
set_option maxRecDepth 16384 in
theorem gactive_11 : (961 / 11 == 0 || ((bins18For 2 11).smallPrimes.isEmpty && bleInt (bins18For 2 11).restMassHi 0)) = false := by decide
set_option maxRecDepth 16384 in
theorem gsurv_11 : bleInt (bins18For 2 11).survLo18 0 = false := by decide
set_option maxRecDepth 16384 in
theorem gcoeffs_11 : (binElemCoeffs18 (bins18For 2 11) (961 / 11)).tail = gpref_11_3 := by decide +kernel
set_option maxRecDepth 16384 in
theorem gfin_11 : (gr_11_3.1.map fun v => ceilDiv (v * S28) (bins18For 2 11).survLo18, gr_11_3.2.map fun v => ceilDiv (v * S28) (bins18For 2 11).survLo18) = g_11 := by decide +kernel

end TrajT2
end BuchstabSwitchingK2.FiniteSlabs


namespace BuchstabSwitchingK2.FiniteSlabs
namespace TrajT2

set_option maxRecDepth 16384 in
theorem grstep_12_0 : addGapBin18.loopR g_11 12 1 gpref_12_0 g_11 = gr_12_0 := by decide +kernel

end TrajT2
end BuchstabSwitchingK2.FiniteSlabs


namespace BuchstabSwitchingK2.FiniteSlabs
namespace TrajT2

set_option maxRecDepth 16384 in
theorem grstep_12_1 : addGapBin18.loopR g_11 12 (1 + gpref_12_0.length) gseg_12_1 gr_12_0 = gr_12_1 := by decide +kernel

end TrajT2
end BuchstabSwitchingK2.FiniteSlabs


namespace BuchstabSwitchingK2.FiniteSlabs
namespace TrajT2

set_option maxRecDepth 16384 in
theorem grstep_12_2 : addGapBin18.loopR g_11 12 (1 + gpref_12_1.length) gseg_12_2 gr_12_1 = gr_12_2 := by decide +kernel

end TrajT2
end BuchstabSwitchingK2.FiniteSlabs


namespace BuchstabSwitchingK2.FiniteSlabs
namespace TrajT2

set_option maxRecDepth 16384 in
theorem grstep_12_3 : addGapBin18.loopR g_11 12 (1 + gpref_12_2.length) gseg_12_3 gr_12_2 = gr_12_3 := by decide +kernel

end TrajT2
end BuchstabSwitchingK2.FiniteSlabs


namespace BuchstabSwitchingK2.FiniteSlabs
namespace TrajT2

set_option maxRecDepth 16384 in
theorem grstep_12_4 : addGapBin18.loopR g_11 12 (1 + gpref_12_3.length) gseg_12_4 gr_12_3 = gr_12_4 := by decide +kernel
set_option maxRecDepth 16384 in
theorem gnonempty_12 : g_11.1.isEmpty = false := by decide
set_option maxRecDepth 16384 in
theorem gactive_12 : (961 / 12 == 0 || ((bins18For 2 12).smallPrimes.isEmpty && bleInt (bins18For 2 12).restMassHi 0)) = false := by decide
set_option maxRecDepth 16384 in
theorem gsurv_12 : bleInt (bins18For 2 12).survLo18 0 = false := by decide
set_option maxRecDepth 16384 in
theorem gcoeffs_12 : (binElemCoeffs18 (bins18For 2 12) (961 / 12)).tail = gpref_12_4 := by decide +kernel
set_option maxRecDepth 16384 in
theorem gfin_12 : (gr_12_4.1.map fun v => ceilDiv (v * S28) (bins18For 2 12).survLo18, gr_12_4.2.map fun v => ceilDiv (v * S28) (bins18For 2 12).survLo18) = g_12 := by decide +kernel

end TrajT2
end BuchstabSwitchingK2.FiniteSlabs


namespace BuchstabSwitchingK2.FiniteSlabs
namespace TrajT2

set_option maxRecDepth 16384 in
theorem grstep_13_0 : addGapBin18.loopR g_12 13 1 gpref_13_0 g_12 = gr_13_0 := by decide +kernel

end TrajT2
end BuchstabSwitchingK2.FiniteSlabs


namespace BuchstabSwitchingK2.FiniteSlabs
namespace TrajT2

set_option maxRecDepth 16384 in
theorem grstep_13_1 : addGapBin18.loopR g_12 13 (1 + gpref_13_0.length) gseg_13_1 gr_13_0 = gr_13_1 := by decide +kernel

end TrajT2
end BuchstabSwitchingK2.FiniteSlabs


namespace BuchstabSwitchingK2.FiniteSlabs
namespace TrajT2

set_option maxRecDepth 16384 in
theorem grstep_13_2 : addGapBin18.loopR g_12 13 (1 + gpref_13_1.length) gseg_13_2 gr_13_1 = gr_13_2 := by decide +kernel

end TrajT2
end BuchstabSwitchingK2.FiniteSlabs


namespace BuchstabSwitchingK2.FiniteSlabs
namespace TrajT2

set_option maxRecDepth 16384 in
theorem grstep_13_3 : addGapBin18.loopR g_12 13 (1 + gpref_13_2.length) gseg_13_3 gr_13_2 = gr_13_3 := by decide +kernel

end TrajT2
end BuchstabSwitchingK2.FiniteSlabs


namespace BuchstabSwitchingK2.FiniteSlabs
namespace TrajT2

set_option maxRecDepth 16384 in
theorem grstep_13_4 : addGapBin18.loopR g_12 13 (1 + gpref_13_3.length) gseg_13_4 gr_13_3 = gr_13_4 := by decide +kernel

end TrajT2
end BuchstabSwitchingK2.FiniteSlabs


namespace BuchstabSwitchingK2.FiniteSlabs
namespace TrajT2

set_option maxRecDepth 16384 in
theorem grstep_13_5 : addGapBin18.loopR g_12 13 (1 + gpref_13_4.length) gseg_13_5 gr_13_4 = gr_13_5 := by decide +kernel
set_option maxRecDepth 16384 in
theorem gnonempty_13 : g_12.1.isEmpty = false := by decide
set_option maxRecDepth 16384 in
theorem gactive_13 : (961 / 13 == 0 || ((bins18For 2 13).smallPrimes.isEmpty && bleInt (bins18For 2 13).restMassHi 0)) = false := by decide
set_option maxRecDepth 16384 in
theorem gsurv_13 : bleInt (bins18For 2 13).survLo18 0 = false := by decide
set_option maxRecDepth 16384 in
theorem gcoeffs_13 : (binElemCoeffs18 (bins18For 2 13) (961 / 13)).tail = gpref_13_5 := by decide +kernel
set_option maxRecDepth 16384 in
theorem gfin_13 : (gr_13_5.1.map fun v => ceilDiv (v * S28) (bins18For 2 13).survLo18, gr_13_5.2.map fun v => ceilDiv (v * S28) (bins18For 2 13).survLo18) = g_13 := by decide +kernel

end TrajT2
end BuchstabSwitchingK2.FiniteSlabs


namespace BuchstabSwitchingK2.FiniteSlabs
namespace TrajT2

set_option maxRecDepth 16384 in
theorem grstep_14_0 : addGapBin18.loopR g_13 14 1 gpref_14_0 g_13 = gr_14_0 := by decide +kernel

end TrajT2
end BuchstabSwitchingK2.FiniteSlabs


namespace BuchstabSwitchingK2.FiniteSlabs
namespace TrajT2

set_option maxRecDepth 16384 in
theorem grstep_14_1 : addGapBin18.loopR g_13 14 (1 + gpref_14_0.length) gseg_14_1 gr_14_0 = gr_14_1 := by decide +kernel

end TrajT2
end BuchstabSwitchingK2.FiniteSlabs


namespace BuchstabSwitchingK2.FiniteSlabs
namespace TrajT2

set_option maxRecDepth 16384 in
theorem grstep_14_2 : addGapBin18.loopR g_13 14 (1 + gpref_14_1.length) gseg_14_2 gr_14_1 = gr_14_2 := by decide +kernel

end TrajT2
end BuchstabSwitchingK2.FiniteSlabs


namespace BuchstabSwitchingK2.FiniteSlabs
namespace TrajT2

set_option maxRecDepth 16384 in
theorem grstep_14_3 : addGapBin18.loopR g_13 14 (1 + gpref_14_2.length) gseg_14_3 gr_14_2 = gr_14_3 := by decide +kernel

end TrajT2
end BuchstabSwitchingK2.FiniteSlabs


namespace BuchstabSwitchingK2.FiniteSlabs
namespace TrajT2

set_option maxRecDepth 16384 in
theorem grstep_14_4 : addGapBin18.loopR g_13 14 (1 + gpref_14_3.length) gseg_14_4 gr_14_3 = gr_14_4 := by decide +kernel

end TrajT2
end BuchstabSwitchingK2.FiniteSlabs


namespace BuchstabSwitchingK2.FiniteSlabs
namespace TrajT2

set_option maxRecDepth 16384 in
theorem grstep_14_5 : addGapBin18.loopR g_13 14 (1 + gpref_14_4.length) gseg_14_5 gr_14_4 = gr_14_5 := by decide +kernel

end TrajT2
end BuchstabSwitchingK2.FiniteSlabs


namespace BuchstabSwitchingK2.FiniteSlabs
namespace TrajT2

set_option maxRecDepth 16384 in
theorem grstep_14_6 : addGapBin18.loopR g_13 14 (1 + gpref_14_5.length) gseg_14_6 gr_14_5 = gr_14_6 := by decide +kernel
set_option maxRecDepth 16384 in
theorem gnonempty_14 : g_13.1.isEmpty = false := by decide
set_option maxRecDepth 16384 in
theorem gactive_14 : (961 / 14 == 0 || ((bins18For 2 14).smallPrimes.isEmpty && bleInt (bins18For 2 14).restMassHi 0)) = false := by decide
set_option maxRecDepth 16384 in
theorem gsurv_14 : bleInt (bins18For 2 14).survLo18 0 = false := by decide
set_option maxRecDepth 16384 in
theorem gcoeffs_14 : (binElemCoeffs18 (bins18For 2 14) (961 / 14)).tail = gpref_14_6 := by decide +kernel
set_option maxRecDepth 16384 in
theorem gfin_14 : (gr_14_6.1.map fun v => ceilDiv (v * S28) (bins18For 2 14).survLo18, gr_14_6.2.map fun v => ceilDiv (v * S28) (bins18For 2 14).survLo18) = g_14 := by decide +kernel

end TrajT2
end BuchstabSwitchingK2.FiniteSlabs


namespace BuchstabSwitchingK2.FiniteSlabs
namespace TrajT2

set_option maxRecDepth 16384 in
theorem grstep_15_0 : addGapBin18.loopR g_14 15 1 gpref_15_0 g_14 = gr_15_0 := by decide +kernel

end TrajT2
end BuchstabSwitchingK2.FiniteSlabs


namespace BuchstabSwitchingK2.FiniteSlabs
namespace TrajT2

set_option maxRecDepth 16384 in
theorem grstep_15_1 : addGapBin18.loopR g_14 15 (1 + gpref_15_0.length) gseg_15_1 gr_15_0 = gr_15_1 := by decide +kernel

end TrajT2
end BuchstabSwitchingK2.FiniteSlabs


namespace BuchstabSwitchingK2.FiniteSlabs
namespace TrajT2

set_option maxRecDepth 16384 in
theorem grstep_15_2 : addGapBin18.loopR g_14 15 (1 + gpref_15_1.length) gseg_15_2 gr_15_1 = gr_15_2 := by decide +kernel

end TrajT2
end BuchstabSwitchingK2.FiniteSlabs


namespace BuchstabSwitchingK2.FiniteSlabs
namespace TrajT2

set_option maxRecDepth 16384 in
theorem grstep_15_3 : addGapBin18.loopR g_14 15 (1 + gpref_15_2.length) gseg_15_3 gr_15_2 = gr_15_3 := by decide +kernel

end TrajT2
end BuchstabSwitchingK2.FiniteSlabs


namespace BuchstabSwitchingK2.FiniteSlabs
namespace TrajT2

set_option maxRecDepth 16384 in
theorem grstep_15_4 : addGapBin18.loopR g_14 15 (1 + gpref_15_3.length) gseg_15_4 gr_15_3 = gr_15_4 := by decide +kernel

end TrajT2
end BuchstabSwitchingK2.FiniteSlabs


namespace BuchstabSwitchingK2.FiniteSlabs
namespace TrajT2

set_option maxRecDepth 16384 in
theorem grstep_15_5 : addGapBin18.loopR g_14 15 (1 + gpref_15_4.length) gseg_15_5 gr_15_4 = gr_15_5 := by decide +kernel

end TrajT2
end BuchstabSwitchingK2.FiniteSlabs
