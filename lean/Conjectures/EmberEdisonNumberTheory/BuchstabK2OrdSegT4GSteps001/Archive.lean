import Conjectures.EmberEdisonNumberTheory.BuchstabK2FineOrdinaryDpFast.BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.LoopRSplit
import Conjectures.EmberEdisonNumberTheory.BuchstabK2FineOrdinaryDpFast.BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.StepHelpers
import Conjectures.EmberEdisonNumberTheory.BuchstabK2OrdSegT4GData001.Archive
import Conjectures.EmberEdisonNumberTheory.BuchstabK2OrdSegT4GData002.Archive
import Conjectures.EmberEdisonNumberTheory.BuchstabK2OrdSegT4GData003.Archive


namespace BuchstabSwitchingK2.FiniteSlabs
namespace TrajT4

set_option maxRecDepth 16384 in
theorem gstep_11 : runGapDp18.go (bins18For 4) 745 (11 - 0) (0 + 1) g_0 = g_11 := by decide +kernel

end TrajT4
end BuchstabSwitchingK2.FiniteSlabs


namespace BuchstabSwitchingK2.FiniteSlabs
namespace TrajT4

set_option maxRecDepth 16384 in
theorem gstep_15 : runGapDp18.go (bins18For 4) 745 (15 - 11) (11 + 1) g_11 = g_15 := by decide +kernel

end TrajT4
end BuchstabSwitchingK2.FiniteSlabs


namespace BuchstabSwitchingK2.FiniteSlabs
namespace TrajT4

set_option maxRecDepth 16384 in
theorem gstep_17 : runGapDp18.go (bins18For 4) 745 (17 - 15) (15 + 1) g_15 = g_17 := by decide +kernel

end TrajT4
end BuchstabSwitchingK2.FiniteSlabs


namespace BuchstabSwitchingK2.FiniteSlabs
namespace TrajT4

set_option maxRecDepth 16384 in
theorem gstep_18 : runGapDp18.go (bins18For 4) 745 (18 - 17) (17 + 1) g_17 = g_18 := by decide +kernel

end TrajT4
end BuchstabSwitchingK2.FiniteSlabs


namespace BuchstabSwitchingK2.FiniteSlabs
namespace TrajT4

set_option maxRecDepth 16384 in
theorem gstep_19 : runGapDp18.go (bins18For 4) 745 (19 - 18) (18 + 1) g_18 = g_19 := by decide +kernel

end TrajT4
end BuchstabSwitchingK2.FiniteSlabs


namespace BuchstabSwitchingK2.FiniteSlabs
namespace TrajT4

set_option maxRecDepth 16384 in
theorem gstep_20 : runGapDp18.go (bins18For 4) 745 (20 - 19) (19 + 1) g_19 = g_20 := by decide +kernel

end TrajT4
end BuchstabSwitchingK2.FiniteSlabs


namespace BuchstabSwitchingK2.FiniteSlabs
namespace TrajT4

set_option maxRecDepth 16384 in
theorem gstep_21 : runGapDp18.go (bins18For 4) 745 (21 - 20) (20 + 1) g_20 = g_21 := by decide +kernel

end TrajT4
end BuchstabSwitchingK2.FiniteSlabs


namespace BuchstabSwitchingK2.FiniteSlabs
namespace TrajT4

set_option maxRecDepth 16384 in
theorem grstep_22_0 : addGapBin18.loopR g_21 22 1 gpref_22_0 g_21 = gr_22_0 := by decide +kernel

end TrajT4
end BuchstabSwitchingK2.FiniteSlabs


namespace BuchstabSwitchingK2.FiniteSlabs
namespace TrajT4

set_option maxRecDepth 16384 in
theorem grstep_22_1 : addGapBin18.loopR g_21 22 (1 + gpref_22_0.length) gseg_22_1 gr_22_0 = gr_22_1 := by decide +kernel
set_option maxRecDepth 16384 in
theorem gnonempty_22 : g_21.1.isEmpty = false := by decide
set_option maxRecDepth 16384 in
theorem gactive_22 : (745 / 22 == 0 || ((bins18For 4 22).smallPrimes.isEmpty && bleInt (bins18For 4 22).restMassHi 0)) = false := by decide
set_option maxRecDepth 16384 in
theorem gsurv_22 : bleInt (bins18For 4 22).survLo18 0 = false := by decide
set_option maxRecDepth 16384 in
theorem gcoeffs_22 : (binElemCoeffs18 (bins18For 4 22) (745 / 22)).tail = gpref_22_1 := by decide +kernel
set_option maxRecDepth 16384 in
theorem gfin_22 : (gr_22_1.1.map fun v => ceilDiv (v * S28) (bins18For 4 22).survLo18, gr_22_1.2.map fun v => ceilDiv (v * S28) (bins18For 4 22).survLo18) = g_22 := by decide +kernel

end TrajT4
end BuchstabSwitchingK2.FiniteSlabs


namespace BuchstabSwitchingK2.FiniteSlabs
namespace TrajT4

set_option maxRecDepth 16384 in
theorem grstep_23_0 : addGapBin18.loopR g_22 23 1 gpref_23_0 g_22 = gr_23_0 := by decide +kernel

end TrajT4
end BuchstabSwitchingK2.FiniteSlabs


namespace BuchstabSwitchingK2.FiniteSlabs
namespace TrajT4

set_option maxRecDepth 16384 in
theorem grstep_23_1 : addGapBin18.loopR g_22 23 (1 + gpref_23_0.length) gseg_23_1 gr_23_0 = gr_23_1 := by decide +kernel
set_option maxRecDepth 16384 in
theorem gnonempty_23 : g_22.1.isEmpty = false := by decide
set_option maxRecDepth 16384 in
theorem gactive_23 : (745 / 23 == 0 || ((bins18For 4 23).smallPrimes.isEmpty && bleInt (bins18For 4 23).restMassHi 0)) = false := by decide
set_option maxRecDepth 16384 in
theorem gsurv_23 : bleInt (bins18For 4 23).survLo18 0 = false := by decide
set_option maxRecDepth 16384 in
theorem gcoeffs_23 : (binElemCoeffs18 (bins18For 4 23) (745 / 23)).tail = gpref_23_1 := by decide +kernel
set_option maxRecDepth 16384 in
theorem gfin_23 : (gr_23_1.1.map fun v => ceilDiv (v * S28) (bins18For 4 23).survLo18, gr_23_1.2.map fun v => ceilDiv (v * S28) (bins18For 4 23).survLo18) = g_23 := by decide +kernel

end TrajT4
end BuchstabSwitchingK2.FiniteSlabs


namespace BuchstabSwitchingK2.FiniteSlabs
namespace TrajT4

set_option maxRecDepth 16384 in
theorem grstep_24_0 : addGapBin18.loopR g_23 24 1 gpref_24_0 g_23 = gr_24_0 := by decide +kernel

end TrajT4
end BuchstabSwitchingK2.FiniteSlabs


namespace BuchstabSwitchingK2.FiniteSlabs
namespace TrajT4

set_option maxRecDepth 16384 in
theorem grstep_24_1 : addGapBin18.loopR g_23 24 (1 + gpref_24_0.length) gseg_24_1 gr_24_0 = gr_24_1 := by decide +kernel
set_option maxRecDepth 16384 in
theorem gnonempty_24 : g_23.1.isEmpty = false := by decide
set_option maxRecDepth 16384 in
theorem gactive_24 : (745 / 24 == 0 || ((bins18For 4 24).smallPrimes.isEmpty && bleInt (bins18For 4 24).restMassHi 0)) = false := by decide
set_option maxRecDepth 16384 in
theorem gsurv_24 : bleInt (bins18For 4 24).survLo18 0 = false := by decide
set_option maxRecDepth 16384 in
theorem gcoeffs_24 : (binElemCoeffs18 (bins18For 4 24) (745 / 24)).tail = gpref_24_1 := by decide +kernel
set_option maxRecDepth 16384 in
theorem gfin_24 : (gr_24_1.1.map fun v => ceilDiv (v * S28) (bins18For 4 24).survLo18, gr_24_1.2.map fun v => ceilDiv (v * S28) (bins18For 4 24).survLo18) = g_24 := by decide +kernel

end TrajT4
end BuchstabSwitchingK2.FiniteSlabs


namespace BuchstabSwitchingK2.FiniteSlabs
namespace TrajT4

set_option maxRecDepth 16384 in
theorem grstep_25_0 : addGapBin18.loopR g_24 25 1 gpref_25_0 g_24 = gr_25_0 := by decide +kernel

end TrajT4
end BuchstabSwitchingK2.FiniteSlabs


namespace BuchstabSwitchingK2.FiniteSlabs
namespace TrajT4

set_option maxRecDepth 16384 in
theorem grstep_25_1 : addGapBin18.loopR g_24 25 (1 + gpref_25_0.length) gseg_25_1 gr_25_0 = gr_25_1 := by decide +kernel
set_option maxRecDepth 16384 in
theorem gnonempty_25 : g_24.1.isEmpty = false := by decide
set_option maxRecDepth 16384 in
theorem gactive_25 : (745 / 25 == 0 || ((bins18For 4 25).smallPrimes.isEmpty && bleInt (bins18For 4 25).restMassHi 0)) = false := by decide
set_option maxRecDepth 16384 in
theorem gsurv_25 : bleInt (bins18For 4 25).survLo18 0 = false := by decide
set_option maxRecDepth 16384 in
theorem gcoeffs_25 : (binElemCoeffs18 (bins18For 4 25) (745 / 25)).tail = gpref_25_1 := by decide +kernel
set_option maxRecDepth 16384 in
theorem gfin_25 : (gr_25_1.1.map fun v => ceilDiv (v * S28) (bins18For 4 25).survLo18, gr_25_1.2.map fun v => ceilDiv (v * S28) (bins18For 4 25).survLo18) = g_25 := by decide +kernel

end TrajT4
end BuchstabSwitchingK2.FiniteSlabs


namespace BuchstabSwitchingK2.FiniteSlabs
namespace TrajT4

set_option maxRecDepth 16384 in
theorem grstep_26_0 : addGapBin18.loopR g_25 26 1 gpref_26_0 g_25 = gr_26_0 := by decide +kernel

end TrajT4
end BuchstabSwitchingK2.FiniteSlabs


namespace BuchstabSwitchingK2.FiniteSlabs
namespace TrajT4

set_option maxRecDepth 16384 in
theorem grstep_26_1 : addGapBin18.loopR g_25 26 (1 + gpref_26_0.length) gseg_26_1 gr_26_0 = gr_26_1 := by decide +kernel
set_option maxRecDepth 16384 in
theorem gnonempty_26 : g_25.1.isEmpty = false := by decide
set_option maxRecDepth 16384 in
theorem gactive_26 : (745 / 26 == 0 || ((bins18For 4 26).smallPrimes.isEmpty && bleInt (bins18For 4 26).restMassHi 0)) = false := by decide
set_option maxRecDepth 16384 in
theorem gsurv_26 : bleInt (bins18For 4 26).survLo18 0 = false := by decide
set_option maxRecDepth 16384 in
theorem gcoeffs_26 : (binElemCoeffs18 (bins18For 4 26) (745 / 26)).tail = gpref_26_1 := by decide +kernel
set_option maxRecDepth 16384 in
theorem gfin_26 : (gr_26_1.1.map fun v => ceilDiv (v * S28) (bins18For 4 26).survLo18, gr_26_1.2.map fun v => ceilDiv (v * S28) (bins18For 4 26).survLo18) = g_26 := by decide +kernel

end TrajT4
end BuchstabSwitchingK2.FiniteSlabs


namespace BuchstabSwitchingK2.FiniteSlabs
namespace TrajT4

set_option maxRecDepth 16384 in
theorem grstep_27_0 : addGapBin18.loopR g_26 27 1 gpref_27_0 g_26 = gr_27_0 := by decide +kernel

end TrajT4
end BuchstabSwitchingK2.FiniteSlabs


namespace BuchstabSwitchingK2.FiniteSlabs
namespace TrajT4

set_option maxRecDepth 16384 in
theorem grstep_27_1 : addGapBin18.loopR g_26 27 (1 + gpref_27_0.length) gseg_27_1 gr_27_0 = gr_27_1 := by decide +kernel
set_option maxRecDepth 16384 in
theorem gnonempty_27 : g_26.1.isEmpty = false := by decide
set_option maxRecDepth 16384 in
theorem gactive_27 : (745 / 27 == 0 || ((bins18For 4 27).smallPrimes.isEmpty && bleInt (bins18For 4 27).restMassHi 0)) = false := by decide
set_option maxRecDepth 16384 in
theorem gsurv_27 : bleInt (bins18For 4 27).survLo18 0 = false := by decide
set_option maxRecDepth 16384 in
theorem gcoeffs_27 : (binElemCoeffs18 (bins18For 4 27) (745 / 27)).tail = gpref_27_1 := by decide +kernel
set_option maxRecDepth 16384 in
theorem gfin_27 : (gr_27_1.1.map fun v => ceilDiv (v * S28) (bins18For 4 27).survLo18, gr_27_1.2.map fun v => ceilDiv (v * S28) (bins18For 4 27).survLo18) = g_27 := by decide +kernel

end TrajT4
end BuchstabSwitchingK2.FiniteSlabs


namespace BuchstabSwitchingK2.FiniteSlabs
namespace TrajT4

set_option maxRecDepth 16384 in
theorem grstep_28_0 : addGapBin18.loopR g_27 28 1 gpref_28_0 g_27 = gr_28_0 := by decide +kernel

end TrajT4
end BuchstabSwitchingK2.FiniteSlabs


namespace BuchstabSwitchingK2.FiniteSlabs
namespace TrajT4

set_option maxRecDepth 16384 in
theorem grstep_28_1 : addGapBin18.loopR g_27 28 (1 + gpref_28_0.length) gseg_28_1 gr_28_0 = gr_28_1 := by decide +kernel
set_option maxRecDepth 16384 in
theorem gnonempty_28 : g_27.1.isEmpty = false := by decide
set_option maxRecDepth 16384 in
theorem gactive_28 : (745 / 28 == 0 || ((bins18For 4 28).smallPrimes.isEmpty && bleInt (bins18For 4 28).restMassHi 0)) = false := by decide
set_option maxRecDepth 16384 in
theorem gsurv_28 : bleInt (bins18For 4 28).survLo18 0 = false := by decide
set_option maxRecDepth 16384 in
theorem gcoeffs_28 : (binElemCoeffs18 (bins18For 4 28) (745 / 28)).tail = gpref_28_1 := by decide +kernel
set_option maxRecDepth 16384 in
theorem gfin_28 : (gr_28_1.1.map fun v => ceilDiv (v * S28) (bins18For 4 28).survLo18, gr_28_1.2.map fun v => ceilDiv (v * S28) (bins18For 4 28).survLo18) = g_28 := by decide +kernel

end TrajT4
end BuchstabSwitchingK2.FiniteSlabs


namespace BuchstabSwitchingK2.FiniteSlabs
namespace TrajT4

set_option maxRecDepth 16384 in
theorem grstep_29_0 : addGapBin18.loopR g_28 29 1 gpref_29_0 g_28 = gr_29_0 := by decide +kernel

end TrajT4
end BuchstabSwitchingK2.FiniteSlabs


namespace BuchstabSwitchingK2.FiniteSlabs
namespace TrajT4

set_option maxRecDepth 16384 in
theorem grstep_29_1 : addGapBin18.loopR g_28 29 (1 + gpref_29_0.length) gseg_29_1 gr_29_0 = gr_29_1 := by decide +kernel
set_option maxRecDepth 16384 in
theorem gnonempty_29 : g_28.1.isEmpty = false := by decide
set_option maxRecDepth 16384 in
theorem gactive_29 : (745 / 29 == 0 || ((bins18For 4 29).smallPrimes.isEmpty && bleInt (bins18For 4 29).restMassHi 0)) = false := by decide
set_option maxRecDepth 16384 in
theorem gsurv_29 : bleInt (bins18For 4 29).survLo18 0 = false := by decide
set_option maxRecDepth 16384 in
theorem gcoeffs_29 : (binElemCoeffs18 (bins18For 4 29) (745 / 29)).tail = gpref_29_1 := by decide +kernel
set_option maxRecDepth 16384 in
theorem gfin_29 : (gr_29_1.1.map fun v => ceilDiv (v * S28) (bins18For 4 29).survLo18, gr_29_1.2.map fun v => ceilDiv (v * S28) (bins18For 4 29).survLo18) = g_29 := by decide +kernel

end TrajT4
end BuchstabSwitchingK2.FiniteSlabs


namespace BuchstabSwitchingK2.FiniteSlabs
namespace TrajT4

set_option maxRecDepth 16384 in
theorem grstep_30_0 : addGapBin18.loopR g_29 30 1 gpref_30_0 g_29 = gr_30_0 := by decide +kernel

end TrajT4
end BuchstabSwitchingK2.FiniteSlabs


namespace BuchstabSwitchingK2.FiniteSlabs
namespace TrajT4

set_option maxRecDepth 16384 in
theorem grstep_30_1 : addGapBin18.loopR g_29 30 (1 + gpref_30_0.length) gseg_30_1 gr_30_0 = gr_30_1 := by decide +kernel
set_option maxRecDepth 16384 in
theorem gnonempty_30 : g_29.1.isEmpty = false := by decide
set_option maxRecDepth 16384 in
theorem gactive_30 : (745 / 30 == 0 || ((bins18For 4 30).smallPrimes.isEmpty && bleInt (bins18For 4 30).restMassHi 0)) = false := by decide
set_option maxRecDepth 16384 in
theorem gsurv_30 : bleInt (bins18For 4 30).survLo18 0 = false := by decide
set_option maxRecDepth 16384 in
theorem gcoeffs_30 : (binElemCoeffs18 (bins18For 4 30) (745 / 30)).tail = gpref_30_1 := by decide +kernel
set_option maxRecDepth 16384 in
theorem gfin_30 : (gr_30_1.1.map fun v => ceilDiv (v * S28) (bins18For 4 30).survLo18, gr_30_1.2.map fun v => ceilDiv (v * S28) (bins18For 4 30).survLo18) = g_30 := by decide +kernel

end TrajT4
end BuchstabSwitchingK2.FiniteSlabs


namespace BuchstabSwitchingK2.FiniteSlabs
namespace TrajT4

set_option maxRecDepth 16384 in
theorem grstep_31_0 : addGapBin18.loopR g_30 31 1 gpref_31_0 g_30 = gr_31_0 := by decide +kernel

end TrajT4
end BuchstabSwitchingK2.FiniteSlabs


namespace BuchstabSwitchingK2.FiniteSlabs
namespace TrajT4

set_option maxRecDepth 16384 in
theorem grstep_31_1 : addGapBin18.loopR g_30 31 (1 + gpref_31_0.length) gseg_31_1 gr_31_0 = gr_31_1 := by decide +kernel
set_option maxRecDepth 16384 in
theorem gnonempty_31 : g_30.1.isEmpty = false := by decide
set_option maxRecDepth 16384 in
theorem gactive_31 : (745 / 31 == 0 || ((bins18For 4 31).smallPrimes.isEmpty && bleInt (bins18For 4 31).restMassHi 0)) = false := by decide
set_option maxRecDepth 16384 in
theorem gsurv_31 : bleInt (bins18For 4 31).survLo18 0 = false := by decide
set_option maxRecDepth 16384 in
theorem gcoeffs_31 : (binElemCoeffs18 (bins18For 4 31) (745 / 31)).tail = gpref_31_1 := by decide +kernel
set_option maxRecDepth 16384 in
theorem gfin_31 : (gr_31_1.1.map fun v => ceilDiv (v * S28) (bins18For 4 31).survLo18, gr_31_1.2.map fun v => ceilDiv (v * S28) (bins18For 4 31).survLo18) = g_31 := by decide +kernel

end TrajT4
end BuchstabSwitchingK2.FiniteSlabs


namespace BuchstabSwitchingK2.FiniteSlabs
namespace TrajT4

set_option maxRecDepth 16384 in
theorem grstep_32_0 : addGapBin18.loopR g_31 32 1 gpref_32_0 g_31 = gr_32_0 := by decide +kernel

end TrajT4
end BuchstabSwitchingK2.FiniteSlabs
