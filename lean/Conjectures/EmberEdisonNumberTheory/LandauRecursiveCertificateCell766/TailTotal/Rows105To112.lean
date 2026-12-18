import Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCell766.TailTotal.Bounds

namespace Landau.WholeCell766.TailTotal

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem rows105To112 :
    recursiveTailChunk (recursiveAlphaBounds 766 1200) 160 104 8 = 0 := by
  apply Landau.WholeCell766.ShortTailBound.recursiveTailChunk_eq_zero_of_check
  decide +kernel

end Landau.WholeCell766.TailTotal
