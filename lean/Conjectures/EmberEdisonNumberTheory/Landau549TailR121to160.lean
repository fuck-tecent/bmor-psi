import Conjectures.EmberEdisonNumberTheory.LandauRecursiveFastTail.FastTail

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem Conjectures.EmberEdisonNumberTheory.Landau549TailR121to160 :
    Landau.recursiveTailChunk (Landau.recursiveAlphaBounds 549 1200) 160 120 40 = 0 := by
  rw [← Landau.recursiveTailChunkFast_eq]
  decide +kernel
