import Conjectures.EmberEdisonNumberTheory.LandauRecursiveFastTail.FastTail

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem Conjectures.EmberEdisonNumberTheory.Landau576TailR1to80 :
    Landau.recursiveTailChunk (Landau.recursiveAlphaBounds 576 1200) 160 0 80 = 441788539384 := by
  rw [← Landau.recursiveTailChunkFast_eq]
  decide +kernel
