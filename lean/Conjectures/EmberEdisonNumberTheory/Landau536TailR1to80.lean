import Conjectures.EmberEdisonNumberTheory.LandauRecursiveFastTail.FastTail

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem Conjectures.EmberEdisonNumberTheory.Landau536TailR1to80 :
    Landau.recursiveTailChunk (Landau.recursiveAlphaBounds 536 1200) 160 0 80 = 428438622236 := by
  rw [← Landau.recursiveTailChunkFast_eq]
  decide +kernel
