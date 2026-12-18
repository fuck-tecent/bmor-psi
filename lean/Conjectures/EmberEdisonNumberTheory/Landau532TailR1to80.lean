import Conjectures.EmberEdisonNumberTheory.LandauRecursiveFastTail.FastTail

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem Conjectures.EmberEdisonNumberTheory.Landau532TailR1to80 :
    Landau.recursiveTailChunk (Landau.recursiveAlphaBounds 532 1200) 160 0 80 = 426871207327 := by
  rw [← Landau.recursiveTailChunkFast_eq]
  decide +kernel
