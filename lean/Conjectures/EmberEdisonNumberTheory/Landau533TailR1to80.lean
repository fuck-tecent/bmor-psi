import Conjectures.EmberEdisonNumberTheory.LandauRecursiveFastTail.FastTail

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem Conjectures.EmberEdisonNumberTheory.Landau533TailR1to80 :
    Landau.recursiveTailChunk (Landau.recursiveAlphaBounds 533 1200) 160 0 80 = 427278088138 := by
  rw [← Landau.recursiveTailChunkFast_eq]
  decide +kernel
