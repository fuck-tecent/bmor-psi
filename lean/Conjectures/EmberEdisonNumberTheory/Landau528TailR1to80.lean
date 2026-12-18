import Conjectures.EmberEdisonNumberTheory.LandauRecursiveFastTail.FastTail

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem Conjectures.EmberEdisonNumberTheory.Landau528TailR1to80 :
    Landau.recursiveTailChunk (Landau.recursiveAlphaBounds 528 1200) 160 0 80 = 425141999098 := by
  rw [← Landau.recursiveTailChunkFast_eq]
  decide +kernel
