import Conjectures.EmberEdisonNumberTheory.LandauRecursiveFastTail.FastTail

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem Conjectures.EmberEdisonNumberTheory.Landau539TailR81to160 :
    Landau.recursiveTailChunk (Landau.recursiveAlphaBounds 539 1200) 160 80 80 = 91499974 := by
  rw [← Landau.recursiveTailChunkFast_eq]
  decide +kernel
