import Conjectures.EmberEdisonNumberTheory.LandauRecursiveFastTail.FastTail

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem Conjectures.EmberEdisonNumberTheory.Landau536TailR81to160 :
    Landau.recursiveTailChunk (Landau.recursiveAlphaBounds 536 1200) 160 80 80 = 236446032 := by
  rw [← Landau.recursiveTailChunkFast_eq]
  decide +kernel
