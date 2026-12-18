import Conjectures.EmberEdisonNumberTheory.LandauRecursiveFastTail.FastTail

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem Conjectures.EmberEdisonNumberTheory.Landau540TailR81to160 :
    Landau.recursiveTailChunk (Landau.recursiveAlphaBounds 540 1200) 160 80 80 = 76448000 := by
  rw [← Landau.recursiveTailChunkFast_eq]
  decide +kernel
