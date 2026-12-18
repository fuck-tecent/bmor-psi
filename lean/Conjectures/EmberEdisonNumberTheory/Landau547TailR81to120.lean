import Conjectures.EmberEdisonNumberTheory.LandauRecursiveFastTail.FastTail

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem Conjectures.EmberEdisonNumberTheory.Landau547TailR81to120 :
    Landau.recursiveTailChunk (Landau.recursiveAlphaBounds 547 1200) 160 80 40 = 0 := by
  rw [← Landau.recursiveTailChunkFast_eq]
  decide +kernel
