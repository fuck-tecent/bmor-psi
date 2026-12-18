import Conjectures.EmberEdisonNumberTheory.LandauRecursiveFastTail.FastTail

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem Conjectures.EmberEdisonNumberTheory.Landau534TailR81to160 :
    Landau.recursiveTailChunk (Landau.recursiveAlphaBounds 534 1200) 160 80 80 = 283384483 := by
  rw [← Landau.recursiveTailChunkFast_eq]
  decide +kernel
