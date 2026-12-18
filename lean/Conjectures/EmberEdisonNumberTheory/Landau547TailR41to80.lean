import Conjectures.EmberEdisonNumberTheory.LandauRecursiveFastTail.FastTail

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem Conjectures.EmberEdisonNumberTheory.Landau547TailR41to80 :
    Landau.recursiveTailChunk (Landau.recursiveAlphaBounds 547 1200) 160 40 40 = 112182788033 := by
  rw [← Landau.recursiveTailChunkFast_eq]
  decide +kernel
