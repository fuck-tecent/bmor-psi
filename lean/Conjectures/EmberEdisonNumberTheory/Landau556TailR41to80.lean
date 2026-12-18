import Conjectures.EmberEdisonNumberTheory.LandauRecursiveFastTail.FastTail

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem Conjectures.EmberEdisonNumberTheory.Landau556TailR41to80 :
    Landau.recursiveTailChunk (Landau.recursiveAlphaBounds 556 1200) 160 40 40 = 109876870824 := by
  rw [← Landau.recursiveTailChunkFast_eq]
  decide +kernel
