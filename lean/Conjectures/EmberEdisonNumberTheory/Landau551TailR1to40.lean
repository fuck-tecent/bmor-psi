import Conjectures.EmberEdisonNumberTheory.LandauRecursiveFastTail.FastTail

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem Conjectures.EmberEdisonNumberTheory.Landau551TailR1to40 :
    Landau.recursiveTailChunk (Landau.recursiveAlphaBounds 551 1200) 160 0 40 = 322676310097 := by
  rw [← Landau.recursiveTailChunkFast_eq]
  decide +kernel
