import Conjectures.EmberEdisonNumberTheory.LandauRecursiveFastTail.FastTail

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem Conjectures.EmberEdisonNumberTheory.Landau554TailR41to80 :
    Landau.recursiveTailChunk (Landau.recursiveAlphaBounds 554 1200) 160 40 40 = 110234345862 := by
  rw [← Landau.recursiveTailChunkFast_eq]
  decide +kernel
