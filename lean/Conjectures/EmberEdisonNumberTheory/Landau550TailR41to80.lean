import Conjectures.EmberEdisonNumberTheory.LandauRecursiveFastTail.FastTail

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem Conjectures.EmberEdisonNumberTheory.Landau550TailR41to80 :
    Landau.recursiveTailChunk (Landau.recursiveAlphaBounds 550 1200) 160 40 40 = 111256702128 := by
  rw [← Landau.recursiveTailChunkFast_eq]
  decide +kernel
