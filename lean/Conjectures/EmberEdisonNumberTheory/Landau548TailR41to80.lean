import Conjectures.EmberEdisonNumberTheory.LandauRecursiveFastTail.FastTail

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem Conjectures.EmberEdisonNumberTheory.Landau548TailR41to80 :
    Landau.recursiveTailChunk (Landau.recursiveAlphaBounds 548 1200) 160 40 40 = 111829131194 := by
  rw [← Landau.recursiveTailChunkFast_eq]
  decide +kernel
