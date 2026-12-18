import Conjectures.EmberEdisonNumberTheory.LandauRecursiveFastTail.FastTail

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem Conjectures.EmberEdisonNumberTheory.Landau552TailR41to80 :
    Landau.recursiveTailChunk (Landau.recursiveAlphaBounds 552 1200) 160 40 40 = 110820650961 := by
  rw [← Landau.recursiveTailChunkFast_eq]
  decide +kernel
