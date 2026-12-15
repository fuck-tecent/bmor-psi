import Conjectures.EmberEdisonNumberTheory.LandauRecursiveFastTail.FastTail

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem Conjectures.EmberEdisonNumberTheory.Landau350TailR137to160.Rows137.replay :
    Landau.recursiveTailChunkFast (Landau.recursiveAlphaBounds 350 1200) 160 136 8 = 0 := by
  decide +kernel
