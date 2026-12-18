import Conjectures.EmberEdisonNumberTheory.LandauRecursiveFastTail.FastTail

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem Conjectures.EmberEdisonNumberTheory.Landau512TailR1to160.Leaves.Landau512TailR9to16Exact :
    Landau.recursiveTailChunkFast (Landau.recursiveAlphaBounds 512 1200) 160 8 8 = 67132695574 := by
  decide +kernel
