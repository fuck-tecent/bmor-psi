import Conjectures.EmberEdisonNumberTheory.LandauRecursiveFastTail.FastTail

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem Conjectures.EmberEdisonNumberTheory.Landau523TailR1to160.Leaves.Landau523TailR1to8Exact :
    Landau.recursiveTailChunkFast (Landau.recursiveAlphaBounds 523 1200) 160 0 8 = 76312040648 := by
  decide +kernel
