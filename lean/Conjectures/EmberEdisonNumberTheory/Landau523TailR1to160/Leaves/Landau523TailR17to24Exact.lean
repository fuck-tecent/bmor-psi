import Conjectures.EmberEdisonNumberTheory.LandauRecursiveFastTail.FastTail

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem Conjectures.EmberEdisonNumberTheory.Landau523TailR1to160.Leaves.Landau523TailR17to24Exact :
    Landau.recursiveTailChunkFast (Landau.recursiveAlphaBounds 523 1200) 160 16 8 = 61323805835 := by
  decide +kernel
