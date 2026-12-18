import Conjectures.EmberEdisonNumberTheory.LandauRecursiveFastTail.FastTail

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem Conjectures.EmberEdisonNumberTheory.Landau523TailR1to160.Leaves.Landau523TailR41to48Exact :
    Landau.recursiveTailChunkFast (Landau.recursiveAlphaBounds 523 1200) 160 40 8 = 38840962299 := by
  decide +kernel
