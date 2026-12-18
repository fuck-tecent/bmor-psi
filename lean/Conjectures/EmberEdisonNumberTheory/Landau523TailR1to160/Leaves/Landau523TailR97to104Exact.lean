import Conjectures.EmberEdisonNumberTheory.LandauRecursiveFastTail.FastTail

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem Conjectures.EmberEdisonNumberTheory.Landau523TailR1to160.Leaves.Landau523TailR97to104Exact :
    Landau.recursiveTailChunkFast (Landau.recursiveAlphaBounds 523 1200) 160 96 8 = 0 := by
  decide +kernel
