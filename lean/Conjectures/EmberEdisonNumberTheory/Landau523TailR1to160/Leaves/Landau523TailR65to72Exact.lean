import Conjectures.EmberEdisonNumberTheory.LandauRecursiveFastTail.FastTail

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem Conjectures.EmberEdisonNumberTheory.Landau523TailR1to160.Leaves.Landau523TailR65to72Exact :
    Landau.recursiveTailChunkFast (Landau.recursiveAlphaBounds 523 1200) 160 64 8 = 15687933960 := by
  decide +kernel
