import Conjectures.EmberEdisonNumberTheory.LandauRecursiveFastTail.FastTail

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem Conjectures.EmberEdisonNumberTheory.Landau512TailR1to160.Leaves.Landau512TailR33to40Exact :
    Landau.recursiveTailChunkFast (Landau.recursiveAlphaBounds 512 1200) 160 32 8 = 45673675474 := by
  decide +kernel
