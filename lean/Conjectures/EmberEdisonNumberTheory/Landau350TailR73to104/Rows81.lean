import Conjectures.EmberEdisonNumberTheory.LandauRecursiveFastTail.FastTail

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem Conjectures.EmberEdisonNumberTheory.Landau350TailR73to104.Rows81.replay :
    Landau.recursiveTailChunkFast (Landau.recursiveAlphaBounds 350 1200) 160 80 8 = 14592397462 := by
  decide +kernel
