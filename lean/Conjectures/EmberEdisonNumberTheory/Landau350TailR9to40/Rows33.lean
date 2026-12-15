import Conjectures.EmberEdisonNumberTheory.LandauRecursiveFastTail.FastTail

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem Conjectures.EmberEdisonNumberTheory.Landau350TailR9to40.Rows33.replay :
    Landau.recursiveTailChunkFast (Landau.recursiveAlphaBounds 350 1200) 160 32 8 = 34353751054 := by
  decide +kernel
