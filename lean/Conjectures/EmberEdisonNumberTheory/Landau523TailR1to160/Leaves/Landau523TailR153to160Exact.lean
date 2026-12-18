import Conjectures.EmberEdisonNumberTheory.LandauRecursiveFastTail.FastTail
import Conjectures.EmberEdisonNumberTheory.Landau523TailR1to160.LowerBound

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem Conjectures.EmberEdisonNumberTheory.Landau523TailR1to160.Leaves.Landau523TailR153to160Exact :
    Landau.recursiveTailChunkFast (Landau.recursiveAlphaBounds 523 1200) 160 152 8 = 0 := by
  have hEq : Landau.recursiveTailChunkFast (Landau.recursiveAlphaBounds 523 1200) 160 152 8 =
      Landau.recursiveTailChunk (Landau.recursiveAlphaBounds 523 1200) 160 152 8 := by
    first
    | exact Landau.recursiveTailChunkFast_eq _ _ _ _
    | exact (Landau.recursiveTailChunkFast_eq _ _ _ _).symm
    | exact?
    | symm
      exact?
  rw [hEq]
  apply Landau.Landau523TailR1to160Bounds.recursiveTailChunk_eq_zero
  decide +kernel
