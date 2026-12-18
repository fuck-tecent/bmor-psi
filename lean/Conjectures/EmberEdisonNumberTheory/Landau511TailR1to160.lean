import Conjectures.EmberEdisonNumberTheory.LandauRecursiveFastTail.FastTail
import Conjectures.EmberEdisonNumberTheory.Landau511TailR1to96
import Conjectures.EmberEdisonNumberTheory.Landau511TailR97to160

theorem Conjectures.EmberEdisonNumberTheory.Landau511TailR1to160 :
    (Landau.recursiveTailChunkFast (Landau.recursiveAlphaBounds 511 1200) 160 0 8 = 74147785960) ∧
    (Landau.recursiveTailChunkFast (Landau.recursiveAlphaBounds 511 1200) 160 8 8 = 67029787992) ∧
    (Landau.recursiveTailChunkFast (Landau.recursiveAlphaBounds 511 1200) 160 16 8 = 59757625546) ∧
    (Landau.recursiveTailChunkFast (Landau.recursiveAlphaBounds 511 1200) 160 24 8 = 52778861129) ∧
    (Landau.recursiveTailChunkFast (Landau.recursiveAlphaBounds 511 1200) 160 32 8 = 45591897303) ∧
    (Landau.recursiveTailChunkFast (Landau.recursiveAlphaBounds 511 1200) 160 40 8 = 38431165834) ∧
    (Landau.recursiveTailChunkFast (Landau.recursiveAlphaBounds 511 1200) 160 48 8 = 31286465174) ∧
    (Landau.recursiveTailChunkFast (Landau.recursiveAlphaBounds 511 1200) 160 56 8 = 23905865811) ∧
    (Landau.recursiveTailChunkFast (Landau.recursiveAlphaBounds 511 1200) 160 64 8 = 16529391423) ∧
    (Landau.recursiveTailChunkFast (Landau.recursiveAlphaBounds 511 1200) 160 72 8 = 8877644512) ∧
    (Landau.recursiveTailChunkFast (Landau.recursiveAlphaBounds 511 1200) 160 80 8 = 1648388729) ∧
    (Landau.recursiveTailChunkFast (Landau.recursiveAlphaBounds 511 1200) 160 88 8 = 0) ∧
    (Landau.recursiveTailChunkFast (Landau.recursiveAlphaBounds 511 1200) 160 96 8 = 0) ∧
    (Landau.recursiveTailChunkFast (Landau.recursiveAlphaBounds 511 1200) 160 104 8 = 0) ∧
    (Landau.recursiveTailChunkFast (Landau.recursiveAlphaBounds 511 1200) 160 112 8 = 0) ∧
    (Landau.recursiveTailChunkFast (Landau.recursiveAlphaBounds 511 1200) 160 120 8 = 0) ∧
    (Landau.recursiveTailChunkFast (Landau.recursiveAlphaBounds 511 1200) 160 128 8 = 0) ∧
    (Landau.recursiveTailChunkFast (Landau.recursiveAlphaBounds 511 1200) 160 136 8 = 0) ∧
    (Landau.recursiveTailChunkFast (Landau.recursiveAlphaBounds 511 1200) 160 144 8 = 0) ∧
    (Landau.recursiveTailChunkFast (Landau.recursiveAlphaBounds 511 1200) 160 152 8 = 0) := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12⟩ := Conjectures.EmberEdisonNumberTheory.Landau511TailR1to96
  obtain ⟨h13, h14, h15, h16, h17, h18, h19, h20⟩ := Conjectures.EmberEdisonNumberTheory.Landau511TailR97to160
  exact ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, h19, h20⟩
