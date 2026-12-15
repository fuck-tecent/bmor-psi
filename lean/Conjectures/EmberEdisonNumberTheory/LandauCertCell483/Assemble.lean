import Conjectures.EmberEdisonNumberTheory.LandauRecursiveSharedThresholdTriple.SharedTriple
import Conjectures.EmberEdisonNumberTheory.LandauRecursiveFastTail.FastTail
import Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCell1.ChunkReduction
import Conjectures.EmberEdisonNumberTheory.Landau483TripleR1to154
import Conjectures.EmberEdisonNumberTheory.Landau483TripleR155to232
import Conjectures.EmberEdisonNumberTheory.Landau483TripleR233to299
import Conjectures.EmberEdisonNumberTheory.Landau483TailR1to160

/-
SPDX-License-Identifier: Apache-2.0
Combine independent fixed-point certificates for one canonical grid cell.
https://github.com/CGandGameEngineLearner/landau-fourth-problem-1.323/blob/42cd8945093d9c82379dc9193b2e5fb6c8758c78/lean/Landau/HarmanRecursiveCertificate.lean
-/

namespace Conjectures.EmberEdisonNumberTheory.LandauCertCell483.Assemble

open Landau

private def tripleLens : List ℕ := [11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 9, 9, 9, 9, 9, 9, 9, 9, 6, 8, 8, 8, 8, 8, 8, 8, 8, 3]

private theorem tripleChunks :
    chunkSums (fun index => weightedTripleRowTermShared 1200 300 483 (72 * 1200 * 300) (floorScaled (4 * 1200 + 5 * 483 - 3) (72 * 1200 * 300)) (index + 1)) tripleLens 0 =
    [weightedTripleChunkShared 1200 300 483 (72 * 1200 * 300) (floorScaled (4 * 1200 + 5 * 483 - 3) (72 * 1200 * 300)) 0 11,
     weightedTripleChunkShared 1200 300 483 (72 * 1200 * 300) (floorScaled (4 * 1200 + 5 * 483 - 3) (72 * 1200 * 300)) 11 11,
     weightedTripleChunkShared 1200 300 483 (72 * 1200 * 300) (floorScaled (4 * 1200 + 5 * 483 - 3) (72 * 1200 * 300)) 22 11,
     weightedTripleChunkShared 1200 300 483 (72 * 1200 * 300) (floorScaled (4 * 1200 + 5 * 483 - 3) (72 * 1200 * 300)) 33 11,
     weightedTripleChunkShared 1200 300 483 (72 * 1200 * 300) (floorScaled (4 * 1200 + 5 * 483 - 3) (72 * 1200 * 300)) 44 11,
     weightedTripleChunkShared 1200 300 483 (72 * 1200 * 300) (floorScaled (4 * 1200 + 5 * 483 - 3) (72 * 1200 * 300)) 55 11,
     weightedTripleChunkShared 1200 300 483 (72 * 1200 * 300) (floorScaled (4 * 1200 + 5 * 483 - 3) (72 * 1200 * 300)) 66 11,
     weightedTripleChunkShared 1200 300 483 (72 * 1200 * 300) (floorScaled (4 * 1200 + 5 * 483 - 3) (72 * 1200 * 300)) 77 11,
     weightedTripleChunkShared 1200 300 483 (72 * 1200 * 300) (floorScaled (4 * 1200 + 5 * 483 - 3) (72 * 1200 * 300)) 88 11,
     weightedTripleChunkShared 1200 300 483 (72 * 1200 * 300) (floorScaled (4 * 1200 + 5 * 483 - 3) (72 * 1200 * 300)) 99 11,
     weightedTripleChunkShared 1200 300 483 (72 * 1200 * 300) (floorScaled (4 * 1200 + 5 * 483 - 3) (72 * 1200 * 300)) 110 11,
     weightedTripleChunkShared 1200 300 483 (72 * 1200 * 300) (floorScaled (4 * 1200 + 5 * 483 - 3) (72 * 1200 * 300)) 121 11,
     weightedTripleChunkShared 1200 300 483 (72 * 1200 * 300) (floorScaled (4 * 1200 + 5 * 483 - 3) (72 * 1200 * 300)) 132 11,
     weightedTripleChunkShared 1200 300 483 (72 * 1200 * 300) (floorScaled (4 * 1200 + 5 * 483 - 3) (72 * 1200 * 300)) 143 11,
     weightedTripleChunkShared 1200 300 483 (72 * 1200 * 300) (floorScaled (4 * 1200 + 5 * 483 - 3) (72 * 1200 * 300)) 154 9,
     weightedTripleChunkShared 1200 300 483 (72 * 1200 * 300) (floorScaled (4 * 1200 + 5 * 483 - 3) (72 * 1200 * 300)) 163 9,
     weightedTripleChunkShared 1200 300 483 (72 * 1200 * 300) (floorScaled (4 * 1200 + 5 * 483 - 3) (72 * 1200 * 300)) 172 9,
     weightedTripleChunkShared 1200 300 483 (72 * 1200 * 300) (floorScaled (4 * 1200 + 5 * 483 - 3) (72 * 1200 * 300)) 181 9,
     weightedTripleChunkShared 1200 300 483 (72 * 1200 * 300) (floorScaled (4 * 1200 + 5 * 483 - 3) (72 * 1200 * 300)) 190 9,
     weightedTripleChunkShared 1200 300 483 (72 * 1200 * 300) (floorScaled (4 * 1200 + 5 * 483 - 3) (72 * 1200 * 300)) 199 9,
     weightedTripleChunkShared 1200 300 483 (72 * 1200 * 300) (floorScaled (4 * 1200 + 5 * 483 - 3) (72 * 1200 * 300)) 208 9,
     weightedTripleChunkShared 1200 300 483 (72 * 1200 * 300) (floorScaled (4 * 1200 + 5 * 483 - 3) (72 * 1200 * 300)) 217 9,
     weightedTripleChunkShared 1200 300 483 (72 * 1200 * 300) (floorScaled (4 * 1200 + 5 * 483 - 3) (72 * 1200 * 300)) 226 6,
     weightedTripleChunkShared 1200 300 483 (72 * 1200 * 300) (floorScaled (4 * 1200 + 5 * 483 - 3) (72 * 1200 * 300)) 232 8,
     weightedTripleChunkShared 1200 300 483 (72 * 1200 * 300) (floorScaled (4 * 1200 + 5 * 483 - 3) (72 * 1200 * 300)) 240 8,
     weightedTripleChunkShared 1200 300 483 (72 * 1200 * 300) (floorScaled (4 * 1200 + 5 * 483 - 3) (72 * 1200 * 300)) 248 8,
     weightedTripleChunkShared 1200 300 483 (72 * 1200 * 300) (floorScaled (4 * 1200 + 5 * 483 - 3) (72 * 1200 * 300)) 256 8,
     weightedTripleChunkShared 1200 300 483 (72 * 1200 * 300) (floorScaled (4 * 1200 + 5 * 483 - 3) (72 * 1200 * 300)) 264 8,
     weightedTripleChunkShared 1200 300 483 (72 * 1200 * 300) (floorScaled (4 * 1200 + 5 * 483 - 3) (72 * 1200 * 300)) 272 8,
     weightedTripleChunkShared 1200 300 483 (72 * 1200 * 300) (floorScaled (4 * 1200 + 5 * 483 - 3) (72 * 1200 * 300)) 280 8,
     weightedTripleChunkShared 1200 300 483 (72 * 1200 * 300) (floorScaled (4 * 1200 + 5 * 483 - 3) (72 * 1200 * 300)) 288 8,
     weightedTripleChunkShared 1200 300 483 (72 * 1200 * 300) (floorScaled (4 * 1200 + 5 * 483 - 3) (72 * 1200 * 300)) 296 3] := rfl

private theorem triple_eq :
    weightedTripleLower 1200 300 483 (72 * 1200 * 300) (floorScaled (4 * 1200 + 5 * 483 - 3) (72 * 1200 * 300)) = 604400191543 := by
  rw [weightedTripleLower_eq_chunksShared 1200 300 483 (72 * 1200 * 300) (floorScaled (4 * 1200 + 5 * 483 - 3) (72 * 1200 * 300)) tripleLens (by decide)]
  rw [tripleChunks]
  simp only [List.sum_cons, List.sum_nil, Nat.add_zero,
    Conjectures.EmberEdisonNumberTheory.Landau483TripleR1to154.Rows1.replay,
    Conjectures.EmberEdisonNumberTheory.Landau483TripleR1to154.Rows12.replay,
    Conjectures.EmberEdisonNumberTheory.Landau483TripleR1to154.Rows23.replay,
    Conjectures.EmberEdisonNumberTheory.Landau483TripleR1to154.Rows34.replay,
    Conjectures.EmberEdisonNumberTheory.Landau483TripleR1to154.Rows45.replay,
    Conjectures.EmberEdisonNumberTheory.Landau483TripleR1to154.Rows56.replay,
    Conjectures.EmberEdisonNumberTheory.Landau483TripleR1to154.Rows67.replay,
    Conjectures.EmberEdisonNumberTheory.Landau483TripleR1to154.Rows78.replay,
    Conjectures.EmberEdisonNumberTheory.Landau483TripleR1to154.Rows89.replay,
    Conjectures.EmberEdisonNumberTheory.Landau483TripleR1to154.Rows100.replay,
    Conjectures.EmberEdisonNumberTheory.Landau483TripleR1to154.Rows111.replay,
    Conjectures.EmberEdisonNumberTheory.Landau483TripleR1to154.Rows122.replay,
    Conjectures.EmberEdisonNumberTheory.Landau483TripleR1to154.Rows133.replay,
    Conjectures.EmberEdisonNumberTheory.Landau483TripleR1to154.Rows144.replay,
    Conjectures.EmberEdisonNumberTheory.Landau483TripleR155to232.Rows155.replay,
    Conjectures.EmberEdisonNumberTheory.Landau483TripleR155to232.Rows164.replay,
    Conjectures.EmberEdisonNumberTheory.Landau483TripleR155to232.Rows173.replay,
    Conjectures.EmberEdisonNumberTheory.Landau483TripleR155to232.Rows182.replay,
    Conjectures.EmberEdisonNumberTheory.Landau483TripleR155to232.Rows191.replay,
    Conjectures.EmberEdisonNumberTheory.Landau483TripleR155to232.Rows200.replay,
    Conjectures.EmberEdisonNumberTheory.Landau483TripleR155to232.Rows209.replay,
    Conjectures.EmberEdisonNumberTheory.Landau483TripleR155to232.Rows218.replay,
    Conjectures.EmberEdisonNumberTheory.Landau483TripleR155to232.Rows227.replay,
    Conjectures.EmberEdisonNumberTheory.Landau483TripleR233to299.Rows233.replay,
    Conjectures.EmberEdisonNumberTheory.Landau483TripleR233to299.Rows241.replay,
    Conjectures.EmberEdisonNumberTheory.Landau483TripleR233to299.Rows249.replay,
    Conjectures.EmberEdisonNumberTheory.Landau483TripleR233to299.Rows257.replay,
    Conjectures.EmberEdisonNumberTheory.Landau483TripleR233to299.Rows265.replay,
    Conjectures.EmberEdisonNumberTheory.Landau483TripleR233to299.Rows273.replay,
    Conjectures.EmberEdisonNumberTheory.Landau483TripleR233to299.Rows281.replay,
    Conjectures.EmberEdisonNumberTheory.Landau483TripleR233to299.Rows289.replay,
    Conjectures.EmberEdisonNumberTheory.Landau483TripleR233to299.Rows297.replay] <;> decide +kernel

private def tailLens : List ℕ := [10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10]

private theorem tailChunks :
    chunkSums (recursiveTailRowLowerFast (recursiveAlphaBounds 483 1200) 160) tailLens 0 =
    [recursiveTailChunkFast (recursiveAlphaBounds 483 1200) 160 0 10,
     recursiveTailChunkFast (recursiveAlphaBounds 483 1200) 160 10 10,
     recursiveTailChunkFast (recursiveAlphaBounds 483 1200) 160 20 10,
     recursiveTailChunkFast (recursiveAlphaBounds 483 1200) 160 30 10,
     recursiveTailChunkFast (recursiveAlphaBounds 483 1200) 160 40 10,
     recursiveTailChunkFast (recursiveAlphaBounds 483 1200) 160 50 10,
     recursiveTailChunkFast (recursiveAlphaBounds 483 1200) 160 60 10,
     recursiveTailChunkFast (recursiveAlphaBounds 483 1200) 160 70 10,
     recursiveTailChunkFast (recursiveAlphaBounds 483 1200) 160 80 10,
     recursiveTailChunkFast (recursiveAlphaBounds 483 1200) 160 90 10,
     recursiveTailChunkFast (recursiveAlphaBounds 483 1200) 160 100 10,
     recursiveTailChunkFast (recursiveAlphaBounds 483 1200) 160 110 10,
     recursiveTailChunkFast (recursiveAlphaBounds 483 1200) 160 120 10,
     recursiveTailChunkFast (recursiveAlphaBounds 483 1200) 160 130 10,
     recursiveTailChunkFast (recursiveAlphaBounds 483 1200) 160 140 10,
     recursiveTailChunkFast (recursiveAlphaBounds 483 1200) 160 150 10] := rfl

private theorem tail_eq :
    recursiveTailLower (recursiveAlphaBounds 483 1200) 160 = 410351626797 := by
  rw [← recursiveTailLowerFast_eq, recursiveTailLowerFast_eq_chunks (recursiveAlphaBounds 483 1200) 160 tailLens (by decide)]
  have hguard : 0 < (recursiveAlphaBounds 483 1200).gammaMin ∧ (recursiveAlphaBounds 483 1200).tauMax < (recursiveAlphaBounds 483 1200).aMin := by decide
  rw [if_pos hguard]
  rw [tailChunks]
  simp only [List.sum_cons, List.sum_nil, Nat.add_zero,
    Conjectures.EmberEdisonNumberTheory.Landau483TailR1to160.Rows1.replay,
    Conjectures.EmberEdisonNumberTheory.Landau483TailR1to160.Rows11.replay,
    Conjectures.EmberEdisonNumberTheory.Landau483TailR1to160.Rows21.replay,
    Conjectures.EmberEdisonNumberTheory.Landau483TailR1to160.Rows31.replay,
    Conjectures.EmberEdisonNumberTheory.Landau483TailR1to160.Rows41.replay,
    Conjectures.EmberEdisonNumberTheory.Landau483TailR1to160.Rows51.replay,
    Conjectures.EmberEdisonNumberTheory.Landau483TailR1to160.Rows61.replay,
    Conjectures.EmberEdisonNumberTheory.Landau483TailR1to160.Rows71.replay,
    Conjectures.EmberEdisonNumberTheory.Landau483TailR1to160.Rows81.replay,
    Conjectures.EmberEdisonNumberTheory.Landau483TailR1to160.Rows91.replay,
    Conjectures.EmberEdisonNumberTheory.Landau483TailR1to160.Rows101.replay,
    Conjectures.EmberEdisonNumberTheory.Landau483TailR1to160.Rows111.replay,
    Conjectures.EmberEdisonNumberTheory.Landau483TailR1to160.Rows121.replay,
    Conjectures.EmberEdisonNumberTheory.Landau483TailR1to160.Rows131.replay,
    Conjectures.EmberEdisonNumberTheory.Landau483TailR1to160.Rows141.replay,
    Conjectures.EmberEdisonNumberTheory.Landau483TailR1to160.Rows151.replay] <;> decide +kernel

set_option maxRecDepth 100000 in
private theorem cell_eq :
    recursiveCellData 1200 300 160 483 = ⟨614506921778, 410351626797, 725406146557⟩ := by
  dsimp only [recursiveCellData]
  have hcut : ¬(122 * 12 * 1200 ≤ 100 * (14 * 1200 + 483) ∨ 1200 ≤ 483 + 1) := by decide
  have hwidth : ¬(4 * 1200 + 5 * 483 - 3 = 0) := by decide
  rw [if_neg hcut, if_neg hwidth]
  rw [triple_eq, tail_eq] <;> decide +kernel

private theorem oneCellRange (start : ℕ) :
    recursiveCertificateDataRange 1200 300 160 start 1 =
      (let cell := recursiveCellData 1200 300 160 start
       ⟨0 + cell.saving, 0 + cell.tail, 0 + cell.a3, 0 + if 0 < cell.saving then 1 else 0⟩) := rfl

theorem result : Landau.recursiveCertificateDataRange 1200 300 160 483 1 = ⟨614506921778, 410351626797, 725406146557, 1⟩ := by
  rw [oneCellRange, cell_eq] <;> decide +kernel

end Conjectures.EmberEdisonNumberTheory.LandauCertCell483.Assemble
