import Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCell1.ChunkReduction
import Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCompactCells386Part387.Cell386.TailLast
import Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCompactCells386Part387.Cell386.TripleHigh
import Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCompactCells386Part387.Cell386.TripleLow
import Conjectures.EmberEdisonNumberTheory.LandauRecursiveFastTail.FastTail
import Conjectures.EmberEdisonNumberTheory.LandauRecursiveSharedThresholdTriple.SharedTriple
import Mathlib

section

/-
SPDX-License-Identifier: Apache-2.0
Combine independent fixed-point certificates for one canonical grid cell.
https://github.com/CGandGameEngineLearner/landau-fourth-problem-1.323/blob/42cd8945093d9c82379dc9193b2e5fb6c8758c78/lean/Landau/HarmanRecursiveCertificate.lean
-/

namespace Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCompactCells386Part387.Cell386.Original.LandauCertCell386.Assemble

open Landau

private def tripleLens : List ℕ := [12, 12, 12, 12, 12, 12, 12, 12, 9, 9, 9, 9, 9, 9, 9, 1, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 6, 6, 6, 6, 6, 6, 6, 1]

private theorem tripleChunks :
    chunkSums (fun index => weightedTripleRowTermShared 1200 300 386 (72 * 1200 * 300) (floorScaled (4 * 1200 + 5 * 386 - 3) (72 * 1200 * 300)) (index + 1)) tripleLens 0 =
    [weightedTripleChunkShared 1200 300 386 (72 * 1200 * 300) (floorScaled (4 * 1200 + 5 * 386 - 3) (72 * 1200 * 300)) 0 12,
     weightedTripleChunkShared 1200 300 386 (72 * 1200 * 300) (floorScaled (4 * 1200 + 5 * 386 - 3) (72 * 1200 * 300)) 12 12,
     weightedTripleChunkShared 1200 300 386 (72 * 1200 * 300) (floorScaled (4 * 1200 + 5 * 386 - 3) (72 * 1200 * 300)) 24 12,
     weightedTripleChunkShared 1200 300 386 (72 * 1200 * 300) (floorScaled (4 * 1200 + 5 * 386 - 3) (72 * 1200 * 300)) 36 12,
     weightedTripleChunkShared 1200 300 386 (72 * 1200 * 300) (floorScaled (4 * 1200 + 5 * 386 - 3) (72 * 1200 * 300)) 48 12,
     weightedTripleChunkShared 1200 300 386 (72 * 1200 * 300) (floorScaled (4 * 1200 + 5 * 386 - 3) (72 * 1200 * 300)) 60 12,
     weightedTripleChunkShared 1200 300 386 (72 * 1200 * 300) (floorScaled (4 * 1200 + 5 * 386 - 3) (72 * 1200 * 300)) 72 12,
     weightedTripleChunkShared 1200 300 386 (72 * 1200 * 300) (floorScaled (4 * 1200 + 5 * 386 - 3) (72 * 1200 * 300)) 84 12,
     weightedTripleChunkShared 1200 300 386 (72 * 1200 * 300) (floorScaled (4 * 1200 + 5 * 386 - 3) (72 * 1200 * 300)) 96 9,
     weightedTripleChunkShared 1200 300 386 (72 * 1200 * 300) (floorScaled (4 * 1200 + 5 * 386 - 3) (72 * 1200 * 300)) 105 9,
     weightedTripleChunkShared 1200 300 386 (72 * 1200 * 300) (floorScaled (4 * 1200 + 5 * 386 - 3) (72 * 1200 * 300)) 114 9,
     weightedTripleChunkShared 1200 300 386 (72 * 1200 * 300) (floorScaled (4 * 1200 + 5 * 386 - 3) (72 * 1200 * 300)) 123 9,
     weightedTripleChunkShared 1200 300 386 (72 * 1200 * 300) (floorScaled (4 * 1200 + 5 * 386 - 3) (72 * 1200 * 300)) 132 9,
     weightedTripleChunkShared 1200 300 386 (72 * 1200 * 300) (floorScaled (4 * 1200 + 5 * 386 - 3) (72 * 1200 * 300)) 141 9,
     weightedTripleChunkShared 1200 300 386 (72 * 1200 * 300) (floorScaled (4 * 1200 + 5 * 386 - 3) (72 * 1200 * 300)) 150 9,
     weightedTripleChunkShared 1200 300 386 (72 * 1200 * 300) (floorScaled (4 * 1200 + 5 * 386 - 3) (72 * 1200 * 300)) 159 1,
     weightedTripleChunkShared 1200 300 386 (72 * 1200 * 300) (floorScaled (4 * 1200 + 5 * 386 - 3) (72 * 1200 * 300)) 160 8,
     weightedTripleChunkShared 1200 300 386 (72 * 1200 * 300) (floorScaled (4 * 1200 + 5 * 386 - 3) (72 * 1200 * 300)) 168 8,
     weightedTripleChunkShared 1200 300 386 (72 * 1200 * 300) (floorScaled (4 * 1200 + 5 * 386 - 3) (72 * 1200 * 300)) 176 8,
     weightedTripleChunkShared 1200 300 386 (72 * 1200 * 300) (floorScaled (4 * 1200 + 5 * 386 - 3) (72 * 1200 * 300)) 184 8,
     weightedTripleChunkShared 1200 300 386 (72 * 1200 * 300) (floorScaled (4 * 1200 + 5 * 386 - 3) (72 * 1200 * 300)) 192 8,
     weightedTripleChunkShared 1200 300 386 (72 * 1200 * 300) (floorScaled (4 * 1200 + 5 * 386 - 3) (72 * 1200 * 300)) 200 8,
     weightedTripleChunkShared 1200 300 386 (72 * 1200 * 300) (floorScaled (4 * 1200 + 5 * 386 - 3) (72 * 1200 * 300)) 208 8,
     weightedTripleChunkShared 1200 300 386 (72 * 1200 * 300) (floorScaled (4 * 1200 + 5 * 386 - 3) (72 * 1200 * 300)) 216 8,
     weightedTripleChunkShared 1200 300 386 (72 * 1200 * 300) (floorScaled (4 * 1200 + 5 * 386 - 3) (72 * 1200 * 300)) 224 8,
     weightedTripleChunkShared 1200 300 386 (72 * 1200 * 300) (floorScaled (4 * 1200 + 5 * 386 - 3) (72 * 1200 * 300)) 232 8,
     weightedTripleChunkShared 1200 300 386 (72 * 1200 * 300) (floorScaled (4 * 1200 + 5 * 386 - 3) (72 * 1200 * 300)) 240 8,
     weightedTripleChunkShared 1200 300 386 (72 * 1200 * 300) (floorScaled (4 * 1200 + 5 * 386 - 3) (72 * 1200 * 300)) 248 8,
     weightedTripleChunkShared 1200 300 386 (72 * 1200 * 300) (floorScaled (4 * 1200 + 5 * 386 - 3) (72 * 1200 * 300)) 256 6,
     weightedTripleChunkShared 1200 300 386 (72 * 1200 * 300) (floorScaled (4 * 1200 + 5 * 386 - 3) (72 * 1200 * 300)) 262 6,
     weightedTripleChunkShared 1200 300 386 (72 * 1200 * 300) (floorScaled (4 * 1200 + 5 * 386 - 3) (72 * 1200 * 300)) 268 6,
     weightedTripleChunkShared 1200 300 386 (72 * 1200 * 300) (floorScaled (4 * 1200 + 5 * 386 - 3) (72 * 1200 * 300)) 274 6,
     weightedTripleChunkShared 1200 300 386 (72 * 1200 * 300) (floorScaled (4 * 1200 + 5 * 386 - 3) (72 * 1200 * 300)) 280 6,
     weightedTripleChunkShared 1200 300 386 (72 * 1200 * 300) (floorScaled (4 * 1200 + 5 * 386 - 3) (72 * 1200 * 300)) 286 6,
     weightedTripleChunkShared 1200 300 386 (72 * 1200 * 300) (floorScaled (4 * 1200 + 5 * 386 - 3) (72 * 1200 * 300)) 292 6,
     weightedTripleChunkShared 1200 300 386 (72 * 1200 * 300) (floorScaled (4 * 1200 + 5 * 386 - 3) (72 * 1200 * 300)) 298 1] := rfl

private theorem triple_eq :
    weightedTripleLower 1200 300 386 (72 * 1200 * 300) (floorScaled (4 * 1200 + 5 * 386 - 3) (72 * 1200 * 300)) = 362928416611 := by
  rw [weightedTripleLower_eq_chunksShared 1200 300 386 (72 * 1200 * 300) (floorScaled (4 * 1200 + 5 * 386 - 3) (72 * 1200 * 300)) tripleLens (by decide)]
  rw [tripleChunks]
  simp only [List.sum_cons, List.sum_nil, Nat.add_zero,
    Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCompactCells386Part387.Cell386.Original.Landau386TripleR1to96.Rows1.replay,
    Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCompactCells386Part387.Cell386.Original.Landau386TripleR1to96.Rows13.replay,
    Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCompactCells386Part387.Cell386.Original.Landau386TripleR1to96.Rows25.replay,
    Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCompactCells386Part387.Cell386.Original.Landau386TripleR1to96.Rows37.replay,
    Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCompactCells386Part387.Cell386.Original.Landau386TripleR1to96.Rows49.replay,
    Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCompactCells386Part387.Cell386.Original.Landau386TripleR1to96.Rows61.replay,
    Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCompactCells386Part387.Cell386.Original.Landau386TripleR1to96.Rows73.replay,
    Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCompactCells386Part387.Cell386.Original.Landau386TripleR1to96.Rows85.replay,
    Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCompactCells386Part387.Cell386.Original.Landau386TripleR97to160.Rows97.replay,
    Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCompactCells386Part387.Cell386.Original.Landau386TripleR97to160.Rows106.replay,
    Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCompactCells386Part387.Cell386.Original.Landau386TripleR97to160.Rows115.replay,
    Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCompactCells386Part387.Cell386.Original.Landau386TripleR97to160.Rows124.replay,
    Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCompactCells386Part387.Cell386.Original.Landau386TripleR97to160.Rows133.replay,
    Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCompactCells386Part387.Cell386.Original.Landau386TripleR97to160.Rows142.replay,
    Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCompactCells386Part387.Cell386.Original.Landau386TripleR97to160.Rows151.replay,
    Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCompactCells386Part387.Cell386.Original.Landau386TripleR97to160.Rows160.replay,
    Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCompactCells386Part387.Cell386.Original.Landau386TripleR161to208.Rows161.replay,
    Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCompactCells386Part387.Cell386.Original.Landau386TripleR161to208.Rows169.replay,
    Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCompactCells386Part387.Cell386.Original.Landau386TripleR161to208.Rows177.replay,
    Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCompactCells386Part387.Cell386.Original.Landau386TripleR161to208.Rows185.replay,
    Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCompactCells386Part387.Cell386.Original.Landau386TripleR161to208.Rows193.replay,
    Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCompactCells386Part387.Cell386.Original.Landau386TripleR161to208.Rows201.replay,
    Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCompactCells386Part387.Cell386.Original.Landau386TripleR209to256.Rows209.replay,
    Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCompactCells386Part387.Cell386.Original.Landau386TripleR209to256.Rows217.replay,
    Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCompactCells386Part387.Cell386.Original.Landau386TripleR209to256.Rows225.replay,
    Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCompactCells386Part387.Cell386.Original.Landau386TripleR209to256.Rows233.replay,
    Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCompactCells386Part387.Cell386.Original.Landau386TripleR209to256.Rows241.replay,
    Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCompactCells386Part387.Cell386.Original.Landau386TripleR209to256.Rows249.replay,
    Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCompactCells386Part387.Cell386.Original.Landau386TripleR257to299.Rows257.replay,
    Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCompactCells386Part387.Cell386.Original.Landau386TripleR257to299.Rows263.replay,
    Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCompactCells386Part387.Cell386.Original.Landau386TripleR257to299.Rows269.replay,
    Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCompactCells386Part387.Cell386.Original.Landau386TripleR257to299.Rows275.replay,
    Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCompactCells386Part387.Cell386.Original.Landau386TripleR257to299.Rows281.replay,
    Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCompactCells386Part387.Cell386.Original.Landau386TripleR257to299.Rows287.replay,
    Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCompactCells386Part387.Cell386.Original.Landau386TripleR257to299.Rows293.replay,
    Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCompactCells386Part387.Cell386.Original.Landau386TripleR257to299.Rows299.replay] <;> decide +kernel

private def tailLens : List ℕ := [10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10]

private theorem tailChunks :
    chunkSums (recursiveTailRowLowerFast (recursiveAlphaBounds 386 1200) 160) tailLens 0 =
    [recursiveTailChunkFast (recursiveAlphaBounds 386 1200) 160 0 10,
     recursiveTailChunkFast (recursiveAlphaBounds 386 1200) 160 10 10,
     recursiveTailChunkFast (recursiveAlphaBounds 386 1200) 160 20 10,
     recursiveTailChunkFast (recursiveAlphaBounds 386 1200) 160 30 10,
     recursiveTailChunkFast (recursiveAlphaBounds 386 1200) 160 40 10,
     recursiveTailChunkFast (recursiveAlphaBounds 386 1200) 160 50 10,
     recursiveTailChunkFast (recursiveAlphaBounds 386 1200) 160 60 10,
     recursiveTailChunkFast (recursiveAlphaBounds 386 1200) 160 70 10,
     recursiveTailChunkFast (recursiveAlphaBounds 386 1200) 160 80 10,
     recursiveTailChunkFast (recursiveAlphaBounds 386 1200) 160 90 10,
     recursiveTailChunkFast (recursiveAlphaBounds 386 1200) 160 100 10,
     recursiveTailChunkFast (recursiveAlphaBounds 386 1200) 160 110 10,
     recursiveTailChunkFast (recursiveAlphaBounds 386 1200) 160 120 10,
     recursiveTailChunkFast (recursiveAlphaBounds 386 1200) 160 130 10,
     recursiveTailChunkFast (recursiveAlphaBounds 386 1200) 160 140 10,
     recursiveTailChunkFast (recursiveAlphaBounds 386 1200) 160 150 10] := rfl

private theorem tail_eq :
    recursiveTailLower (recursiveAlphaBounds 386 1200) 160 = 377069858972 := by
  rw [← recursiveTailLowerFast_eq, recursiveTailLowerFast_eq_chunks (recursiveAlphaBounds 386 1200) 160 tailLens (by decide)]
  have hguard : 0 < (recursiveAlphaBounds 386 1200).gammaMin ∧ (recursiveAlphaBounds 386 1200).tauMax < (recursiveAlphaBounds 386 1200).aMin := by decide
  rw [if_pos hguard]
  rw [tailChunks]
  simp only [List.sum_cons, List.sum_nil, Nat.add_zero,
    Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCompactCells386Part387.Cell386.Original.Landau386TailR1to160.Rows1.replay,
    Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCompactCells386Part387.Cell386.Original.Landau386TailR1to160.Rows11.replay,
    Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCompactCells386Part387.Cell386.Original.Landau386TailR1to160.Rows21.replay,
    Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCompactCells386Part387.Cell386.Original.Landau386TailR1to160.Rows31.replay,
    Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCompactCells386Part387.Cell386.Original.Landau386TailR1to160.Rows41.replay,
    Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCompactCells386Part387.Cell386.Original.Landau386TailR1to160.Rows51.replay,
    Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCompactCells386Part387.Cell386.Original.Landau386TailR1to160.Rows61.replay,
    Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCompactCells386Part387.Cell386.Original.Landau386TailR1to160.Rows71.replay,
    Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCompactCells386Part387.Cell386.Original.Landau386TailR1to160.Rows81.replay,
    Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCompactCells386Part387.Cell386.Original.Landau386TailR1to160.Rows91.replay,
    Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCompactCells386Part387.Cell386.Original.Landau386TailR1to160.Rows101.replay,
    Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCompactCells386Part387.Cell386.Original.Landau386TailR1to160.Rows111.replay,
    Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCompactCells386Part387.Cell386.Original.Landau386TailR1to160.Rows121.replay,
    Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCompactCells386Part387.Cell386.Original.Landau386TailR1to160.Rows131.replay,
    Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCompactCells386Part387.Cell386.Original.Landau386TailR1to160.Rows141.replay,
    Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCompactCells386Part387.Cell386.Original.Landau386TailR1to160.Rows151.replay] <;> decide +kernel

set_option maxRecDepth 100000 in
private theorem cell_eq :
    recursiveCellData 1200 300 160 386 = ⟨713544318717, 377069858972, 433144983880⟩ := by
  dsimp only [recursiveCellData]
  have hcut : ¬(122 * 12 * 1200 ≤ 100 * (14 * 1200 + 386) ∨ 1200 ≤ 386 + 1) := by decide
  have hwidth : ¬(4 * 1200 + 5 * 386 - 3 = 0) := by decide
  rw [if_neg hcut, if_neg hwidth]
  rw [triple_eq, tail_eq] <;> decide +kernel

private theorem oneCellRange (start : ℕ) :
    recursiveCertificateDataRange 1200 300 160 start 1 =
      (let cell := recursiveCellData 1200 300 160 start
       ⟨0 + cell.saving, 0 + cell.tail, 0 + cell.a3, 0 + if 0 < cell.saving then 1 else 0⟩) := rfl

theorem result : Landau.recursiveCertificateDataRange 1200 300 160 386 1 = ⟨713544318717, 377069858972, 433144983880, 1⟩ := by
  rw [oneCellRange, cell_eq] <;> decide +kernel

end Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCompactCells386Part387.Cell386.Original.LandauCertCell386.Assemble

end

section

/-
SPDX-License-Identifier: Apache-2.0
Goldbach entry for the mathematics of CGandGameEngineLearner.
https://github.com/CGandGameEngineLearner/landau-fourth-problem-1.323/blob/42cd8945093d9c82379dc9193b2e5fb6c8758c78/lean/Landau/HarmanRecursiveCertificate.lean
-/

theorem Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCompactCells386Part387.Cell386.Original.LandauCertCell386 : (Landau.recursiveCertificateDataRange 1200 300 160 386 1 = ⟨713544318717, 377069858972, 433144983880, 1⟩) := by
  exact Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCompactCells386Part387.Cell386.Original.LandauCertCell386.Assemble.result

end
