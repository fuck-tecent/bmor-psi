import Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCell1.ChunkReduction
import Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCompactCells408Part409.Cell409.TailLast
import Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCompactCells408Part409.Cell409.TripleHigh
import Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCompactCells408Part409.Cell409.TripleLow
import Conjectures.EmberEdisonNumberTheory.LandauRecursiveFastTail.FastTail
import Conjectures.EmberEdisonNumberTheory.LandauRecursiveSharedThresholdTriple.SharedTriple
import Mathlib

section

/-
SPDX-License-Identifier: Apache-2.0
Combine independent fixed-point certificates for one canonical grid cell.
https://github.com/CGandGameEngineLearner/landau-fourth-problem-1.323/blob/42cd8945093d9c82379dc9193b2e5fb6c8758c78/lean/Landau/HarmanRecursiveCertificate.lean
-/

namespace Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCompactCells408Part409.Cell409.Original.LandauCertCell409.Assemble

open Landau

private def tripleLens : List ℕ := [16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 7]

private theorem tripleChunks :
    chunkSums (fun index => weightedTripleRowTermShared 1200 300 409 (72 * 1200 * 300) (floorScaled (4 * 1200 + 5 * 409 - 3) (72 * 1200 * 300)) (index + 1)) tripleLens 0 =
    [weightedTripleChunkShared 1200 300 409 (72 * 1200 * 300) (floorScaled (4 * 1200 + 5 * 409 - 3) (72 * 1200 * 300)) 0 16,
     weightedTripleChunkShared 1200 300 409 (72 * 1200 * 300) (floorScaled (4 * 1200 + 5 * 409 - 3) (72 * 1200 * 300)) 16 16,
     weightedTripleChunkShared 1200 300 409 (72 * 1200 * 300) (floorScaled (4 * 1200 + 5 * 409 - 3) (72 * 1200 * 300)) 32 16,
     weightedTripleChunkShared 1200 300 409 (72 * 1200 * 300) (floorScaled (4 * 1200 + 5 * 409 - 3) (72 * 1200 * 300)) 48 16,
     weightedTripleChunkShared 1200 300 409 (72 * 1200 * 300) (floorScaled (4 * 1200 + 5 * 409 - 3) (72 * 1200 * 300)) 64 16,
     weightedTripleChunkShared 1200 300 409 (72 * 1200 * 300) (floorScaled (4 * 1200 + 5 * 409 - 3) (72 * 1200 * 300)) 80 16,
     weightedTripleChunkShared 1200 300 409 (72 * 1200 * 300) (floorScaled (4 * 1200 + 5 * 409 - 3) (72 * 1200 * 300)) 96 16,
     weightedTripleChunkShared 1200 300 409 (72 * 1200 * 300) (floorScaled (4 * 1200 + 5 * 409 - 3) (72 * 1200 * 300)) 112 16,
     weightedTripleChunkShared 1200 300 409 (72 * 1200 * 300) (floorScaled (4 * 1200 + 5 * 409 - 3) (72 * 1200 * 300)) 128 16,
     weightedTripleChunkShared 1200 300 409 (72 * 1200 * 300) (floorScaled (4 * 1200 + 5 * 409 - 3) (72 * 1200 * 300)) 144 16,
     weightedTripleChunkShared 1200 300 409 (72 * 1200 * 300) (floorScaled (4 * 1200 + 5 * 409 - 3) (72 * 1200 * 300)) 160 12,
     weightedTripleChunkShared 1200 300 409 (72 * 1200 * 300) (floorScaled (4 * 1200 + 5 * 409 - 3) (72 * 1200 * 300)) 172 12,
     weightedTripleChunkShared 1200 300 409 (72 * 1200 * 300) (floorScaled (4 * 1200 + 5 * 409 - 3) (72 * 1200 * 300)) 184 12,
     weightedTripleChunkShared 1200 300 409 (72 * 1200 * 300) (floorScaled (4 * 1200 + 5 * 409 - 3) (72 * 1200 * 300)) 196 12,
     weightedTripleChunkShared 1200 300 409 (72 * 1200 * 300) (floorScaled (4 * 1200 + 5 * 409 - 3) (72 * 1200 * 300)) 208 12,
     weightedTripleChunkShared 1200 300 409 (72 * 1200 * 300) (floorScaled (4 * 1200 + 5 * 409 - 3) (72 * 1200 * 300)) 220 12,
     weightedTripleChunkShared 1200 300 409 (72 * 1200 * 300) (floorScaled (4 * 1200 + 5 * 409 - 3) (72 * 1200 * 300)) 232 12,
     weightedTripleChunkShared 1200 300 409 (72 * 1200 * 300) (floorScaled (4 * 1200 + 5 * 409 - 3) (72 * 1200 * 300)) 244 12,
     weightedTripleChunkShared 1200 300 409 (72 * 1200 * 300) (floorScaled (4 * 1200 + 5 * 409 - 3) (72 * 1200 * 300)) 256 12,
     weightedTripleChunkShared 1200 300 409 (72 * 1200 * 300) (floorScaled (4 * 1200 + 5 * 409 - 3) (72 * 1200 * 300)) 268 12,
     weightedTripleChunkShared 1200 300 409 (72 * 1200 * 300) (floorScaled (4 * 1200 + 5 * 409 - 3) (72 * 1200 * 300)) 280 12,
     weightedTripleChunkShared 1200 300 409 (72 * 1200 * 300) (floorScaled (4 * 1200 + 5 * 409 - 3) (72 * 1200 * 300)) 292 7] := rfl

private theorem triple_eq :
    weightedTripleLower 1200 300 409 (72 * 1200 * 300) (floorScaled (4 * 1200 + 5 * 409 - 3) (72 * 1200 * 300)) = 408983751206 := by
  rw [weightedTripleLower_eq_chunksShared 1200 300 409 (72 * 1200 * 300) (floorScaled (4 * 1200 + 5 * 409 - 3) (72 * 1200 * 300)) tripleLens (by decide)]
  rw [tripleChunks]
  simp only [List.sum_cons, List.sum_nil, Nat.add_zero,
    Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCompactCells408Part409.Cell409.Original.Landau409TripleR1to160.Rows1.replay,
    Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCompactCells408Part409.Cell409.Original.Landau409TripleR1to160.Rows17.replay,
    Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCompactCells408Part409.Cell409.Original.Landau409TripleR1to160.Rows33.replay,
    Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCompactCells408Part409.Cell409.Original.Landau409TripleR1to160.Rows49.replay,
    Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCompactCells408Part409.Cell409.Original.Landau409TripleR1to160.Rows65.replay,
    Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCompactCells408Part409.Cell409.Original.Landau409TripleR1to160.Rows81.replay,
    Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCompactCells408Part409.Cell409.Original.Landau409TripleR1to160.Rows97.replay,
    Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCompactCells408Part409.Cell409.Original.Landau409TripleR1to160.Rows113.replay,
    Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCompactCells408Part409.Cell409.Original.Landau409TripleR1to160.Rows129.replay,
    Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCompactCells408Part409.Cell409.Original.Landau409TripleR1to160.Rows145.replay,
    Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCompactCells408Part409.Cell409.Original.Landau409TripleR161to299.Rows161.replay,
    Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCompactCells408Part409.Cell409.Original.Landau409TripleR161to299.Rows173.replay,
    Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCompactCells408Part409.Cell409.Original.Landau409TripleR161to299.Rows185.replay,
    Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCompactCells408Part409.Cell409.Original.Landau409TripleR161to299.Rows197.replay,
    Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCompactCells408Part409.Cell409.Original.Landau409TripleR161to299.Rows209.replay,
    Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCompactCells408Part409.Cell409.Original.Landau409TripleR161to299.Rows221.replay,
    Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCompactCells408Part409.Cell409.Original.Landau409TripleR161to299.Rows233.replay,
    Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCompactCells408Part409.Cell409.Original.Landau409TripleR161to299.Rows245.replay,
    Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCompactCells408Part409.Cell409.Original.Landau409TripleR161to299.Rows257.replay,
    Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCompactCells408Part409.Cell409.Original.Landau409TripleR161to299.Rows269.replay,
    Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCompactCells408Part409.Cell409.Original.Landau409TripleR161to299.Rows281.replay,
    Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCompactCells408Part409.Cell409.Original.Landau409TripleR161to299.Rows293.replay] <;> decide +kernel

private def tailLens : List ℕ := [10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10]

private theorem tailChunks :
    chunkSums (recursiveTailRowLowerFast (recursiveAlphaBounds 409 1200) 160) tailLens 0 =
    [recursiveTailChunkFast (recursiveAlphaBounds 409 1200) 160 0 10,
     recursiveTailChunkFast (recursiveAlphaBounds 409 1200) 160 10 10,
     recursiveTailChunkFast (recursiveAlphaBounds 409 1200) 160 20 10,
     recursiveTailChunkFast (recursiveAlphaBounds 409 1200) 160 30 10,
     recursiveTailChunkFast (recursiveAlphaBounds 409 1200) 160 40 10,
     recursiveTailChunkFast (recursiveAlphaBounds 409 1200) 160 50 10,
     recursiveTailChunkFast (recursiveAlphaBounds 409 1200) 160 60 10,
     recursiveTailChunkFast (recursiveAlphaBounds 409 1200) 160 70 10,
     recursiveTailChunkFast (recursiveAlphaBounds 409 1200) 160 80 10,
     recursiveTailChunkFast (recursiveAlphaBounds 409 1200) 160 90 10,
     recursiveTailChunkFast (recursiveAlphaBounds 409 1200) 160 100 10,
     recursiveTailChunkFast (recursiveAlphaBounds 409 1200) 160 110 10,
     recursiveTailChunkFast (recursiveAlphaBounds 409 1200) 160 120 10,
     recursiveTailChunkFast (recursiveAlphaBounds 409 1200) 160 130 10,
     recursiveTailChunkFast (recursiveAlphaBounds 409 1200) 160 140 10,
     recursiveTailChunkFast (recursiveAlphaBounds 409 1200) 160 150 10] := rfl

private theorem tail_eq :
    recursiveTailLower (recursiveAlphaBounds 409 1200) 160 = 384927747005 := by
  rw [← recursiveTailLowerFast_eq, recursiveTailLowerFast_eq_chunks (recursiveAlphaBounds 409 1200) 160 tailLens (by decide)]
  have hguard : 0 < (recursiveAlphaBounds 409 1200).gammaMin ∧ (recursiveAlphaBounds 409 1200).tauMax < (recursiveAlphaBounds 409 1200).aMin := by decide
  rw [if_pos hguard]
  rw [tailChunks]
  simp only [List.sum_cons, List.sum_nil, Nat.add_zero,
    Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCompactCells408Part409.Cell409.Original.Landau409TailR1to160.Rows1.replay,
    Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCompactCells408Part409.Cell409.Original.Landau409TailR1to160.Rows11.replay,
    Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCompactCells408Part409.Cell409.Original.Landau409TailR1to160.Rows21.replay,
    Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCompactCells408Part409.Cell409.Original.Landau409TailR1to160.Rows31.replay,
    Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCompactCells408Part409.Cell409.Original.Landau409TailR1to160.Rows41.replay,
    Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCompactCells408Part409.Cell409.Original.Landau409TailR1to160.Rows51.replay,
    Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCompactCells408Part409.Cell409.Original.Landau409TailR1to160.Rows61.replay,
    Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCompactCells408Part409.Cell409.Original.Landau409TailR1to160.Rows71.replay,
    Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCompactCells408Part409.Cell409.Original.Landau409TailR1to160.Rows81.replay,
    Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCompactCells408Part409.Cell409.Original.Landau409TailR1to160.Rows91.replay,
    Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCompactCells408Part409.Cell409.Original.Landau409TailR1to160.Rows101.replay,
    Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCompactCells408Part409.Cell409.Original.Landau409TailR1to160.Rows111.replay,
    Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCompactCells408Part409.Cell409.Original.Landau409TailR1to160.Rows121.replay,
    Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCompactCells408Part409.Cell409.Original.Landau409TailR1to160.Rows131.replay,
    Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCompactCells408Part409.Cell409.Original.Landau409TailR1to160.Rows141.replay,
    Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCompactCells408Part409.Cell409.Original.Landau409TailR1to160.Rows151.replay] <;> decide +kernel

set_option maxRecDepth 100000 in
private theorem cell_eq :
    recursiveCellData 1200 300 160 409 = ⟨692233226347, 384927747005, 488763984340⟩ := by
  dsimp only [recursiveCellData]
  have hcut : ¬(122 * 12 * 1200 ≤ 100 * (14 * 1200 + 409) ∨ 1200 ≤ 409 + 1) := by decide
  have hwidth : ¬(4 * 1200 + 5 * 409 - 3 = 0) := by decide
  rw [if_neg hcut, if_neg hwidth]
  rw [triple_eq, tail_eq] <;> decide +kernel

private theorem oneCellRange (start : ℕ) :
    recursiveCertificateDataRange 1200 300 160 start 1 =
      (let cell := recursiveCellData 1200 300 160 start
       ⟨0 + cell.saving, 0 + cell.tail, 0 + cell.a3, 0 + if 0 < cell.saving then 1 else 0⟩) := rfl

theorem result : Landau.recursiveCertificateDataRange 1200 300 160 409 1 = ⟨692233226347, 384927747005, 488763984340, 1⟩ := by
  rw [oneCellRange, cell_eq] <;> decide +kernel

end Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCompactCells408Part409.Cell409.Original.LandauCertCell409.Assemble

end

section

/-
SPDX-License-Identifier: Apache-2.0
Goldbach entry for the mathematics of CGandGameEngineLearner.
https://github.com/CGandGameEngineLearner/landau-fourth-problem-1.323/blob/42cd8945093d9c82379dc9193b2e5fb6c8758c78/lean/Landau/HarmanRecursiveCertificate.lean
-/

theorem Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCompactCells408Part409.Cell409.Original.LandauCertCell409 : (Landau.recursiveCertificateDataRange 1200 300 160 409 1 = ⟨692233226347, 384927747005, 488763984340, 1⟩) := by
  exact Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCompactCells408Part409.Cell409.Original.LandauCertCell409.Assemble.result

end
