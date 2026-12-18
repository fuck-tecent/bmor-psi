import Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCell1.ChunkReduction
import Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCompactCells336Part337.Cell336.TailLast
import Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCompactCells336Part337.Cell336.TripleHigh
import Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCompactCells336Part337.Cell336.TripleLow
import Conjectures.EmberEdisonNumberTheory.LandauRecursiveFastTail.FastTail
import Conjectures.EmberEdisonNumberTheory.LandauRecursiveSharedThresholdTriple.SharedTriple
import Mathlib

section

/-
SPDX-License-Identifier: Apache-2.0
Combine independent fixed-point certificates for one canonical grid cell.
https://github.com/CGandGameEngineLearner/landau-fourth-problem-1.323/blob/42cd8945093d9c82379dc9193b2e5fb6c8758c78/lean/Landau/HarmanRecursiveCertificate.lean
-/

namespace Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCompactCells336Part337.Cell336.Original.LandauCertCell336.Assemble

open Landau

private def tripleLens : List ℕ := [16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 11]

private theorem tripleChunks :
    chunkSums (fun index => weightedTripleRowTermShared 1200 300 336 (72 * 1200 * 300) (floorScaled (4 * 1200 + 5 * 336 - 3) (72 * 1200 * 300)) (index + 1)) tripleLens 0 =
    [weightedTripleChunkShared 1200 300 336 (72 * 1200 * 300) (floorScaled (4 * 1200 + 5 * 336 - 3) (72 * 1200 * 300)) 0 16,
     weightedTripleChunkShared 1200 300 336 (72 * 1200 * 300) (floorScaled (4 * 1200 + 5 * 336 - 3) (72 * 1200 * 300)) 16 16,
     weightedTripleChunkShared 1200 300 336 (72 * 1200 * 300) (floorScaled (4 * 1200 + 5 * 336 - 3) (72 * 1200 * 300)) 32 16,
     weightedTripleChunkShared 1200 300 336 (72 * 1200 * 300) (floorScaled (4 * 1200 + 5 * 336 - 3) (72 * 1200 * 300)) 48 16,
     weightedTripleChunkShared 1200 300 336 (72 * 1200 * 300) (floorScaled (4 * 1200 + 5 * 336 - 3) (72 * 1200 * 300)) 64 16,
     weightedTripleChunkShared 1200 300 336 (72 * 1200 * 300) (floorScaled (4 * 1200 + 5 * 336 - 3) (72 * 1200 * 300)) 80 16,
     weightedTripleChunkShared 1200 300 336 (72 * 1200 * 300) (floorScaled (4 * 1200 + 5 * 336 - 3) (72 * 1200 * 300)) 96 16,
     weightedTripleChunkShared 1200 300 336 (72 * 1200 * 300) (floorScaled (4 * 1200 + 5 * 336 - 3) (72 * 1200 * 300)) 112 16,
     weightedTripleChunkShared 1200 300 336 (72 * 1200 * 300) (floorScaled (4 * 1200 + 5 * 336 - 3) (72 * 1200 * 300)) 128 16,
     weightedTripleChunkShared 1200 300 336 (72 * 1200 * 300) (floorScaled (4 * 1200 + 5 * 336 - 3) (72 * 1200 * 300)) 144 16,
     weightedTripleChunkShared 1200 300 336 (72 * 1200 * 300) (floorScaled (4 * 1200 + 5 * 336 - 3) (72 * 1200 * 300)) 160 16,
     weightedTripleChunkShared 1200 300 336 (72 * 1200 * 300) (floorScaled (4 * 1200 + 5 * 336 - 3) (72 * 1200 * 300)) 176 16,
     weightedTripleChunkShared 1200 300 336 (72 * 1200 * 300) (floorScaled (4 * 1200 + 5 * 336 - 3) (72 * 1200 * 300)) 192 16,
     weightedTripleChunkShared 1200 300 336 (72 * 1200 * 300) (floorScaled (4 * 1200 + 5 * 336 - 3) (72 * 1200 * 300)) 208 16,
     weightedTripleChunkShared 1200 300 336 (72 * 1200 * 300) (floorScaled (4 * 1200 + 5 * 336 - 3) (72 * 1200 * 300)) 224 16,
     weightedTripleChunkShared 1200 300 336 (72 * 1200 * 300) (floorScaled (4 * 1200 + 5 * 336 - 3) (72 * 1200 * 300)) 240 16,
     weightedTripleChunkShared 1200 300 336 (72 * 1200 * 300) (floorScaled (4 * 1200 + 5 * 336 - 3) (72 * 1200 * 300)) 256 16,
     weightedTripleChunkShared 1200 300 336 (72 * 1200 * 300) (floorScaled (4 * 1200 + 5 * 336 - 3) (72 * 1200 * 300)) 272 16,
     weightedTripleChunkShared 1200 300 336 (72 * 1200 * 300) (floorScaled (4 * 1200 + 5 * 336 - 3) (72 * 1200 * 300)) 288 11] := rfl

private theorem triple_eq :
    weightedTripleLower 1200 300 336 (72 * 1200 * 300) (floorScaled (4 * 1200 + 5 * 336 - 3) (72 * 1200 * 300)) = 279866224861 := by
  rw [weightedTripleLower_eq_chunksShared 1200 300 336 (72 * 1200 * 300) (floorScaled (4 * 1200 + 5 * 336 - 3) (72 * 1200 * 300)) tripleLens (by decide)]
  rw [tripleChunks]
  simp only [List.sum_cons, List.sum_nil, Nat.add_zero,
    Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCompactCells336Part337.Cell336.Original.Landau336TripleR1to48.Rows1.replay,
    Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCompactCells336Part337.Cell336.Original.Landau336TripleR1to48.Rows17.replay,
    Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCompactCells336Part337.Cell336.Original.Landau336TripleR1to48.Rows33.replay,
    Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCompactCells336Part337.Cell336.Original.Landau336TripleR49to96.Rows49.replay,
    Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCompactCells336Part337.Cell336.Original.Landau336TripleR49to96.Rows65.replay,
    Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCompactCells336Part337.Cell336.Original.Landau336TripleR49to96.Rows81.replay,
    Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCompactCells336Part337.Cell336.Original.Landau336TripleR97to144.Rows97.replay,
    Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCompactCells336Part337.Cell336.Original.Landau336TripleR97to144.Rows113.replay,
    Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCompactCells336Part337.Cell336.Original.Landau336TripleR97to144.Rows129.replay,
    Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCompactCells336Part337.Cell336.Original.Landau336TripleR145to192.Rows145.replay,
    Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCompactCells336Part337.Cell336.Original.Landau336TripleR145to192.Rows161.replay,
    Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCompactCells336Part337.Cell336.Original.Landau336TripleR145to192.Rows177.replay,
    Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCompactCells336Part337.Cell336.Original.Landau336TripleR193to240.Rows193.replay,
    Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCompactCells336Part337.Cell336.Original.Landau336TripleR193to240.Rows209.replay,
    Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCompactCells336Part337.Cell336.Original.Landau336TripleR193to240.Rows225.replay,
    Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCompactCells336Part337.Cell336.Original.Landau336TripleR241to288.Rows241.replay,
    Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCompactCells336Part337.Cell336.Original.Landau336TripleR241to288.Rows257.replay,
    Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCompactCells336Part337.Cell336.Original.Landau336TripleR241to288.Rows273.replay,
    Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCompactCells336Part337.Cell336.Original.Landau336TripleR289to299.Rows289.replay] <;> decide +kernel

private def tailLens : List ℕ := [8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8]

private theorem tailChunks :
    chunkSums (recursiveTailRowLowerFast (recursiveAlphaBounds 336 1200) 160) tailLens 0 =
    [recursiveTailChunkFast (recursiveAlphaBounds 336 1200) 160 0 8,
     recursiveTailChunkFast (recursiveAlphaBounds 336 1200) 160 8 8,
     recursiveTailChunkFast (recursiveAlphaBounds 336 1200) 160 16 8,
     recursiveTailChunkFast (recursiveAlphaBounds 336 1200) 160 24 8,
     recursiveTailChunkFast (recursiveAlphaBounds 336 1200) 160 32 8,
     recursiveTailChunkFast (recursiveAlphaBounds 336 1200) 160 40 8,
     recursiveTailChunkFast (recursiveAlphaBounds 336 1200) 160 48 8,
     recursiveTailChunkFast (recursiveAlphaBounds 336 1200) 160 56 8,
     recursiveTailChunkFast (recursiveAlphaBounds 336 1200) 160 64 8,
     recursiveTailChunkFast (recursiveAlphaBounds 336 1200) 160 72 8,
     recursiveTailChunkFast (recursiveAlphaBounds 336 1200) 160 80 8,
     recursiveTailChunkFast (recursiveAlphaBounds 336 1200) 160 88 8,
     recursiveTailChunkFast (recursiveAlphaBounds 336 1200) 160 96 8,
     recursiveTailChunkFast (recursiveAlphaBounds 336 1200) 160 104 8,
     recursiveTailChunkFast (recursiveAlphaBounds 336 1200) 160 112 8,
     recursiveTailChunkFast (recursiveAlphaBounds 336 1200) 160 120 8,
     recursiveTailChunkFast (recursiveAlphaBounds 336 1200) 160 128 8,
     recursiveTailChunkFast (recursiveAlphaBounds 336 1200) 160 136 8,
     recursiveTailChunkFast (recursiveAlphaBounds 336 1200) 160 144 8,
     recursiveTailChunkFast (recursiveAlphaBounds 336 1200) 160 152 8] := rfl

private theorem tail_eq :
    recursiveTailLower (recursiveAlphaBounds 336 1200) 160 = 360623343872 := by
  rw [← recursiveTailLowerFast_eq, recursiveTailLowerFast_eq_chunks (recursiveAlphaBounds 336 1200) 160 tailLens (by decide)]
  have hguard : 0 < (recursiveAlphaBounds 336 1200).gammaMin ∧ (recursiveAlphaBounds 336 1200).tauMax < (recursiveAlphaBounds 336 1200).aMin := by decide
  rw [if_pos hguard]
  rw [tailChunks]
  simp only [List.sum_cons, List.sum_nil, Nat.add_zero,
    Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCompactCells336Part337.Cell336.Original.Landau336TailR1to32.Rows1.replay,
    Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCompactCells336Part337.Cell336.Original.Landau336TailR1to32.Rows9.replay,
    Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCompactCells336Part337.Cell336.Original.Landau336TailR1to32.Rows17.replay,
    Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCompactCells336Part337.Cell336.Original.Landau336TailR1to32.Rows25.replay,
    Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCompactCells336Part337.Cell336.Original.Landau336TailR33to64.Rows33.replay,
    Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCompactCells336Part337.Cell336.Original.Landau336TailR33to64.Rows41.replay,
    Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCompactCells336Part337.Cell336.Original.Landau336TailR33to64.Rows49.replay,
    Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCompactCells336Part337.Cell336.Original.Landau336TailR33to64.Rows57.replay,
    Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCompactCells336Part337.Cell336.Original.Landau336TailR65to96.Rows65.replay,
    Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCompactCells336Part337.Cell336.Original.Landau336TailR65to96.Rows73.replay,
    Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCompactCells336Part337.Cell336.Original.Landau336TailR65to96.Rows81.replay,
    Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCompactCells336Part337.Cell336.Original.Landau336TailR65to96.Rows89.replay,
    Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCompactCells336Part337.Cell336.Original.Landau336TailR97to128.Rows97.replay,
    Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCompactCells336Part337.Cell336.Original.Landau336TailR97to128.Rows105.replay,
    Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCompactCells336Part337.Cell336.Original.Landau336TailR97to128.Rows113.replay,
    Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCompactCells336Part337.Cell336.Original.Landau336TailR97to128.Rows121.replay,
    Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCompactCells336Part337.Cell336.Original.Landau336TailR129to160.Rows129.replay,
    Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCompactCells336Part337.Cell336.Original.Landau336TailR129to160.Rows137.replay,
    Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCompactCells336Part337.Cell336.Original.Landau336TailR129to160.Rows145.replay,
    Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCompactCells336Part337.Cell336.Original.Landau336TailR129to160.Rows153.replay] <;> decide +kernel

set_option maxRecDepth 100000 in
private theorem cell_eq :
    recursiveCellData 1200 300 160 336 = ⟨756027397947, 360623343872, 333040807584⟩ := by
  dsimp only [recursiveCellData]
  have hcut : ¬(122 * 12 * 1200 ≤ 100 * (14 * 1200 + 336) ∨ 1200 ≤ 336 + 1) := by decide
  have hwidth : ¬(4 * 1200 + 5 * 336 - 3 = 0) := by decide
  rw [if_neg hcut, if_neg hwidth]
  rw [triple_eq, tail_eq] <;> decide +kernel

private theorem oneCellRange (start : ℕ) :
    recursiveCertificateDataRange 1200 300 160 start 1 =
      (let cell := recursiveCellData 1200 300 160 start
       ⟨0 + cell.saving, 0 + cell.tail, 0 + cell.a3, 0 + if 0 < cell.saving then 1 else 0⟩) := rfl

theorem result : Landau.recursiveCertificateDataRange 1200 300 160 336 1 = ⟨756027397947, 360623343872, 333040807584, 1⟩ := by
  rw [oneCellRange, cell_eq] <;> decide +kernel

end Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCompactCells336Part337.Cell336.Original.LandauCertCell336.Assemble

end

section

/-
SPDX-License-Identifier: Apache-2.0
Goldbach entry for the mathematics of CGandGameEngineLearner.
https://github.com/CGandGameEngineLearner/landau-fourth-problem-1.323/blob/42cd8945093d9c82379dc9193b2e5fb6c8758c78/lean/Landau/HarmanRecursiveCertificate.lean
-/

theorem Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCompactCells336Part337.Cell336.Original.LandauCertCell336 : (Landau.recursiveCertificateDataRange 1200 300 160 336 1 = ⟨756027397947, 360623343872, 333040807584, 1⟩) := by
  exact Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCompactCells336Part337.Cell336.Original.LandauCertCell336.Assemble.result

end
