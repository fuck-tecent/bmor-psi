import Conjectures.EmberEdisonNumberTheory.LandauRecursiveSharedThresholdTriple.SharedTriple
import Conjectures.EmberEdisonNumberTheory.LandauRecursiveFastTail.FastTail
import Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCell1.ChunkReduction
import Conjectures.EmberEdisonNumberTheory.Landau492TripleR1to154
import Conjectures.EmberEdisonNumberTheory.Landau492TripleR155to232
import Conjectures.EmberEdisonNumberTheory.Landau492TripleR233to299
import Conjectures.EmberEdisonNumberTheory.Landau492TailR1to160

/-
SPDX-License-Identifier: Apache-2.0
Combine independent fixed-point certificates for one canonical grid cell.
https://github.com/CGandGameEngineLearner/landau-fourth-problem-1.323/blob/42cd8945093d9c82379dc9193b2e5fb6c8758c78/lean/Landau/HarmanRecursiveCertificate.lean
-/

namespace Conjectures.EmberEdisonNumberTheory.LandauCertCell492.Assemble

open Landau

private def tripleLens : List ℕ := [12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 10, 8, 8, 8, 8, 8, 8, 8, 8, 8, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 1]

private theorem tripleChunks :
    chunkSums (fun index => weightedTripleRowTermShared 1200 300 492 (72 * 1200 * 300) (floorScaled (4 * 1200 + 5 * 492 - 3) (72 * 1200 * 300)) (index + 1)) tripleLens 0 =
    [weightedTripleChunkShared 1200 300 492 (72 * 1200 * 300) (floorScaled (4 * 1200 + 5 * 492 - 3) (72 * 1200 * 300)) 0 12,
     weightedTripleChunkShared 1200 300 492 (72 * 1200 * 300) (floorScaled (4 * 1200 + 5 * 492 - 3) (72 * 1200 * 300)) 12 12,
     weightedTripleChunkShared 1200 300 492 (72 * 1200 * 300) (floorScaled (4 * 1200 + 5 * 492 - 3) (72 * 1200 * 300)) 24 12,
     weightedTripleChunkShared 1200 300 492 (72 * 1200 * 300) (floorScaled (4 * 1200 + 5 * 492 - 3) (72 * 1200 * 300)) 36 12,
     weightedTripleChunkShared 1200 300 492 (72 * 1200 * 300) (floorScaled (4 * 1200 + 5 * 492 - 3) (72 * 1200 * 300)) 48 12,
     weightedTripleChunkShared 1200 300 492 (72 * 1200 * 300) (floorScaled (4 * 1200 + 5 * 492 - 3) (72 * 1200 * 300)) 60 12,
     weightedTripleChunkShared 1200 300 492 (72 * 1200 * 300) (floorScaled (4 * 1200 + 5 * 492 - 3) (72 * 1200 * 300)) 72 12,
     weightedTripleChunkShared 1200 300 492 (72 * 1200 * 300) (floorScaled (4 * 1200 + 5 * 492 - 3) (72 * 1200 * 300)) 84 12,
     weightedTripleChunkShared 1200 300 492 (72 * 1200 * 300) (floorScaled (4 * 1200 + 5 * 492 - 3) (72 * 1200 * 300)) 96 12,
     weightedTripleChunkShared 1200 300 492 (72 * 1200 * 300) (floorScaled (4 * 1200 + 5 * 492 - 3) (72 * 1200 * 300)) 108 12,
     weightedTripleChunkShared 1200 300 492 (72 * 1200 * 300) (floorScaled (4 * 1200 + 5 * 492 - 3) (72 * 1200 * 300)) 120 12,
     weightedTripleChunkShared 1200 300 492 (72 * 1200 * 300) (floorScaled (4 * 1200 + 5 * 492 - 3) (72 * 1200 * 300)) 132 12,
     weightedTripleChunkShared 1200 300 492 (72 * 1200 * 300) (floorScaled (4 * 1200 + 5 * 492 - 3) (72 * 1200 * 300)) 144 10,
     weightedTripleChunkShared 1200 300 492 (72 * 1200 * 300) (floorScaled (4 * 1200 + 5 * 492 - 3) (72 * 1200 * 300)) 154 8,
     weightedTripleChunkShared 1200 300 492 (72 * 1200 * 300) (floorScaled (4 * 1200 + 5 * 492 - 3) (72 * 1200 * 300)) 162 8,
     weightedTripleChunkShared 1200 300 492 (72 * 1200 * 300) (floorScaled (4 * 1200 + 5 * 492 - 3) (72 * 1200 * 300)) 170 8,
     weightedTripleChunkShared 1200 300 492 (72 * 1200 * 300) (floorScaled (4 * 1200 + 5 * 492 - 3) (72 * 1200 * 300)) 178 8,
     weightedTripleChunkShared 1200 300 492 (72 * 1200 * 300) (floorScaled (4 * 1200 + 5 * 492 - 3) (72 * 1200 * 300)) 186 8,
     weightedTripleChunkShared 1200 300 492 (72 * 1200 * 300) (floorScaled (4 * 1200 + 5 * 492 - 3) (72 * 1200 * 300)) 194 8,
     weightedTripleChunkShared 1200 300 492 (72 * 1200 * 300) (floorScaled (4 * 1200 + 5 * 492 - 3) (72 * 1200 * 300)) 202 8,
     weightedTripleChunkShared 1200 300 492 (72 * 1200 * 300) (floorScaled (4 * 1200 + 5 * 492 - 3) (72 * 1200 * 300)) 210 8,
     weightedTripleChunkShared 1200 300 492 (72 * 1200 * 300) (floorScaled (4 * 1200 + 5 * 492 - 3) (72 * 1200 * 300)) 218 8,
     weightedTripleChunkShared 1200 300 492 (72 * 1200 * 300) (floorScaled (4 * 1200 + 5 * 492 - 3) (72 * 1200 * 300)) 226 6,
     weightedTripleChunkShared 1200 300 492 (72 * 1200 * 300) (floorScaled (4 * 1200 + 5 * 492 - 3) (72 * 1200 * 300)) 232 6,
     weightedTripleChunkShared 1200 300 492 (72 * 1200 * 300) (floorScaled (4 * 1200 + 5 * 492 - 3) (72 * 1200 * 300)) 238 6,
     weightedTripleChunkShared 1200 300 492 (72 * 1200 * 300) (floorScaled (4 * 1200 + 5 * 492 - 3) (72 * 1200 * 300)) 244 6,
     weightedTripleChunkShared 1200 300 492 (72 * 1200 * 300) (floorScaled (4 * 1200 + 5 * 492 - 3) (72 * 1200 * 300)) 250 6,
     weightedTripleChunkShared 1200 300 492 (72 * 1200 * 300) (floorScaled (4 * 1200 + 5 * 492 - 3) (72 * 1200 * 300)) 256 6,
     weightedTripleChunkShared 1200 300 492 (72 * 1200 * 300) (floorScaled (4 * 1200 + 5 * 492 - 3) (72 * 1200 * 300)) 262 6,
     weightedTripleChunkShared 1200 300 492 (72 * 1200 * 300) (floorScaled (4 * 1200 + 5 * 492 - 3) (72 * 1200 * 300)) 268 6,
     weightedTripleChunkShared 1200 300 492 (72 * 1200 * 300) (floorScaled (4 * 1200 + 5 * 492 - 3) (72 * 1200 * 300)) 274 6,
     weightedTripleChunkShared 1200 300 492 (72 * 1200 * 300) (floorScaled (4 * 1200 + 5 * 492 - 3) (72 * 1200 * 300)) 280 6,
     weightedTripleChunkShared 1200 300 492 (72 * 1200 * 300) (floorScaled (4 * 1200 + 5 * 492 - 3) (72 * 1200 * 300)) 286 6,
     weightedTripleChunkShared 1200 300 492 (72 * 1200 * 300) (floorScaled (4 * 1200 + 5 * 492 - 3) (72 * 1200 * 300)) 292 6,
     weightedTripleChunkShared 1200 300 492 (72 * 1200 * 300) (floorScaled (4 * 1200 + 5 * 492 - 3) (72 * 1200 * 300)) 298 1] := rfl

private theorem triple_eq :
    weightedTripleLower 1200 300 492 (72 * 1200 * 300) (floorScaled (4 * 1200 + 5 * 492 - 3) (72 * 1200 * 300)) = 634129313159 := by
  rw [weightedTripleLower_eq_chunksShared 1200 300 492 (72 * 1200 * 300) (floorScaled (4 * 1200 + 5 * 492 - 3) (72 * 1200 * 300)) tripleLens (by decide)]
  rw [tripleChunks]
  simp only [List.sum_cons, List.sum_nil, Nat.add_zero,
    Conjectures.EmberEdisonNumberTheory.Landau492TripleR1to154.Rows1.replay,
    Conjectures.EmberEdisonNumberTheory.Landau492TripleR1to154.Rows13.replay,
    Conjectures.EmberEdisonNumberTheory.Landau492TripleR1to154.Rows25.replay,
    Conjectures.EmberEdisonNumberTheory.Landau492TripleR1to154.Rows37.replay,
    Conjectures.EmberEdisonNumberTheory.Landau492TripleR1to154.Rows49.replay,
    Conjectures.EmberEdisonNumberTheory.Landau492TripleR1to154.Rows61.replay,
    Conjectures.EmberEdisonNumberTheory.Landau492TripleR1to154.Rows73.replay,
    Conjectures.EmberEdisonNumberTheory.Landau492TripleR1to154.Rows85.replay,
    Conjectures.EmberEdisonNumberTheory.Landau492TripleR1to154.Rows97.replay,
    Conjectures.EmberEdisonNumberTheory.Landau492TripleR1to154.Rows109.replay,
    Conjectures.EmberEdisonNumberTheory.Landau492TripleR1to154.Rows121.replay,
    Conjectures.EmberEdisonNumberTheory.Landau492TripleR1to154.Rows133.replay,
    Conjectures.EmberEdisonNumberTheory.Landau492TripleR1to154.Rows145.replay,
    Conjectures.EmberEdisonNumberTheory.Landau492TripleR155to232.Rows155.replay,
    Conjectures.EmberEdisonNumberTheory.Landau492TripleR155to232.Rows163.replay,
    Conjectures.EmberEdisonNumberTheory.Landau492TripleR155to232.Rows171.replay,
    Conjectures.EmberEdisonNumberTheory.Landau492TripleR155to232.Rows179.replay,
    Conjectures.EmberEdisonNumberTheory.Landau492TripleR155to232.Rows187.replay,
    Conjectures.EmberEdisonNumberTheory.Landau492TripleR155to232.Rows195.replay,
    Conjectures.EmberEdisonNumberTheory.Landau492TripleR155to232.Rows203.replay,
    Conjectures.EmberEdisonNumberTheory.Landau492TripleR155to232.Rows211.replay,
    Conjectures.EmberEdisonNumberTheory.Landau492TripleR155to232.Rows219.replay,
    Conjectures.EmberEdisonNumberTheory.Landau492TripleR155to232.Rows227.replay,
    Conjectures.EmberEdisonNumberTheory.Landau492TripleR233to299.Rows233.replay,
    Conjectures.EmberEdisonNumberTheory.Landau492TripleR233to299.Rows239.replay,
    Conjectures.EmberEdisonNumberTheory.Landau492TripleR233to299.Rows245.replay,
    Conjectures.EmberEdisonNumberTheory.Landau492TripleR233to299.Rows251.replay,
    Conjectures.EmberEdisonNumberTheory.Landau492TripleR233to299.Rows257.replay,
    Conjectures.EmberEdisonNumberTheory.Landau492TripleR233to299.Rows263.replay,
    Conjectures.EmberEdisonNumberTheory.Landau492TripleR233to299.Rows269.replay,
    Conjectures.EmberEdisonNumberTheory.Landau492TripleR233to299.Rows275.replay,
    Conjectures.EmberEdisonNumberTheory.Landau492TripleR233to299.Rows281.replay,
    Conjectures.EmberEdisonNumberTheory.Landau492TripleR233to299.Rows287.replay,
    Conjectures.EmberEdisonNumberTheory.Landau492TripleR233to299.Rows293.replay,
    Conjectures.EmberEdisonNumberTheory.Landau492TripleR233to299.Rows299.replay] <;> decide +kernel

private def tailLens : List ℕ := [8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8]

private theorem tailChunks :
    chunkSums (recursiveTailRowLowerFast (recursiveAlphaBounds 492 1200) 160) tailLens 0 =
    [recursiveTailChunkFast (recursiveAlphaBounds 492 1200) 160 0 8,
     recursiveTailChunkFast (recursiveAlphaBounds 492 1200) 160 8 8,
     recursiveTailChunkFast (recursiveAlphaBounds 492 1200) 160 16 8,
     recursiveTailChunkFast (recursiveAlphaBounds 492 1200) 160 24 8,
     recursiveTailChunkFast (recursiveAlphaBounds 492 1200) 160 32 8,
     recursiveTailChunkFast (recursiveAlphaBounds 492 1200) 160 40 8,
     recursiveTailChunkFast (recursiveAlphaBounds 492 1200) 160 48 8,
     recursiveTailChunkFast (recursiveAlphaBounds 492 1200) 160 56 8,
     recursiveTailChunkFast (recursiveAlphaBounds 492 1200) 160 64 8,
     recursiveTailChunkFast (recursiveAlphaBounds 492 1200) 160 72 8,
     recursiveTailChunkFast (recursiveAlphaBounds 492 1200) 160 80 8,
     recursiveTailChunkFast (recursiveAlphaBounds 492 1200) 160 88 8,
     recursiveTailChunkFast (recursiveAlphaBounds 492 1200) 160 96 8,
     recursiveTailChunkFast (recursiveAlphaBounds 492 1200) 160 104 8,
     recursiveTailChunkFast (recursiveAlphaBounds 492 1200) 160 112 8,
     recursiveTailChunkFast (recursiveAlphaBounds 492 1200) 160 120 8,
     recursiveTailChunkFast (recursiveAlphaBounds 492 1200) 160 128 8,
     recursiveTailChunkFast (recursiveAlphaBounds 492 1200) 160 136 8,
     recursiveTailChunkFast (recursiveAlphaBounds 492 1200) 160 144 8,
     recursiveTailChunkFast (recursiveAlphaBounds 492 1200) 160 152 8] := rfl

private theorem tail_eq :
    recursiveTailLower (recursiveAlphaBounds 492 1200) 160 = 413870646254 := by
  rw [← recursiveTailLowerFast_eq, recursiveTailLowerFast_eq_chunks (recursiveAlphaBounds 492 1200) 160 tailLens (by decide)]
  have hguard : 0 < (recursiveAlphaBounds 492 1200).gammaMin ∧ (recursiveAlphaBounds 492 1200).tauMax < (recursiveAlphaBounds 492 1200).aMin := by decide
  rw [if_pos hguard]
  rw [tailChunks]
  simp only [List.sum_cons, List.sum_nil, Nat.add_zero,
    Conjectures.EmberEdisonNumberTheory.Landau492TailR1to160.Rows1.replay,
    Conjectures.EmberEdisonNumberTheory.Landau492TailR1to160.Rows9.replay,
    Conjectures.EmberEdisonNumberTheory.Landau492TailR1to160.Rows17.replay,
    Conjectures.EmberEdisonNumberTheory.Landau492TailR1to160.Rows25.replay,
    Conjectures.EmberEdisonNumberTheory.Landau492TailR1to160.Rows33.replay,
    Conjectures.EmberEdisonNumberTheory.Landau492TailR1to160.Rows41.replay,
    Conjectures.EmberEdisonNumberTheory.Landau492TailR1to160.Rows49.replay,
    Conjectures.EmberEdisonNumberTheory.Landau492TailR1to160.Rows57.replay,
    Conjectures.EmberEdisonNumberTheory.Landau492TailR1to160.Rows65.replay,
    Conjectures.EmberEdisonNumberTheory.Landau492TailR1to160.Rows73.replay,
    Conjectures.EmberEdisonNumberTheory.Landau492TailR1to160.Rows81.replay,
    Conjectures.EmberEdisonNumberTheory.Landau492TailR1to160.Rows89.replay,
    Conjectures.EmberEdisonNumberTheory.Landau492TailR1to160.Rows97.replay,
    Conjectures.EmberEdisonNumberTheory.Landau492TailR1to160.Rows105.replay,
    Conjectures.EmberEdisonNumberTheory.Landau492TailR1to160.Rows113.replay,
    Conjectures.EmberEdisonNumberTheory.Landau492TailR1to160.Rows121.replay,
    Conjectures.EmberEdisonNumberTheory.Landau492TailR1to160.Rows129.replay,
    Conjectures.EmberEdisonNumberTheory.Landau492TailR1to160.Rows137.replay,
    Conjectures.EmberEdisonNumberTheory.Landau492TailR1to160.Rows145.replay,
    Conjectures.EmberEdisonNumberTheory.Landau492TailR1to160.Rows153.replay] <;> decide +kernel

set_option maxRecDepth 100000 in
private theorem cell_eq :
    recursiveCellData 1200 300 160 492 = ⟨604098539214, 413870646254, 761483616884⟩ := by
  dsimp only [recursiveCellData]
  have hcut : ¬(122 * 12 * 1200 ≤ 100 * (14 * 1200 + 492) ∨ 1200 ≤ 492 + 1) := by decide
  have hwidth : ¬(4 * 1200 + 5 * 492 - 3 = 0) := by decide
  rw [if_neg hcut, if_neg hwidth]
  rw [triple_eq, tail_eq] <;> decide +kernel

private theorem oneCellRange (start : ℕ) :
    recursiveCertificateDataRange 1200 300 160 start 1 =
      (let cell := recursiveCellData 1200 300 160 start
       ⟨0 + cell.saving, 0 + cell.tail, 0 + cell.a3, 0 + if 0 < cell.saving then 1 else 0⟩) := rfl

theorem result : Landau.recursiveCertificateDataRange 1200 300 160 492 1 = ⟨604098539214, 413870646254, 761483616884, 1⟩ := by
  rw [oneCellRange, cell_eq] <;> decide +kernel

end Conjectures.EmberEdisonNumberTheory.LandauCertCell492.Assemble
