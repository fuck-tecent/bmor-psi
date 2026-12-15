import Conjectures.EmberEdisonNumberTheory.LandauRecursiveSharedThresholdTriple.SharedTriple
import Conjectures.EmberEdisonNumberTheory.LandauRecursiveFastTail.FastTail
import Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCell1.ChunkReduction
import Conjectures.EmberEdisonNumberTheory.Landau511TripleR1to96
import Conjectures.EmberEdisonNumberTheory.Landau511TripleR97to160
import Conjectures.EmberEdisonNumberTheory.Landau511TripleR161to208
import Conjectures.EmberEdisonNumberTheory.Landau511TripleR209to256
import Conjectures.EmberEdisonNumberTheory.Landau511TripleR257to278
import Conjectures.EmberEdisonNumberTheory.Landau511TripleR279to299
import Conjectures.EmberEdisonNumberTheory.Landau511TailR1to96
import Conjectures.EmberEdisonNumberTheory.Landau511TailR97to160

/-
SPDX-License-Identifier: Apache-2.0
Combine independent fixed-point certificates for one canonical grid cell.
https://github.com/CGandGameEngineLearner/landau-fourth-problem-1.323/blob/42cd8945093d9c82379dc9193b2e5fb6c8758c78/lean/Landau/HarmanRecursiveCertificate.lean
-/

namespace Conjectures.EmberEdisonNumberTheory.LandauCertCell511.Assemble

open Landau

private def tripleLens : List ℕ := [12, 12, 12, 12, 12, 12, 12, 12, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 4, 4, 4, 4, 4, 2, 3, 3, 3, 3, 3, 3, 3]

private theorem tripleChunks :
    chunkSums (fun index => weightedTripleRowTermShared 1200 300 511 (72 * 1200 * 300) (floorScaled (4 * 1200 + 5 * 511 - 3) (72 * 1200 * 300)) (index + 1)) tripleLens 0 =
    [weightedTripleChunkShared 1200 300 511 (72 * 1200 * 300) (floorScaled (4 * 1200 + 5 * 511 - 3) (72 * 1200 * 300)) 0 12,
     weightedTripleChunkShared 1200 300 511 (72 * 1200 * 300) (floorScaled (4 * 1200 + 5 * 511 - 3) (72 * 1200 * 300)) 12 12,
     weightedTripleChunkShared 1200 300 511 (72 * 1200 * 300) (floorScaled (4 * 1200 + 5 * 511 - 3) (72 * 1200 * 300)) 24 12,
     weightedTripleChunkShared 1200 300 511 (72 * 1200 * 300) (floorScaled (4 * 1200 + 5 * 511 - 3) (72 * 1200 * 300)) 36 12,
     weightedTripleChunkShared 1200 300 511 (72 * 1200 * 300) (floorScaled (4 * 1200 + 5 * 511 - 3) (72 * 1200 * 300)) 48 12,
     weightedTripleChunkShared 1200 300 511 (72 * 1200 * 300) (floorScaled (4 * 1200 + 5 * 511 - 3) (72 * 1200 * 300)) 60 12,
     weightedTripleChunkShared 1200 300 511 (72 * 1200 * 300) (floorScaled (4 * 1200 + 5 * 511 - 3) (72 * 1200 * 300)) 72 12,
     weightedTripleChunkShared 1200 300 511 (72 * 1200 * 300) (floorScaled (4 * 1200 + 5 * 511 - 3) (72 * 1200 * 300)) 84 12,
     weightedTripleChunkShared 1200 300 511 (72 * 1200 * 300) (floorScaled (4 * 1200 + 5 * 511 - 3) (72 * 1200 * 300)) 96 8,
     weightedTripleChunkShared 1200 300 511 (72 * 1200 * 300) (floorScaled (4 * 1200 + 5 * 511 - 3) (72 * 1200 * 300)) 104 8,
     weightedTripleChunkShared 1200 300 511 (72 * 1200 * 300) (floorScaled (4 * 1200 + 5 * 511 - 3) (72 * 1200 * 300)) 112 8,
     weightedTripleChunkShared 1200 300 511 (72 * 1200 * 300) (floorScaled (4 * 1200 + 5 * 511 - 3) (72 * 1200 * 300)) 120 8,
     weightedTripleChunkShared 1200 300 511 (72 * 1200 * 300) (floorScaled (4 * 1200 + 5 * 511 - 3) (72 * 1200 * 300)) 128 8,
     weightedTripleChunkShared 1200 300 511 (72 * 1200 * 300) (floorScaled (4 * 1200 + 5 * 511 - 3) (72 * 1200 * 300)) 136 8,
     weightedTripleChunkShared 1200 300 511 (72 * 1200 * 300) (floorScaled (4 * 1200 + 5 * 511 - 3) (72 * 1200 * 300)) 144 8,
     weightedTripleChunkShared 1200 300 511 (72 * 1200 * 300) (floorScaled (4 * 1200 + 5 * 511 - 3) (72 * 1200 * 300)) 152 8,
     weightedTripleChunkShared 1200 300 511 (72 * 1200 * 300) (floorScaled (4 * 1200 + 5 * 511 - 3) (72 * 1200 * 300)) 160 8,
     weightedTripleChunkShared 1200 300 511 (72 * 1200 * 300) (floorScaled (4 * 1200 + 5 * 511 - 3) (72 * 1200 * 300)) 168 8,
     weightedTripleChunkShared 1200 300 511 (72 * 1200 * 300) (floorScaled (4 * 1200 + 5 * 511 - 3) (72 * 1200 * 300)) 176 8,
     weightedTripleChunkShared 1200 300 511 (72 * 1200 * 300) (floorScaled (4 * 1200 + 5 * 511 - 3) (72 * 1200 * 300)) 184 8,
     weightedTripleChunkShared 1200 300 511 (72 * 1200 * 300) (floorScaled (4 * 1200 + 5 * 511 - 3) (72 * 1200 * 300)) 192 8,
     weightedTripleChunkShared 1200 300 511 (72 * 1200 * 300) (floorScaled (4 * 1200 + 5 * 511 - 3) (72 * 1200 * 300)) 200 8,
     weightedTripleChunkShared 1200 300 511 (72 * 1200 * 300) (floorScaled (4 * 1200 + 5 * 511 - 3) (72 * 1200 * 300)) 208 8,
     weightedTripleChunkShared 1200 300 511 (72 * 1200 * 300) (floorScaled (4 * 1200 + 5 * 511 - 3) (72 * 1200 * 300)) 216 8,
     weightedTripleChunkShared 1200 300 511 (72 * 1200 * 300) (floorScaled (4 * 1200 + 5 * 511 - 3) (72 * 1200 * 300)) 224 8,
     weightedTripleChunkShared 1200 300 511 (72 * 1200 * 300) (floorScaled (4 * 1200 + 5 * 511 - 3) (72 * 1200 * 300)) 232 8,
     weightedTripleChunkShared 1200 300 511 (72 * 1200 * 300) (floorScaled (4 * 1200 + 5 * 511 - 3) (72 * 1200 * 300)) 240 8,
     weightedTripleChunkShared 1200 300 511 (72 * 1200 * 300) (floorScaled (4 * 1200 + 5 * 511 - 3) (72 * 1200 * 300)) 248 8,
     weightedTripleChunkShared 1200 300 511 (72 * 1200 * 300) (floorScaled (4 * 1200 + 5 * 511 - 3) (72 * 1200 * 300)) 256 4,
     weightedTripleChunkShared 1200 300 511 (72 * 1200 * 300) (floorScaled (4 * 1200 + 5 * 511 - 3) (72 * 1200 * 300)) 260 4,
     weightedTripleChunkShared 1200 300 511 (72 * 1200 * 300) (floorScaled (4 * 1200 + 5 * 511 - 3) (72 * 1200 * 300)) 264 4,
     weightedTripleChunkShared 1200 300 511 (72 * 1200 * 300) (floorScaled (4 * 1200 + 5 * 511 - 3) (72 * 1200 * 300)) 268 4,
     weightedTripleChunkShared 1200 300 511 (72 * 1200 * 300) (floorScaled (4 * 1200 + 5 * 511 - 3) (72 * 1200 * 300)) 272 4,
     weightedTripleChunkShared 1200 300 511 (72 * 1200 * 300) (floorScaled (4 * 1200 + 5 * 511 - 3) (72 * 1200 * 300)) 276 2,
     weightedTripleChunkShared 1200 300 511 (72 * 1200 * 300) (floorScaled (4 * 1200 + 5 * 511 - 3) (72 * 1200 * 300)) 278 3,
     weightedTripleChunkShared 1200 300 511 (72 * 1200 * 300) (floorScaled (4 * 1200 + 5 * 511 - 3) (72 * 1200 * 300)) 281 3,
     weightedTripleChunkShared 1200 300 511 (72 * 1200 * 300) (floorScaled (4 * 1200 + 5 * 511 - 3) (72 * 1200 * 300)) 284 3,
     weightedTripleChunkShared 1200 300 511 (72 * 1200 * 300) (floorScaled (4 * 1200 + 5 * 511 - 3) (72 * 1200 * 300)) 287 3,
     weightedTripleChunkShared 1200 300 511 (72 * 1200 * 300) (floorScaled (4 * 1200 + 5 * 511 - 3) (72 * 1200 * 300)) 290 3,
     weightedTripleChunkShared 1200 300 511 (72 * 1200 * 300) (floorScaled (4 * 1200 + 5 * 511 - 3) (72 * 1200 * 300)) 293 3,
     weightedTripleChunkShared 1200 300 511 (72 * 1200 * 300) (floorScaled (4 * 1200 + 5 * 511 - 3) (72 * 1200 * 300)) 296 3] := rfl

private theorem triple_eq :
    weightedTripleLower 1200 300 511 (72 * 1200 * 300) (floorScaled (4 * 1200 + 5 * 511 - 3) (72 * 1200 * 300)) = 702278770161 := by
  rw [weightedTripleLower_eq_chunksShared 1200 300 511 (72 * 1200 * 300) (floorScaled (4 * 1200 + 5 * 511 - 3) (72 * 1200 * 300)) tripleLens (by decide)]
  rw [tripleChunks]
  simp only [List.sum_cons, List.sum_nil, Nat.add_zero,
    Conjectures.EmberEdisonNumberTheory.Landau511TripleR1to96.Rows1.replay,
    Conjectures.EmberEdisonNumberTheory.Landau511TripleR1to96.Rows13.replay,
    Conjectures.EmberEdisonNumberTheory.Landau511TripleR1to96.Rows25.replay,
    Conjectures.EmberEdisonNumberTheory.Landau511TripleR1to96.Rows37.replay,
    Conjectures.EmberEdisonNumberTheory.Landau511TripleR1to96.Rows49.replay,
    Conjectures.EmberEdisonNumberTheory.Landau511TripleR1to96.Rows61.replay,
    Conjectures.EmberEdisonNumberTheory.Landau511TripleR1to96.Rows73.replay,
    Conjectures.EmberEdisonNumberTheory.Landau511TripleR1to96.Rows85.replay,
    Conjectures.EmberEdisonNumberTheory.Landau511TripleR97to160.Rows97.replay,
    Conjectures.EmberEdisonNumberTheory.Landau511TripleR97to160.Rows105.replay,
    Conjectures.EmberEdisonNumberTheory.Landau511TripleR97to160.Rows113.replay,
    Conjectures.EmberEdisonNumberTheory.Landau511TripleR97to160.Rows121.replay,
    Conjectures.EmberEdisonNumberTheory.Landau511TripleR97to160.Rows129.replay,
    Conjectures.EmberEdisonNumberTheory.Landau511TripleR97to160.Rows137.replay,
    Conjectures.EmberEdisonNumberTheory.Landau511TripleR97to160.Rows145.replay,
    Conjectures.EmberEdisonNumberTheory.Landau511TripleR97to160.Rows153.replay,
    Conjectures.EmberEdisonNumberTheory.Landau511TripleR161to208.Rows161.replay,
    Conjectures.EmberEdisonNumberTheory.Landau511TripleR161to208.Rows169.replay,
    Conjectures.EmberEdisonNumberTheory.Landau511TripleR161to208.Rows177.replay,
    Conjectures.EmberEdisonNumberTheory.Landau511TripleR161to208.Rows185.replay,
    Conjectures.EmberEdisonNumberTheory.Landau511TripleR161to208.Rows193.replay,
    Conjectures.EmberEdisonNumberTheory.Landau511TripleR161to208.Rows201.replay,
    Conjectures.EmberEdisonNumberTheory.Landau511TripleR209to256.Rows209.replay,
    Conjectures.EmberEdisonNumberTheory.Landau511TripleR209to256.Rows217.replay,
    Conjectures.EmberEdisonNumberTheory.Landau511TripleR209to256.Rows225.replay,
    Conjectures.EmberEdisonNumberTheory.Landau511TripleR209to256.Rows233.replay,
    Conjectures.EmberEdisonNumberTheory.Landau511TripleR209to256.Rows241.replay,
    Conjectures.EmberEdisonNumberTheory.Landau511TripleR209to256.Rows249.replay,
    Conjectures.EmberEdisonNumberTheory.Landau511TripleR257to278.Rows257.replay,
    Conjectures.EmberEdisonNumberTheory.Landau511TripleR257to278.Rows261.replay,
    Conjectures.EmberEdisonNumberTheory.Landau511TripleR257to278.Rows265.replay,
    Conjectures.EmberEdisonNumberTheory.Landau511TripleR257to278.Rows269.replay,
    Conjectures.EmberEdisonNumberTheory.Landau511TripleR257to278.Rows273.replay,
    Conjectures.EmberEdisonNumberTheory.Landau511TripleR257to278.Rows277.replay,
    Conjectures.EmberEdisonNumberTheory.Landau511TripleR279to299.Rows279.replay,
    Conjectures.EmberEdisonNumberTheory.Landau511TripleR279to299.Rows282.replay,
    Conjectures.EmberEdisonNumberTheory.Landau511TripleR279to299.Rows285.replay,
    Conjectures.EmberEdisonNumberTheory.Landau511TripleR279to299.Rows288.replay,
    Conjectures.EmberEdisonNumberTheory.Landau511TripleR279to299.Rows291.replay,
    Conjectures.EmberEdisonNumberTheory.Landau511TripleR279to299.Rows294.replay,
    Conjectures.EmberEdisonNumberTheory.Landau511TripleR279to299.Rows297.replay] <;> decide +kernel

private def tailLens : List ℕ := [8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8]

private theorem tailChunks :
    chunkSums (recursiveTailRowLowerFast (recursiveAlphaBounds 511 1200) 160) tailLens 0 =
    [recursiveTailChunkFast (recursiveAlphaBounds 511 1200) 160 0 8,
     recursiveTailChunkFast (recursiveAlphaBounds 511 1200) 160 8 8,
     recursiveTailChunkFast (recursiveAlphaBounds 511 1200) 160 16 8,
     recursiveTailChunkFast (recursiveAlphaBounds 511 1200) 160 24 8,
     recursiveTailChunkFast (recursiveAlphaBounds 511 1200) 160 32 8,
     recursiveTailChunkFast (recursiveAlphaBounds 511 1200) 160 40 8,
     recursiveTailChunkFast (recursiveAlphaBounds 511 1200) 160 48 8,
     recursiveTailChunkFast (recursiveAlphaBounds 511 1200) 160 56 8,
     recursiveTailChunkFast (recursiveAlphaBounds 511 1200) 160 64 8,
     recursiveTailChunkFast (recursiveAlphaBounds 511 1200) 160 72 8,
     recursiveTailChunkFast (recursiveAlphaBounds 511 1200) 160 80 8,
     recursiveTailChunkFast (recursiveAlphaBounds 511 1200) 160 88 8,
     recursiveTailChunkFast (recursiveAlphaBounds 511 1200) 160 96 8,
     recursiveTailChunkFast (recursiveAlphaBounds 511 1200) 160 104 8,
     recursiveTailChunkFast (recursiveAlphaBounds 511 1200) 160 112 8,
     recursiveTailChunkFast (recursiveAlphaBounds 511 1200) 160 120 8,
     recursiveTailChunkFast (recursiveAlphaBounds 511 1200) 160 128 8,
     recursiveTailChunkFast (recursiveAlphaBounds 511 1200) 160 136 8,
     recursiveTailChunkFast (recursiveAlphaBounds 511 1200) 160 144 8,
     recursiveTailChunkFast (recursiveAlphaBounds 511 1200) 160 152 8] := rfl

private theorem tail_eq :
    recursiveTailLower (recursiveAlphaBounds 511 1200) 160 = 419984879413 := by
  rw [← recursiveTailLowerFast_eq, recursiveTailLowerFast_eq_chunks (recursiveAlphaBounds 511 1200) 160 tailLens (by decide)]
  have hguard : 0 < (recursiveAlphaBounds 511 1200).gammaMin ∧ (recursiveAlphaBounds 511 1200).tauMax < (recursiveAlphaBounds 511 1200).aMin := by decide
  rw [if_pos hguard]
  rw [tailChunks]
  simp only [List.sum_cons, List.sum_nil, Nat.add_zero,
    Conjectures.EmberEdisonNumberTheory.Landau511TailR1to96.Rows1.replay,
    Conjectures.EmberEdisonNumberTheory.Landau511TailR1to96.Rows9.replay,
    Conjectures.EmberEdisonNumberTheory.Landau511TailR1to96.Rows17.replay,
    Conjectures.EmberEdisonNumberTheory.Landau511TailR1to96.Rows25.replay,
    Conjectures.EmberEdisonNumberTheory.Landau511TailR1to96.Rows33.replay,
    Conjectures.EmberEdisonNumberTheory.Landau511TailR1to96.Rows41.replay,
    Conjectures.EmberEdisonNumberTheory.Landau511TailR1to96.Rows49.replay,
    Conjectures.EmberEdisonNumberTheory.Landau511TailR1to96.Rows57.replay,
    Conjectures.EmberEdisonNumberTheory.Landau511TailR1to96.Rows65.replay,
    Conjectures.EmberEdisonNumberTheory.Landau511TailR1to96.Rows73.replay,
    Conjectures.EmberEdisonNumberTheory.Landau511TailR1to96.Rows81.replay,
    Conjectures.EmberEdisonNumberTheory.Landau511TailR1to96.Rows89.replay,
    Conjectures.EmberEdisonNumberTheory.Landau511TailR97to160.Rows97.replay,
    Conjectures.EmberEdisonNumberTheory.Landau511TailR97to160.Rows105.replay,
    Conjectures.EmberEdisonNumberTheory.Landau511TailR97to160.Rows113.replay,
    Conjectures.EmberEdisonNumberTheory.Landau511TailR97to160.Rows121.replay,
    Conjectures.EmberEdisonNumberTheory.Landau511TailR97to160.Rows129.replay,
    Conjectures.EmberEdisonNumberTheory.Landau511TailR97to160.Rows137.replay,
    Conjectures.EmberEdisonNumberTheory.Landau511TailR97to160.Rows145.replay,
    Conjectures.EmberEdisonNumberTheory.Landau511TailR97to160.Rows153.replay] <;> decide +kernel

set_option maxRecDepth 100000 in
private theorem cell_eq :
    recursiveCellData 1200 300 160 511 = ⟨579758854428, 419984879413, 844246374322⟩ := by
  dsimp only [recursiveCellData]
  have hcut : ¬(122 * 12 * 1200 ≤ 100 * (14 * 1200 + 511) ∨ 1200 ≤ 511 + 1) := by decide
  have hwidth : ¬(4 * 1200 + 5 * 511 - 3 = 0) := by decide
  rw [if_neg hcut, if_neg hwidth]
  rw [triple_eq, tail_eq] <;> decide +kernel

private theorem oneCellRange (start : ℕ) :
    recursiveCertificateDataRange 1200 300 160 start 1 =
      (let cell := recursiveCellData 1200 300 160 start
       ⟨0 + cell.saving, 0 + cell.tail, 0 + cell.a3, 0 + if 0 < cell.saving then 1 else 0⟩) := rfl

theorem result : Landau.recursiveCertificateDataRange 1200 300 160 511 1 = ⟨579758854428, 419984879413, 844246374322, 1⟩ := by
  rw [oneCellRange, cell_eq] <;> decide +kernel

end Conjectures.EmberEdisonNumberTheory.LandauCertCell511.Assemble
