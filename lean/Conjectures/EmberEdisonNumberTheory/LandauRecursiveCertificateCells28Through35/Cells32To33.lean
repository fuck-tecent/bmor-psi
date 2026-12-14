import Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCell1.ChunkReduction

/-
SPDX-License-Identifier: Apache-2.0
Kernel replay of the canonical Landau grid.
https://github.com/CGandGameEngineLearner/landau-fourth-problem-1.323/blob/42cd8945093d9c82379dc9193b2e5fb6c8758c78/lean/Landau/HarmanRecursiveCertificate.lean
-/

namespace Landau.Cell32Replay

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cell32_wtl_chunk_00 :
    weightedTripleChunk 1200 300 32 (72 * 1200 * 300)
        (floorScaled (4 * 1200 + 5 * 32 - 3) (72 * 1200 * 300)) 0 16 = 18483408 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cell32_wtl_chunk_01 :
    weightedTripleChunk 1200 300 32 (72 * 1200 * 300)
        (floorScaled (4 * 1200 + 5 * 32 - 3) (72 * 1200 * 300)) 16 16 = 122915878 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cell32_wtl_chunk_02 :
    weightedTripleChunk 1200 300 32 (72 * 1200 * 300)
        (floorScaled (4 * 1200 + 5 * 32 - 3) (72 * 1200 * 300)) 32 16 = 314361929 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cell32_wtl_chunk_03 :
    weightedTripleChunk 1200 300 32 (72 * 1200 * 300)
        (floorScaled (4 * 1200 + 5 * 32 - 3) (72 * 1200 * 300)) 48 16 = 576701797 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cell32_wtl_chunk_04 :
    weightedTripleChunk 1200 300 32 (72 * 1200 * 300)
        (floorScaled (4 * 1200 + 5 * 32 - 3) (72 * 1200 * 300)) 64 16 = 896471876 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cell32_wtl_chunk_05 :
    weightedTripleChunk 1200 300 32 (72 * 1200 * 300)
        (floorScaled (4 * 1200 + 5 * 32 - 3) (72 * 1200 * 300)) 80 16 = 1262407283 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cell32_wtl_chunk_06 :
    weightedTripleChunk 1200 300 32 (72 * 1200 * 300)
        (floorScaled (4 * 1200 + 5 * 32 - 3) (72 * 1200 * 300)) 96 16 = 1665069284 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cell32_wtl_chunk_07 :
    weightedTripleChunk 1200 300 32 (72 * 1200 * 300)
        (floorScaled (4 * 1200 + 5 * 32 - 3) (72 * 1200 * 300)) 112 16 = 2096540583 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cell32_wtl_chunk_08 :
    weightedTripleChunk 1200 300 32 (72 * 1200 * 300)
        (floorScaled (4 * 1200 + 5 * 32 - 3) (72 * 1200 * 300)) 128 16 = 2550175100 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cell32_wtl_chunk_09 :
    weightedTripleChunk 1200 300 32 (72 * 1200 * 300)
        (floorScaled (4 * 1200 + 5 * 32 - 3) (72 * 1200 * 300)) 144 16 = 3020375678 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cell32_wtl_chunk_10 :
    weightedTripleChunk 1200 300 32 (72 * 1200 * 300)
        (floorScaled (4 * 1200 + 5 * 32 - 3) (72 * 1200 * 300)) 160 16 = 3483269928 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cell32_wtl_chunk_11 :
    weightedTripleChunk 1200 300 32 (72 * 1200 * 300)
        (floorScaled (4 * 1200 + 5 * 32 - 3) (72 * 1200 * 300)) 176 16 = 3882855432 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cell32_wtl_chunk_12 :
    weightedTripleChunk 1200 300 32 (72 * 1200 * 300)
        (floorScaled (4 * 1200 + 5 * 32 - 3) (72 * 1200 * 300)) 192 16 = 4213592648 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cell32_wtl_chunk_13 :
    weightedTripleChunk 1200 300 32 (72 * 1200 * 300)
        (floorScaled (4 * 1200 + 5 * 32 - 3) (72 * 1200 * 300)) 208 16 = 4479883920 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cell32_wtl_chunk_14 :
    weightedTripleChunk 1200 300 32 (72 * 1200 * 300)
        (floorScaled (4 * 1200 + 5 * 32 - 3) (72 * 1200 * 300)) 224 16 = 4685632798 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cell32_wtl_chunk_15 :
    weightedTripleChunk 1200 300 32 (72 * 1200 * 300)
        (floorScaled (4 * 1200 + 5 * 32 - 3) (72 * 1200 * 300)) 240 16 = 4834291446 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cell32_wtl_chunk_16 :
    weightedTripleChunk 1200 300 32 (72 * 1200 * 300)
        (floorScaled (4 * 1200 + 5 * 32 - 3) (72 * 1200 * 300)) 256 16 = 4928901067 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cell32_wtl_chunk_17 :
    weightedTripleChunk 1200 300 32 (72 * 1200 * 300)
        (floorScaled (4 * 1200 + 5 * 32 - 3) (72 * 1200 * 300)) 272 16 = 4972126302 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cell32_wtl_chunk_18 :
    weightedTripleChunk 1200 300 32 (72 * 1200 * 300)
        (floorScaled (4 * 1200 + 5 * 32 - 3) (72 * 1200 * 300)) 288 11 = 3417828586 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cell32_tail_chunk_00 :
    recursiveTailChunk (recursiveAlphaBounds 32 1200) 160 0 8 = 3775498292 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cell32_tail_chunk_01 :
    recursiveTailChunk (recursiveAlphaBounds 32 1200) 160 8 8 = 3750274494 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cell32_tail_chunk_02 :
    recursiveTailChunk (recursiveAlphaBounds 32 1200) 160 16 8 = 3724971415 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cell32_tail_chunk_03 :
    recursiveTailChunk (recursiveAlphaBounds 32 1200) 160 24 8 = 3697349655 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cell32_tail_chunk_04 :
    recursiveTailChunk (recursiveAlphaBounds 32 1200) 160 32 8 = 3671849179 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cell32_tail_chunk_05 :
    recursiveTailChunk (recursiveAlphaBounds 32 1200) 160 40 8 = 3646233381 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cell32_tail_chunk_06 :
    recursiveTailChunk (recursiveAlphaBounds 32 1200) 160 48 8 = 3620536490 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cell32_tail_chunk_07 :
    recursiveTailChunk (recursiveAlphaBounds 32 1200) 160 56 8 = 3594732777 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cell32_tail_chunk_08 :
    recursiveTailChunk (recursiveAlphaBounds 32 1200) 160 64 8 = 3568850969 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cell32_tail_chunk_09 :
    recursiveTailChunk (recursiveAlphaBounds 32 1200) 160 72 8 = 3542861829 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cell32_tail_chunk_10 :
    recursiveTailChunk (recursiveAlphaBounds 32 1200) 160 80 8 = 3516778055 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cell32_tail_chunk_11 :
    recursiveTailChunk (recursiveAlphaBounds 32 1200) 160 88 8 = 3490596162 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cell32_tail_chunk_12 :
    recursiveTailChunk (recursiveAlphaBounds 32 1200) 160 96 8 = 3462029323 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cell32_tail_chunk_13 :
    recursiveTailChunk (recursiveAlphaBounds 32 1200) 160 104 8 = 3435641766 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cell32_tail_chunk_14 :
    recursiveTailChunk (recursiveAlphaBounds 32 1200) 160 112 8 = 3411445944 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cell32_tail_chunk_15 :
    recursiveTailChunk (recursiveAlphaBounds 32 1200) 160 120 8 = 3384868667 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cell32_tail_chunk_16 :
    recursiveTailChunk (recursiveAlphaBounds 32 1200) 160 128 8 = 3358182364 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cell32_tail_chunk_17 :
    recursiveTailChunk (recursiveAlphaBounds 32 1200) 160 136 8 = 3333749250 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cell32_tail_chunk_18 :
    recursiveTailChunk (recursiveAlphaBounds 32 1200) 160 144 8 = 3293518455 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cell32_tail_chunk_19 :
    recursiveTailChunk (recursiveAlphaBounds 32 1200) 160 152 8 = 3264582454 := by
  decide +kernel

/-!
Generated by `CellEntry/gen_cell1_leaves.py`; do not edit.

Rows of `weightedTripleLower 1200 300 32`: 19 blocks.
Outer steps of `recursiveTailLower`: 20 blocks.
-/

def cell32WtlLens : List Nat := [16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 11]

theorem cell32_wtl_chunkList :
    chunkSums (fun index => weightedTripleRowTerm 1200 300 32 (72 * 1200 * 300)
        (floorScaled (4 * 1200 + 5 * 32 - 3) (72 * 1200 * 300)) (index + 1))
      cell32WtlLens 0 =
      [weightedTripleChunk 1200 300 32 (72 * 1200 * 300)
        (floorScaled (4 * 1200 + 5 * 32 - 3) (72 * 1200 * 300)) 0 16,
       weightedTripleChunk 1200 300 32 (72 * 1200 * 300)
        (floorScaled (4 * 1200 + 5 * 32 - 3) (72 * 1200 * 300)) 16 16,
       weightedTripleChunk 1200 300 32 (72 * 1200 * 300)
        (floorScaled (4 * 1200 + 5 * 32 - 3) (72 * 1200 * 300)) 32 16,
       weightedTripleChunk 1200 300 32 (72 * 1200 * 300)
        (floorScaled (4 * 1200 + 5 * 32 - 3) (72 * 1200 * 300)) 48 16,
       weightedTripleChunk 1200 300 32 (72 * 1200 * 300)
        (floorScaled (4 * 1200 + 5 * 32 - 3) (72 * 1200 * 300)) 64 16,
       weightedTripleChunk 1200 300 32 (72 * 1200 * 300)
        (floorScaled (4 * 1200 + 5 * 32 - 3) (72 * 1200 * 300)) 80 16,
       weightedTripleChunk 1200 300 32 (72 * 1200 * 300)
        (floorScaled (4 * 1200 + 5 * 32 - 3) (72 * 1200 * 300)) 96 16,
       weightedTripleChunk 1200 300 32 (72 * 1200 * 300)
        (floorScaled (4 * 1200 + 5 * 32 - 3) (72 * 1200 * 300)) 112 16,
       weightedTripleChunk 1200 300 32 (72 * 1200 * 300)
        (floorScaled (4 * 1200 + 5 * 32 - 3) (72 * 1200 * 300)) 128 16,
       weightedTripleChunk 1200 300 32 (72 * 1200 * 300)
        (floorScaled (4 * 1200 + 5 * 32 - 3) (72 * 1200 * 300)) 144 16,
       weightedTripleChunk 1200 300 32 (72 * 1200 * 300)
        (floorScaled (4 * 1200 + 5 * 32 - 3) (72 * 1200 * 300)) 160 16,
       weightedTripleChunk 1200 300 32 (72 * 1200 * 300)
        (floorScaled (4 * 1200 + 5 * 32 - 3) (72 * 1200 * 300)) 176 16,
       weightedTripleChunk 1200 300 32 (72 * 1200 * 300)
        (floorScaled (4 * 1200 + 5 * 32 - 3) (72 * 1200 * 300)) 192 16,
       weightedTripleChunk 1200 300 32 (72 * 1200 * 300)
        (floorScaled (4 * 1200 + 5 * 32 - 3) (72 * 1200 * 300)) 208 16,
       weightedTripleChunk 1200 300 32 (72 * 1200 * 300)
        (floorScaled (4 * 1200 + 5 * 32 - 3) (72 * 1200 * 300)) 224 16,
       weightedTripleChunk 1200 300 32 (72 * 1200 * 300)
        (floorScaled (4 * 1200 + 5 * 32 - 3) (72 * 1200 * 300)) 240 16,
       weightedTripleChunk 1200 300 32 (72 * 1200 * 300)
        (floorScaled (4 * 1200 + 5 * 32 - 3) (72 * 1200 * 300)) 256 16,
       weightedTripleChunk 1200 300 32 (72 * 1200 * 300)
        (floorScaled (4 * 1200 + 5 * 32 - 3) (72 * 1200 * 300)) 272 16,
       weightedTripleChunk 1200 300 32 (72 * 1200 * 300)
        (floorScaled (4 * 1200 + 5 * 32 - 3) (72 * 1200 * 300)) 288 11] := rfl

theorem cell32_triple_eq :
    weightedTripleLower 1200 300 32 (72 * 1200 * 300)
      (floorScaled (4 * 1200 + 5 * 32 - 3) (72 * 1200 * 300)) = 51421884943 := by
  rw [weightedTripleLower_eq_chunks 1200 300 32 (72 * 1200 * 300)
    (floorScaled (4 * 1200 + 5 * 32 - 3) (72 * 1200 * 300)) cell32WtlLens (by decide)]
  rw [cell32_wtl_chunkList]
  simp only [
    List.sum_cons,
    List.sum_nil,
    Nat.add_zero,
    cell32_wtl_chunk_00,
    cell32_wtl_chunk_01,
    cell32_wtl_chunk_02,
    cell32_wtl_chunk_03,
    cell32_wtl_chunk_04,
    cell32_wtl_chunk_05,
    cell32_wtl_chunk_06,
    cell32_wtl_chunk_07,
    cell32_wtl_chunk_08,
    cell32_wtl_chunk_09,
    cell32_wtl_chunk_10,
    cell32_wtl_chunk_11,
    cell32_wtl_chunk_12,
    cell32_wtl_chunk_13,
    cell32_wtl_chunk_14,
    cell32_wtl_chunk_15,
    cell32_wtl_chunk_16,
    cell32_wtl_chunk_17,
    cell32_wtl_chunk_18]
  all_goals decide +kernel

def cell32TailLens : List Nat := [8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8]

theorem cell32_tail_chunkList :
    chunkSums (recursiveTailRowLower (recursiveAlphaBounds 32 1200) 160) cell32TailLens 0 =
      [recursiveTailChunk (recursiveAlphaBounds 32 1200) 160 0 8,
       recursiveTailChunk (recursiveAlphaBounds 32 1200) 160 8 8,
       recursiveTailChunk (recursiveAlphaBounds 32 1200) 160 16 8,
       recursiveTailChunk (recursiveAlphaBounds 32 1200) 160 24 8,
       recursiveTailChunk (recursiveAlphaBounds 32 1200) 160 32 8,
       recursiveTailChunk (recursiveAlphaBounds 32 1200) 160 40 8,
       recursiveTailChunk (recursiveAlphaBounds 32 1200) 160 48 8,
       recursiveTailChunk (recursiveAlphaBounds 32 1200) 160 56 8,
       recursiveTailChunk (recursiveAlphaBounds 32 1200) 160 64 8,
       recursiveTailChunk (recursiveAlphaBounds 32 1200) 160 72 8,
       recursiveTailChunk (recursiveAlphaBounds 32 1200) 160 80 8,
       recursiveTailChunk (recursiveAlphaBounds 32 1200) 160 88 8,
       recursiveTailChunk (recursiveAlphaBounds 32 1200) 160 96 8,
       recursiveTailChunk (recursiveAlphaBounds 32 1200) 160 104 8,
       recursiveTailChunk (recursiveAlphaBounds 32 1200) 160 112 8,
       recursiveTailChunk (recursiveAlphaBounds 32 1200) 160 120 8,
       recursiveTailChunk (recursiveAlphaBounds 32 1200) 160 128 8,
       recursiveTailChunk (recursiveAlphaBounds 32 1200) 160 136 8,
       recursiveTailChunk (recursiveAlphaBounds 32 1200) 160 144 8,
       recursiveTailChunk (recursiveAlphaBounds 32 1200) 160 152 8] := rfl

theorem cell32_tail_eq :
    recursiveTailLower (recursiveAlphaBounds 32 1200) 160 = 70544550921 := by
  rw [recursiveTailLower_eq_chunks (recursiveAlphaBounds 32 1200) 160 cell32TailLens (by decide)]
  have hguard : 0 < (recursiveAlphaBounds 32 1200).gammaMin ∧
      (recursiveAlphaBounds 32 1200).tauMax < (recursiveAlphaBounds 32 1200).aMin := by
    decide
  rw [if_pos hguard]
  rw [cell32_tail_chunkList]
  simp only [
    List.sum_cons,
    List.sum_nil,
    Nat.add_zero,
    cell32_tail_chunk_00,
    cell32_tail_chunk_01,
    cell32_tail_chunk_02,
    cell32_tail_chunk_03,
    cell32_tail_chunk_04,
    cell32_tail_chunk_05,
    cell32_tail_chunk_06,
    cell32_tail_chunk_07,
    cell32_tail_chunk_08,
    cell32_tail_chunk_09,
    cell32_tail_chunk_10,
    cell32_tail_chunk_11,
    cell32_tail_chunk_12,
    cell32_tail_chunk_13,
    cell32_tail_chunk_14,
    cell32_tail_chunk_15,
    cell32_tail_chunk_16,
    cell32_tail_chunk_17,
    cell32_tail_chunk_18,
    cell32_tail_chunk_19]
  all_goals decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cell32_recursiveCellData :
    Landau.recursiveCellData 1200 300 160 32 = ⟨753102359025, 70544550921, 60106469955⟩ := by
  dsimp only [Landau.recursiveCellData]
  have hcut : ¬(122 * 12 * 1200 ≤ 100 * (14 * 1200 + 32) ∨ 1200 ≤ 32 + 1) := by decide
  have hwidth : ¬(4 * 1200 + 5 * 32 - 3 = 0) := by decide
  rw [if_neg hcut, if_neg hwidth]
  rw [cell32_triple_eq, cell32_tail_eq] <;> decide +kernel



private theorem oneCellRange (start : ℕ) :
    recursiveCertificateDataRange 1200 300 160 start 1 =
      (let cell := recursiveCellData 1200 300 160 start
       { savingSum := 0 + cell.saving
         tailSum := 0 + cell.tail
         a3Sum := 0 + cell.a3
         positive := 0 + if 0 < cell.saving then 1 else 0 }) := rfl

theorem cell32_certificateDataRange : recursiveCertificateDataRange 1200 300 160 32 1 = ⟨753102359025, 70544550921, 60106469955, 1⟩ := by
  rw [oneCellRange, cell32_recursiveCellData] <;> decide +kernel

end Landau.Cell32Replay

namespace Landau.Cell33Replay

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cell33_wtl_chunk_00 :
    weightedTripleChunk 1200 300 33 (72 * 1200 * 300)
        (floorScaled (4 * 1200 + 5 * 33 - 3) (72 * 1200 * 300)) 0 16 = 18601290 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cell33_wtl_chunk_01 :
    weightedTripleChunk 1200 300 33 (72 * 1200 * 300)
        (floorScaled (4 * 1200 + 5 * 33 - 3) (72 * 1200 * 300)) 16 16 = 123687615 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cell33_wtl_chunk_02 :
    weightedTripleChunk 1200 300 33 (72 * 1200 * 300)
        (floorScaled (4 * 1200 + 5 * 33 - 3) (72 * 1200 * 300)) 32 16 = 316302270 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cell33_wtl_chunk_03 :
    weightedTripleChunk 1200 300 33 (72 * 1200 * 300)
        (floorScaled (4 * 1200 + 5 * 33 - 3) (72 * 1200 * 300)) 48 16 = 580201604 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cell33_wtl_chunk_04 :
    weightedTripleChunk 1200 300 33 (72 * 1200 * 300)
        (floorScaled (4 * 1200 + 5 * 33 - 3) (72 * 1200 * 300)) 64 16 = 901822990 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cell33_wtl_chunk_05 :
    weightedTripleChunk 1200 300 33 (72 * 1200 * 300)
        (floorScaled (4 * 1200 + 5 * 33 - 3) (72 * 1200 * 300)) 80 16 = 1269822324 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cell33_wtl_chunk_06 :
    weightedTripleChunk 1200 300 33 (72 * 1200 * 300)
        (floorScaled (4 * 1200 + 5 * 33 - 3) (72 * 1200 * 300)) 96 16 = 1674697555 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cell33_wtl_chunk_07 :
    weightedTripleChunk 1200 300 33 (72 * 1200 * 300)
        (floorScaled (4 * 1200 + 5 * 33 - 3) (72 * 1200 * 300)) 112 16 = 2108480811 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cell33_wtl_chunk_08 :
    weightedTripleChunk 1200 300 33 (72 * 1200 * 300)
        (floorScaled (4 * 1200 + 5 * 33 - 3) (72 * 1200 * 300)) 128 16 = 2564485683 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cell33_wtl_chunk_09 :
    weightedTripleChunk 1200 300 33 (72 * 1200 * 300)
        (floorScaled (4 * 1200 + 5 * 33 - 3) (72 * 1200 * 300)) 144 16 = 3037088519 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cell33_wtl_chunk_10 :
    weightedTripleChunk 1200 300 33 (72 * 1200 * 300)
        (floorScaled (4 * 1200 + 5 * 33 - 3) (72 * 1200 * 300)) 160 16 = 3503131935 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cell33_wtl_chunk_11 :
    weightedTripleChunk 1200 300 33 (72 * 1200 * 300)
        (floorScaled (4 * 1200 + 5 * 33 - 3) (72 * 1200 * 300)) 176 16 = 3906077554 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cell33_wtl_chunk_12 :
    weightedTripleChunk 1200 300 33 (72 * 1200 * 300)
        (floorScaled (4 * 1200 + 5 * 33 - 3) (72 * 1200 * 300)) 192 16 = 4239778837 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cell33_wtl_chunk_13 :
    weightedTripleChunk 1200 300 33 (72 * 1200 * 300)
        (floorScaled (4 * 1200 + 5 * 33 - 3) (72 * 1200 * 300)) 208 16 = 4508672646 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cell33_wtl_chunk_14 :
    weightedTripleChunk 1200 300 33 (72 * 1200 * 300)
        (floorScaled (4 * 1200 + 5 * 33 - 3) (72 * 1200 * 300)) 224 16 = 4716692899 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cell33_wtl_chunk_15 :
    weightedTripleChunk 1200 300 33 (72 * 1200 * 300)
        (floorScaled (4 * 1200 + 5 * 33 - 3) (72 * 1200 * 300)) 240 16 = 4867318429 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cell33_wtl_chunk_16 :
    weightedTripleChunk 1200 300 33 (72 * 1200 * 300)
        (floorScaled (4 * 1200 + 5 * 33 - 3) (72 * 1200 * 300)) 256 16 = 4963613876 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cell33_wtl_chunk_17 :
    weightedTripleChunk 1200 300 33 (72 * 1200 * 300)
        (floorScaled (4 * 1200 + 5 * 33 - 3) (72 * 1200 * 300)) 272 16 = 5008264375 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cell33_wtl_chunk_18 :
    weightedTripleChunk 1200 300 33 (72 * 1200 * 300)
        (floorScaled (4 * 1200 + 5 * 33 - 3) (72 * 1200 * 300)) 288 11 = 3443373523 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cell33_tail_chunk_00 :
    recursiveTailChunk (recursiveAlphaBounds 33 1200) 160 0 8 = 3895386426 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cell33_tail_chunk_01 :
    recursiveTailChunk (recursiveAlphaBounds 33 1200) 160 8 8 = 3869044656 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cell33_tail_chunk_02 :
    recursiveTailChunk (recursiveAlphaBounds 33 1200) 160 16 8 = 3840328439 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cell33_tail_chunk_03 :
    recursiveTailChunk (recursiveAlphaBounds 33 1200) 160 24 8 = 3813775365 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cell33_tail_chunk_04 :
    recursiveTailChunk (recursiveAlphaBounds 33 1200) 160 32 8 = 3784839473 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cell33_tail_chunk_05 :
    recursiveTailChunk (recursiveAlphaBounds 33 1200) 160 40 8 = 3755784008 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cell33_tail_chunk_06 :
    recursiveTailChunk (recursiveAlphaBounds 33 1200) 160 48 8 = 3728903315 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cell33_tail_chunk_07 :
    recursiveTailChunk (recursiveAlphaBounds 33 1200) 160 56 8 = 3701924967 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cell33_tail_chunk_08 :
    recursiveTailChunk (recursiveAlphaBounds 33 1200) 160 64 8 = 3674850097 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cell33_tail_chunk_09 :
    recursiveTailChunk (recursiveAlphaBounds 33 1200) 160 72 8 = 3645344785 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cell33_tail_chunk_10 :
    recursiveTailChunk (recursiveAlphaBounds 33 1200) 160 80 8 = 3618048414 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cell33_tail_chunk_11 :
    recursiveTailChunk (recursiveAlphaBounds 33 1200) 160 88 8 = 3590655779 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cell33_tail_chunk_12 :
    recursiveTailChunk (recursiveAlphaBounds 33 1200) 160 96 8 = 3563159766 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cell33_tail_chunk_13 :
    recursiveTailChunk (recursiveAlphaBounds 33 1200) 160 104 8 = 3535571166 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cell33_tail_chunk_14 :
    recursiveTailChunk (recursiveAlphaBounds 33 1200) 160 112 8 = 3507862452 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cell33_tail_chunk_15 :
    recursiveTailChunk (recursiveAlphaBounds 33 1200) 160 120 8 = 3477664897 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cell33_tail_chunk_16 :
    recursiveTailChunk (recursiveAlphaBounds 33 1200) 160 128 8 = 3452122468 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cell33_tail_chunk_17 :
    recursiveTailChunk (recursiveAlphaBounds 33 1200) 160 136 8 = 3424109806 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cell33_tail_chunk_18 :
    recursiveTailChunk (recursiveAlphaBounds 33 1200) 160 144 8 = 3382177641 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cell33_tail_chunk_19 :
    recursiveTailChunk (recursiveAlphaBounds 33 1200) 160 152 8 = 3351916719 := by
  decide +kernel

/-!
Generated by `CellEntry/gen_cell1_leaves.py`; do not edit.

Rows of `weightedTripleLower 1200 300 33`: 19 blocks.
Outer steps of `recursiveTailLower`: 20 blocks.
-/

def cell33WtlLens : List Nat := [16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 11]

theorem cell33_wtl_chunkList :
    chunkSums (fun index => weightedTripleRowTerm 1200 300 33 (72 * 1200 * 300)
        (floorScaled (4 * 1200 + 5 * 33 - 3) (72 * 1200 * 300)) (index + 1))
      cell33WtlLens 0 =
      [weightedTripleChunk 1200 300 33 (72 * 1200 * 300)
        (floorScaled (4 * 1200 + 5 * 33 - 3) (72 * 1200 * 300)) 0 16,
       weightedTripleChunk 1200 300 33 (72 * 1200 * 300)
        (floorScaled (4 * 1200 + 5 * 33 - 3) (72 * 1200 * 300)) 16 16,
       weightedTripleChunk 1200 300 33 (72 * 1200 * 300)
        (floorScaled (4 * 1200 + 5 * 33 - 3) (72 * 1200 * 300)) 32 16,
       weightedTripleChunk 1200 300 33 (72 * 1200 * 300)
        (floorScaled (4 * 1200 + 5 * 33 - 3) (72 * 1200 * 300)) 48 16,
       weightedTripleChunk 1200 300 33 (72 * 1200 * 300)
        (floorScaled (4 * 1200 + 5 * 33 - 3) (72 * 1200 * 300)) 64 16,
       weightedTripleChunk 1200 300 33 (72 * 1200 * 300)
        (floorScaled (4 * 1200 + 5 * 33 - 3) (72 * 1200 * 300)) 80 16,
       weightedTripleChunk 1200 300 33 (72 * 1200 * 300)
        (floorScaled (4 * 1200 + 5 * 33 - 3) (72 * 1200 * 300)) 96 16,
       weightedTripleChunk 1200 300 33 (72 * 1200 * 300)
        (floorScaled (4 * 1200 + 5 * 33 - 3) (72 * 1200 * 300)) 112 16,
       weightedTripleChunk 1200 300 33 (72 * 1200 * 300)
        (floorScaled (4 * 1200 + 5 * 33 - 3) (72 * 1200 * 300)) 128 16,
       weightedTripleChunk 1200 300 33 (72 * 1200 * 300)
        (floorScaled (4 * 1200 + 5 * 33 - 3) (72 * 1200 * 300)) 144 16,
       weightedTripleChunk 1200 300 33 (72 * 1200 * 300)
        (floorScaled (4 * 1200 + 5 * 33 - 3) (72 * 1200 * 300)) 160 16,
       weightedTripleChunk 1200 300 33 (72 * 1200 * 300)
        (floorScaled (4 * 1200 + 5 * 33 - 3) (72 * 1200 * 300)) 176 16,
       weightedTripleChunk 1200 300 33 (72 * 1200 * 300)
        (floorScaled (4 * 1200 + 5 * 33 - 3) (72 * 1200 * 300)) 192 16,
       weightedTripleChunk 1200 300 33 (72 * 1200 * 300)
        (floorScaled (4 * 1200 + 5 * 33 - 3) (72 * 1200 * 300)) 208 16,
       weightedTripleChunk 1200 300 33 (72 * 1200 * 300)
        (floorScaled (4 * 1200 + 5 * 33 - 3) (72 * 1200 * 300)) 224 16,
       weightedTripleChunk 1200 300 33 (72 * 1200 * 300)
        (floorScaled (4 * 1200 + 5 * 33 - 3) (72 * 1200 * 300)) 240 16,
       weightedTripleChunk 1200 300 33 (72 * 1200 * 300)
        (floorScaled (4 * 1200 + 5 * 33 - 3) (72 * 1200 * 300)) 256 16,
       weightedTripleChunk 1200 300 33 (72 * 1200 * 300)
        (floorScaled (4 * 1200 + 5 * 33 - 3) (72 * 1200 * 300)) 272 16,
       weightedTripleChunk 1200 300 33 (72 * 1200 * 300)
        (floorScaled (4 * 1200 + 5 * 33 - 3) (72 * 1200 * 300)) 288 11] := rfl

theorem cell33_triple_eq :
    weightedTripleLower 1200 300 33 (72 * 1200 * 300)
      (floorScaled (4 * 1200 + 5 * 33 - 3) (72 * 1200 * 300)) = 51752114735 := by
  rw [weightedTripleLower_eq_chunks 1200 300 33 (72 * 1200 * 300)
    (floorScaled (4 * 1200 + 5 * 33 - 3) (72 * 1200 * 300)) cell33WtlLens (by decide)]
  rw [cell33_wtl_chunkList]
  simp only [
    List.sum_cons,
    List.sum_nil,
    Nat.add_zero,
    cell33_wtl_chunk_00,
    cell33_wtl_chunk_01,
    cell33_wtl_chunk_02,
    cell33_wtl_chunk_03,
    cell33_wtl_chunk_04,
    cell33_wtl_chunk_05,
    cell33_wtl_chunk_06,
    cell33_wtl_chunk_07,
    cell33_wtl_chunk_08,
    cell33_wtl_chunk_09,
    cell33_wtl_chunk_10,
    cell33_wtl_chunk_11,
    cell33_wtl_chunk_12,
    cell33_wtl_chunk_13,
    cell33_wtl_chunk_14,
    cell33_wtl_chunk_15,
    cell33_wtl_chunk_16,
    cell33_wtl_chunk_17,
    cell33_wtl_chunk_18]
  all_goals decide +kernel

def cell33TailLens : List Nat := [8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8]

theorem cell33_tail_chunkList :
    chunkSums (recursiveTailRowLower (recursiveAlphaBounds 33 1200) 160) cell33TailLens 0 =
      [recursiveTailChunk (recursiveAlphaBounds 33 1200) 160 0 8,
       recursiveTailChunk (recursiveAlphaBounds 33 1200) 160 8 8,
       recursiveTailChunk (recursiveAlphaBounds 33 1200) 160 16 8,
       recursiveTailChunk (recursiveAlphaBounds 33 1200) 160 24 8,
       recursiveTailChunk (recursiveAlphaBounds 33 1200) 160 32 8,
       recursiveTailChunk (recursiveAlphaBounds 33 1200) 160 40 8,
       recursiveTailChunk (recursiveAlphaBounds 33 1200) 160 48 8,
       recursiveTailChunk (recursiveAlphaBounds 33 1200) 160 56 8,
       recursiveTailChunk (recursiveAlphaBounds 33 1200) 160 64 8,
       recursiveTailChunk (recursiveAlphaBounds 33 1200) 160 72 8,
       recursiveTailChunk (recursiveAlphaBounds 33 1200) 160 80 8,
       recursiveTailChunk (recursiveAlphaBounds 33 1200) 160 88 8,
       recursiveTailChunk (recursiveAlphaBounds 33 1200) 160 96 8,
       recursiveTailChunk (recursiveAlphaBounds 33 1200) 160 104 8,
       recursiveTailChunk (recursiveAlphaBounds 33 1200) 160 112 8,
       recursiveTailChunk (recursiveAlphaBounds 33 1200) 160 120 8,
       recursiveTailChunk (recursiveAlphaBounds 33 1200) 160 128 8,
       recursiveTailChunk (recursiveAlphaBounds 33 1200) 160 136 8,
       recursiveTailChunk (recursiveAlphaBounds 33 1200) 160 144 8,
       recursiveTailChunk (recursiveAlphaBounds 33 1200) 160 152 8] := rfl

theorem cell33_tail_eq :
    recursiveTailLower (recursiveAlphaBounds 33 1200) 160 = 72613470639 := by
  rw [recursiveTailLower_eq_chunks (recursiveAlphaBounds 33 1200) 160 cell33TailLens (by decide)]
  have hguard : 0 < (recursiveAlphaBounds 33 1200).gammaMin ∧
      (recursiveAlphaBounds 33 1200).tauMax < (recursiveAlphaBounds 33 1200).aMin := by
    decide
  rw [if_pos hguard]
  rw [cell33_tail_chunkList]
  simp only [
    List.sum_cons,
    List.sum_nil,
    Nat.add_zero,
    cell33_tail_chunk_00,
    cell33_tail_chunk_01,
    cell33_tail_chunk_02,
    cell33_tail_chunk_03,
    cell33_tail_chunk_04,
    cell33_tail_chunk_05,
    cell33_tail_chunk_06,
    cell33_tail_chunk_07,
    cell33_tail_chunk_08,
    cell33_tail_chunk_09,
    cell33_tail_chunk_10,
    cell33_tail_chunk_11,
    cell33_tail_chunk_12,
    cell33_tail_chunk_13,
    cell33_tail_chunk_14,
    cell33_tail_chunk_15,
    cell33_tail_chunk_16,
    cell33_tail_chunk_17,
    cell33_tail_chunk_18,
    cell33_tail_chunk_19]
  all_goals decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cell33_recursiveCellData :
    Landau.recursiveCellData 1200 300 160 33 = ⟨754351616917, 72613470639, 60496065787⟩ := by
  dsimp only [Landau.recursiveCellData]
  have hcut : ¬(122 * 12 * 1200 ≤ 100 * (14 * 1200 + 33) ∨ 1200 ≤ 33 + 1) := by decide
  have hwidth : ¬(4 * 1200 + 5 * 33 - 3 = 0) := by decide
  rw [if_neg hcut, if_neg hwidth]
  rw [cell33_triple_eq, cell33_tail_eq] <;> decide +kernel



private theorem oneCellRange (start : ℕ) :
    recursiveCertificateDataRange 1200 300 160 start 1 =
      (let cell := recursiveCellData 1200 300 160 start
       { savingSum := 0 + cell.saving
         tailSum := 0 + cell.tail
         a3Sum := 0 + cell.a3
         positive := 0 + if 0 < cell.saving then 1 else 0 }) := rfl

theorem cell33_certificateDataRange : recursiveCertificateDataRange 1200 300 160 33 1 = ⟨754351616917, 72613470639, 60496065787, 1⟩ := by
  rw [oneCellRange, cell33_recursiveCellData] <;> decide +kernel

end Landau.Cell33Replay
