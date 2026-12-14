import Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCell1.ChunkReduction

/-
SPDX-License-Identifier: Apache-2.0
Kernel replay of the canonical Landau grid.
https://github.com/CGandGameEngineLearner/landau-fourth-problem-1.323/blob/42cd8945093d9c82379dc9193b2e5fb6c8758c78/lean/Landau/HarmanRecursiveCertificate.lean
-/

namespace Landau.Cell10Replay

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cell10_wtl_chunk_00 :
    weightedTripleChunk 1200 300 10 (72 * 1200 * 300)
        (floorScaled (4 * 1200 + 5 * 10 - 3) (72 * 1200 * 300)) 0 16 = 16071255 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cell10_wtl_chunk_01 :
    weightedTripleChunk 1200 300 10 (72 * 1200 * 300)
        (floorScaled (4 * 1200 + 5 * 10 - 3) (72 * 1200 * 300)) 16 16 = 107102644 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cell10_wtl_chunk_02 :
    weightedTripleChunk 1200 300 10 (72 * 1200 * 300)
        (floorScaled (4 * 1200 + 5 * 10 - 3) (72 * 1200 * 300)) 32 16 = 274545211 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cell10_wtl_chunk_03 :
    weightedTripleChunk 1200 300 10 (72 * 1200 * 300)
        (floorScaled (4 * 1200 + 5 * 10 - 3) (72 * 1200 * 300)) 48 16 = 504781733 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cell10_wtl_chunk_04 :
    weightedTripleChunk 1200 300 10 (72 * 1200 * 300)
        (floorScaled (4 * 1200 + 5 * 10 - 3) (72 * 1200 * 300)) 64 16 = 786358133 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cell10_wtl_chunk_05 :
    weightedTripleChunk 1200 300 10 (72 * 1200 * 300)
        (floorScaled (4 * 1200 + 5 * 10 - 3) (72 * 1200 * 300)) 80 16 = 1109623924 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cell10_wtl_chunk_06 :
    weightedTripleChunk 1200 300 10 (72 * 1200 * 300)
        (floorScaled (4 * 1200 + 5 * 10 - 3) (72 * 1200 * 300)) 96 16 = 1466437100 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cell10_wtl_chunk_07 :
    weightedTripleChunk 1200 300 10 (72 * 1200 * 300)
        (floorScaled (4 * 1200 + 5 * 10 - 3) (72 * 1200 * 300)) 112 16 = 1849920977 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cell10_wtl_chunk_08 :
    weightedTripleChunk 1200 300 10 (72 * 1200 * 300)
        (floorScaled (4 * 1200 + 5 * 10 - 3) (72 * 1200 * 300)) 128 16 = 2254263086 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cell10_wtl_chunk_09 :
    weightedTripleChunk 1200 300 10 (72 * 1200 * 300)
        (floorScaled (4 * 1200 + 5 * 10 - 3) (72 * 1200 * 300)) 144 16 = 2673081817 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cell10_wtl_chunk_10 :
    weightedTripleChunk 1200 300 10 (72 * 1200 * 300)
        (floorScaled (4 * 1200 + 5 * 10 - 3) (72 * 1200 * 300)) 160 16 = 3066024188 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cell10_wtl_chunk_11 :
    weightedTripleChunk 1200 300 10 (72 * 1200 * 300)
        (floorScaled (4 * 1200 + 5 * 10 - 3) (72 * 1200 * 300)) 176 16 = 3396054795 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cell10_wtl_chunk_12 :
    weightedTripleChunk 1200 300 10 (72 * 1200 * 300)
        (floorScaled (4 * 1200 + 5 * 10 - 3) (72 * 1200 * 300)) 192 16 = 3665422988 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cell10_wtl_chunk_13 :
    weightedTripleChunk 1200 300 10 (72 * 1200 * 300)
        (floorScaled (4 * 1200 + 5 * 10 - 3) (72 * 1200 * 300)) 208 16 = 3877830885 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cell10_wtl_chunk_14 :
    weightedTripleChunk 1200 300 10 (72 * 1200 * 300)
        (floorScaled (4 * 1200 + 5 * 10 - 3) (72 * 1200 * 300)) 224 16 = 4036565469 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cell10_wtl_chunk_15 :
    weightedTripleChunk 1200 300 10 (72 * 1200 * 300)
        (floorScaled (4 * 1200 + 5 * 10 - 3) (72 * 1200 * 300)) 240 16 = 4144536353 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cell10_wtl_chunk_16 :
    weightedTripleChunk 1200 300 10 (72 * 1200 * 300)
        (floorScaled (4 * 1200 + 5 * 10 - 3) (72 * 1200 * 300)) 256 16 = 4204308065 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cell10_wtl_chunk_17 :
    weightedTripleChunk 1200 300 10 (72 * 1200 * 300)
        (floorScaled (4 * 1200 + 5 * 10 - 3) (72 * 1200 * 300)) 272 16 = 4218127500 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cell10_wtl_chunk_18 :
    weightedTripleChunk 1200 300 10 (72 * 1200 * 300)
        (floorScaled (4 * 1200 + 5 * 10 - 3) (72 * 1200 * 300)) 288 11 = 2885043435 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cell10_tail_chunk_00 :
    recursiveTailChunk (recursiveAlphaBounds 10 1200) 160 0 8 = 1168526149 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cell10_tail_chunk_01 :
    recursiveTailChunk (recursiveAlphaBounds 10 1200) 160 8 8 = 1167566378 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cell10_tail_chunk_02 :
    recursiveTailChunk (recursiveAlphaBounds 10 1200) 160 16 8 = 1164602662 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cell10_tail_chunk_03 :
    recursiveTailChunk (recursiveAlphaBounds 10 1200) 160 24 8 = 1160296528 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cell10_tail_chunk_04 :
    recursiveTailChunk (recursiveAlphaBounds 10 1200) 160 32 8 = 1159337286 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cell10_tail_chunk_05 :
    recursiveTailChunk (recursiveAlphaBounds 10 1200) 160 40 8 = 1158378664 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cell10_tail_chunk_06 :
    recursiveTailChunk (recursiveAlphaBounds 10 1200) 160 48 8 = 1152039025 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cell10_tail_chunk_07 :
    recursiveTailChunk (recursiveAlphaBounds 10 1200) 160 56 8 = 1151074126 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cell10_tail_chunk_08 :
    recursiveTailChunk (recursiveAlphaBounds 10 1200) 160 64 8 = 1150108572 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cell10_tail_chunk_09 :
    recursiveTailChunk (recursiveAlphaBounds 10 1200) 160 72 8 = 1146444781 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cell10_tail_chunk_10 :
    recursiveTailChunk (recursiveAlphaBounds 10 1200) 160 80 8 = 1142777357 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cell10_tail_chunk_11 :
    recursiveTailChunk (recursiveAlphaBounds 10 1200) 160 88 8 = 1141811134 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cell10_tail_chunk_12 :
    recursiveTailChunk (recursiveAlphaBounds 10 1200) 160 96 8 = 1140167229 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cell10_tail_chunk_13 :
    recursiveTailChunk (recursiveAlphaBounds 10 1200) 160 104 8 = 1134451266 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cell10_tail_chunk_14 :
    recursiveTailChunk (recursiveAlphaBounds 10 1200) 160 112 8 = 1130619763 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cell10_tail_chunk_15 :
    recursiveTailChunk (recursiveAlphaBounds 10 1200) 160 120 8 = 1127928000 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cell10_tail_chunk_16 :
    recursiveTailChunk (recursiveAlphaBounds 10 1200) 160 128 8 = 1123545345 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cell10_tail_chunk_17 :
    recursiveTailChunk (recursiveAlphaBounds 10 1200) 160 136 8 = 1120521490 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cell10_tail_chunk_18 :
    recursiveTailChunk (recursiveAlphaBounds 10 1200) 160 144 8 = 1119541400 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cell10_tail_chunk_19 :
    recursiveTailChunk (recursiveAlphaBounds 10 1200) 160 152 8 = 1117877671 := by
  decide +kernel

/-!
Generated by `CellEntry/gen_cell1_leaves.py`; do not edit.

Rows of `weightedTripleLower 1200 300 10`: 19 blocks.
Outer steps of `recursiveTailLower`: 20 blocks.
-/

def cell10WtlLens : List Nat := [16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 11]

theorem cell10_wtl_chunkList :
    chunkSums (fun index => weightedTripleRowTerm 1200 300 10 (72 * 1200 * 300)
        (floorScaled (4 * 1200 + 5 * 10 - 3) (72 * 1200 * 300)) (index + 1))
      cell10WtlLens 0 =
      [weightedTripleChunk 1200 300 10 (72 * 1200 * 300)
        (floorScaled (4 * 1200 + 5 * 10 - 3) (72 * 1200 * 300)) 0 16,
       weightedTripleChunk 1200 300 10 (72 * 1200 * 300)
        (floorScaled (4 * 1200 + 5 * 10 - 3) (72 * 1200 * 300)) 16 16,
       weightedTripleChunk 1200 300 10 (72 * 1200 * 300)
        (floorScaled (4 * 1200 + 5 * 10 - 3) (72 * 1200 * 300)) 32 16,
       weightedTripleChunk 1200 300 10 (72 * 1200 * 300)
        (floorScaled (4 * 1200 + 5 * 10 - 3) (72 * 1200 * 300)) 48 16,
       weightedTripleChunk 1200 300 10 (72 * 1200 * 300)
        (floorScaled (4 * 1200 + 5 * 10 - 3) (72 * 1200 * 300)) 64 16,
       weightedTripleChunk 1200 300 10 (72 * 1200 * 300)
        (floorScaled (4 * 1200 + 5 * 10 - 3) (72 * 1200 * 300)) 80 16,
       weightedTripleChunk 1200 300 10 (72 * 1200 * 300)
        (floorScaled (4 * 1200 + 5 * 10 - 3) (72 * 1200 * 300)) 96 16,
       weightedTripleChunk 1200 300 10 (72 * 1200 * 300)
        (floorScaled (4 * 1200 + 5 * 10 - 3) (72 * 1200 * 300)) 112 16,
       weightedTripleChunk 1200 300 10 (72 * 1200 * 300)
        (floorScaled (4 * 1200 + 5 * 10 - 3) (72 * 1200 * 300)) 128 16,
       weightedTripleChunk 1200 300 10 (72 * 1200 * 300)
        (floorScaled (4 * 1200 + 5 * 10 - 3) (72 * 1200 * 300)) 144 16,
       weightedTripleChunk 1200 300 10 (72 * 1200 * 300)
        (floorScaled (4 * 1200 + 5 * 10 - 3) (72 * 1200 * 300)) 160 16,
       weightedTripleChunk 1200 300 10 (72 * 1200 * 300)
        (floorScaled (4 * 1200 + 5 * 10 - 3) (72 * 1200 * 300)) 176 16,
       weightedTripleChunk 1200 300 10 (72 * 1200 * 300)
        (floorScaled (4 * 1200 + 5 * 10 - 3) (72 * 1200 * 300)) 192 16,
       weightedTripleChunk 1200 300 10 (72 * 1200 * 300)
        (floorScaled (4 * 1200 + 5 * 10 - 3) (72 * 1200 * 300)) 208 16,
       weightedTripleChunk 1200 300 10 (72 * 1200 * 300)
        (floorScaled (4 * 1200 + 5 * 10 - 3) (72 * 1200 * 300)) 224 16,
       weightedTripleChunk 1200 300 10 (72 * 1200 * 300)
        (floorScaled (4 * 1200 + 5 * 10 - 3) (72 * 1200 * 300)) 240 16,
       weightedTripleChunk 1200 300 10 (72 * 1200 * 300)
        (floorScaled (4 * 1200 + 5 * 10 - 3) (72 * 1200 * 300)) 256 16,
       weightedTripleChunk 1200 300 10 (72 * 1200 * 300)
        (floorScaled (4 * 1200 + 5 * 10 - 3) (72 * 1200 * 300)) 272 16,
       weightedTripleChunk 1200 300 10 (72 * 1200 * 300)
        (floorScaled (4 * 1200 + 5 * 10 - 3) (72 * 1200 * 300)) 288 11] := rfl

theorem cell10_triple_eq :
    weightedTripleLower 1200 300 10 (72 * 1200 * 300)
      (floorScaled (4 * 1200 + 5 * 10 - 3) (72 * 1200 * 300)) = 44536099558 := by
  rw [weightedTripleLower_eq_chunks 1200 300 10 (72 * 1200 * 300)
    (floorScaled (4 * 1200 + 5 * 10 - 3) (72 * 1200 * 300)) cell10WtlLens (by decide)]
  rw [cell10_wtl_chunkList]
  simp only [
    List.sum_cons,
    List.sum_nil,
    Nat.add_zero,
    cell10_wtl_chunk_00,
    cell10_wtl_chunk_01,
    cell10_wtl_chunk_02,
    cell10_wtl_chunk_03,
    cell10_wtl_chunk_04,
    cell10_wtl_chunk_05,
    cell10_wtl_chunk_06,
    cell10_wtl_chunk_07,
    cell10_wtl_chunk_08,
    cell10_wtl_chunk_09,
    cell10_wtl_chunk_10,
    cell10_wtl_chunk_11,
    cell10_wtl_chunk_12,
    cell10_wtl_chunk_13,
    cell10_wtl_chunk_14,
    cell10_wtl_chunk_15,
    cell10_wtl_chunk_16,
    cell10_wtl_chunk_17,
    cell10_wtl_chunk_18]
  all_goals decide +kernel

def cell10TailLens : List Nat := [8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8]

theorem cell10_tail_chunkList :
    chunkSums (recursiveTailRowLower (recursiveAlphaBounds 10 1200) 160) cell10TailLens 0 =
      [recursiveTailChunk (recursiveAlphaBounds 10 1200) 160 0 8,
       recursiveTailChunk (recursiveAlphaBounds 10 1200) 160 8 8,
       recursiveTailChunk (recursiveAlphaBounds 10 1200) 160 16 8,
       recursiveTailChunk (recursiveAlphaBounds 10 1200) 160 24 8,
       recursiveTailChunk (recursiveAlphaBounds 10 1200) 160 32 8,
       recursiveTailChunk (recursiveAlphaBounds 10 1200) 160 40 8,
       recursiveTailChunk (recursiveAlphaBounds 10 1200) 160 48 8,
       recursiveTailChunk (recursiveAlphaBounds 10 1200) 160 56 8,
       recursiveTailChunk (recursiveAlphaBounds 10 1200) 160 64 8,
       recursiveTailChunk (recursiveAlphaBounds 10 1200) 160 72 8,
       recursiveTailChunk (recursiveAlphaBounds 10 1200) 160 80 8,
       recursiveTailChunk (recursiveAlphaBounds 10 1200) 160 88 8,
       recursiveTailChunk (recursiveAlphaBounds 10 1200) 160 96 8,
       recursiveTailChunk (recursiveAlphaBounds 10 1200) 160 104 8,
       recursiveTailChunk (recursiveAlphaBounds 10 1200) 160 112 8,
       recursiveTailChunk (recursiveAlphaBounds 10 1200) 160 120 8,
       recursiveTailChunk (recursiveAlphaBounds 10 1200) 160 128 8,
       recursiveTailChunk (recursiveAlphaBounds 10 1200) 160 136 8,
       recursiveTailChunk (recursiveAlphaBounds 10 1200) 160 144 8,
       recursiveTailChunk (recursiveAlphaBounds 10 1200) 160 152 8] := rfl

theorem cell10_tail_eq :
    recursiveTailLower (recursiveAlphaBounds 10 1200) 160 = 22877614826 := by
  rw [recursiveTailLower_eq_chunks (recursiveAlphaBounds 10 1200) 160 cell10TailLens (by decide)]
  have hguard : 0 < (recursiveAlphaBounds 10 1200).gammaMin ∧
      (recursiveAlphaBounds 10 1200).tauMax < (recursiveAlphaBounds 10 1200).aMin := by
    decide
  rw [if_pos hguard]
  rw [cell10_tail_chunkList]
  simp only [
    List.sum_cons,
    List.sum_nil,
    Nat.add_zero,
    cell10_tail_chunk_00,
    cell10_tail_chunk_01,
    cell10_tail_chunk_02,
    cell10_tail_chunk_03,
    cell10_tail_chunk_04,
    cell10_tail_chunk_05,
    cell10_tail_chunk_06,
    cell10_tail_chunk_07,
    cell10_tail_chunk_08,
    cell10_tail_chunk_09,
    cell10_tail_chunk_10,
    cell10_tail_chunk_11,
    cell10_tail_chunk_12,
    cell10_tail_chunk_13,
    cell10_tail_chunk_14,
    cell10_tail_chunk_15,
    cell10_tail_chunk_16,
    cell10_tail_chunk_17,
    cell10_tail_chunk_18,
    cell10_tail_chunk_19]
  all_goals decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cell10_recursiveCellData :
    Landau.recursiveCellData 1200 300 160 10 = ⟨723312726280, 22877614826, 51989710664⟩ := by
  dsimp only [Landau.recursiveCellData]
  have hcut : ¬(122 * 12 * 1200 ≤ 100 * (14 * 1200 + 10) ∨ 1200 ≤ 10 + 1) := by decide
  have hwidth : ¬(4 * 1200 + 5 * 10 - 3 = 0) := by decide
  rw [if_neg hcut, if_neg hwidth]
  rw [cell10_triple_eq, cell10_tail_eq] <;> decide +kernel



private theorem oneCellRange (start : ℕ) :
    recursiveCertificateDataRange 1200 300 160 start 1 =
      (let cell := recursiveCellData 1200 300 160 start
       { savingSum := 0 + cell.saving
         tailSum := 0 + cell.tail
         a3Sum := 0 + cell.a3
         positive := 0 + if 0 < cell.saving then 1 else 0 }) := rfl

theorem cell10_certificateDataRange : recursiveCertificateDataRange 1200 300 160 10 1 = ⟨723312726280, 22877614826, 51989710664, 1⟩ := by
  rw [oneCellRange, cell10_recursiveCellData] <;> decide +kernel

end Landau.Cell10Replay

namespace Landau.Cell11Replay

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cell11_wtl_chunk_00 :
    weightedTripleChunk 1200 300 11 (72 * 1200 * 300)
        (floorScaled (4 * 1200 + 5 * 11 - 3) (72 * 1200 * 300)) 0 16 = 16173731 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cell11_wtl_chunk_01 :
    weightedTripleChunk 1200 300 11 (72 * 1200 * 300)
        (floorScaled (4 * 1200 + 5 * 11 - 3) (72 * 1200 * 300)) 16 16 = 107775307 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cell11_wtl_chunk_02 :
    weightedTripleChunk 1200 300 11 (72 * 1200 * 300)
        (floorScaled (4 * 1200 + 5 * 11 - 3) (72 * 1200 * 300)) 32 16 = 276241277 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cell11_wtl_chunk_03 :
    weightedTripleChunk 1200 300 11 (72 * 1200 * 300)
        (floorScaled (4 * 1200 + 5 * 11 - 3) (72 * 1200 * 300)) 48 16 = 507849424 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cell11_wtl_chunk_04 :
    weightedTripleChunk 1200 300 11 (72 * 1200 * 300)
        (floorScaled (4 * 1200 + 5 * 11 - 3) (72 * 1200 * 300)) 64 16 = 791060993 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cell11_wtl_chunk_05 :
    weightedTripleChunk 1200 300 11 (72 * 1200 * 300)
        (floorScaled (4 * 1200 + 5 * 11 - 3) (72 * 1200 * 300)) 80 16 = 1116157184 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cell11_wtl_chunk_06 :
    weightedTripleChunk 1200 300 11 (72 * 1200 * 300)
        (floorScaled (4 * 1200 + 5 * 11 - 3) (72 * 1200 * 300)) 96 16 = 1474940881 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cell11_wtl_chunk_07 :
    weightedTripleChunk 1200 300 11 (72 * 1200 * 300)
        (floorScaled (4 * 1200 + 5 * 11 - 3) (72 * 1200 * 300)) 112 16 = 1860490973 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cell11_wtl_chunk_08 :
    weightedTripleChunk 1200 300 11 (72 * 1200 * 300)
        (floorScaled (4 * 1200 + 5 * 11 - 3) (72 * 1200 * 300)) 128 16 = 2266959248 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cell11_wtl_chunk_09 :
    weightedTripleChunk 1200 300 11 (72 * 1200 * 300)
        (floorScaled (4 * 1200 + 5 * 11 - 3) (72 * 1200 * 300)) 144 16 = 2688080717 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cell11_wtl_chunk_10 :
    weightedTripleChunk 1200 300 11 (72 * 1200 * 300)
        (floorScaled (4 * 1200 + 5 * 11 - 3) (72 * 1200 * 300)) 160 16 = 3084186934 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cell11_wtl_chunk_11 :
    weightedTripleChunk 1200 300 11 (72 * 1200 * 300)
        (floorScaled (4 * 1200 + 5 * 11 - 3) (72 * 1200 * 300)) 176 16 = 3417203828 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cell11_wtl_chunk_12 :
    weightedTripleChunk 1200 300 11 (72 * 1200 * 300)
        (floorScaled (4 * 1200 + 5 * 11 - 3) (72 * 1200 * 300)) 192 16 = 3689207259 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cell11_wtl_chunk_13 :
    weightedTripleChunk 1200 300 11 (72 * 1200 * 300)
        (floorScaled (4 * 1200 + 5 * 11 - 3) (72 * 1200 * 300)) 208 16 = 3903928836 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cell11_wtl_chunk_14 :
    weightedTripleChunk 1200 300 11 (72 * 1200 * 300)
        (floorScaled (4 * 1200 + 5 * 11 - 3) (72 * 1200 * 300)) 224 16 = 4064681542 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cell11_wtl_chunk_15 :
    weightedTripleChunk 1200 300 11 (72 * 1200 * 300)
        (floorScaled (4 * 1200 + 5 * 11 - 3) (72 * 1200 * 300)) 240 16 = 4174397882 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cell11_wtl_chunk_16 :
    weightedTripleChunk 1200 300 11 (72 * 1200 * 300)
        (floorScaled (4 * 1200 + 5 * 11 - 3) (72 * 1200 * 300)) 256 16 = 4235662520 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cell11_wtl_chunk_17 :
    weightedTripleChunk 1200 300 11 (72 * 1200 * 300)
        (floorScaled (4 * 1200 + 5 * 11 - 3) (72 * 1200 * 300)) 272 16 = 4250740016 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cell11_wtl_chunk_18 :
    weightedTripleChunk 1200 300 11 (72 * 1200 * 300)
        (floorScaled (4 * 1200 + 5 * 11 - 3) (72 * 1200 * 300)) 288 11 = 2908079712 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cell11_tail_chunk_00 :
    recursiveTailChunk (recursiveAlphaBounds 11 1200) 160 0 8 = 1286006803 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cell11_tail_chunk_01 :
    recursiveTailChunk (recursiveAlphaBounds 11 1200) 160 8 8 = 1284851676 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cell11_tail_chunk_02 :
    recursiveTailChunk (recursiveAlphaBounds 11 1200) 160 16 8 = 1280008490 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cell11_tail_chunk_03 :
    recursiveTailChunk (recursiveAlphaBounds 11 1200) 160 24 8 = 1276632708 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cell11_tail_chunk_04 :
    recursiveTailChunk (recursiveAlphaBounds 11 1200) 160 32 8 = 1275471504 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cell11_tail_chunk_05 :
    recursiveTailChunk (recursiveAlphaBounds 11 1200) 160 40 8 = 1271349141 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cell11_tail_chunk_06 :
    recursiveTailChunk (recursiveAlphaBounds 11 1200) 160 48 8 = 1267222565 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cell11_tail_chunk_07 :
    recursiveTailChunk (recursiveAlphaBounds 11 1200) 160 56 8 = 1266056980 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cell11_tail_chunk_08 :
    recursiveTailChunk (recursiveAlphaBounds 11 1200) 160 64 8 = 1262659890 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cell11_tail_chunk_09 :
    recursiveTailChunk (recursiveAlphaBounds 11 1200) 160 72 8 = 1257768840 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cell11_tail_chunk_10 :
    recursiveTailChunk (recursiveAlphaBounds 11 1200) 160 80 8 = 1256598857 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cell11_tail_chunk_11 :
    recursiveTailChunk (recursiveAlphaBounds 11 1200) 160 88 8 = 1253936049 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cell11_tail_chunk_12 :
    recursiveTailChunk (recursiveAlphaBounds 11 1200) 160 96 8 = 1248282472 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cell11_tail_chunk_13 :
    recursiveTailChunk (recursiveAlphaBounds 11 1200) 160 104 8 = 1247108085 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cell11_tail_chunk_14 :
    recursiveTailChunk (recursiveAlphaBounds 11 1200) 160 112 8 = 1244553902 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cell11_tail_chunk_15 :
    recursiveTailChunk (recursiveAlphaBounds 11 1200) 160 120 8 = 1233708890 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cell11_tail_chunk_16 :
    recursiveTailChunk (recursiveAlphaBounds 11 1200) 160 128 8 = 1232521914 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cell11_tail_chunk_17 :
    recursiveTailChunk (recursiveAlphaBounds 11 1200) 160 136 8 = 1231335642 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cell11_tail_chunk_18 :
    recursiveTailChunk (recursiveAlphaBounds 11 1200) 160 144 8 = 1224874506 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cell11_tail_chunk_19 :
    recursiveTailChunk (recursiveAlphaBounds 11 1200) 160 152 8 = 1222929714 := by
  decide +kernel

/-!
Generated by `CellEntry/gen_cell1_leaves.py`; do not edit.

Rows of `weightedTripleLower 1200 300 11`: 19 blocks.
Outer steps of `recursiveTailLower`: 20 blocks.
-/

def cell11WtlLens : List Nat := [16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 11]

theorem cell11_wtl_chunkList :
    chunkSums (fun index => weightedTripleRowTerm 1200 300 11 (72 * 1200 * 300)
        (floorScaled (4 * 1200 + 5 * 11 - 3) (72 * 1200 * 300)) (index + 1))
      cell11WtlLens 0 =
      [weightedTripleChunk 1200 300 11 (72 * 1200 * 300)
        (floorScaled (4 * 1200 + 5 * 11 - 3) (72 * 1200 * 300)) 0 16,
       weightedTripleChunk 1200 300 11 (72 * 1200 * 300)
        (floorScaled (4 * 1200 + 5 * 11 - 3) (72 * 1200 * 300)) 16 16,
       weightedTripleChunk 1200 300 11 (72 * 1200 * 300)
        (floorScaled (4 * 1200 + 5 * 11 - 3) (72 * 1200 * 300)) 32 16,
       weightedTripleChunk 1200 300 11 (72 * 1200 * 300)
        (floorScaled (4 * 1200 + 5 * 11 - 3) (72 * 1200 * 300)) 48 16,
       weightedTripleChunk 1200 300 11 (72 * 1200 * 300)
        (floorScaled (4 * 1200 + 5 * 11 - 3) (72 * 1200 * 300)) 64 16,
       weightedTripleChunk 1200 300 11 (72 * 1200 * 300)
        (floorScaled (4 * 1200 + 5 * 11 - 3) (72 * 1200 * 300)) 80 16,
       weightedTripleChunk 1200 300 11 (72 * 1200 * 300)
        (floorScaled (4 * 1200 + 5 * 11 - 3) (72 * 1200 * 300)) 96 16,
       weightedTripleChunk 1200 300 11 (72 * 1200 * 300)
        (floorScaled (4 * 1200 + 5 * 11 - 3) (72 * 1200 * 300)) 112 16,
       weightedTripleChunk 1200 300 11 (72 * 1200 * 300)
        (floorScaled (4 * 1200 + 5 * 11 - 3) (72 * 1200 * 300)) 128 16,
       weightedTripleChunk 1200 300 11 (72 * 1200 * 300)
        (floorScaled (4 * 1200 + 5 * 11 - 3) (72 * 1200 * 300)) 144 16,
       weightedTripleChunk 1200 300 11 (72 * 1200 * 300)
        (floorScaled (4 * 1200 + 5 * 11 - 3) (72 * 1200 * 300)) 160 16,
       weightedTripleChunk 1200 300 11 (72 * 1200 * 300)
        (floorScaled (4 * 1200 + 5 * 11 - 3) (72 * 1200 * 300)) 176 16,
       weightedTripleChunk 1200 300 11 (72 * 1200 * 300)
        (floorScaled (4 * 1200 + 5 * 11 - 3) (72 * 1200 * 300)) 192 16,
       weightedTripleChunk 1200 300 11 (72 * 1200 * 300)
        (floorScaled (4 * 1200 + 5 * 11 - 3) (72 * 1200 * 300)) 208 16,
       weightedTripleChunk 1200 300 11 (72 * 1200 * 300)
        (floorScaled (4 * 1200 + 5 * 11 - 3) (72 * 1200 * 300)) 224 16,
       weightedTripleChunk 1200 300 11 (72 * 1200 * 300)
        (floorScaled (4 * 1200 + 5 * 11 - 3) (72 * 1200 * 300)) 240 16,
       weightedTripleChunk 1200 300 11 (72 * 1200 * 300)
        (floorScaled (4 * 1200 + 5 * 11 - 3) (72 * 1200 * 300)) 256 16,
       weightedTripleChunk 1200 300 11 (72 * 1200 * 300)
        (floorScaled (4 * 1200 + 5 * 11 - 3) (72 * 1200 * 300)) 272 16,
       weightedTripleChunk 1200 300 11 (72 * 1200 * 300)
        (floorScaled (4 * 1200 + 5 * 11 - 3) (72 * 1200 * 300)) 288 11] := rfl

theorem cell11_triple_eq :
    weightedTripleLower 1200 300 11 (72 * 1200 * 300)
      (floorScaled (4 * 1200 + 5 * 11 - 3) (72 * 1200 * 300)) = 44833818264 := by
  rw [weightedTripleLower_eq_chunks 1200 300 11 (72 * 1200 * 300)
    (floorScaled (4 * 1200 + 5 * 11 - 3) (72 * 1200 * 300)) cell11WtlLens (by decide)]
  rw [cell11_wtl_chunkList]
  simp only [
    List.sum_cons,
    List.sum_nil,
    Nat.add_zero,
    cell11_wtl_chunk_00,
    cell11_wtl_chunk_01,
    cell11_wtl_chunk_02,
    cell11_wtl_chunk_03,
    cell11_wtl_chunk_04,
    cell11_wtl_chunk_05,
    cell11_wtl_chunk_06,
    cell11_wtl_chunk_07,
    cell11_wtl_chunk_08,
    cell11_wtl_chunk_09,
    cell11_wtl_chunk_10,
    cell11_wtl_chunk_11,
    cell11_wtl_chunk_12,
    cell11_wtl_chunk_13,
    cell11_wtl_chunk_14,
    cell11_wtl_chunk_15,
    cell11_wtl_chunk_16,
    cell11_wtl_chunk_17,
    cell11_wtl_chunk_18]
  all_goals decide +kernel

def cell11TailLens : List Nat := [8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8]

theorem cell11_tail_chunkList :
    chunkSums (recursiveTailRowLower (recursiveAlphaBounds 11 1200) 160) cell11TailLens 0 =
      [recursiveTailChunk (recursiveAlphaBounds 11 1200) 160 0 8,
       recursiveTailChunk (recursiveAlphaBounds 11 1200) 160 8 8,
       recursiveTailChunk (recursiveAlphaBounds 11 1200) 160 16 8,
       recursiveTailChunk (recursiveAlphaBounds 11 1200) 160 24 8,
       recursiveTailChunk (recursiveAlphaBounds 11 1200) 160 32 8,
       recursiveTailChunk (recursiveAlphaBounds 11 1200) 160 40 8,
       recursiveTailChunk (recursiveAlphaBounds 11 1200) 160 48 8,
       recursiveTailChunk (recursiveAlphaBounds 11 1200) 160 56 8,
       recursiveTailChunk (recursiveAlphaBounds 11 1200) 160 64 8,
       recursiveTailChunk (recursiveAlphaBounds 11 1200) 160 72 8,
       recursiveTailChunk (recursiveAlphaBounds 11 1200) 160 80 8,
       recursiveTailChunk (recursiveAlphaBounds 11 1200) 160 88 8,
       recursiveTailChunk (recursiveAlphaBounds 11 1200) 160 96 8,
       recursiveTailChunk (recursiveAlphaBounds 11 1200) 160 104 8,
       recursiveTailChunk (recursiveAlphaBounds 11 1200) 160 112 8,
       recursiveTailChunk (recursiveAlphaBounds 11 1200) 160 120 8,
       recursiveTailChunk (recursiveAlphaBounds 11 1200) 160 128 8,
       recursiveTailChunk (recursiveAlphaBounds 11 1200) 160 136 8,
       recursiveTailChunk (recursiveAlphaBounds 11 1200) 160 144 8,
       recursiveTailChunk (recursiveAlphaBounds 11 1200) 160 152 8] := rfl

theorem cell11_tail_eq :
    recursiveTailLower (recursiveAlphaBounds 11 1200) 160 = 25123878628 := by
  rw [recursiveTailLower_eq_chunks (recursiveAlphaBounds 11 1200) 160 cell11TailLens (by decide)]
  have hguard : 0 < (recursiveAlphaBounds 11 1200).gammaMin ∧
      (recursiveAlphaBounds 11 1200).tauMax < (recursiveAlphaBounds 11 1200).aMin := by
    decide
  rw [if_pos hguard]
  rw [cell11_tail_chunkList]
  simp only [
    List.sum_cons,
    List.sum_nil,
    Nat.add_zero,
    cell11_tail_chunk_00,
    cell11_tail_chunk_01,
    cell11_tail_chunk_02,
    cell11_tail_chunk_03,
    cell11_tail_chunk_04,
    cell11_tail_chunk_05,
    cell11_tail_chunk_06,
    cell11_tail_chunk_07,
    cell11_tail_chunk_08,
    cell11_tail_chunk_09,
    cell11_tail_chunk_10,
    cell11_tail_chunk_11,
    cell11_tail_chunk_12,
    cell11_tail_chunk_13,
    cell11_tail_chunk_14,
    cell11_tail_chunk_15,
    cell11_tail_chunk_16,
    cell11_tail_chunk_17,
    cell11_tail_chunk_18,
    cell11_tail_chunk_19]
  all_goals decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cell11_recursiveCellData :
    Landau.recursiveCellData 1200 300 160 11 = ⟨724752640747, 25123878628, 52340369363⟩ := by
  dsimp only [Landau.recursiveCellData]
  have hcut : ¬(122 * 12 * 1200 ≤ 100 * (14 * 1200 + 11) ∨ 1200 ≤ 11 + 1) := by decide
  have hwidth : ¬(4 * 1200 + 5 * 11 - 3 = 0) := by decide
  rw [if_neg hcut, if_neg hwidth]
  rw [cell11_triple_eq, cell11_tail_eq] <;> decide +kernel



private theorem oneCellRange (start : ℕ) :
    recursiveCertificateDataRange 1200 300 160 start 1 =
      (let cell := recursiveCellData 1200 300 160 start
       { savingSum := 0 + cell.saving
         tailSum := 0 + cell.tail
         a3Sum := 0 + cell.a3
         positive := 0 + if 0 < cell.saving then 1 else 0 }) := rfl

theorem cell11_certificateDataRange : recursiveCertificateDataRange 1200 300 160 11 1 = ⟨724752640747, 25123878628, 52340369363, 1⟩ := by
  rw [oneCellRange, cell11_recursiveCellData] <;> decide +kernel

end Landau.Cell11Replay
