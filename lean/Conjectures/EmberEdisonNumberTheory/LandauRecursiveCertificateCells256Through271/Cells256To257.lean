import Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCell1.ChunkReduction

/-
SPDX-License-Identifier: Apache-2.0
Kernel replay of the canonical Landau grid.
https://github.com/CGandGameEngineLearner/landau-fourth-problem-1.323/blob/42cd8945093d9c82379dc9193b2e5fb6c8758c78/lean/Landau/HarmanRecursiveCertificate.lean
-/

namespace Landau.Cell256Replay

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cell256_wtl_chunk_00 :
    weightedTripleChunk 1200 300 256 (72 * 1200 * 300)
        (floorScaled (4 * 1200 + 5 * 256 - 3) (72 * 1200 * 300)) 0 16 = 76612870 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cell256_wtl_chunk_01 :
    weightedTripleChunk 1200 300 256 (72 * 1200 * 300)
        (floorScaled (4 * 1200 + 5 * 256 - 3) (72 * 1200 * 300)) 16 16 = 447933855 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cell256_wtl_chunk_02 :
    weightedTripleChunk 1200 300 256 (72 * 1200 * 300)
        (floorScaled (4 * 1200 + 5 * 256 - 3) (72 * 1200 * 300)) 32 16 = 1245744301 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cell256_wtl_chunk_03 :
    weightedTripleChunk 1200 300 256 (72 * 1200 * 300)
        (floorScaled (4 * 1200 + 5 * 256 - 3) (72 * 1200 * 300)) 48 16 = 2231493719 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cell256_wtl_chunk_04 :
    weightedTripleChunk 1200 300 256 (72 * 1200 * 300)
        (floorScaled (4 * 1200 + 5 * 256 - 3) (72 * 1200 * 300)) 64 16 = 3379464781 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cell256_wtl_chunk_05 :
    weightedTripleChunk 1200 300 256 (72 * 1200 * 300)
        (floorScaled (4 * 1200 + 5 * 256 - 3) (72 * 1200 * 300)) 80 16 = 4642675652 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cell256_wtl_chunk_06 :
    weightedTripleChunk 1200 300 256 (72 * 1200 * 300)
        (floorScaled (4 * 1200 + 5 * 256 - 3) (72 * 1200 * 300)) 96 16 = 5981636352 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cell256_wtl_chunk_07 :
    weightedTripleChunk 1200 300 256 (72 * 1200 * 300)
        (floorScaled (4 * 1200 + 5 * 256 - 3) (72 * 1200 * 300)) 112 16 = 7366043917 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cell256_wtl_chunk_08 :
    weightedTripleChunk 1200 300 256 (72 * 1200 * 300)
        (floorScaled (4 * 1200 + 5 * 256 - 3) (72 * 1200 * 300)) 128 16 = 8772669891 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cell256_wtl_chunk_09 :
    weightedTripleChunk 1200 300 256 (72 * 1200 * 300)
        (floorScaled (4 * 1200 + 5 * 256 - 3) (72 * 1200 * 300)) 144 16 = 10183758512 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cell256_wtl_chunk_10 :
    weightedTripleChunk 1200 300 256 (72 * 1200 * 300)
        (floorScaled (4 * 1200 + 5 * 256 - 3) (72 * 1200 * 300)) 160 16 = 11585804098 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cell256_wtl_chunk_11 :
    weightedTripleChunk 1200 300 256 (72 * 1200 * 300)
        (floorScaled (4 * 1200 + 5 * 256 - 3) (72 * 1200 * 300)) 176 16 = 12968612145 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cell256_wtl_chunk_12 :
    weightedTripleChunk 1200 300 256 (72 * 1200 * 300)
        (floorScaled (4 * 1200 + 5 * 256 - 3) (72 * 1200 * 300)) 192 16 = 14324548760 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cell256_wtl_chunk_13 :
    weightedTripleChunk 1200 300 256 (72 * 1200 * 300)
        (floorScaled (4 * 1200 + 5 * 256 - 3) (72 * 1200 * 300)) 208 16 = 15611086141 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cell256_wtl_chunk_14 :
    weightedTripleChunk 1200 300 256 (72 * 1200 * 300)
        (floorScaled (4 * 1200 + 5 * 256 - 3) (72 * 1200 * 300)) 224 16 = 16722684600 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cell256_wtl_chunk_15 :
    weightedTripleChunk 1200 300 256 (72 * 1200 * 300)
        (floorScaled (4 * 1200 + 5 * 256 - 3) (72 * 1200 * 300)) 240 16 = 17654676412 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cell256_wtl_chunk_16 :
    weightedTripleChunk 1200 300 256 (72 * 1200 * 300)
        (floorScaled (4 * 1200 + 5 * 256 - 3) (72 * 1200 * 300)) 256 16 = 18421829115 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cell256_wtl_chunk_17 :
    weightedTripleChunk 1200 300 256 (72 * 1200 * 300)
        (floorScaled (4 * 1200 + 5 * 256 - 3) (72 * 1200 * 300)) 272 16 = 19036946313 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cell256_wtl_chunk_18 :
    weightedTripleChunk 1200 300 256 (72 * 1200 * 300)
        (floorScaled (4 * 1200 + 5 * 256 - 3) (72 * 1200 * 300)) 288 11 = 13371061602 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cell256_tail_chunk_00 :
    recursiveTailChunk (recursiveAlphaBounds 256 1200) 160 0 8 = 33248570824 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cell256_tail_chunk_01 :
    recursiveTailChunk (recursiveAlphaBounds 256 1200) 160 8 8 = 31544422429 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cell256_tail_chunk_02 :
    recursiveTailChunk (recursiveAlphaBounds 256 1200) 160 16 8 = 29825395195 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cell256_tail_chunk_03 :
    recursiveTailChunk (recursiveAlphaBounds 256 1200) 160 24 8 = 28068773375 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cell256_tail_chunk_04 :
    recursiveTailChunk (recursiveAlphaBounds 256 1200) 160 32 8 = 26389941633 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cell256_tail_chunk_05 :
    recursiveTailChunk (recursiveAlphaBounds 256 1200) 160 40 8 = 24652417407 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cell256_tail_chunk_06 :
    recursiveTailChunk (recursiveAlphaBounds 256 1200) 160 48 8 = 22950958707 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cell256_tail_chunk_07 :
    recursiveTailChunk (recursiveAlphaBounds 256 1200) 160 56 8 = 21188449921 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cell256_tail_chunk_08 :
    recursiveTailChunk (recursiveAlphaBounds 256 1200) 160 64 8 = 19465337235 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cell256_tail_chunk_09 :
    recursiveTailChunk (recursiveAlphaBounds 256 1200) 160 72 8 = 17732597480 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cell256_tail_chunk_10 :
    recursiveTailChunk (recursiveAlphaBounds 256 1200) 160 80 8 = 15963161955 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cell256_tail_chunk_11 :
    recursiveTailChunk (recursiveAlphaBounds 256 1200) 160 88 8 = 14239098801 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cell256_tail_chunk_12 :
    recursiveTailChunk (recursiveAlphaBounds 256 1200) 160 96 8 = 12479172892 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cell256_tail_chunk_13 :
    recursiveTailChunk (recursiveAlphaBounds 256 1200) 160 104 8 = 10681488595 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cell256_tail_chunk_14 :
    recursiveTailChunk (recursiveAlphaBounds 256 1200) 160 112 8 = 8905097936 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cell256_tail_chunk_15 :
    recursiveTailChunk (recursiveAlphaBounds 256 1200) 160 120 8 = 7089856559 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cell256_tail_chunk_16 :
    recursiveTailChunk (recursiveAlphaBounds 256 1200) 160 128 8 = 5297728638 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cell256_tail_chunk_17 :
    recursiveTailChunk (recursiveAlphaBounds 256 1200) 160 136 8 = 3489524790 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cell256_tail_chunk_18 :
    recursiveTailChunk (recursiveAlphaBounds 256 1200) 160 144 8 = 1626125682 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cell256_tail_chunk_19 :
    recursiveTailChunk (recursiveAlphaBounds 256 1200) 160 152 8 = 124661646 := by
  decide +kernel

/-!
Generated by `CellEntry/gen_cell1_leaves.py`; do not edit.

Rows of `weightedTripleLower 1200 300 256`: 19 blocks.
Outer steps of `recursiveTailLower`: 20 blocks.
-/

def cell256WtlLens : List Nat := [16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 11]

theorem cell256_wtl_chunkList :
    chunkSums (fun index => weightedTripleRowTerm 1200 300 256 (72 * 1200 * 300)
        (floorScaled (4 * 1200 + 5 * 256 - 3) (72 * 1200 * 300)) (index + 1))
      cell256WtlLens 0 =
      [weightedTripleChunk 1200 300 256 (72 * 1200 * 300)
        (floorScaled (4 * 1200 + 5 * 256 - 3) (72 * 1200 * 300)) 0 16,
       weightedTripleChunk 1200 300 256 (72 * 1200 * 300)
        (floorScaled (4 * 1200 + 5 * 256 - 3) (72 * 1200 * 300)) 16 16,
       weightedTripleChunk 1200 300 256 (72 * 1200 * 300)
        (floorScaled (4 * 1200 + 5 * 256 - 3) (72 * 1200 * 300)) 32 16,
       weightedTripleChunk 1200 300 256 (72 * 1200 * 300)
        (floorScaled (4 * 1200 + 5 * 256 - 3) (72 * 1200 * 300)) 48 16,
       weightedTripleChunk 1200 300 256 (72 * 1200 * 300)
        (floorScaled (4 * 1200 + 5 * 256 - 3) (72 * 1200 * 300)) 64 16,
       weightedTripleChunk 1200 300 256 (72 * 1200 * 300)
        (floorScaled (4 * 1200 + 5 * 256 - 3) (72 * 1200 * 300)) 80 16,
       weightedTripleChunk 1200 300 256 (72 * 1200 * 300)
        (floorScaled (4 * 1200 + 5 * 256 - 3) (72 * 1200 * 300)) 96 16,
       weightedTripleChunk 1200 300 256 (72 * 1200 * 300)
        (floorScaled (4 * 1200 + 5 * 256 - 3) (72 * 1200 * 300)) 112 16,
       weightedTripleChunk 1200 300 256 (72 * 1200 * 300)
        (floorScaled (4 * 1200 + 5 * 256 - 3) (72 * 1200 * 300)) 128 16,
       weightedTripleChunk 1200 300 256 (72 * 1200 * 300)
        (floorScaled (4 * 1200 + 5 * 256 - 3) (72 * 1200 * 300)) 144 16,
       weightedTripleChunk 1200 300 256 (72 * 1200 * 300)
        (floorScaled (4 * 1200 + 5 * 256 - 3) (72 * 1200 * 300)) 160 16,
       weightedTripleChunk 1200 300 256 (72 * 1200 * 300)
        (floorScaled (4 * 1200 + 5 * 256 - 3) (72 * 1200 * 300)) 176 16,
       weightedTripleChunk 1200 300 256 (72 * 1200 * 300)
        (floorScaled (4 * 1200 + 5 * 256 - 3) (72 * 1200 * 300)) 192 16,
       weightedTripleChunk 1200 300 256 (72 * 1200 * 300)
        (floorScaled (4 * 1200 + 5 * 256 - 3) (72 * 1200 * 300)) 208 16,
       weightedTripleChunk 1200 300 256 (72 * 1200 * 300)
        (floorScaled (4 * 1200 + 5 * 256 - 3) (72 * 1200 * 300)) 224 16,
       weightedTripleChunk 1200 300 256 (72 * 1200 * 300)
        (floorScaled (4 * 1200 + 5 * 256 - 3) (72 * 1200 * 300)) 240 16,
       weightedTripleChunk 1200 300 256 (72 * 1200 * 300)
        (floorScaled (4 * 1200 + 5 * 256 - 3) (72 * 1200 * 300)) 256 16,
       weightedTripleChunk 1200 300 256 (72 * 1200 * 300)
        (floorScaled (4 * 1200 + 5 * 256 - 3) (72 * 1200 * 300)) 272 16,
       weightedTripleChunk 1200 300 256 (72 * 1200 * 300)
        (floorScaled (4 * 1200 + 5 * 256 - 3) (72 * 1200 * 300)) 288 11] := rfl

theorem cell256_triple_eq :
    weightedTripleLower 1200 300 256 (72 * 1200 * 300)
      (floorScaled (4 * 1200 + 5 * 256 - 3) (72 * 1200 * 300)) = 184025283036 := by
  rw [weightedTripleLower_eq_chunks 1200 300 256 (72 * 1200 * 300)
    (floorScaled (4 * 1200 + 5 * 256 - 3) (72 * 1200 * 300)) cell256WtlLens (by decide)]
  rw [cell256_wtl_chunkList]
  simp only [
    List.sum_cons,
    List.sum_nil,
    Nat.add_zero,
    cell256_wtl_chunk_00,
    cell256_wtl_chunk_01,
    cell256_wtl_chunk_02,
    cell256_wtl_chunk_03,
    cell256_wtl_chunk_04,
    cell256_wtl_chunk_05,
    cell256_wtl_chunk_06,
    cell256_wtl_chunk_07,
    cell256_wtl_chunk_08,
    cell256_wtl_chunk_09,
    cell256_wtl_chunk_10,
    cell256_wtl_chunk_11,
    cell256_wtl_chunk_12,
    cell256_wtl_chunk_13,
    cell256_wtl_chunk_14,
    cell256_wtl_chunk_15,
    cell256_wtl_chunk_16,
    cell256_wtl_chunk_17,
    cell256_wtl_chunk_18]
  all_goals decide +kernel

def cell256TailLens : List Nat := [8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8]

theorem cell256_tail_chunkList :
    chunkSums (recursiveTailRowLower (recursiveAlphaBounds 256 1200) 160) cell256TailLens 0 =
      [recursiveTailChunk (recursiveAlphaBounds 256 1200) 160 0 8,
       recursiveTailChunk (recursiveAlphaBounds 256 1200) 160 8 8,
       recursiveTailChunk (recursiveAlphaBounds 256 1200) 160 16 8,
       recursiveTailChunk (recursiveAlphaBounds 256 1200) 160 24 8,
       recursiveTailChunk (recursiveAlphaBounds 256 1200) 160 32 8,
       recursiveTailChunk (recursiveAlphaBounds 256 1200) 160 40 8,
       recursiveTailChunk (recursiveAlphaBounds 256 1200) 160 48 8,
       recursiveTailChunk (recursiveAlphaBounds 256 1200) 160 56 8,
       recursiveTailChunk (recursiveAlphaBounds 256 1200) 160 64 8,
       recursiveTailChunk (recursiveAlphaBounds 256 1200) 160 72 8,
       recursiveTailChunk (recursiveAlphaBounds 256 1200) 160 80 8,
       recursiveTailChunk (recursiveAlphaBounds 256 1200) 160 88 8,
       recursiveTailChunk (recursiveAlphaBounds 256 1200) 160 96 8,
       recursiveTailChunk (recursiveAlphaBounds 256 1200) 160 104 8,
       recursiveTailChunk (recursiveAlphaBounds 256 1200) 160 112 8,
       recursiveTailChunk (recursiveAlphaBounds 256 1200) 160 120 8,
       recursiveTailChunk (recursiveAlphaBounds 256 1200) 160 128 8,
       recursiveTailChunk (recursiveAlphaBounds 256 1200) 160 136 8,
       recursiveTailChunk (recursiveAlphaBounds 256 1200) 160 144 8,
       recursiveTailChunk (recursiveAlphaBounds 256 1200) 160 152 8] := rfl

theorem cell256_tail_eq :
    recursiveTailLower (recursiveAlphaBounds 256 1200) 160 = 334962781700 := by
  rw [recursiveTailLower_eq_chunks (recursiveAlphaBounds 256 1200) 160 cell256TailLens (by decide)]
  have hguard : 0 < (recursiveAlphaBounds 256 1200).gammaMin ∧
      (recursiveAlphaBounds 256 1200).tauMax < (recursiveAlphaBounds 256 1200).aMin := by
    decide
  rw [if_pos hguard]
  rw [cell256_tail_chunkList]
  simp only [
    List.sum_cons,
    List.sum_nil,
    Nat.add_zero,
    cell256_tail_chunk_00,
    cell256_tail_chunk_01,
    cell256_tail_chunk_02,
    cell256_tail_chunk_03,
    cell256_tail_chunk_04,
    cell256_tail_chunk_05,
    cell256_tail_chunk_06,
    cell256_tail_chunk_07,
    cell256_tail_chunk_08,
    cell256_tail_chunk_09,
    cell256_tail_chunk_10,
    cell256_tail_chunk_11,
    cell256_tail_chunk_12,
    cell256_tail_chunk_13,
    cell256_tail_chunk_14,
    cell256_tail_chunk_15,
    cell256_tail_chunk_16,
    cell256_tail_chunk_17,
    cell256_tail_chunk_18,
    cell256_tail_chunk_19]
  all_goals decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cell256_recursiveCellData :
    Landau.recursiveCellData 1200 300 160 256 = ⟨815394273078, 334962781700, 217967724129⟩ := by
  dsimp only [Landau.recursiveCellData]
  have hcut : ¬(122 * 12 * 1200 ≤ 100 * (14 * 1200 + 256) ∨ 1200 ≤ 256 + 1) := by decide
  have hwidth : ¬(4 * 1200 + 5 * 256 - 3 = 0) := by decide
  rw [if_neg hcut, if_neg hwidth]
  rw [cell256_triple_eq, cell256_tail_eq] <;> decide +kernel



private theorem oneCellRange (start : ℕ) :
    recursiveCertificateDataRange 1200 300 160 start 1 =
      (let cell := recursiveCellData 1200 300 160 start
       { savingSum := 0 + cell.saving
         tailSum := 0 + cell.tail
         a3Sum := 0 + cell.a3
         positive := 0 + if 0 < cell.saving then 1 else 0 }) := rfl

theorem cell256_certificateDataRange : recursiveCertificateDataRange 1200 300 160 256 1 = ⟨815394273078, 334962781700, 217967724129, 1⟩ := by
  rw [oneCellRange, cell256_recursiveCellData] <;> decide +kernel

end Landau.Cell256Replay

namespace Landau.Cell257Replay

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cell257_wtl_chunk_00 :
    weightedTripleChunk 1200 300 257 (72 * 1200 * 300)
        (floorScaled (4 * 1200 + 5 * 257 - 3) (72 * 1200 * 300)) 0 16 = 77464608 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cell257_wtl_chunk_01 :
    weightedTripleChunk 1200 300 257 (72 * 1200 * 300)
        (floorScaled (4 * 1200 + 5 * 257 - 3) (72 * 1200 * 300)) 16 16 = 448676194 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cell257_wtl_chunk_02 :
    weightedTripleChunk 1200 300 257 (72 * 1200 * 300)
        (floorScaled (4 * 1200 + 5 * 257 - 3) (72 * 1200 * 300)) 32 16 = 1252147936 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cell257_wtl_chunk_03 :
    weightedTripleChunk 1200 300 257 (72 * 1200 * 300)
        (floorScaled (4 * 1200 + 5 * 257 - 3) (72 * 1200 * 300)) 48 16 = 2245199066 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cell257_wtl_chunk_04 :
    weightedTripleChunk 1200 300 257 (72 * 1200 * 300)
        (floorScaled (4 * 1200 + 5 * 257 - 3) (72 * 1200 * 300)) 64 16 = 3399753842 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cell257_wtl_chunk_05 :
    weightedTripleChunk 1200 300 257 (72 * 1200 * 300)
        (floorScaled (4 * 1200 + 5 * 257 - 3) (72 * 1200 * 300)) 80 16 = 4669946855 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cell257_wtl_chunk_06 :
    weightedTripleChunk 1200 300 257 (72 * 1200 * 300)
        (floorScaled (4 * 1200 + 5 * 257 - 3) (72 * 1200 * 300)) 96 16 = 6016045017 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cell257_wtl_chunk_07 :
    weightedTripleChunk 1200 300 257 (72 * 1200 * 300)
        (floorScaled (4 * 1200 + 5 * 257 - 3) (72 * 1200 * 300)) 112 16 = 7407574123 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cell257_wtl_chunk_08 :
    weightedTripleChunk 1200 300 257 (72 * 1200 * 300)
        (floorScaled (4 * 1200 + 5 * 257 - 3) (72 * 1200 * 300)) 128 16 = 8821186660 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cell257_wtl_chunk_09 :
    weightedTripleChunk 1200 300 257 (72 * 1200 * 300)
        (floorScaled (4 * 1200 + 5 * 257 - 3) (72 * 1200 * 300)) 144 16 = 10239045849 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cell257_wtl_chunk_10 :
    weightedTripleChunk 1200 300 257 (72 * 1200 * 300)
        (floorScaled (4 * 1200 + 5 * 257 - 3) (72 * 1200 * 300)) 160 16 = 11647592698 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cell257_wtl_chunk_11 :
    weightedTripleChunk 1200 300 257 (72 * 1200 * 300)
        (floorScaled (4 * 1200 + 5 * 257 - 3) (72 * 1200 * 300)) 176 16 = 13036599575 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cell257_wtl_chunk_12 :
    weightedTripleChunk 1200 300 257 (72 * 1200 * 300)
        (floorScaled (4 * 1200 + 5 * 257 - 3) (72 * 1200 * 300)) 192 16 = 14398421445 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cell257_wtl_chunk_13 :
    weightedTripleChunk 1200 300 257 (72 * 1200 * 300)
        (floorScaled (4 * 1200 + 5 * 257 - 3) (72 * 1200 * 300)) 208 16 = 15691472780 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cell257_wtl_chunk_14 :
    weightedTripleChunk 1200 300 257 (72 * 1200 * 300)
        (floorScaled (4 * 1200 + 5 * 257 - 3) (72 * 1200 * 300)) 224 16 = 16809454070 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cell257_wtl_chunk_15 :
    weightedTripleChunk 1200 300 257 (72 * 1200 * 300)
        (floorScaled (4 * 1200 + 5 * 257 - 3) (72 * 1200 * 300)) 240 16 = 17746935429 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cell257_wtl_chunk_16 :
    weightedTripleChunk 1200 300 257 (72 * 1200 * 300)
        (floorScaled (4 * 1200 + 5 * 257 - 3) (72 * 1200 * 300)) 256 16 = 18518781881 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cell257_wtl_chunk_17 :
    weightedTripleChunk 1200 300 257 (72 * 1200 * 300)
        (floorScaled (4 * 1200 + 5 * 257 - 3) (72 * 1200 * 300)) 272 16 = 19137880495 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cell257_wtl_chunk_18 :
    weightedTripleChunk 1200 300 257 (72 * 1200 * 300)
        (floorScaled (4 * 1200 + 5 * 257 - 3) (72 * 1200 * 300)) 288 11 = 13442427785 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cell257_tail_chunk_00 :
    recursiveTailChunk (recursiveAlphaBounds 257 1200) 160 0 8 = 33394605089 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cell257_tail_chunk_01 :
    recursiveTailChunk (recursiveAlphaBounds 257 1200) 160 8 8 = 31658158349 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cell257_tail_chunk_02 :
    recursiveTailChunk (recursiveAlphaBounds 257 1200) 160 16 8 = 29927661393 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cell257_tail_chunk_03 :
    recursiveTailChunk (recursiveAlphaBounds 257 1200) 160 24 8 = 28182605631 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cell257_tail_chunk_04 :
    recursiveTailChunk (recursiveAlphaBounds 257 1200) 160 32 8 = 26469771087 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cell257_tail_chunk_05 :
    recursiveTailChunk (recursiveAlphaBounds 257 1200) 160 40 8 = 24720414935 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cell257_tail_chunk_06 :
    recursiveTailChunk (recursiveAlphaBounds 257 1200) 160 48 8 = 22982650026 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cell257_tail_chunk_07 :
    recursiveTailChunk (recursiveAlphaBounds 257 1200) 160 56 8 = 21233123587 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cell257_tail_chunk_08 :
    recursiveTailChunk (recursiveAlphaBounds 257 1200) 160 64 8 = 19498383599 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cell257_tail_chunk_09 :
    recursiveTailChunk (recursiveAlphaBounds 257 1200) 160 72 8 = 17726710155 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cell257_tail_chunk_10 :
    recursiveTailChunk (recursiveAlphaBounds 257 1200) 160 80 8 = 15999439160 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cell257_tail_chunk_11 :
    recursiveTailChunk (recursiveAlphaBounds 257 1200) 160 88 8 = 14264048255 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cell257_tail_chunk_12 :
    recursiveTailChunk (recursiveAlphaBounds 257 1200) 160 96 8 = 12492391239 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cell257_tail_chunk_13 :
    recursiveTailChunk (recursiveAlphaBounds 257 1200) 160 104 8 = 10682714211 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cell257_tail_chunk_14 :
    recursiveTailChunk (recursiveAlphaBounds 257 1200) 160 112 8 = 8833351987 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cell257_tail_chunk_15 :
    recursiveTailChunk (recursiveAlphaBounds 257 1200) 160 120 8 = 7066728943 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cell257_tail_chunk_16 :
    recursiveTailChunk (recursiveAlphaBounds 257 1200) 160 128 8 = 5230309109 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cell257_tail_chunk_17 :
    recursiveTailChunk (recursiveAlphaBounds 257 1200) 160 136 8 = 3375293683 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cell257_tail_chunk_18 :
    recursiveTailChunk (recursiveAlphaBounds 257 1200) 160 144 8 = 1496217754 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cell257_tail_chunk_19 :
    recursiveTailChunk (recursiveAlphaBounds 257 1200) 160 152 8 = 80817143 := by
  decide +kernel

/-!
Generated by `CellEntry/gen_cell1_leaves.py`; do not edit.

Rows of `weightedTripleLower 1200 300 257`: 19 blocks.
Outer steps of `recursiveTailLower`: 20 blocks.
-/

def cell257WtlLens : List Nat := [16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 11]

theorem cell257_wtl_chunkList :
    chunkSums (fun index => weightedTripleRowTerm 1200 300 257 (72 * 1200 * 300)
        (floorScaled (4 * 1200 + 5 * 257 - 3) (72 * 1200 * 300)) (index + 1))
      cell257WtlLens 0 =
      [weightedTripleChunk 1200 300 257 (72 * 1200 * 300)
        (floorScaled (4 * 1200 + 5 * 257 - 3) (72 * 1200 * 300)) 0 16,
       weightedTripleChunk 1200 300 257 (72 * 1200 * 300)
        (floorScaled (4 * 1200 + 5 * 257 - 3) (72 * 1200 * 300)) 16 16,
       weightedTripleChunk 1200 300 257 (72 * 1200 * 300)
        (floorScaled (4 * 1200 + 5 * 257 - 3) (72 * 1200 * 300)) 32 16,
       weightedTripleChunk 1200 300 257 (72 * 1200 * 300)
        (floorScaled (4 * 1200 + 5 * 257 - 3) (72 * 1200 * 300)) 48 16,
       weightedTripleChunk 1200 300 257 (72 * 1200 * 300)
        (floorScaled (4 * 1200 + 5 * 257 - 3) (72 * 1200 * 300)) 64 16,
       weightedTripleChunk 1200 300 257 (72 * 1200 * 300)
        (floorScaled (4 * 1200 + 5 * 257 - 3) (72 * 1200 * 300)) 80 16,
       weightedTripleChunk 1200 300 257 (72 * 1200 * 300)
        (floorScaled (4 * 1200 + 5 * 257 - 3) (72 * 1200 * 300)) 96 16,
       weightedTripleChunk 1200 300 257 (72 * 1200 * 300)
        (floorScaled (4 * 1200 + 5 * 257 - 3) (72 * 1200 * 300)) 112 16,
       weightedTripleChunk 1200 300 257 (72 * 1200 * 300)
        (floorScaled (4 * 1200 + 5 * 257 - 3) (72 * 1200 * 300)) 128 16,
       weightedTripleChunk 1200 300 257 (72 * 1200 * 300)
        (floorScaled (4 * 1200 + 5 * 257 - 3) (72 * 1200 * 300)) 144 16,
       weightedTripleChunk 1200 300 257 (72 * 1200 * 300)
        (floorScaled (4 * 1200 + 5 * 257 - 3) (72 * 1200 * 300)) 160 16,
       weightedTripleChunk 1200 300 257 (72 * 1200 * 300)
        (floorScaled (4 * 1200 + 5 * 257 - 3) (72 * 1200 * 300)) 176 16,
       weightedTripleChunk 1200 300 257 (72 * 1200 * 300)
        (floorScaled (4 * 1200 + 5 * 257 - 3) (72 * 1200 * 300)) 192 16,
       weightedTripleChunk 1200 300 257 (72 * 1200 * 300)
        (floorScaled (4 * 1200 + 5 * 257 - 3) (72 * 1200 * 300)) 208 16,
       weightedTripleChunk 1200 300 257 (72 * 1200 * 300)
        (floorScaled (4 * 1200 + 5 * 257 - 3) (72 * 1200 * 300)) 224 16,
       weightedTripleChunk 1200 300 257 (72 * 1200 * 300)
        (floorScaled (4 * 1200 + 5 * 257 - 3) (72 * 1200 * 300)) 240 16,
       weightedTripleChunk 1200 300 257 (72 * 1200 * 300)
        (floorScaled (4 * 1200 + 5 * 257 - 3) (72 * 1200 * 300)) 256 16,
       weightedTripleChunk 1200 300 257 (72 * 1200 * 300)
        (floorScaled (4 * 1200 + 5 * 257 - 3) (72 * 1200 * 300)) 272 16,
       weightedTripleChunk 1200 300 257 (72 * 1200 * 300)
        (floorScaled (4 * 1200 + 5 * 257 - 3) (72 * 1200 * 300)) 288 11] := rfl

theorem cell257_triple_eq :
    weightedTripleLower 1200 300 257 (72 * 1200 * 300)
      (floorScaled (4 * 1200 + 5 * 257 - 3) (72 * 1200 * 300)) = 185006606308 := by
  rw [weightedTripleLower_eq_chunks 1200 300 257 (72 * 1200 * 300)
    (floorScaled (4 * 1200 + 5 * 257 - 3) (72 * 1200 * 300)) cell257WtlLens (by decide)]
  rw [cell257_wtl_chunkList]
  simp only [
    List.sum_cons,
    List.sum_nil,
    Nat.add_zero,
    cell257_wtl_chunk_00,
    cell257_wtl_chunk_01,
    cell257_wtl_chunk_02,
    cell257_wtl_chunk_03,
    cell257_wtl_chunk_04,
    cell257_wtl_chunk_05,
    cell257_wtl_chunk_06,
    cell257_wtl_chunk_07,
    cell257_wtl_chunk_08,
    cell257_wtl_chunk_09,
    cell257_wtl_chunk_10,
    cell257_wtl_chunk_11,
    cell257_wtl_chunk_12,
    cell257_wtl_chunk_13,
    cell257_wtl_chunk_14,
    cell257_wtl_chunk_15,
    cell257_wtl_chunk_16,
    cell257_wtl_chunk_17,
    cell257_wtl_chunk_18]
  all_goals decide +kernel

def cell257TailLens : List Nat := [8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8]

theorem cell257_tail_chunkList :
    chunkSums (recursiveTailRowLower (recursiveAlphaBounds 257 1200) 160) cell257TailLens 0 =
      [recursiveTailChunk (recursiveAlphaBounds 257 1200) 160 0 8,
       recursiveTailChunk (recursiveAlphaBounds 257 1200) 160 8 8,
       recursiveTailChunk (recursiveAlphaBounds 257 1200) 160 16 8,
       recursiveTailChunk (recursiveAlphaBounds 257 1200) 160 24 8,
       recursiveTailChunk (recursiveAlphaBounds 257 1200) 160 32 8,
       recursiveTailChunk (recursiveAlphaBounds 257 1200) 160 40 8,
       recursiveTailChunk (recursiveAlphaBounds 257 1200) 160 48 8,
       recursiveTailChunk (recursiveAlphaBounds 257 1200) 160 56 8,
       recursiveTailChunk (recursiveAlphaBounds 257 1200) 160 64 8,
       recursiveTailChunk (recursiveAlphaBounds 257 1200) 160 72 8,
       recursiveTailChunk (recursiveAlphaBounds 257 1200) 160 80 8,
       recursiveTailChunk (recursiveAlphaBounds 257 1200) 160 88 8,
       recursiveTailChunk (recursiveAlphaBounds 257 1200) 160 96 8,
       recursiveTailChunk (recursiveAlphaBounds 257 1200) 160 104 8,
       recursiveTailChunk (recursiveAlphaBounds 257 1200) 160 112 8,
       recursiveTailChunk (recursiveAlphaBounds 257 1200) 160 120 8,
       recursiveTailChunk (recursiveAlphaBounds 257 1200) 160 128 8,
       recursiveTailChunk (recursiveAlphaBounds 257 1200) 160 136 8,
       recursiveTailChunk (recursiveAlphaBounds 257 1200) 160 144 8,
       recursiveTailChunk (recursiveAlphaBounds 257 1200) 160 152 8] := rfl

theorem cell257_tail_eq :
    recursiveTailLower (recursiveAlphaBounds 257 1200) 160 = 335315395335 := by
  rw [recursiveTailLower_eq_chunks (recursiveAlphaBounds 257 1200) 160 cell257TailLens (by decide)]
  have hguard : 0 < (recursiveAlphaBounds 257 1200).gammaMin ∧
      (recursiveAlphaBounds 257 1200).tauMax < (recursiveAlphaBounds 257 1200).aMin := by
    decide
  rw [if_pos hguard]
  rw [cell257_tail_chunkList]
  simp only [
    List.sum_cons,
    List.sum_nil,
    Nat.add_zero,
    cell257_tail_chunk_00,
    cell257_tail_chunk_01,
    cell257_tail_chunk_02,
    cell257_tail_chunk_03,
    cell257_tail_chunk_04,
    cell257_tail_chunk_05,
    cell257_tail_chunk_06,
    cell257_tail_chunk_07,
    cell257_tail_chunk_08,
    cell257_tail_chunk_09,
    cell257_tail_chunk_10,
    cell257_tail_chunk_11,
    cell257_tail_chunk_12,
    cell257_tail_chunk_13,
    cell257_tail_chunk_14,
    cell257_tail_chunk_15,
    cell257_tail_chunk_16,
    cell257_tail_chunk_17,
    cell257_tail_chunk_18,
    cell257_tail_chunk_19]
  all_goals decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cell257_recursiveCellData :
    Landau.recursiveCellData 1200 300 160 257 = ⟨814745391633, 335315395335, 219142894707⟩ := by
  dsimp only [Landau.recursiveCellData]
  have hcut : ¬(122 * 12 * 1200 ≤ 100 * (14 * 1200 + 257) ∨ 1200 ≤ 257 + 1) := by decide
  have hwidth : ¬(4 * 1200 + 5 * 257 - 3 = 0) := by decide
  rw [if_neg hcut, if_neg hwidth]
  rw [cell257_triple_eq, cell257_tail_eq] <;> decide +kernel



private theorem oneCellRange (start : ℕ) :
    recursiveCertificateDataRange 1200 300 160 start 1 =
      (let cell := recursiveCellData 1200 300 160 start
       { savingSum := 0 + cell.saving
         tailSum := 0 + cell.tail
         a3Sum := 0 + cell.a3
         positive := 0 + if 0 < cell.saving then 1 else 0 }) := rfl

theorem cell257_certificateDataRange : recursiveCertificateDataRange 1200 300 160 257 1 = ⟨814745391633, 335315395335, 219142894707, 1⟩ := by
  rw [oneCellRange, cell257_recursiveCellData] <;> decide +kernel

end Landau.Cell257Replay
