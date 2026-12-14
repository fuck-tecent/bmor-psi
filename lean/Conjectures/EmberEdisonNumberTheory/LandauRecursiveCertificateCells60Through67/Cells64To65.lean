import Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCell1.ChunkReduction

/-
SPDX-License-Identifier: Apache-2.0
Kernel replay of the canonical Landau grid.
https://github.com/CGandGameEngineLearner/landau-fourth-problem-1.323/blob/42cd8945093d9c82379dc9193b2e5fb6c8758c78/lean/Landau/HarmanRecursiveCertificate.lean
-/

namespace Landau.Cell64Replay

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cell64_wtl_chunk_00 :
    weightedTripleChunk 1200 300 64 (72 * 1200 * 300)
        (floorScaled (4 * 1200 + 5 * 64 - 3) (72 * 1200 * 300)) 0 16 = 22647949 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cell64_wtl_chunk_01 :
    weightedTripleChunk 1200 300 64 (72 * 1200 * 300)
        (floorScaled (4 * 1200 + 5 * 64 - 3) (72 * 1200 * 300)) 16 16 = 150124295 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cell64_wtl_chunk_02 :
    weightedTripleChunk 1200 300 64 (72 * 1200 * 300)
        (floorScaled (4 * 1200 + 5 * 64 - 3) (72 * 1200 * 300)) 32 16 = 382622176 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cell64_wtl_chunk_03 :
    weightedTripleChunk 1200 300 64 (72 * 1200 * 300)
        (floorScaled (4 * 1200 + 5 * 64 - 3) (72 * 1200 * 300)) 48 16 = 699563877 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cell64_wtl_chunk_04 :
    weightedTripleChunk 1200 300 64 (72 * 1200 * 300)
        (floorScaled (4 * 1200 + 5 * 64 - 3) (72 * 1200 * 300)) 64 16 = 1083946077 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cell64_wtl_chunk_05 :
    weightedTripleChunk 1200 300 64 (72 * 1200 * 300)
        (floorScaled (4 * 1200 + 5 * 64 - 3) (72 * 1200 * 300)) 80 16 = 1521692069 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cell64_wtl_chunk_06 :
    weightedTripleChunk 1200 300 64 (72 * 1200 * 300)
        (floorScaled (4 * 1200 + 5 * 64 - 3) (72 * 1200 * 300)) 96 16 = 2001130255 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cell64_wtl_chunk_07 :
    weightedTripleChunk 1200 300 64 (72 * 1200 * 300)
        (floorScaled (4 * 1200 + 5 * 64 - 3) (72 * 1200 * 300)) 112 16 = 2512572384 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cell64_wtl_chunk_08 :
    weightedTripleChunk 1200 300 64 (72 * 1200 * 300)
        (floorScaled (4 * 1200 + 5 * 64 - 3) (72 * 1200 * 300)) 128 16 = 3047970894 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cell64_wtl_chunk_09 :
    weightedTripleChunk 1200 300 64 (72 * 1200 * 300)
        (floorScaled (4 * 1200 + 5 * 64 - 3) (72 * 1200 * 300)) 144 16 = 3600639413 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cell64_wtl_chunk_10 :
    weightedTripleChunk 1200 300 64 (72 * 1200 * 300)
        (floorScaled (4 * 1200 + 5 * 64 - 3) (72 * 1200 * 300)) 160 16 = 4161616274 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cell64_wtl_chunk_11 :
    weightedTripleChunk 1200 300 64 (72 * 1200 * 300)
        (floorScaled (4 * 1200 + 5 * 64 - 3) (72 * 1200 * 300)) 176 16 = 4676729410 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cell64_wtl_chunk_12 :
    weightedTripleChunk 1200 300 64 (72 * 1200 * 300)
        (floorScaled (4 * 1200 + 5 * 64 - 3) (72 * 1200 * 300)) 192 16 = 5110261422 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cell64_wtl_chunk_13 :
    weightedTripleChunk 1200 300 64 (72 * 1200 * 300)
        (floorScaled (4 * 1200 + 5 * 64 - 3) (72 * 1200 * 300)) 208 16 = 5466801484 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cell64_wtl_chunk_14 :
    weightedTripleChunk 1200 300 64 (72 * 1200 * 300)
        (floorScaled (4 * 1200 + 5 * 64 - 3) (72 * 1200 * 300)) 224 16 = 5751335809 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cell64_wtl_chunk_15 :
    weightedTripleChunk 1200 300 64 (72 * 1200 * 300)
        (floorScaled (4 * 1200 + 5 * 64 - 3) (72 * 1200 * 300)) 240 16 = 5968266559 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cell64_wtl_chunk_16 :
    weightedTripleChunk 1200 300 64 (72 * 1200 * 300)
        (floorScaled (4 * 1200 + 5 * 64 - 3) (72 * 1200 * 300)) 256 16 = 6121467649 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cell64_wtl_chunk_17 :
    weightedTripleChunk 1200 300 64 (72 * 1200 * 300)
        (floorScaled (4 * 1200 + 5 * 64 - 3) (72 * 1200 * 300)) 272 16 = 6214332018 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cell64_wtl_chunk_18 :
    weightedTripleChunk 1200 300 64 (72 * 1200 * 300)
        (floorScaled (4 * 1200 + 5 * 64 - 3) (72 * 1200 * 300)) 288 11 = 4296294159 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cell64_tail_chunk_00 :
    recursiveTailChunk (recursiveAlphaBounds 64 1200) 160 0 8 = 7656956394 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cell64_tail_chunk_01 :
    recursiveTailChunk (recursiveAlphaBounds 64 1200) 160 8 8 = 7548874856 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cell64_tail_chunk_02 :
    recursiveTailChunk (recursiveAlphaBounds 64 1200) 160 16 8 = 7444513129 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cell64_tail_chunk_03 :
    recursiveTailChunk (recursiveAlphaBounds 64 1200) 160 24 8 = 7344017247 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cell64_tail_chunk_04 :
    recursiveTailChunk (recursiveAlphaBounds 64 1200) 160 32 8 = 7238194224 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cell64_tail_chunk_05 :
    recursiveTailChunk (recursiveAlphaBounds 64 1200) 160 40 8 = 7131596414 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cell64_tail_chunk_06 :
    recursiveTailChunk (recursiveAlphaBounds 64 1200) 160 48 8 = 7024198843 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cell64_tail_chunk_07 :
    recursiveTailChunk (recursiveAlphaBounds 64 1200) 160 56 8 = 6925519238 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cell64_tail_chunk_08 :
    recursiveTailChunk (recursiveAlphaBounds 64 1200) 160 64 8 = 6816616977 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cell64_tail_chunk_09 :
    recursiveTailChunk (recursiveAlphaBounds 64 1200) 160 72 8 = 6716541317 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cell64_tail_chunk_10 :
    recursiveTailChunk (recursiveAlphaBounds 64 1200) 160 80 8 = 6610950225 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cell64_tail_chunk_11 :
    recursiveTailChunk (recursiveAlphaBounds 64 1200) 160 88 8 = 6504616153 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cell64_tail_chunk_12 :
    recursiveTailChunk (recursiveAlphaBounds 64 1200) 160 96 8 = 6402450328 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cell64_tail_chunk_13 :
    recursiveTailChunk (recursiveAlphaBounds 64 1200) 160 104 8 = 6289678484 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cell64_tail_chunk_14 :
    recursiveTailChunk (recursiveAlphaBounds 64 1200) 160 112 8 = 6186047819 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cell64_tail_chunk_15 :
    recursiveTailChunk (recursiveAlphaBounds 64 1200) 160 120 8 = 6081721089 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cell64_tail_chunk_16 :
    recursiveTailChunk (recursiveAlphaBounds 64 1200) 160 128 8 = 5976690174 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cell64_tail_chunk_17 :
    recursiveTailChunk (recursiveAlphaBounds 64 1200) 160 136 8 = 5870939830 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cell64_tail_chunk_18 :
    recursiveTailChunk (recursiveAlphaBounds 64 1200) 160 144 8 = 5760452968 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cell64_tail_chunk_19 :
    recursiveTailChunk (recursiveAlphaBounds 64 1200) 160 152 8 = 5625075695 := by
  decide +kernel

/-!
Generated by `CellEntry/gen_cell1_leaves.py`; do not edit.

Rows of `weightedTripleLower 1200 300 64`: 19 blocks.
Outer steps of `recursiveTailLower`: 20 blocks.
-/

def cell64WtlLens : List Nat := [16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 11]

theorem cell64_wtl_chunkList :
    chunkSums (fun index => weightedTripleRowTerm 1200 300 64 (72 * 1200 * 300)
        (floorScaled (4 * 1200 + 5 * 64 - 3) (72 * 1200 * 300)) (index + 1))
      cell64WtlLens 0 =
      [weightedTripleChunk 1200 300 64 (72 * 1200 * 300)
        (floorScaled (4 * 1200 + 5 * 64 - 3) (72 * 1200 * 300)) 0 16,
       weightedTripleChunk 1200 300 64 (72 * 1200 * 300)
        (floorScaled (4 * 1200 + 5 * 64 - 3) (72 * 1200 * 300)) 16 16,
       weightedTripleChunk 1200 300 64 (72 * 1200 * 300)
        (floorScaled (4 * 1200 + 5 * 64 - 3) (72 * 1200 * 300)) 32 16,
       weightedTripleChunk 1200 300 64 (72 * 1200 * 300)
        (floorScaled (4 * 1200 + 5 * 64 - 3) (72 * 1200 * 300)) 48 16,
       weightedTripleChunk 1200 300 64 (72 * 1200 * 300)
        (floorScaled (4 * 1200 + 5 * 64 - 3) (72 * 1200 * 300)) 64 16,
       weightedTripleChunk 1200 300 64 (72 * 1200 * 300)
        (floorScaled (4 * 1200 + 5 * 64 - 3) (72 * 1200 * 300)) 80 16,
       weightedTripleChunk 1200 300 64 (72 * 1200 * 300)
        (floorScaled (4 * 1200 + 5 * 64 - 3) (72 * 1200 * 300)) 96 16,
       weightedTripleChunk 1200 300 64 (72 * 1200 * 300)
        (floorScaled (4 * 1200 + 5 * 64 - 3) (72 * 1200 * 300)) 112 16,
       weightedTripleChunk 1200 300 64 (72 * 1200 * 300)
        (floorScaled (4 * 1200 + 5 * 64 - 3) (72 * 1200 * 300)) 128 16,
       weightedTripleChunk 1200 300 64 (72 * 1200 * 300)
        (floorScaled (4 * 1200 + 5 * 64 - 3) (72 * 1200 * 300)) 144 16,
       weightedTripleChunk 1200 300 64 (72 * 1200 * 300)
        (floorScaled (4 * 1200 + 5 * 64 - 3) (72 * 1200 * 300)) 160 16,
       weightedTripleChunk 1200 300 64 (72 * 1200 * 300)
        (floorScaled (4 * 1200 + 5 * 64 - 3) (72 * 1200 * 300)) 176 16,
       weightedTripleChunk 1200 300 64 (72 * 1200 * 300)
        (floorScaled (4 * 1200 + 5 * 64 - 3) (72 * 1200 * 300)) 192 16,
       weightedTripleChunk 1200 300 64 (72 * 1200 * 300)
        (floorScaled (4 * 1200 + 5 * 64 - 3) (72 * 1200 * 300)) 208 16,
       weightedTripleChunk 1200 300 64 (72 * 1200 * 300)
        (floorScaled (4 * 1200 + 5 * 64 - 3) (72 * 1200 * 300)) 224 16,
       weightedTripleChunk 1200 300 64 (72 * 1200 * 300)
        (floorScaled (4 * 1200 + 5 * 64 - 3) (72 * 1200 * 300)) 240 16,
       weightedTripleChunk 1200 300 64 (72 * 1200 * 300)
        (floorScaled (4 * 1200 + 5 * 64 - 3) (72 * 1200 * 300)) 256 16,
       weightedTripleChunk 1200 300 64 (72 * 1200 * 300)
        (floorScaled (4 * 1200 + 5 * 64 - 3) (72 * 1200 * 300)) 272 16,
       weightedTripleChunk 1200 300 64 (72 * 1200 * 300)
        (floorScaled (4 * 1200 + 5 * 64 - 3) (72 * 1200 * 300)) 288 11] := rfl

theorem cell64_triple_eq :
    weightedTripleLower 1200 300 64 (72 * 1200 * 300)
      (floorScaled (4 * 1200 + 5 * 64 - 3) (72 * 1200 * 300)) = 62790014173 := by
  rw [weightedTripleLower_eq_chunks 1200 300 64 (72 * 1200 * 300)
    (floorScaled (4 * 1200 + 5 * 64 - 3) (72 * 1200 * 300)) cell64WtlLens (by decide)]
  rw [cell64_wtl_chunkList]
  simp only [
    List.sum_cons,
    List.sum_nil,
    Nat.add_zero,
    cell64_wtl_chunk_00,
    cell64_wtl_chunk_01,
    cell64_wtl_chunk_02,
    cell64_wtl_chunk_03,
    cell64_wtl_chunk_04,
    cell64_wtl_chunk_05,
    cell64_wtl_chunk_06,
    cell64_wtl_chunk_07,
    cell64_wtl_chunk_08,
    cell64_wtl_chunk_09,
    cell64_wtl_chunk_10,
    cell64_wtl_chunk_11,
    cell64_wtl_chunk_12,
    cell64_wtl_chunk_13,
    cell64_wtl_chunk_14,
    cell64_wtl_chunk_15,
    cell64_wtl_chunk_16,
    cell64_wtl_chunk_17,
    cell64_wtl_chunk_18]
  all_goals decide +kernel

def cell64TailLens : List Nat := [8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8]

theorem cell64_tail_chunkList :
    chunkSums (recursiveTailRowLower (recursiveAlphaBounds 64 1200) 160) cell64TailLens 0 =
      [recursiveTailChunk (recursiveAlphaBounds 64 1200) 160 0 8,
       recursiveTailChunk (recursiveAlphaBounds 64 1200) 160 8 8,
       recursiveTailChunk (recursiveAlphaBounds 64 1200) 160 16 8,
       recursiveTailChunk (recursiveAlphaBounds 64 1200) 160 24 8,
       recursiveTailChunk (recursiveAlphaBounds 64 1200) 160 32 8,
       recursiveTailChunk (recursiveAlphaBounds 64 1200) 160 40 8,
       recursiveTailChunk (recursiveAlphaBounds 64 1200) 160 48 8,
       recursiveTailChunk (recursiveAlphaBounds 64 1200) 160 56 8,
       recursiveTailChunk (recursiveAlphaBounds 64 1200) 160 64 8,
       recursiveTailChunk (recursiveAlphaBounds 64 1200) 160 72 8,
       recursiveTailChunk (recursiveAlphaBounds 64 1200) 160 80 8,
       recursiveTailChunk (recursiveAlphaBounds 64 1200) 160 88 8,
       recursiveTailChunk (recursiveAlphaBounds 64 1200) 160 96 8,
       recursiveTailChunk (recursiveAlphaBounds 64 1200) 160 104 8,
       recursiveTailChunk (recursiveAlphaBounds 64 1200) 160 112 8,
       recursiveTailChunk (recursiveAlphaBounds 64 1200) 160 120 8,
       recursiveTailChunk (recursiveAlphaBounds 64 1200) 160 128 8,
       recursiveTailChunk (recursiveAlphaBounds 64 1200) 160 136 8,
       recursiveTailChunk (recursiveAlphaBounds 64 1200) 160 144 8,
       recursiveTailChunk (recursiveAlphaBounds 64 1200) 160 152 8] := rfl

theorem cell64_tail_eq :
    recursiveTailLower (recursiveAlphaBounds 64 1200) 160 = 133155651404 := by
  rw [recursiveTailLower_eq_chunks (recursiveAlphaBounds 64 1200) 160 cell64TailLens (by decide)]
  have hguard : 0 < (recursiveAlphaBounds 64 1200).gammaMin ∧
      (recursiveAlphaBounds 64 1200).tauMax < (recursiveAlphaBounds 64 1200).aMin := by
    decide
  rw [if_pos hguard]
  rw [cell64_tail_chunkList]
  simp only [
    List.sum_cons,
    List.sum_nil,
    Nat.add_zero,
    cell64_tail_chunk_00,
    cell64_tail_chunk_01,
    cell64_tail_chunk_02,
    cell64_tail_chunk_03,
    cell64_tail_chunk_04,
    cell64_tail_chunk_05,
    cell64_tail_chunk_06,
    cell64_tail_chunk_07,
    cell64_tail_chunk_08,
    cell64_tail_chunk_09,
    cell64_tail_chunk_10,
    cell64_tail_chunk_11,
    cell64_tail_chunk_12,
    cell64_tail_chunk_13,
    cell64_tail_chunk_14,
    cell64_tail_chunk_15,
    cell64_tail_chunk_16,
    cell64_tail_chunk_17,
    cell64_tail_chunk_18,
    cell64_tail_chunk_19]
  all_goals decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cell64_recursiveCellData :
    Landau.recursiveCellData 1200 300 160 64 = ⟨789155294417, 133155651404, 73534083264⟩ := by
  dsimp only [Landau.recursiveCellData]
  have hcut : ¬(122 * 12 * 1200 ≤ 100 * (14 * 1200 + 64) ∨ 1200 ≤ 64 + 1) := by decide
  have hwidth : ¬(4 * 1200 + 5 * 64 - 3 = 0) := by decide
  rw [if_neg hcut, if_neg hwidth]
  rw [cell64_triple_eq, cell64_tail_eq] <;> decide +kernel



private theorem oneCellRange (start : ℕ) :
    recursiveCertificateDataRange 1200 300 160 start 1 =
      (let cell := recursiveCellData 1200 300 160 start
       { savingSum := 0 + cell.saving
         tailSum := 0 + cell.tail
         a3Sum := 0 + cell.a3
         positive := 0 + if 0 < cell.saving then 1 else 0 }) := rfl

theorem cell64_certificateDataRange : recursiveCertificateDataRange 1200 300 160 64 1 = ⟨789155294417, 133155651404, 73534083264, 1⟩ := by
  rw [oneCellRange, cell64_recursiveCellData] <;> decide +kernel

end Landau.Cell64Replay

namespace Landau.Cell65Replay

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cell65_wtl_chunk_00 :
    weightedTripleChunk 1200 300 65 (72 * 1200 * 300)
        (floorScaled (4 * 1200 + 5 * 65 - 3) (72 * 1200 * 300)) 0 16 = 22792083 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cell65_wtl_chunk_01 :
    weightedTripleChunk 1200 300 65 (72 * 1200 * 300)
        (floorScaled (4 * 1200 + 5 * 65 - 3) (72 * 1200 * 300)) 16 16 = 151064039 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cell65_wtl_chunk_02 :
    weightedTripleChunk 1200 300 65 (72 * 1200 * 300)
        (floorScaled (4 * 1200 + 5 * 65 - 3) (72 * 1200 * 300)) 32 16 = 384974604 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cell65_wtl_chunk_03 :
    weightedTripleChunk 1200 300 65 (72 * 1200 * 300)
        (floorScaled (4 * 1200 + 5 * 65 - 3) (72 * 1200 * 300)) 48 16 = 703788982 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cell65_wtl_chunk_04 :
    weightedTripleChunk 1200 300 65 (72 * 1200 * 300)
        (floorScaled (4 * 1200 + 5 * 65 - 3) (72 * 1200 * 300)) 64 16 = 1090379957 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cell65_wtl_chunk_05 :
    weightedTripleChunk 1200 300 65 (72 * 1200 * 300)
        (floorScaled (4 * 1200 + 5 * 65 - 3) (72 * 1200 * 300)) 80 16 = 1530573075 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cell65_wtl_chunk_06 :
    weightedTripleChunk 1200 300 65 (72 * 1200 * 300)
        (floorScaled (4 * 1200 + 5 * 65 - 3) (72 * 1200 * 300)) 96 16 = 2012619659 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cell65_wtl_chunk_07 :
    weightedTripleChunk 1200 300 65 (72 * 1200 * 300)
        (floorScaled (4 * 1200 + 5 * 65 - 3) (72 * 1200 * 300)) 112 16 = 2526770760 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cell65_wtl_chunk_08 :
    weightedTripleChunk 1200 300 65 (72 * 1200 * 300)
        (floorScaled (4 * 1200 + 5 * 65 - 3) (72 * 1200 * 300)) 128 16 = 3064931140 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cell65_wtl_chunk_09 :
    weightedTripleChunk 1200 300 65 (72 * 1200 * 300)
        (floorScaled (4 * 1200 + 5 * 65 - 3) (72 * 1200 * 300)) 144 16 = 3620377132 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cell65_wtl_chunk_10 :
    weightedTripleChunk 1200 300 65 (72 * 1200 * 300)
        (floorScaled (4 * 1200 + 5 * 65 - 3) (72 * 1200 * 300)) 160 16 = 4184365300 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cell65_wtl_chunk_11 :
    weightedTripleChunk 1200 300 65 (72 * 1200 * 300)
        (floorScaled (4 * 1200 + 5 * 65 - 3) (72 * 1200 * 300)) 176 16 = 4703307235 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cell65_wtl_chunk_12 :
    weightedTripleChunk 1200 300 65 (72 * 1200 * 300)
        (floorScaled (4 * 1200 + 5 * 65 - 3) (72 * 1200 * 300)) 192 16 = 5140327220 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cell65_wtl_chunk_13 :
    weightedTripleChunk 1200 300 65 (72 * 1200 * 300)
        (floorScaled (4 * 1200 + 5 * 65 - 3) (72 * 1200 * 300)) 208 16 = 5499928933 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cell65_wtl_chunk_14 :
    weightedTripleChunk 1200 300 65 (72 * 1200 * 300)
        (floorScaled (4 * 1200 + 5 * 65 - 3) (72 * 1200 * 300)) 224 16 = 5787136362 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cell65_wtl_chunk_15 :
    weightedTripleChunk 1200 300 65 (72 * 1200 * 300)
        (floorScaled (4 * 1200 + 5 * 65 - 3) (72 * 1200 * 300)) 240 16 = 6006384779 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cell65_wtl_chunk_16 :
    weightedTripleChunk 1200 300 65 (72 * 1200 * 300)
        (floorScaled (4 * 1200 + 5 * 65 - 3) (72 * 1200 * 300)) 256 16 = 6161577071 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cell65_wtl_chunk_17 :
    weightedTripleChunk 1200 300 65 (72 * 1200 * 300)
        (floorScaled (4 * 1200 + 5 * 65 - 3) (72 * 1200 * 300)) 272 16 = 6256131483 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cell65_wtl_chunk_18 :
    weightedTripleChunk 1200 300 65 (72 * 1200 * 300)
        (floorScaled (4 * 1200 + 5 * 65 - 3) (72 * 1200 * 300)) 288 11 = 4325865798 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cell65_tail_chunk_00 :
    recursiveTailChunk (recursiveAlphaBounds 65 1200) 160 0 8 = 7780404330 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cell65_tail_chunk_01 :
    recursiveTailChunk (recursiveAlphaBounds 65 1200) 160 8 8 = 7669914335 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cell65_tail_chunk_02 :
    recursiveTailChunk (recursiveAlphaBounds 65 1200) 160 16 8 = 7558568921 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cell65_tail_chunk_03 :
    recursiveTailChunk (recursiveAlphaBounds 65 1200) 160 24 8 = 7451050434 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cell65_tail_chunk_04 :
    recursiveTailChunk (recursiveAlphaBounds 65 1200) 160 32 8 = 7347440027 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cell65_tail_chunk_05 :
    recursiveTailChunk (recursiveAlphaBounds 65 1200) 160 40 8 = 7238402538 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cell65_tail_chunk_06 :
    recursiveTailChunk (recursiveAlphaBounds 65 1200) 160 48 8 = 7128520068 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cell65_tail_chunk_07 :
    recursiveTailChunk (recursiveAlphaBounds 65 1200) 160 56 8 = 7022683161 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cell65_tail_chunk_08 :
    recursiveTailChunk (recursiveAlphaBounds 65 1200) 160 64 8 = 6916087917 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cell65_tail_chunk_09 :
    recursiveTailChunk (recursiveAlphaBounds 65 1200) 160 72 8 = 6803843750 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cell65_tail_chunk_10 :
    recursiveTailChunk (recursiveAlphaBounds 65 1200) 160 80 8 = 6695700984 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cell65_tail_chunk_11 :
    recursiveTailChunk (recursiveAlphaBounds 65 1200) 160 88 8 = 6586804857 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cell65_tail_chunk_12 :
    recursiveTailChunk (recursiveAlphaBounds 65 1200) 160 96 8 = 6477104698 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cell65_tail_chunk_13 :
    recursiveTailChunk (recursiveAlphaBounds 65 1200) 160 104 8 = 6371688665 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cell65_tail_chunk_14 :
    recursiveTailChunk (recursiveAlphaBounds 65 1200) 160 112 8 = 6260480907 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cell65_tail_chunk_15 :
    recursiveTailChunk (recursiveAlphaBounds 65 1200) 160 120 8 = 6158683761 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cell65_tail_chunk_16 :
    recursiveTailChunk (recursiveAlphaBounds 65 1200) 160 128 8 = 6040787305 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cell65_tail_chunk_17 :
    recursiveTailChunk (recursiveAlphaBounds 65 1200) 160 136 8 = 5942764989 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cell65_tail_chunk_18 :
    recursiveTailChunk (recursiveAlphaBounds 65 1200) 160 144 8 = 5819153693 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cell65_tail_chunk_19 :
    recursiveTailChunk (recursiveAlphaBounds 65 1200) 160 152 8 = 5691132460 := by
  decide +kernel

/-!
Generated by `CellEntry/gen_cell1_leaves.py`; do not edit.

Rows of `weightedTripleLower 1200 300 65`: 19 blocks.
Outer steps of `recursiveTailLower`: 20 blocks.
-/

def cell65WtlLens : List Nat := [16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 11]

theorem cell65_wtl_chunkList :
    chunkSums (fun index => weightedTripleRowTerm 1200 300 65 (72 * 1200 * 300)
        (floorScaled (4 * 1200 + 5 * 65 - 3) (72 * 1200 * 300)) (index + 1))
      cell65WtlLens 0 =
      [weightedTripleChunk 1200 300 65 (72 * 1200 * 300)
        (floorScaled (4 * 1200 + 5 * 65 - 3) (72 * 1200 * 300)) 0 16,
       weightedTripleChunk 1200 300 65 (72 * 1200 * 300)
        (floorScaled (4 * 1200 + 5 * 65 - 3) (72 * 1200 * 300)) 16 16,
       weightedTripleChunk 1200 300 65 (72 * 1200 * 300)
        (floorScaled (4 * 1200 + 5 * 65 - 3) (72 * 1200 * 300)) 32 16,
       weightedTripleChunk 1200 300 65 (72 * 1200 * 300)
        (floorScaled (4 * 1200 + 5 * 65 - 3) (72 * 1200 * 300)) 48 16,
       weightedTripleChunk 1200 300 65 (72 * 1200 * 300)
        (floorScaled (4 * 1200 + 5 * 65 - 3) (72 * 1200 * 300)) 64 16,
       weightedTripleChunk 1200 300 65 (72 * 1200 * 300)
        (floorScaled (4 * 1200 + 5 * 65 - 3) (72 * 1200 * 300)) 80 16,
       weightedTripleChunk 1200 300 65 (72 * 1200 * 300)
        (floorScaled (4 * 1200 + 5 * 65 - 3) (72 * 1200 * 300)) 96 16,
       weightedTripleChunk 1200 300 65 (72 * 1200 * 300)
        (floorScaled (4 * 1200 + 5 * 65 - 3) (72 * 1200 * 300)) 112 16,
       weightedTripleChunk 1200 300 65 (72 * 1200 * 300)
        (floorScaled (4 * 1200 + 5 * 65 - 3) (72 * 1200 * 300)) 128 16,
       weightedTripleChunk 1200 300 65 (72 * 1200 * 300)
        (floorScaled (4 * 1200 + 5 * 65 - 3) (72 * 1200 * 300)) 144 16,
       weightedTripleChunk 1200 300 65 (72 * 1200 * 300)
        (floorScaled (4 * 1200 + 5 * 65 - 3) (72 * 1200 * 300)) 160 16,
       weightedTripleChunk 1200 300 65 (72 * 1200 * 300)
        (floorScaled (4 * 1200 + 5 * 65 - 3) (72 * 1200 * 300)) 176 16,
       weightedTripleChunk 1200 300 65 (72 * 1200 * 300)
        (floorScaled (4 * 1200 + 5 * 65 - 3) (72 * 1200 * 300)) 192 16,
       weightedTripleChunk 1200 300 65 (72 * 1200 * 300)
        (floorScaled (4 * 1200 + 5 * 65 - 3) (72 * 1200 * 300)) 208 16,
       weightedTripleChunk 1200 300 65 (72 * 1200 * 300)
        (floorScaled (4 * 1200 + 5 * 65 - 3) (72 * 1200 * 300)) 224 16,
       weightedTripleChunk 1200 300 65 (72 * 1200 * 300)
        (floorScaled (4 * 1200 + 5 * 65 - 3) (72 * 1200 * 300)) 240 16,
       weightedTripleChunk 1200 300 65 (72 * 1200 * 300)
        (floorScaled (4 * 1200 + 5 * 65 - 3) (72 * 1200 * 300)) 256 16,
       weightedTripleChunk 1200 300 65 (72 * 1200 * 300)
        (floorScaled (4 * 1200 + 5 * 65 - 3) (72 * 1200 * 300)) 272 16,
       weightedTripleChunk 1200 300 65 (72 * 1200 * 300)
        (floorScaled (4 * 1200 + 5 * 65 - 3) (72 * 1200 * 300)) 288 11] := rfl

theorem cell65_triple_eq :
    weightedTripleLower 1200 300 65 (72 * 1200 * 300)
      (floorScaled (4 * 1200 + 5 * 65 - 3) (72 * 1200 * 300)) = 63173295612 := by
  rw [weightedTripleLower_eq_chunks 1200 300 65 (72 * 1200 * 300)
    (floorScaled (4 * 1200 + 5 * 65 - 3) (72 * 1200 * 300)) cell65WtlLens (by decide)]
  rw [cell65_wtl_chunkList]
  simp only [
    List.sum_cons,
    List.sum_nil,
    Nat.add_zero,
    cell65_wtl_chunk_00,
    cell65_wtl_chunk_01,
    cell65_wtl_chunk_02,
    cell65_wtl_chunk_03,
    cell65_wtl_chunk_04,
    cell65_wtl_chunk_05,
    cell65_wtl_chunk_06,
    cell65_wtl_chunk_07,
    cell65_wtl_chunk_08,
    cell65_wtl_chunk_09,
    cell65_wtl_chunk_10,
    cell65_wtl_chunk_11,
    cell65_wtl_chunk_12,
    cell65_wtl_chunk_13,
    cell65_wtl_chunk_14,
    cell65_wtl_chunk_15,
    cell65_wtl_chunk_16,
    cell65_wtl_chunk_17,
    cell65_wtl_chunk_18]
  all_goals decide +kernel

def cell65TailLens : List Nat := [8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8]

theorem cell65_tail_chunkList :
    chunkSums (recursiveTailRowLower (recursiveAlphaBounds 65 1200) 160) cell65TailLens 0 =
      [recursiveTailChunk (recursiveAlphaBounds 65 1200) 160 0 8,
       recursiveTailChunk (recursiveAlphaBounds 65 1200) 160 8 8,
       recursiveTailChunk (recursiveAlphaBounds 65 1200) 160 16 8,
       recursiveTailChunk (recursiveAlphaBounds 65 1200) 160 24 8,
       recursiveTailChunk (recursiveAlphaBounds 65 1200) 160 32 8,
       recursiveTailChunk (recursiveAlphaBounds 65 1200) 160 40 8,
       recursiveTailChunk (recursiveAlphaBounds 65 1200) 160 48 8,
       recursiveTailChunk (recursiveAlphaBounds 65 1200) 160 56 8,
       recursiveTailChunk (recursiveAlphaBounds 65 1200) 160 64 8,
       recursiveTailChunk (recursiveAlphaBounds 65 1200) 160 72 8,
       recursiveTailChunk (recursiveAlphaBounds 65 1200) 160 80 8,
       recursiveTailChunk (recursiveAlphaBounds 65 1200) 160 88 8,
       recursiveTailChunk (recursiveAlphaBounds 65 1200) 160 96 8,
       recursiveTailChunk (recursiveAlphaBounds 65 1200) 160 104 8,
       recursiveTailChunk (recursiveAlphaBounds 65 1200) 160 112 8,
       recursiveTailChunk (recursiveAlphaBounds 65 1200) 160 120 8,
       recursiveTailChunk (recursiveAlphaBounds 65 1200) 160 128 8,
       recursiveTailChunk (recursiveAlphaBounds 65 1200) 160 136 8,
       recursiveTailChunk (recursiveAlphaBounds 65 1200) 160 144 8,
       recursiveTailChunk (recursiveAlphaBounds 65 1200) 160 152 8] := rfl

theorem cell65_tail_eq :
    recursiveTailLower (recursiveAlphaBounds 65 1200) 160 = 134961217800 := by
  rw [recursiveTailLower_eq_chunks (recursiveAlphaBounds 65 1200) 160 cell65TailLens (by decide)]
  have hguard : 0 < (recursiveAlphaBounds 65 1200).gammaMin ∧
      (recursiveAlphaBounds 65 1200).tauMax < (recursiveAlphaBounds 65 1200).aMin := by
    decide
  rw [if_pos hguard]
  rw [cell65_tail_chunkList]
  simp only [
    List.sum_cons,
    List.sum_nil,
    Nat.add_zero,
    cell65_tail_chunk_00,
    cell65_tail_chunk_01,
    cell65_tail_chunk_02,
    cell65_tail_chunk_03,
    cell65_tail_chunk_04,
    cell65_tail_chunk_05,
    cell65_tail_chunk_06,
    cell65_tail_chunk_07,
    cell65_tail_chunk_08,
    cell65_tail_chunk_09,
    cell65_tail_chunk_10,
    cell65_tail_chunk_11,
    cell65_tail_chunk_12,
    cell65_tail_chunk_13,
    cell65_tail_chunk_14,
    cell65_tail_chunk_15,
    cell65_tail_chunk_16,
    cell65_tail_chunk_17,
    cell65_tail_chunk_18,
    cell65_tail_chunk_19]
  all_goals decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cell65_recursiveCellData :
    Landau.recursiveCellData 1200 300 160 65 = ⟨790119659675, 134961217800, 73987335451⟩ := by
  dsimp only [Landau.recursiveCellData]
  have hcut : ¬(122 * 12 * 1200 ≤ 100 * (14 * 1200 + 65) ∨ 1200 ≤ 65 + 1) := by decide
  have hwidth : ¬(4 * 1200 + 5 * 65 - 3 = 0) := by decide
  rw [if_neg hcut, if_neg hwidth]
  rw [cell65_triple_eq, cell65_tail_eq] <;> decide +kernel



private theorem oneCellRange (start : ℕ) :
    recursiveCertificateDataRange 1200 300 160 start 1 =
      (let cell := recursiveCellData 1200 300 160 start
       { savingSum := 0 + cell.saving
         tailSum := 0 + cell.tail
         a3Sum := 0 + cell.a3
         positive := 0 + if 0 < cell.saving then 1 else 0 }) := rfl

theorem cell65_certificateDataRange : recursiveCertificateDataRange 1200 300 160 65 1 = ⟨790119659675, 134961217800, 73987335451, 1⟩ := by
  rw [oneCellRange, cell65_recursiveCellData] <;> decide +kernel

end Landau.Cell65Replay
