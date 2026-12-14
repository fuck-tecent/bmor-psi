import Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCell1.ChunkReduction

/-
SPDX-License-Identifier: Apache-2.0
Kernel replay of the canonical Landau grid.
https://github.com/CGandGameEngineLearner/landau-fourth-problem-1.323/blob/42cd8945093d9c82379dc9193b2e5fb6c8758c78/lean/Landau/HarmanRecursiveCertificate.lean
-/

namespace Landau.Cell16Replay

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cell16_wtl_chunk_00 :
    weightedTripleChunk 1200 300 16 (72 * 1200 * 300)
        (floorScaled (4 * 1200 + 5 * 16 - 3) (72 * 1200 * 300)) 0 16 = 16696288 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cell16_wtl_chunk_01 :
    weightedTripleChunk 1200 300 16 (72 * 1200 * 300)
        (floorScaled (4 * 1200 + 5 * 16 - 3) (72 * 1200 * 300)) 16 16 = 111204259 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cell16_wtl_chunk_02 :
    weightedTripleChunk 1200 300 16 (72 * 1200 * 300)
        (floorScaled (4 * 1200 + 5 * 16 - 3) (72 * 1200 * 300)) 32 16 = 284883868 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cell16_wtl_chunk_03 :
    weightedTripleChunk 1200 300 16 (72 * 1200 * 300)
        (floorScaled (4 * 1200 + 5 * 16 - 3) (72 * 1200 * 300)) 48 16 = 523475652 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cell16_wtl_chunk_04 :
    weightedTripleChunk 1200 300 16 (72 * 1200 * 300)
        (floorScaled (4 * 1200 + 5 * 16 - 3) (72 * 1200 * 300)) 64 16 = 815008112 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cell16_wtl_chunk_05 :
    weightedTripleChunk 1200 300 16 (72 * 1200 * 300)
        (floorScaled (4 * 1200 + 5 * 16 - 3) (72 * 1200 * 300)) 80 16 = 1149413695 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cell16_wtl_chunk_06 :
    weightedTripleChunk 1200 300 16 (72 * 1200 * 300)
        (floorScaled (4 * 1200 + 5 * 16 - 3) (72 * 1200 * 300)) 96 16 = 1518214274 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cell16_wtl_chunk_07 :
    weightedTripleChunk 1200 300 16 (72 * 1200 * 300)
        (floorScaled (4 * 1200 + 5 * 16 - 3) (72 * 1200 * 300)) 112 16 = 1914262518 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cell16_wtl_chunk_08 :
    weightedTripleChunk 1200 300 16 (72 * 1200 * 300)
        (floorScaled (4 * 1200 + 5 * 16 - 3) (72 * 1200 * 300)) 128 16 = 2331528365 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cell16_wtl_chunk_09 :
    weightedTripleChunk 1200 300 16 (72 * 1200 * 300)
        (floorScaled (4 * 1200 + 5 * 16 - 3) (72 * 1200 * 300)) 144 16 = 2764206317 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cell16_wtl_chunk_10 :
    weightedTripleChunk 1200 300 16 (72 * 1200 * 300)
        (floorScaled (4 * 1200 + 5 * 16 - 3) (72 * 1200 * 300)) 160 16 = 3176220560 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cell16_wtl_chunk_11 :
    weightedTripleChunk 1200 300 16 (72 * 1200 * 300)
        (floorScaled (4 * 1200 + 5 * 16 - 3) (72 * 1200 * 300)) 176 16 = 3524418844 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cell16_wtl_chunk_12 :
    weightedTripleChunk 1200 300 16 (72 * 1200 * 300)
        (floorScaled (4 * 1200 + 5 * 16 - 3) (72 * 1200 * 300)) 192 16 = 3809818126 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cell16_wtl_chunk_13 :
    weightedTripleChunk 1200 300 16 (72 * 1200 * 300)
        (floorScaled (4 * 1200 + 5 * 16 - 3) (72 * 1200 * 300)) 208 16 = 4036300746 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cell16_wtl_chunk_14 :
    weightedTripleChunk 1200 300 16 (72 * 1200 * 300)
        (floorScaled (4 * 1200 + 5 * 16 - 3) (72 * 1200 * 300)) 224 16 = 4207312524 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cell16_wtl_chunk_15 :
    weightedTripleChunk 1200 300 16 (72 * 1200 * 300)
        (floorScaled (4 * 1200 + 5 * 16 - 3) (72 * 1200 * 300)) 240 16 = 4325902956 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cell16_wtl_chunk_16 :
    weightedTripleChunk 1200 300 16 (72 * 1200 * 300)
        (floorScaled (4 * 1200 + 5 * 16 - 3) (72 * 1200 * 300)) 256 16 = 4394759548 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cell16_wtl_chunk_17 :
    weightedTripleChunk 1200 300 16 (72 * 1200 * 300)
        (floorScaled (4 * 1200 + 5 * 16 - 3) (72 * 1200 * 300)) 272 16 = 4416237032 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cell16_wtl_chunk_18 :
    weightedTripleChunk 1200 300 16 (72 * 1200 * 300)
        (floorScaled (4 * 1200 + 5 * 16 - 3) (72 * 1200 * 300)) 288 11 = 3024990031 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cell16_tail_chunk_00 :
    recursiveTailChunk (recursiveAlphaBounds 16 1200) 160 0 8 = 1875147224 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cell16_tail_chunk_01 :
    recursiveTailChunk (recursiveAlphaBounds 16 1200) 160 8 8 = 1869463839 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cell16_tail_chunk_02 :
    recursiveTailChunk (recursiveAlphaBounds 16 1200) 160 16 8 = 1861619066 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cell16_tail_chunk_03 :
    recursiveTailChunk (recursiveAlphaBounds 16 1200) 160 24 8 = 1856992450 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cell16_tail_chunk_04 :
    recursiveTailChunk (recursiveAlphaBounds 16 1200) 160 32 8 = 1848028859 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cell16_tail_chunk_05 :
    recursiveTailChunk (recursiveAlphaBounds 16 1200) 160 40 8 = 1845558174 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cell16_tail_chunk_06 :
    recursiveTailChunk (recursiveAlphaBounds 16 1200) 160 48 8 = 1834392890 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cell16_tail_chunk_07 :
    recursiveTailChunk (recursiveAlphaBounds 16 1200) 160 56 8 = 1831911789 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cell16_tail_chunk_08 :
    recursiveTailChunk (recursiveAlphaBounds 16 1200) 160 64 8 = 1821782826 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cell16_tail_chunk_09 :
    recursiveTailChunk (recursiveAlphaBounds 16 1200) 160 72 8 = 1818198739 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cell16_tail_chunk_10 :
    recursiveTailChunk (recursiveAlphaBounds 16 1200) 160 80 8 = 1809130365 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cell16_tail_chunk_11 :
    recursiveTailChunk (recursiveAlphaBounds 16 1200) 160 88 8 = 1804436809 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cell16_tail_chunk_12 :
    recursiveTailChunk (recursiveAlphaBounds 16 1200) 160 96 8 = 1797525275 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cell16_tail_chunk_13 :
    recursiveTailChunk (recursiveAlphaBounds 16 1200) 160 104 8 = 1790611548 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cell16_tail_chunk_14 :
    recursiveTailChunk (recursiveAlphaBounds 16 1200) 160 112 8 = 1785890044 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cell16_tail_chunk_15 :
    recursiveTailChunk (recursiveAlphaBounds 16 1200) 160 120 8 = 1776739395 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cell16_tail_chunk_16 :
    recursiveTailChunk (recursiveAlphaBounds 16 1200) 160 128 8 = 1768476118 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cell16_tail_chunk_17 :
    recursiveTailChunk (recursiveAlphaBounds 16 1200) 160 136 8 = 1755384945 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cell16_tail_chunk_18 :
    recursiveTailChunk (recursiveAlphaBounds 16 1200) 160 144 8 = 1752837768 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cell16_tail_chunk_19 :
    recursiveTailChunk (recursiveAlphaBounds 16 1200) 160 152 8 = 1742481954 := by
  decide +kernel

/-!
Generated by `CellEntry/gen_cell1_leaves.py`; do not edit.

Rows of `weightedTripleLower 1200 300 16`: 19 blocks.
Outer steps of `recursiveTailLower`: 20 blocks.
-/

def cell16WtlLens : List Nat := [16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 11]

theorem cell16_wtl_chunkList :
    chunkSums (fun index => weightedTripleRowTerm 1200 300 16 (72 * 1200 * 300)
        (floorScaled (4 * 1200 + 5 * 16 - 3) (72 * 1200 * 300)) (index + 1))
      cell16WtlLens 0 =
      [weightedTripleChunk 1200 300 16 (72 * 1200 * 300)
        (floorScaled (4 * 1200 + 5 * 16 - 3) (72 * 1200 * 300)) 0 16,
       weightedTripleChunk 1200 300 16 (72 * 1200 * 300)
        (floorScaled (4 * 1200 + 5 * 16 - 3) (72 * 1200 * 300)) 16 16,
       weightedTripleChunk 1200 300 16 (72 * 1200 * 300)
        (floorScaled (4 * 1200 + 5 * 16 - 3) (72 * 1200 * 300)) 32 16,
       weightedTripleChunk 1200 300 16 (72 * 1200 * 300)
        (floorScaled (4 * 1200 + 5 * 16 - 3) (72 * 1200 * 300)) 48 16,
       weightedTripleChunk 1200 300 16 (72 * 1200 * 300)
        (floorScaled (4 * 1200 + 5 * 16 - 3) (72 * 1200 * 300)) 64 16,
       weightedTripleChunk 1200 300 16 (72 * 1200 * 300)
        (floorScaled (4 * 1200 + 5 * 16 - 3) (72 * 1200 * 300)) 80 16,
       weightedTripleChunk 1200 300 16 (72 * 1200 * 300)
        (floorScaled (4 * 1200 + 5 * 16 - 3) (72 * 1200 * 300)) 96 16,
       weightedTripleChunk 1200 300 16 (72 * 1200 * 300)
        (floorScaled (4 * 1200 + 5 * 16 - 3) (72 * 1200 * 300)) 112 16,
       weightedTripleChunk 1200 300 16 (72 * 1200 * 300)
        (floorScaled (4 * 1200 + 5 * 16 - 3) (72 * 1200 * 300)) 128 16,
       weightedTripleChunk 1200 300 16 (72 * 1200 * 300)
        (floorScaled (4 * 1200 + 5 * 16 - 3) (72 * 1200 * 300)) 144 16,
       weightedTripleChunk 1200 300 16 (72 * 1200 * 300)
        (floorScaled (4 * 1200 + 5 * 16 - 3) (72 * 1200 * 300)) 160 16,
       weightedTripleChunk 1200 300 16 (72 * 1200 * 300)
        (floorScaled (4 * 1200 + 5 * 16 - 3) (72 * 1200 * 300)) 176 16,
       weightedTripleChunk 1200 300 16 (72 * 1200 * 300)
        (floorScaled (4 * 1200 + 5 * 16 - 3) (72 * 1200 * 300)) 192 16,
       weightedTripleChunk 1200 300 16 (72 * 1200 * 300)
        (floorScaled (4 * 1200 + 5 * 16 - 3) (72 * 1200 * 300)) 208 16,
       weightedTripleChunk 1200 300 16 (72 * 1200 * 300)
        (floorScaled (4 * 1200 + 5 * 16 - 3) (72 * 1200 * 300)) 224 16,
       weightedTripleChunk 1200 300 16 (72 * 1200 * 300)
        (floorScaled (4 * 1200 + 5 * 16 - 3) (72 * 1200 * 300)) 240 16,
       weightedTripleChunk 1200 300 16 (72 * 1200 * 300)
        (floorScaled (4 * 1200 + 5 * 16 - 3) (72 * 1200 * 300)) 256 16,
       weightedTripleChunk 1200 300 16 (72 * 1200 * 300)
        (floorScaled (4 * 1200 + 5 * 16 - 3) (72 * 1200 * 300)) 272 16,
       weightedTripleChunk 1200 300 16 (72 * 1200 * 300)
        (floorScaled (4 * 1200 + 5 * 16 - 3) (72 * 1200 * 300)) 288 11] := rfl

theorem cell16_triple_eq :
    weightedTripleLower 1200 300 16 (72 * 1200 * 300)
      (floorScaled (4 * 1200 + 5 * 16 - 3) (72 * 1200 * 300)) = 46344853715 := by
  rw [weightedTripleLower_eq_chunks 1200 300 16 (72 * 1200 * 300)
    (floorScaled (4 * 1200 + 5 * 16 - 3) (72 * 1200 * 300)) cell16WtlLens (by decide)]
  rw [cell16_wtl_chunkList]
  simp only [
    List.sum_cons,
    List.sum_nil,
    Nat.add_zero,
    cell16_wtl_chunk_00,
    cell16_wtl_chunk_01,
    cell16_wtl_chunk_02,
    cell16_wtl_chunk_03,
    cell16_wtl_chunk_04,
    cell16_wtl_chunk_05,
    cell16_wtl_chunk_06,
    cell16_wtl_chunk_07,
    cell16_wtl_chunk_08,
    cell16_wtl_chunk_09,
    cell16_wtl_chunk_10,
    cell16_wtl_chunk_11,
    cell16_wtl_chunk_12,
    cell16_wtl_chunk_13,
    cell16_wtl_chunk_14,
    cell16_wtl_chunk_15,
    cell16_wtl_chunk_16,
    cell16_wtl_chunk_17,
    cell16_wtl_chunk_18]
  all_goals decide +kernel

def cell16TailLens : List Nat := [8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8]

theorem cell16_tail_chunkList :
    chunkSums (recursiveTailRowLower (recursiveAlphaBounds 16 1200) 160) cell16TailLens 0 =
      [recursiveTailChunk (recursiveAlphaBounds 16 1200) 160 0 8,
       recursiveTailChunk (recursiveAlphaBounds 16 1200) 160 8 8,
       recursiveTailChunk (recursiveAlphaBounds 16 1200) 160 16 8,
       recursiveTailChunk (recursiveAlphaBounds 16 1200) 160 24 8,
       recursiveTailChunk (recursiveAlphaBounds 16 1200) 160 32 8,
       recursiveTailChunk (recursiveAlphaBounds 16 1200) 160 40 8,
       recursiveTailChunk (recursiveAlphaBounds 16 1200) 160 48 8,
       recursiveTailChunk (recursiveAlphaBounds 16 1200) 160 56 8,
       recursiveTailChunk (recursiveAlphaBounds 16 1200) 160 64 8,
       recursiveTailChunk (recursiveAlphaBounds 16 1200) 160 72 8,
       recursiveTailChunk (recursiveAlphaBounds 16 1200) 160 80 8,
       recursiveTailChunk (recursiveAlphaBounds 16 1200) 160 88 8,
       recursiveTailChunk (recursiveAlphaBounds 16 1200) 160 96 8,
       recursiveTailChunk (recursiveAlphaBounds 16 1200) 160 104 8,
       recursiveTailChunk (recursiveAlphaBounds 16 1200) 160 112 8,
       recursiveTailChunk (recursiveAlphaBounds 16 1200) 160 120 8,
       recursiveTailChunk (recursiveAlphaBounds 16 1200) 160 128 8,
       recursiveTailChunk (recursiveAlphaBounds 16 1200) 160 136 8,
       recursiveTailChunk (recursiveAlphaBounds 16 1200) 160 144 8,
       recursiveTailChunk (recursiveAlphaBounds 16 1200) 160 152 8] := rfl

theorem cell16_tail_eq :
    recursiveTailLower (recursiveAlphaBounds 16 1200) 160 = 36246610077 := by
  rw [recursiveTailLower_eq_chunks (recursiveAlphaBounds 16 1200) 160 cell16TailLens (by decide)]
  have hguard : 0 < (recursiveAlphaBounds 16 1200).gammaMin ∧
      (recursiveAlphaBounds 16 1200).tauMax < (recursiveAlphaBounds 16 1200).aMin := by
    decide
  rw [if_pos hguard]
  rw [cell16_tail_chunkList]
  simp only [
    List.sum_cons,
    List.sum_nil,
    Nat.add_zero,
    cell16_tail_chunk_00,
    cell16_tail_chunk_01,
    cell16_tail_chunk_02,
    cell16_tail_chunk_03,
    cell16_tail_chunk_04,
    cell16_tail_chunk_05,
    cell16_tail_chunk_06,
    cell16_tail_chunk_07,
    cell16_tail_chunk_08,
    cell16_tail_chunk_09,
    cell16_tail_chunk_10,
    cell16_tail_chunk_11,
    cell16_tail_chunk_12,
    cell16_tail_chunk_13,
    cell16_tail_chunk_14,
    cell16_tail_chunk_15,
    cell16_tail_chunk_16,
    cell16_tail_chunk_17,
    cell16_tail_chunk_18,
    cell16_tail_chunk_19]
  all_goals decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cell16_recursiveCellData :
    Landau.recursiveCellData 1200 300 160 16 = ⟨731836167459, 36246610077, 54120490282⟩ := by
  dsimp only [Landau.recursiveCellData]
  have hcut : ¬(122 * 12 * 1200 ≤ 100 * (14 * 1200 + 16) ∨ 1200 ≤ 16 + 1) := by decide
  have hwidth : ¬(4 * 1200 + 5 * 16 - 3 = 0) := by decide
  rw [if_neg hcut, if_neg hwidth]
  rw [cell16_triple_eq, cell16_tail_eq] <;> decide +kernel



private theorem oneCellRange (start : ℕ) :
    recursiveCertificateDataRange 1200 300 160 start 1 =
      (let cell := recursiveCellData 1200 300 160 start
       { savingSum := 0 + cell.saving
         tailSum := 0 + cell.tail
         a3Sum := 0 + cell.a3
         positive := 0 + if 0 < cell.saving then 1 else 0 }) := rfl

theorem cell16_certificateDataRange : recursiveCertificateDataRange 1200 300 160 16 1 = ⟨731836167459, 36246610077, 54120490282, 1⟩ := by
  rw [oneCellRange, cell16_recursiveCellData] <;> decide +kernel

end Landau.Cell16Replay

namespace Landau.Cell17Replay

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cell17_wtl_chunk_00 :
    weightedTripleChunk 1200 300 17 (72 * 1200 * 300)
        (floorScaled (4 * 1200 + 5 * 17 - 3) (72 * 1200 * 300)) 0 16 = 16802966 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cell17_wtl_chunk_01 :
    weightedTripleChunk 1200 300 17 (72 * 1200 * 300)
        (floorScaled (4 * 1200 + 5 * 17 - 3) (72 * 1200 * 300)) 16 16 = 111904012 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cell17_wtl_chunk_02 :
    weightedTripleChunk 1200 300 17 (72 * 1200 * 300)
        (floorScaled (4 * 1200 + 5 * 17 - 3) (72 * 1200 * 300)) 32 16 = 286646944 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cell17_wtl_chunk_03 :
    weightedTripleChunk 1200 300 17 (72 * 1200 * 300)
        (floorScaled (4 * 1200 + 5 * 17 - 3) (72 * 1200 * 300)) 48 16 = 526662274 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cell17_wtl_chunk_04 :
    weightedTripleChunk 1200 300 17 (72 * 1200 * 300)
        (floorScaled (4 * 1200 + 5 * 17 - 3) (72 * 1200 * 300)) 64 16 = 819889971 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cell17_wtl_chunk_05 :
    weightedTripleChunk 1200 300 17 (72 * 1200 * 300)
        (floorScaled (4 * 1200 + 5 * 17 - 3) (72 * 1200 * 300)) 80 16 = 1156191225 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cell17_wtl_chunk_06 :
    weightedTripleChunk 1200 300 17 (72 * 1200 * 300)
        (floorScaled (4 * 1200 + 5 * 17 - 3) (72 * 1200 * 300)) 96 16 = 1527030551 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cell17_wtl_chunk_07 :
    weightedTripleChunk 1200 300 17 (72 * 1200 * 300)
        (floorScaled (4 * 1200 + 5 * 17 - 3) (72 * 1200 * 300)) 112 16 = 1925214489 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cell17_wtl_chunk_08 :
    weightedTripleChunk 1200 300 17 (72 * 1200 * 300)
        (floorScaled (4 * 1200 + 5 * 17 - 3) (72 * 1200 * 300)) 128 16 = 2344675958 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cell17_wtl_chunk_09 :
    weightedTripleChunk 1200 300 17 (72 * 1200 * 300)
        (floorScaled (4 * 1200 + 5 * 17 - 3) (72 * 1200 * 300)) 144 16 = 2779663628 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cell17_wtl_chunk_10 :
    weightedTripleChunk 1200 300 17 (72 * 1200 * 300)
        (floorScaled (4 * 1200 + 5 * 17 - 3) (72 * 1200 * 300)) 160 16 = 3194853341 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cell17_wtl_chunk_11 :
    weightedTripleChunk 1200 300 17 (72 * 1200 * 300)
        (floorScaled (4 * 1200 + 5 * 17 - 3) (72 * 1200 * 300)) 176 16 = 3546141236 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cell17_wtl_chunk_12 :
    weightedTripleChunk 1200 300 17 (72 * 1200 * 300)
        (floorScaled (4 * 1200 + 5 * 17 - 3) (72 * 1200 * 300)) 192 16 = 3834266494 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cell17_wtl_chunk_13 :
    weightedTripleChunk 1200 300 17 (72 * 1200 * 300)
        (floorScaled (4 * 1200 + 5 * 17 - 3) (72 * 1200 * 300)) 208 16 = 4063142295 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cell17_wtl_chunk_14 :
    weightedTripleChunk 1200 300 17 (72 * 1200 * 300)
        (floorScaled (4 * 1200 + 5 * 17 - 3) (72 * 1200 * 300)) 224 16 = 4236241634 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cell17_wtl_chunk_15 :
    weightedTripleChunk 1200 300 17 (72 * 1200 * 300)
        (floorScaled (4 * 1200 + 5 * 17 - 3) (72 * 1200 * 300)) 240 16 = 4356637917 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cell17_wtl_chunk_16 :
    weightedTripleChunk 1200 300 17 (72 * 1200 * 300)
        (floorScaled (4 * 1200 + 5 * 17 - 3) (72 * 1200 * 300)) 256 16 = 4427039680 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cell17_wtl_chunk_17 :
    weightedTripleChunk 1200 300 17 (72 * 1200 * 300)
        (floorScaled (4 * 1200 + 5 * 17 - 3) (72 * 1200 * 300)) 272 16 = 4449820086 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cell17_wtl_chunk_18 :
    weightedTripleChunk 1200 300 17 (72 * 1200 * 300)
        (floorScaled (4 * 1200 + 5 * 17 - 3) (72 * 1200 * 300)) 288 11 = 3048716063 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cell17_tail_chunk_00 :
    recursiveTailChunk (recursiveAlphaBounds 17 1200) 160 0 8 = 1993326935 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cell17_tail_chunk_01 :
    recursiveTailChunk (recursiveAlphaBounds 17 1200) 160 8 8 = 1985969399 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cell17_tail_chunk_02 :
    recursiveTailChunk (recursiveAlphaBounds 17 1200) 160 16 8 = 1978608393 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cell17_tail_chunk_03 :
    recursiveTailChunk (recursiveAlphaBounds 17 1200) 160 24 8 = 1972376690 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cell17_tail_chunk_04 :
    recursiveTailChunk (recursiveAlphaBounds 17 1200) 160 32 8 = 1963832571 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cell17_tail_chunk_05 :
    recursiveTailChunk (recursiveAlphaBounds 17 1200) 160 40 8 = 1957570336 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cell17_tail_chunk_06 :
    recursiveTailChunk (recursiveAlphaBounds 17 1200) 160 48 8 = 1948994640 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cell17_tail_chunk_07 :
    recursiveTailChunk (recursiveAlphaBounds 17 1200) 160 56 8 = 1942712839 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cell17_tail_chunk_08 :
    recursiveTailChunk (recursiveAlphaBounds 17 1200) 160 64 8 = 1934098308 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cell17_tail_chunk_09 :
    recursiveTailChunk (recursiveAlphaBounds 17 1200) 160 72 8 = 1928947278 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cell17_tail_chunk_10 :
    recursiveTailChunk (recursiveAlphaBounds 17 1200) 160 80 8 = 1919131851 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cell17_tail_chunk_11 :
    recursiveTailChunk (recursiveAlphaBounds 17 1200) 160 88 8 = 1913965189 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cell17_tail_chunk_12 :
    recursiveTailChunk (recursiveAlphaBounds 17 1200) 160 96 8 = 1904106023 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cell17_tail_chunk_13 :
    recursiveTailChunk (recursiveAlphaBounds 17 1200) 160 104 8 = 1900088593 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cell17_tail_chunk_14 :
    recursiveTailChunk (recursiveAlphaBounds 17 1200) 160 112 8 = 1889016737 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cell17_tail_chunk_15 :
    recursiveTailChunk (recursiveAlphaBounds 17 1200) 160 120 8 = 1884989140 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cell17_tail_chunk_16 :
    recursiveTailChunk (recursiveAlphaBounds 17 1200) 160 128 8 = 1870912752 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cell17_tail_chunk_17 :
    recursiveTailChunk (recursiveAlphaBounds 17 1200) 160 136 8 = 1863110283 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cell17_tail_chunk_18 :
    recursiveTailChunk (recursiveAlphaBounds 17 1200) 160 144 8 = 1850741560 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cell17_tail_chunk_19 :
    recursiveTailChunk (recursiveAlphaBounds 17 1200) 160 152 8 = 1847853284 := by
  decide +kernel

/-!
Generated by `CellEntry/gen_cell1_leaves.py`; do not edit.

Rows of `weightedTripleLower 1200 300 17`: 19 blocks.
Outer steps of `recursiveTailLower`: 20 blocks.
-/

def cell17WtlLens : List Nat := [16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 11]

theorem cell17_wtl_chunkList :
    chunkSums (fun index => weightedTripleRowTerm 1200 300 17 (72 * 1200 * 300)
        (floorScaled (4 * 1200 + 5 * 17 - 3) (72 * 1200 * 300)) (index + 1))
      cell17WtlLens 0 =
      [weightedTripleChunk 1200 300 17 (72 * 1200 * 300)
        (floorScaled (4 * 1200 + 5 * 17 - 3) (72 * 1200 * 300)) 0 16,
       weightedTripleChunk 1200 300 17 (72 * 1200 * 300)
        (floorScaled (4 * 1200 + 5 * 17 - 3) (72 * 1200 * 300)) 16 16,
       weightedTripleChunk 1200 300 17 (72 * 1200 * 300)
        (floorScaled (4 * 1200 + 5 * 17 - 3) (72 * 1200 * 300)) 32 16,
       weightedTripleChunk 1200 300 17 (72 * 1200 * 300)
        (floorScaled (4 * 1200 + 5 * 17 - 3) (72 * 1200 * 300)) 48 16,
       weightedTripleChunk 1200 300 17 (72 * 1200 * 300)
        (floorScaled (4 * 1200 + 5 * 17 - 3) (72 * 1200 * 300)) 64 16,
       weightedTripleChunk 1200 300 17 (72 * 1200 * 300)
        (floorScaled (4 * 1200 + 5 * 17 - 3) (72 * 1200 * 300)) 80 16,
       weightedTripleChunk 1200 300 17 (72 * 1200 * 300)
        (floorScaled (4 * 1200 + 5 * 17 - 3) (72 * 1200 * 300)) 96 16,
       weightedTripleChunk 1200 300 17 (72 * 1200 * 300)
        (floorScaled (4 * 1200 + 5 * 17 - 3) (72 * 1200 * 300)) 112 16,
       weightedTripleChunk 1200 300 17 (72 * 1200 * 300)
        (floorScaled (4 * 1200 + 5 * 17 - 3) (72 * 1200 * 300)) 128 16,
       weightedTripleChunk 1200 300 17 (72 * 1200 * 300)
        (floorScaled (4 * 1200 + 5 * 17 - 3) (72 * 1200 * 300)) 144 16,
       weightedTripleChunk 1200 300 17 (72 * 1200 * 300)
        (floorScaled (4 * 1200 + 5 * 17 - 3) (72 * 1200 * 300)) 160 16,
       weightedTripleChunk 1200 300 17 (72 * 1200 * 300)
        (floorScaled (4 * 1200 + 5 * 17 - 3) (72 * 1200 * 300)) 176 16,
       weightedTripleChunk 1200 300 17 (72 * 1200 * 300)
        (floorScaled (4 * 1200 + 5 * 17 - 3) (72 * 1200 * 300)) 192 16,
       weightedTripleChunk 1200 300 17 (72 * 1200 * 300)
        (floorScaled (4 * 1200 + 5 * 17 - 3) (72 * 1200 * 300)) 208 16,
       weightedTripleChunk 1200 300 17 (72 * 1200 * 300)
        (floorScaled (4 * 1200 + 5 * 17 - 3) (72 * 1200 * 300)) 224 16,
       weightedTripleChunk 1200 300 17 (72 * 1200 * 300)
        (floorScaled (4 * 1200 + 5 * 17 - 3) (72 * 1200 * 300)) 240 16,
       weightedTripleChunk 1200 300 17 (72 * 1200 * 300)
        (floorScaled (4 * 1200 + 5 * 17 - 3) (72 * 1200 * 300)) 256 16,
       weightedTripleChunk 1200 300 17 (72 * 1200 * 300)
        (floorScaled (4 * 1200 + 5 * 17 - 3) (72 * 1200 * 300)) 272 16,
       weightedTripleChunk 1200 300 17 (72 * 1200 * 300)
        (floorScaled (4 * 1200 + 5 * 17 - 3) (72 * 1200 * 300)) 288 11] := rfl

theorem cell17_triple_eq :
    weightedTripleLower 1200 300 17 (72 * 1200 * 300)
      (floorScaled (4 * 1200 + 5 * 17 - 3) (72 * 1200 * 300)) = 46651540764 := by
  rw [weightedTripleLower_eq_chunks 1200 300 17 (72 * 1200 * 300)
    (floorScaled (4 * 1200 + 5 * 17 - 3) (72 * 1200 * 300)) cell17WtlLens (by decide)]
  rw [cell17_wtl_chunkList]
  simp only [
    List.sum_cons,
    List.sum_nil,
    Nat.add_zero,
    cell17_wtl_chunk_00,
    cell17_wtl_chunk_01,
    cell17_wtl_chunk_02,
    cell17_wtl_chunk_03,
    cell17_wtl_chunk_04,
    cell17_wtl_chunk_05,
    cell17_wtl_chunk_06,
    cell17_wtl_chunk_07,
    cell17_wtl_chunk_08,
    cell17_wtl_chunk_09,
    cell17_wtl_chunk_10,
    cell17_wtl_chunk_11,
    cell17_wtl_chunk_12,
    cell17_wtl_chunk_13,
    cell17_wtl_chunk_14,
    cell17_wtl_chunk_15,
    cell17_wtl_chunk_16,
    cell17_wtl_chunk_17,
    cell17_wtl_chunk_18]
  all_goals decide +kernel

def cell17TailLens : List Nat := [8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8]

theorem cell17_tail_chunkList :
    chunkSums (recursiveTailRowLower (recursiveAlphaBounds 17 1200) 160) cell17TailLens 0 =
      [recursiveTailChunk (recursiveAlphaBounds 17 1200) 160 0 8,
       recursiveTailChunk (recursiveAlphaBounds 17 1200) 160 8 8,
       recursiveTailChunk (recursiveAlphaBounds 17 1200) 160 16 8,
       recursiveTailChunk (recursiveAlphaBounds 17 1200) 160 24 8,
       recursiveTailChunk (recursiveAlphaBounds 17 1200) 160 32 8,
       recursiveTailChunk (recursiveAlphaBounds 17 1200) 160 40 8,
       recursiveTailChunk (recursiveAlphaBounds 17 1200) 160 48 8,
       recursiveTailChunk (recursiveAlphaBounds 17 1200) 160 56 8,
       recursiveTailChunk (recursiveAlphaBounds 17 1200) 160 64 8,
       recursiveTailChunk (recursiveAlphaBounds 17 1200) 160 72 8,
       recursiveTailChunk (recursiveAlphaBounds 17 1200) 160 80 8,
       recursiveTailChunk (recursiveAlphaBounds 17 1200) 160 88 8,
       recursiveTailChunk (recursiveAlphaBounds 17 1200) 160 96 8,
       recursiveTailChunk (recursiveAlphaBounds 17 1200) 160 104 8,
       recursiveTailChunk (recursiveAlphaBounds 17 1200) 160 112 8,
       recursiveTailChunk (recursiveAlphaBounds 17 1200) 160 120 8,
       recursiveTailChunk (recursiveAlphaBounds 17 1200) 160 128 8,
       recursiveTailChunk (recursiveAlphaBounds 17 1200) 160 136 8,
       recursiveTailChunk (recursiveAlphaBounds 17 1200) 160 144 8,
       recursiveTailChunk (recursiveAlphaBounds 17 1200) 160 152 8] := rfl

theorem cell17_tail_eq :
    recursiveTailLower (recursiveAlphaBounds 17 1200) 160 = 38450352801 := by
  rw [recursiveTailLower_eq_chunks (recursiveAlphaBounds 17 1200) 160 cell17TailLens (by decide)]
  have hguard : 0 < (recursiveAlphaBounds 17 1200).gammaMin ∧
      (recursiveAlphaBounds 17 1200).tauMax < (recursiveAlphaBounds 17 1200).aMin := by
    decide
  rw [if_pos hguard]
  rw [cell17_tail_chunkList]
  simp only [
    List.sum_cons,
    List.sum_nil,
    Nat.add_zero,
    cell17_tail_chunk_00,
    cell17_tail_chunk_01,
    cell17_tail_chunk_02,
    cell17_tail_chunk_03,
    cell17_tail_chunk_04,
    cell17_tail_chunk_05,
    cell17_tail_chunk_06,
    cell17_tail_chunk_07,
    cell17_tail_chunk_08,
    cell17_tail_chunk_09,
    cell17_tail_chunk_10,
    cell17_tail_chunk_11,
    cell17_tail_chunk_12,
    cell17_tail_chunk_13,
    cell17_tail_chunk_14,
    cell17_tail_chunk_15,
    cell17_tail_chunk_16,
    cell17_tail_chunk_17,
    cell17_tail_chunk_18,
    cell17_tail_chunk_19]
  all_goals decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cell17_recursiveCellData :
    Landau.recursiveCellData 1200 300 160 17 = ⟨733230503653, 38450352801, 54481872293⟩ := by
  dsimp only [Landau.recursiveCellData]
  have hcut : ¬(122 * 12 * 1200 ≤ 100 * (14 * 1200 + 17) ∨ 1200 ≤ 17 + 1) := by decide
  have hwidth : ¬(4 * 1200 + 5 * 17 - 3 = 0) := by decide
  rw [if_neg hcut, if_neg hwidth]
  rw [cell17_triple_eq, cell17_tail_eq] <;> decide +kernel



private theorem oneCellRange (start : ℕ) :
    recursiveCertificateDataRange 1200 300 160 start 1 =
      (let cell := recursiveCellData 1200 300 160 start
       { savingSum := 0 + cell.saving
         tailSum := 0 + cell.tail
         a3Sum := 0 + cell.a3
         positive := 0 + if 0 < cell.saving then 1 else 0 }) := rfl

theorem cell17_certificateDataRange : recursiveCertificateDataRange 1200 300 160 17 1 = ⟨733230503653, 38450352801, 54481872293, 1⟩ := by
  rw [oneCellRange, cell17_recursiveCellData] <;> decide +kernel

end Landau.Cell17Replay
