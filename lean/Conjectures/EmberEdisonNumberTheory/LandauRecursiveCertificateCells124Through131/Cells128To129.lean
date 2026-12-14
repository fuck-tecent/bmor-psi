import Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCell1.ChunkReduction

/-
SPDX-License-Identifier: Apache-2.0
Kernel replay of the canonical Landau grid.
https://github.com/CGandGameEngineLearner/landau-fourth-problem-1.323/blob/42cd8945093d9c82379dc9193b2e5fb6c8758c78/lean/Landau/HarmanRecursiveCertificate.lean
-/

namespace Landau.Cell128Replay

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cell128_wtl_chunk_00 :
    weightedTripleChunk 1200 300 128 (72 * 1200 * 300)
        (floorScaled (4 * 1200 + 5 * 128 - 3) (72 * 1200 * 300)) 0 16 = 34021559 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cell128_wtl_chunk_01 :
    weightedTripleChunk 1200 300 128 (72 * 1200 * 300)
        (floorScaled (4 * 1200 + 5 * 128 - 3) (72 * 1200 * 300)) 16 16 = 223942799 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cell128_wtl_chunk_02 :
    weightedTripleChunk 1200 300 128 (72 * 1200 * 300)
        (floorScaled (4 * 1200 + 5 * 128 - 3) (72 * 1200 * 300)) 32 16 = 566520484 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cell128_wtl_chunk_03 :
    weightedTripleChunk 1200 300 128 (72 * 1200 * 300)
        (floorScaled (4 * 1200 + 5 * 128 - 3) (72 * 1200 * 300)) 48 16 = 1028322209 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cell128_wtl_chunk_04 :
    weightedTripleChunk 1200 300 128 (72 * 1200 * 300)
        (floorScaled (4 * 1200 + 5 * 128 - 3) (72 * 1200 * 300)) 64 16 = 1582359776 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cell128_wtl_chunk_05 :
    weightedTripleChunk 1200 300 128 (72 * 1200 * 300)
        (floorScaled (4 * 1200 + 5 * 128 - 3) (72 * 1200 * 300)) 80 16 = 2206798037 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cell128_wtl_chunk_06 :
    weightedTripleChunk 1200 300 128 (72 * 1200 * 300)
        (floorScaled (4 * 1200 + 5 * 128 - 3) (72 * 1200 * 300)) 96 16 = 2883941250 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cell128_wtl_chunk_07 :
    weightedTripleChunk 1200 300 128 (72 * 1200 * 300)
        (floorScaled (4 * 1200 + 5 * 128 - 3) (72 * 1200 * 300)) 112 16 = 3599432623 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cell128_wtl_chunk_08 :
    weightedTripleChunk 1200 300 128 (72 * 1200 * 300)
        (floorScaled (4 * 1200 + 5 * 128 - 3) (72 * 1200 * 300)) 128 16 = 4341618912 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cell128_wtl_chunk_09 :
    weightedTripleChunk 1200 300 128 (72 * 1200 * 300)
        (floorScaled (4 * 1200 + 5 * 128 - 3) (72 * 1200 * 300)) 144 16 = 5101043376 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cell128_wtl_chunk_10 :
    weightedTripleChunk 1200 300 128 (72 * 1200 * 300)
        (floorScaled (4 * 1200 + 5 * 128 - 3) (72 * 1200 * 300)) 160 16 = 5870039365 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cell128_wtl_chunk_11 :
    weightedTripleChunk 1200 300 128 (72 * 1200 * 300)
        (floorScaled (4 * 1200 + 5 * 128 - 3) (72 * 1200 * 300)) 176 16 = 6636630309 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cell128_wtl_chunk_12 :
    weightedTripleChunk 1200 300 128 (72 * 1200 * 300)
        (floorScaled (4 * 1200 + 5 * 128 - 3) (72 * 1200 * 300)) 192 16 = 7331427312 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cell128_wtl_chunk_13 :
    weightedTripleChunk 1200 300 128 (72 * 1200 * 300)
        (floorScaled (4 * 1200 + 5 * 128 - 3) (72 * 1200 * 300)) 208 16 = 7917666655 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cell128_wtl_chunk_14 :
    weightedTripleChunk 1200 300 128 (72 * 1200 * 300)
        (floorScaled (4 * 1200 + 5 * 128 - 3) (72 * 1200 * 300)) 224 16 = 8402629139 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cell128_wtl_chunk_15 :
    weightedTripleChunk 1200 300 128 (72 * 1200 * 300)
        (floorScaled (4 * 1200 + 5 * 128 - 3) (72 * 1200 * 300)) 240 16 = 8793349663 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cell128_wtl_chunk_16 :
    weightedTripleChunk 1200 300 128 (72 * 1200 * 300)
        (floorScaled (4 * 1200 + 5 * 128 - 3) (72 * 1200 * 300)) 256 16 = 9095998551 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cell128_wtl_chunk_17 :
    weightedTripleChunk 1200 300 128 (72 * 1200 * 300)
        (floorScaled (4 * 1200 + 5 * 128 - 3) (72 * 1200 * 300)) 272 16 = 9315969010 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cell128_wtl_chunk_18 :
    weightedTripleChunk 1200 300 128 (72 * 1200 * 300)
        (floorScaled (4 * 1200 + 5 * 128 - 3) (72 * 1200 * 300)) 288 11 = 6491630773 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cell128_tail_chunk_00 :
    recursiveTailChunk (recursiveAlphaBounds 128 1200) 160 0 8 = 15725811117 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cell128_tail_chunk_01 :
    recursiveTailChunk (recursiveAlphaBounds 128 1200) 160 8 8 = 15318560244 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cell128_tail_chunk_02 :
    recursiveTailChunk (recursiveAlphaBounds 128 1200) 160 16 8 = 14876823790 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cell128_tail_chunk_03 :
    recursiveTailChunk (recursiveAlphaBounds 128 1200) 160 24 8 = 14468591707 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cell128_tail_chunk_04 :
    recursiveTailChunk (recursiveAlphaBounds 128 1200) 160 32 8 = 14045167533 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cell128_tail_chunk_05 :
    recursiveTailChunk (recursiveAlphaBounds 128 1200) 160 40 8 = 13626474288 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cell128_tail_chunk_06 :
    recursiveTailChunk (recursiveAlphaBounds 128 1200) 160 48 8 = 13202426011 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cell128_tail_chunk_07 :
    recursiveTailChunk (recursiveAlphaBounds 128 1200) 160 56 8 = 12772935859 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cell128_tail_chunk_08 :
    recursiveTailChunk (recursiveAlphaBounds 128 1200) 160 64 8 = 12359288901 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cell128_tail_chunk_09 :
    recursiveTailChunk (recursiveAlphaBounds 128 1200) 160 72 8 = 11918837499 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cell128_tail_chunk_10 :
    recursiveTailChunk (recursiveAlphaBounds 128 1200) 160 80 8 = 11494562555 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cell128_tail_chunk_11 :
    recursiveTailChunk (recursiveAlphaBounds 128 1200) 160 88 8 = 11076042240 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cell128_tail_chunk_12 :
    recursiveTailChunk (recursiveAlphaBounds 128 1200) 160 96 8 = 10652470364 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cell128_tail_chunk_13 :
    recursiveTailChunk (recursiveAlphaBounds 128 1200) 160 104 8 = 10212256826 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cell128_tail_chunk_14 :
    recursiveTailChunk (recursiveAlphaBounds 128 1200) 160 112 8 = 9789600211 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cell128_tail_chunk_15 :
    recursiveTailChunk (recursiveAlphaBounds 128 1200) 160 120 8 = 9361760079 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cell128_tail_chunk_16 :
    recursiveTailChunk (recursiveAlphaBounds 128 1200) 160 128 8 = 8940656726 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cell128_tail_chunk_17 :
    recursiveTailChunk (recursiveAlphaBounds 128 1200) 160 136 8 = 8490335232 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cell128_tail_chunk_18 :
    recursiveTailChunk (recursiveAlphaBounds 128 1200) 160 144 8 = 8070908970 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cell128_tail_chunk_19 :
    recursiveTailChunk (recursiveAlphaBounds 128 1200) 160 152 8 = 7603438191 := by
  decide +kernel

/-!
Generated by `CellEntry/gen_cell1_leaves.py`; do not edit.

Rows of `weightedTripleLower 1200 300 128`: 19 blocks.
Outer steps of `recursiveTailLower`: 20 blocks.
-/

def cell128WtlLens : List Nat := [16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 11]

theorem cell128_wtl_chunkList :
    chunkSums (fun index => weightedTripleRowTerm 1200 300 128 (72 * 1200 * 300)
        (floorScaled (4 * 1200 + 5 * 128 - 3) (72 * 1200 * 300)) (index + 1))
      cell128WtlLens 0 =
      [weightedTripleChunk 1200 300 128 (72 * 1200 * 300)
        (floorScaled (4 * 1200 + 5 * 128 - 3) (72 * 1200 * 300)) 0 16,
       weightedTripleChunk 1200 300 128 (72 * 1200 * 300)
        (floorScaled (4 * 1200 + 5 * 128 - 3) (72 * 1200 * 300)) 16 16,
       weightedTripleChunk 1200 300 128 (72 * 1200 * 300)
        (floorScaled (4 * 1200 + 5 * 128 - 3) (72 * 1200 * 300)) 32 16,
       weightedTripleChunk 1200 300 128 (72 * 1200 * 300)
        (floorScaled (4 * 1200 + 5 * 128 - 3) (72 * 1200 * 300)) 48 16,
       weightedTripleChunk 1200 300 128 (72 * 1200 * 300)
        (floorScaled (4 * 1200 + 5 * 128 - 3) (72 * 1200 * 300)) 64 16,
       weightedTripleChunk 1200 300 128 (72 * 1200 * 300)
        (floorScaled (4 * 1200 + 5 * 128 - 3) (72 * 1200 * 300)) 80 16,
       weightedTripleChunk 1200 300 128 (72 * 1200 * 300)
        (floorScaled (4 * 1200 + 5 * 128 - 3) (72 * 1200 * 300)) 96 16,
       weightedTripleChunk 1200 300 128 (72 * 1200 * 300)
        (floorScaled (4 * 1200 + 5 * 128 - 3) (72 * 1200 * 300)) 112 16,
       weightedTripleChunk 1200 300 128 (72 * 1200 * 300)
        (floorScaled (4 * 1200 + 5 * 128 - 3) (72 * 1200 * 300)) 128 16,
       weightedTripleChunk 1200 300 128 (72 * 1200 * 300)
        (floorScaled (4 * 1200 + 5 * 128 - 3) (72 * 1200 * 300)) 144 16,
       weightedTripleChunk 1200 300 128 (72 * 1200 * 300)
        (floorScaled (4 * 1200 + 5 * 128 - 3) (72 * 1200 * 300)) 160 16,
       weightedTripleChunk 1200 300 128 (72 * 1200 * 300)
        (floorScaled (4 * 1200 + 5 * 128 - 3) (72 * 1200 * 300)) 176 16,
       weightedTripleChunk 1200 300 128 (72 * 1200 * 300)
        (floorScaled (4 * 1200 + 5 * 128 - 3) (72 * 1200 * 300)) 192 16,
       weightedTripleChunk 1200 300 128 (72 * 1200 * 300)
        (floorScaled (4 * 1200 + 5 * 128 - 3) (72 * 1200 * 300)) 208 16,
       weightedTripleChunk 1200 300 128 (72 * 1200 * 300)
        (floorScaled (4 * 1200 + 5 * 128 - 3) (72 * 1200 * 300)) 224 16,
       weightedTripleChunk 1200 300 128 (72 * 1200 * 300)
        (floorScaled (4 * 1200 + 5 * 128 - 3) (72 * 1200 * 300)) 240 16,
       weightedTripleChunk 1200 300 128 (72 * 1200 * 300)
        (floorScaled (4 * 1200 + 5 * 128 - 3) (72 * 1200 * 300)) 256 16,
       weightedTripleChunk 1200 300 128 (72 * 1200 * 300)
        (floorScaled (4 * 1200 + 5 * 128 - 3) (72 * 1200 * 300)) 272 16,
       weightedTripleChunk 1200 300 128 (72 * 1200 * 300)
        (floorScaled (4 * 1200 + 5 * 128 - 3) (72 * 1200 * 300)) 288 11] := rfl

theorem cell128_triple_eq :
    weightedTripleLower 1200 300 128 (72 * 1200 * 300)
      (floorScaled (4 * 1200 + 5 * 128 - 3) (72 * 1200 * 300)) = 91423341802 := by
  rw [weightedTripleLower_eq_chunks 1200 300 128 (72 * 1200 * 300)
    (floorScaled (4 * 1200 + 5 * 128 - 3) (72 * 1200 * 300)) cell128WtlLens (by decide)]
  rw [cell128_wtl_chunkList]
  simp only [
    List.sum_cons,
    List.sum_nil,
    Nat.add_zero,
    cell128_wtl_chunk_00,
    cell128_wtl_chunk_01,
    cell128_wtl_chunk_02,
    cell128_wtl_chunk_03,
    cell128_wtl_chunk_04,
    cell128_wtl_chunk_05,
    cell128_wtl_chunk_06,
    cell128_wtl_chunk_07,
    cell128_wtl_chunk_08,
    cell128_wtl_chunk_09,
    cell128_wtl_chunk_10,
    cell128_wtl_chunk_11,
    cell128_wtl_chunk_12,
    cell128_wtl_chunk_13,
    cell128_wtl_chunk_14,
    cell128_wtl_chunk_15,
    cell128_wtl_chunk_16,
    cell128_wtl_chunk_17,
    cell128_wtl_chunk_18]
  all_goals decide +kernel

def cell128TailLens : List Nat := [8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8]

theorem cell128_tail_chunkList :
    chunkSums (recursiveTailRowLower (recursiveAlphaBounds 128 1200) 160) cell128TailLens 0 =
      [recursiveTailChunk (recursiveAlphaBounds 128 1200) 160 0 8,
       recursiveTailChunk (recursiveAlphaBounds 128 1200) 160 8 8,
       recursiveTailChunk (recursiveAlphaBounds 128 1200) 160 16 8,
       recursiveTailChunk (recursiveAlphaBounds 128 1200) 160 24 8,
       recursiveTailChunk (recursiveAlphaBounds 128 1200) 160 32 8,
       recursiveTailChunk (recursiveAlphaBounds 128 1200) 160 40 8,
       recursiveTailChunk (recursiveAlphaBounds 128 1200) 160 48 8,
       recursiveTailChunk (recursiveAlphaBounds 128 1200) 160 56 8,
       recursiveTailChunk (recursiveAlphaBounds 128 1200) 160 64 8,
       recursiveTailChunk (recursiveAlphaBounds 128 1200) 160 72 8,
       recursiveTailChunk (recursiveAlphaBounds 128 1200) 160 80 8,
       recursiveTailChunk (recursiveAlphaBounds 128 1200) 160 88 8,
       recursiveTailChunk (recursiveAlphaBounds 128 1200) 160 96 8,
       recursiveTailChunk (recursiveAlphaBounds 128 1200) 160 104 8,
       recursiveTailChunk (recursiveAlphaBounds 128 1200) 160 112 8,
       recursiveTailChunk (recursiveAlphaBounds 128 1200) 160 120 8,
       recursiveTailChunk (recursiveAlphaBounds 128 1200) 160 128 8,
       recursiveTailChunk (recursiveAlphaBounds 128 1200) 160 136 8,
       recursiveTailChunk (recursiveAlphaBounds 128 1200) 160 144 8,
       recursiveTailChunk (recursiveAlphaBounds 128 1200) 160 152 8] := rfl

theorem cell128_tail_eq :
    recursiveTailLower (recursiveAlphaBounds 128 1200) 160 = 234006948343 := by
  rw [recursiveTailLower_eq_chunks (recursiveAlphaBounds 128 1200) 160 cell128TailLens (by decide)]
  have hguard : 0 < (recursiveAlphaBounds 128 1200).gammaMin ∧
      (recursiveAlphaBounds 128 1200).tauMax < (recursiveAlphaBounds 128 1200).aMin := by
    decide
  rw [if_pos hguard]
  rw [cell128_tail_chunkList]
  simp only [
    List.sum_cons,
    List.sum_nil,
    Nat.add_zero,
    cell128_tail_chunk_00,
    cell128_tail_chunk_01,
    cell128_tail_chunk_02,
    cell128_tail_chunk_03,
    cell128_tail_chunk_04,
    cell128_tail_chunk_05,
    cell128_tail_chunk_06,
    cell128_tail_chunk_07,
    cell128_tail_chunk_08,
    cell128_tail_chunk_09,
    cell128_tail_chunk_10,
    cell128_tail_chunk_11,
    cell128_tail_chunk_12,
    cell128_tail_chunk_13,
    cell128_tail_chunk_14,
    cell128_tail_chunk_15,
    cell128_tail_chunk_16,
    cell128_tail_chunk_17,
    cell128_tail_chunk_18,
    cell128_tail_chunk_19]
  all_goals decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cell128_recursiveCellData :
    Landau.recursiveCellData 1200 300 160 128 = ⟨834780857712, 234006948343, 107473217362⟩ := by
  dsimp only [Landau.recursiveCellData]
  have hcut : ¬(122 * 12 * 1200 ≤ 100 * (14 * 1200 + 128) ∨ 1200 ≤ 128 + 1) := by decide
  have hwidth : ¬(4 * 1200 + 5 * 128 - 3 = 0) := by decide
  rw [if_neg hcut, if_neg hwidth]
  rw [cell128_triple_eq, cell128_tail_eq] <;> decide +kernel



private theorem oneCellRange (start : ℕ) :
    recursiveCertificateDataRange 1200 300 160 start 1 =
      (let cell := recursiveCellData 1200 300 160 start
       { savingSum := 0 + cell.saving
         tailSum := 0 + cell.tail
         a3Sum := 0 + cell.a3
         positive := 0 + if 0 < cell.saving then 1 else 0 }) := rfl

theorem cell128_certificateDataRange : recursiveCertificateDataRange 1200 300 160 128 1 = ⟨834780857712, 234006948343, 107473217362, 1⟩ := by
  rw [oneCellRange, cell128_recursiveCellData] <;> decide +kernel

end Landau.Cell128Replay

namespace Landau.Cell129Replay

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cell129_wtl_chunk_00 :
    weightedTripleChunk 1200 300 129 (72 * 1200 * 300)
        (floorScaled (4 * 1200 + 5 * 129 - 3) (72 * 1200 * 300)) 0 16 = 34239161 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cell129_wtl_chunk_01 :
    weightedTripleChunk 1200 300 129 (72 * 1200 * 300)
        (floorScaled (4 * 1200 + 5 * 129 - 3) (72 * 1200 * 300)) 16 16 = 225349116 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cell129_wtl_chunk_02 :
    weightedTripleChunk 1200 300 129 (72 * 1200 * 300)
        (floorScaled (4 * 1200 + 5 * 129 - 3) (72 * 1200 * 300)) 32 16 = 570008138 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cell129_wtl_chunk_03 :
    weightedTripleChunk 1200 300 129 (72 * 1200 * 300)
        (floorScaled (4 * 1200 + 5 * 129 - 3) (72 * 1200 * 300)) 48 16 = 1034529993 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cell129_wtl_chunk_04 :
    weightedTripleChunk 1200 300 129 (72 * 1200 * 300)
        (floorScaled (4 * 1200 + 5 * 129 - 3) (72 * 1200 * 300)) 64 16 = 1591732060 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cell129_wtl_chunk_05 :
    weightedTripleChunk 1200 300 129 (72 * 1200 * 300)
        (floorScaled (4 * 1200 + 5 * 129 - 3) (72 * 1200 * 300)) 80 16 = 2219630267 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cell129_wtl_chunk_06 :
    weightedTripleChunk 1200 300 129 (72 * 1200 * 300)
        (floorScaled (4 * 1200 + 5 * 129 - 3) (72 * 1200 * 300)) 96 16 = 2900414900 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cell129_wtl_chunk_07 :
    weightedTripleChunk 1200 300 129 (72 * 1200 * 300)
        (floorScaled (4 * 1200 + 5 * 129 - 3) (72 * 1200 * 300)) 112 16 = 3619642199 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cell129_wtl_chunk_08 :
    weightedTripleChunk 1200 300 129 (72 * 1200 * 300)
        (floorScaled (4 * 1200 + 5 * 129 - 3) (72 * 1200 * 300)) 128 16 = 4365592833 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cell129_wtl_chunk_09 :
    weightedTripleChunk 1200 300 129 (72 * 1200 * 300)
        (floorScaled (4 * 1200 + 5 * 129 - 3) (72 * 1200 * 300)) 144 16 = 5128760189 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cell129_wtl_chunk_10 :
    weightedTripleChunk 1200 300 129 (72 * 1200 * 300)
        (floorScaled (4 * 1200 + 5 * 129 - 3) (72 * 1200 * 300)) 160 16 = 5901440357 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cell129_wtl_chunk_11 :
    weightedTripleChunk 1200 300 129 (72 * 1200 * 300)
        (floorScaled (4 * 1200 + 5 * 129 - 3) (72 * 1200 * 300)) 176 16 = 6671952634 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cell129_wtl_chunk_12 :
    weightedTripleChunk 1200 300 129 (72 * 1200 * 300)
        (floorScaled (4 * 1200 + 5 * 129 - 3) (72 * 1200 * 300)) 192 16 = 7371421786 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cell129_wtl_chunk_13 :
    weightedTripleChunk 1200 300 129 (72 * 1200 * 300)
        (floorScaled (4 * 1200 + 5 * 129 - 3) (72 * 1200 * 300)) 208 16 = 7961838573 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cell129_wtl_chunk_14 :
    weightedTripleChunk 1200 300 129 (72 * 1200 * 300)
        (floorScaled (4 * 1200 + 5 * 129 - 3) (72 * 1200 * 300)) 224 16 = 8450442824 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cell129_wtl_chunk_15 :
    weightedTripleChunk 1200 300 129 (72 * 1200 * 300)
        (floorScaled (4 * 1200 + 5 * 129 - 3) (72 * 1200 * 300)) 240 16 = 8844320000 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cell129_wtl_chunk_16 :
    weightedTripleChunk 1200 300 129 (72 * 1200 * 300)
        (floorScaled (4 * 1200 + 5 * 129 - 3) (72 * 1200 * 300)) 256 16 = 9149684374 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cell129_wtl_chunk_17 :
    weightedTripleChunk 1200 300 129 (72 * 1200 * 300)
        (floorScaled (4 * 1200 + 5 * 129 - 3) (72 * 1200 * 300)) 272 16 = 9371967340 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cell129_wtl_chunk_18 :
    weightedTripleChunk 1200 300 129 (72 * 1200 * 300)
        (floorScaled (4 * 1200 + 5 * 129 - 3) (72 * 1200 * 300)) 288 11 = 6531277636 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cell129_tail_chunk_00 :
    recursiveTailChunk (recursiveAlphaBounds 129 1200) 160 0 8 = 15856416302 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cell129_tail_chunk_01 :
    recursiveTailChunk (recursiveAlphaBounds 129 1200) 160 8 8 = 15434628051 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cell129_tail_chunk_02 :
    recursiveTailChunk (recursiveAlphaBounds 129 1200) 160 16 8 = 14997491652 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cell129_tail_chunk_03 :
    recursiveTailChunk (recursiveAlphaBounds 129 1200) 160 24 8 = 14574408633 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cell129_tail_chunk_04 :
    recursiveTailChunk (recursiveAlphaBounds 129 1200) 160 32 8 = 14145902247 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cell129_tail_chunk_05 :
    recursiveTailChunk (recursiveAlphaBounds 129 1200) 160 40 8 = 13711707133 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cell129_tail_chunk_06 :
    recursiveTailChunk (recursiveAlphaBounds 129 1200) 160 48 8 = 13292810144 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cell129_tail_chunk_07 :
    recursiveTailChunk (recursiveAlphaBounds 129 1200) 160 56 8 = 12858037441 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cell129_tail_chunk_08 :
    recursiveTailChunk (recursiveAlphaBounds 129 1200) 160 64 8 = 12428329700 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cell129_tail_chunk_09 :
    recursiveTailChunk (recursiveAlphaBounds 129 1200) 160 72 8 = 12004207800 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cell129_tail_chunk_10 :
    recursiveTailChunk (recursiveAlphaBounds 129 1200) 160 80 8 = 11563657534 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cell129_tail_chunk_11 :
    recursiveTailChunk (recursiveAlphaBounds 129 1200) 160 88 8 = 11117474153 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cell129_tail_chunk_12 :
    recursiveTailChunk (recursiveAlphaBounds 129 1200) 160 96 8 = 10688182688 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cell129_tail_chunk_13 :
    recursiveTailChunk (recursiveAlphaBounds 129 1200) 160 104 8 = 10253662616 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cell129_tail_chunk_14 :
    recursiveTailChunk (recursiveAlphaBounds 129 1200) 160 112 8 = 9837031116 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cell129_tail_chunk_15 :
    recursiveTailChunk (recursiveAlphaBounds 129 1200) 160 120 8 = 9391912444 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cell129_tail_chunk_16 :
    recursiveTailChunk (recursiveAlphaBounds 129 1200) 160 128 8 = 8953171409 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cell129_tail_chunk_17 :
    recursiveTailChunk (recursiveAlphaBounds 129 1200) 160 136 8 = 8508932158 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cell129_tail_chunk_18 :
    recursiveTailChunk (recursiveAlphaBounds 129 1200) 160 144 8 = 8083862971 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cell129_tail_chunk_19 :
    recursiveTailChunk (recursiveAlphaBounds 129 1200) 160 152 8 = 7585211498 := by
  decide +kernel

/-!
Generated by `CellEntry/gen_cell1_leaves.py`; do not edit.

Rows of `weightedTripleLower 1200 300 129`: 19 blocks.
Outer steps of `recursiveTailLower`: 20 blocks.
-/

def cell129WtlLens : List Nat := [16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 11]

theorem cell129_wtl_chunkList :
    chunkSums (fun index => weightedTripleRowTerm 1200 300 129 (72 * 1200 * 300)
        (floorScaled (4 * 1200 + 5 * 129 - 3) (72 * 1200 * 300)) (index + 1))
      cell129WtlLens 0 =
      [weightedTripleChunk 1200 300 129 (72 * 1200 * 300)
        (floorScaled (4 * 1200 + 5 * 129 - 3) (72 * 1200 * 300)) 0 16,
       weightedTripleChunk 1200 300 129 (72 * 1200 * 300)
        (floorScaled (4 * 1200 + 5 * 129 - 3) (72 * 1200 * 300)) 16 16,
       weightedTripleChunk 1200 300 129 (72 * 1200 * 300)
        (floorScaled (4 * 1200 + 5 * 129 - 3) (72 * 1200 * 300)) 32 16,
       weightedTripleChunk 1200 300 129 (72 * 1200 * 300)
        (floorScaled (4 * 1200 + 5 * 129 - 3) (72 * 1200 * 300)) 48 16,
       weightedTripleChunk 1200 300 129 (72 * 1200 * 300)
        (floorScaled (4 * 1200 + 5 * 129 - 3) (72 * 1200 * 300)) 64 16,
       weightedTripleChunk 1200 300 129 (72 * 1200 * 300)
        (floorScaled (4 * 1200 + 5 * 129 - 3) (72 * 1200 * 300)) 80 16,
       weightedTripleChunk 1200 300 129 (72 * 1200 * 300)
        (floorScaled (4 * 1200 + 5 * 129 - 3) (72 * 1200 * 300)) 96 16,
       weightedTripleChunk 1200 300 129 (72 * 1200 * 300)
        (floorScaled (4 * 1200 + 5 * 129 - 3) (72 * 1200 * 300)) 112 16,
       weightedTripleChunk 1200 300 129 (72 * 1200 * 300)
        (floorScaled (4 * 1200 + 5 * 129 - 3) (72 * 1200 * 300)) 128 16,
       weightedTripleChunk 1200 300 129 (72 * 1200 * 300)
        (floorScaled (4 * 1200 + 5 * 129 - 3) (72 * 1200 * 300)) 144 16,
       weightedTripleChunk 1200 300 129 (72 * 1200 * 300)
        (floorScaled (4 * 1200 + 5 * 129 - 3) (72 * 1200 * 300)) 160 16,
       weightedTripleChunk 1200 300 129 (72 * 1200 * 300)
        (floorScaled (4 * 1200 + 5 * 129 - 3) (72 * 1200 * 300)) 176 16,
       weightedTripleChunk 1200 300 129 (72 * 1200 * 300)
        (floorScaled (4 * 1200 + 5 * 129 - 3) (72 * 1200 * 300)) 192 16,
       weightedTripleChunk 1200 300 129 (72 * 1200 * 300)
        (floorScaled (4 * 1200 + 5 * 129 - 3) (72 * 1200 * 300)) 208 16,
       weightedTripleChunk 1200 300 129 (72 * 1200 * 300)
        (floorScaled (4 * 1200 + 5 * 129 - 3) (72 * 1200 * 300)) 224 16,
       weightedTripleChunk 1200 300 129 (72 * 1200 * 300)
        (floorScaled (4 * 1200 + 5 * 129 - 3) (72 * 1200 * 300)) 240 16,
       weightedTripleChunk 1200 300 129 (72 * 1200 * 300)
        (floorScaled (4 * 1200 + 5 * 129 - 3) (72 * 1200 * 300)) 256 16,
       weightedTripleChunk 1200 300 129 (72 * 1200 * 300)
        (floorScaled (4 * 1200 + 5 * 129 - 3) (72 * 1200 * 300)) 272 16,
       weightedTripleChunk 1200 300 129 (72 * 1200 * 300)
        (floorScaled (4 * 1200 + 5 * 129 - 3) (72 * 1200 * 300)) 288 11] := rfl

theorem cell129_triple_eq :
    weightedTripleLower 1200 300 129 (72 * 1200 * 300)
      (floorScaled (4 * 1200 + 5 * 129 - 3) (72 * 1200 * 300)) = 91944244380 := by
  rw [weightedTripleLower_eq_chunks 1200 300 129 (72 * 1200 * 300)
    (floorScaled (4 * 1200 + 5 * 129 - 3) (72 * 1200 * 300)) cell129WtlLens (by decide)]
  rw [cell129_wtl_chunkList]
  simp only [
    List.sum_cons,
    List.sum_nil,
    Nat.add_zero,
    cell129_wtl_chunk_00,
    cell129_wtl_chunk_01,
    cell129_wtl_chunk_02,
    cell129_wtl_chunk_03,
    cell129_wtl_chunk_04,
    cell129_wtl_chunk_05,
    cell129_wtl_chunk_06,
    cell129_wtl_chunk_07,
    cell129_wtl_chunk_08,
    cell129_wtl_chunk_09,
    cell129_wtl_chunk_10,
    cell129_wtl_chunk_11,
    cell129_wtl_chunk_12,
    cell129_wtl_chunk_13,
    cell129_wtl_chunk_14,
    cell129_wtl_chunk_15,
    cell129_wtl_chunk_16,
    cell129_wtl_chunk_17,
    cell129_wtl_chunk_18]
  all_goals decide +kernel

def cell129TailLens : List Nat := [8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8]

theorem cell129_tail_chunkList :
    chunkSums (recursiveTailRowLower (recursiveAlphaBounds 129 1200) 160) cell129TailLens 0 =
      [recursiveTailChunk (recursiveAlphaBounds 129 1200) 160 0 8,
       recursiveTailChunk (recursiveAlphaBounds 129 1200) 160 8 8,
       recursiveTailChunk (recursiveAlphaBounds 129 1200) 160 16 8,
       recursiveTailChunk (recursiveAlphaBounds 129 1200) 160 24 8,
       recursiveTailChunk (recursiveAlphaBounds 129 1200) 160 32 8,
       recursiveTailChunk (recursiveAlphaBounds 129 1200) 160 40 8,
       recursiveTailChunk (recursiveAlphaBounds 129 1200) 160 48 8,
       recursiveTailChunk (recursiveAlphaBounds 129 1200) 160 56 8,
       recursiveTailChunk (recursiveAlphaBounds 129 1200) 160 64 8,
       recursiveTailChunk (recursiveAlphaBounds 129 1200) 160 72 8,
       recursiveTailChunk (recursiveAlphaBounds 129 1200) 160 80 8,
       recursiveTailChunk (recursiveAlphaBounds 129 1200) 160 88 8,
       recursiveTailChunk (recursiveAlphaBounds 129 1200) 160 96 8,
       recursiveTailChunk (recursiveAlphaBounds 129 1200) 160 104 8,
       recursiveTailChunk (recursiveAlphaBounds 129 1200) 160 112 8,
       recursiveTailChunk (recursiveAlphaBounds 129 1200) 160 120 8,
       recursiveTailChunk (recursiveAlphaBounds 129 1200) 160 128 8,
       recursiveTailChunk (recursiveAlphaBounds 129 1200) 160 136 8,
       recursiveTailChunk (recursiveAlphaBounds 129 1200) 160 144 8,
       recursiveTailChunk (recursiveAlphaBounds 129 1200) 160 152 8] := rfl

theorem cell129_tail_eq :
    recursiveTailLower (recursiveAlphaBounds 129 1200) 160 = 235287037690 := by
  rw [recursiveTailLower_eq_chunks (recursiveAlphaBounds 129 1200) 160 cell129TailLens (by decide)]
  have hguard : 0 < (recursiveAlphaBounds 129 1200).gammaMin ∧
      (recursiveAlphaBounds 129 1200).tauMax < (recursiveAlphaBounds 129 1200).aMin := by
    decide
  rw [if_pos hguard]
  rw [cell129_tail_chunkList]
  simp only [
    List.sum_cons,
    List.sum_nil,
    Nat.add_zero,
    cell129_tail_chunk_00,
    cell129_tail_chunk_01,
    cell129_tail_chunk_02,
    cell129_tail_chunk_03,
    cell129_tail_chunk_04,
    cell129_tail_chunk_05,
    cell129_tail_chunk_06,
    cell129_tail_chunk_07,
    cell129_tail_chunk_08,
    cell129_tail_chunk_09,
    cell129_tail_chunk_10,
    cell129_tail_chunk_11,
    cell129_tail_chunk_12,
    cell129_tail_chunk_13,
    cell129_tail_chunk_14,
    cell129_tail_chunk_15,
    cell129_tail_chunk_16,
    cell129_tail_chunk_17,
    cell129_tail_chunk_18,
    cell129_tail_chunk_19]
  all_goals decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cell129_recursiveCellData :
    Landau.recursiveCellData 1200 300 160 129 = ⟨835174385588, 235287037690, 108091952299⟩ := by
  dsimp only [Landau.recursiveCellData]
  have hcut : ¬(122 * 12 * 1200 ≤ 100 * (14 * 1200 + 129) ∨ 1200 ≤ 129 + 1) := by decide
  have hwidth : ¬(4 * 1200 + 5 * 129 - 3 = 0) := by decide
  rw [if_neg hcut, if_neg hwidth]
  rw [cell129_triple_eq, cell129_tail_eq] <;> decide +kernel



private theorem oneCellRange (start : ℕ) :
    recursiveCertificateDataRange 1200 300 160 start 1 =
      (let cell := recursiveCellData 1200 300 160 start
       { savingSum := 0 + cell.saving
         tailSum := 0 + cell.tail
         a3Sum := 0 + cell.a3
         positive := 0 + if 0 < cell.saving then 1 else 0 }) := rfl

theorem cell129_certificateDataRange : recursiveCertificateDataRange 1200 300 160 129 1 = ⟨835174385588, 235287037690, 108091952299, 1⟩ := by
  rw [oneCellRange, cell129_recursiveCellData] <;> decide +kernel

end Landau.Cell129Replay
