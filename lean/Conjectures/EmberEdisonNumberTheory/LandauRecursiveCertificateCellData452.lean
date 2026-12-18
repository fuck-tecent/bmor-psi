import Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCell1.ChunkReduction
import Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCellData452.TailLast
import Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCellData452.TripleHigh
import Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCellData452.TripleLow
import Conjectures.EmberEdisonNumberTheory.LandauRecursiveFastTail.FastTail
import Conjectures.EmberEdisonNumberTheory.LandauRecursiveSharedThresholdTriple.SharedTriple
import Mathlib

section

/-
SPDX-License-Identifier: Apache-2.0
Combine independent fixed-point certificates for one canonical grid cell.
https://github.com/CGandGameEngineLearner/landau-fourth-problem-1.323/blob/42cd8945093d9c82379dc9193b2e5fb6c8758c78/lean/Landau/HarmanRecursiveCertificate.lean
-/

namespace Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCellData452.Original.LandauCertCell452.Assemble

open Landau

private def tripleLens : List ℕ := [12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 10, 10, 10, 10, 10, 10, 10, 10, 8, 8, 8, 8, 8, 8, 8, 8, 8, 3]

private theorem tripleChunks :
    chunkSums (fun index => weightedTripleRowTermShared 1200 300 452 (72 * 1200 * 300) (floorScaled (4 * 1200 + 5 * 452 - 3) (72 * 1200 * 300)) (index + 1)) tripleLens 0 =
    [weightedTripleChunkShared 1200 300 452 (72 * 1200 * 300) (floorScaled (4 * 1200 + 5 * 452 - 3) (72 * 1200 * 300)) 0 12,
     weightedTripleChunkShared 1200 300 452 (72 * 1200 * 300) (floorScaled (4 * 1200 + 5 * 452 - 3) (72 * 1200 * 300)) 12 12,
     weightedTripleChunkShared 1200 300 452 (72 * 1200 * 300) (floorScaled (4 * 1200 + 5 * 452 - 3) (72 * 1200 * 300)) 24 12,
     weightedTripleChunkShared 1200 300 452 (72 * 1200 * 300) (floorScaled (4 * 1200 + 5 * 452 - 3) (72 * 1200 * 300)) 36 12,
     weightedTripleChunkShared 1200 300 452 (72 * 1200 * 300) (floorScaled (4 * 1200 + 5 * 452 - 3) (72 * 1200 * 300)) 48 12,
     weightedTripleChunkShared 1200 300 452 (72 * 1200 * 300) (floorScaled (4 * 1200 + 5 * 452 - 3) (72 * 1200 * 300)) 60 12,
     weightedTripleChunkShared 1200 300 452 (72 * 1200 * 300) (floorScaled (4 * 1200 + 5 * 452 - 3) (72 * 1200 * 300)) 72 12,
     weightedTripleChunkShared 1200 300 452 (72 * 1200 * 300) (floorScaled (4 * 1200 + 5 * 452 - 3) (72 * 1200 * 300)) 84 12,
     weightedTripleChunkShared 1200 300 452 (72 * 1200 * 300) (floorScaled (4 * 1200 + 5 * 452 - 3) (72 * 1200 * 300)) 96 12,
     weightedTripleChunkShared 1200 300 452 (72 * 1200 * 300) (floorScaled (4 * 1200 + 5 * 452 - 3) (72 * 1200 * 300)) 108 12,
     weightedTripleChunkShared 1200 300 452 (72 * 1200 * 300) (floorScaled (4 * 1200 + 5 * 452 - 3) (72 * 1200 * 300)) 120 12,
     weightedTripleChunkShared 1200 300 452 (72 * 1200 * 300) (floorScaled (4 * 1200 + 5 * 452 - 3) (72 * 1200 * 300)) 132 12,
     weightedTripleChunkShared 1200 300 452 (72 * 1200 * 300) (floorScaled (4 * 1200 + 5 * 452 - 3) (72 * 1200 * 300)) 144 10,
     weightedTripleChunkShared 1200 300 452 (72 * 1200 * 300) (floorScaled (4 * 1200 + 5 * 452 - 3) (72 * 1200 * 300)) 154 10,
     weightedTripleChunkShared 1200 300 452 (72 * 1200 * 300) (floorScaled (4 * 1200 + 5 * 452 - 3) (72 * 1200 * 300)) 164 10,
     weightedTripleChunkShared 1200 300 452 (72 * 1200 * 300) (floorScaled (4 * 1200 + 5 * 452 - 3) (72 * 1200 * 300)) 174 10,
     weightedTripleChunkShared 1200 300 452 (72 * 1200 * 300) (floorScaled (4 * 1200 + 5 * 452 - 3) (72 * 1200 * 300)) 184 10,
     weightedTripleChunkShared 1200 300 452 (72 * 1200 * 300) (floorScaled (4 * 1200 + 5 * 452 - 3) (72 * 1200 * 300)) 194 10,
     weightedTripleChunkShared 1200 300 452 (72 * 1200 * 300) (floorScaled (4 * 1200 + 5 * 452 - 3) (72 * 1200 * 300)) 204 10,
     weightedTripleChunkShared 1200 300 452 (72 * 1200 * 300) (floorScaled (4 * 1200 + 5 * 452 - 3) (72 * 1200 * 300)) 214 10,
     weightedTripleChunkShared 1200 300 452 (72 * 1200 * 300) (floorScaled (4 * 1200 + 5 * 452 - 3) (72 * 1200 * 300)) 224 8,
     weightedTripleChunkShared 1200 300 452 (72 * 1200 * 300) (floorScaled (4 * 1200 + 5 * 452 - 3) (72 * 1200 * 300)) 232 8,
     weightedTripleChunkShared 1200 300 452 (72 * 1200 * 300) (floorScaled (4 * 1200 + 5 * 452 - 3) (72 * 1200 * 300)) 240 8,
     weightedTripleChunkShared 1200 300 452 (72 * 1200 * 300) (floorScaled (4 * 1200 + 5 * 452 - 3) (72 * 1200 * 300)) 248 8,
     weightedTripleChunkShared 1200 300 452 (72 * 1200 * 300) (floorScaled (4 * 1200 + 5 * 452 - 3) (72 * 1200 * 300)) 256 8,
     weightedTripleChunkShared 1200 300 452 (72 * 1200 * 300) (floorScaled (4 * 1200 + 5 * 452 - 3) (72 * 1200 * 300)) 264 8,
     weightedTripleChunkShared 1200 300 452 (72 * 1200 * 300) (floorScaled (4 * 1200 + 5 * 452 - 3) (72 * 1200 * 300)) 272 8,
     weightedTripleChunkShared 1200 300 452 (72 * 1200 * 300) (floorScaled (4 * 1200 + 5 * 452 - 3) (72 * 1200 * 300)) 280 8,
     weightedTripleChunkShared 1200 300 452 (72 * 1200 * 300) (floorScaled (4 * 1200 + 5 * 452 - 3) (72 * 1200 * 300)) 288 8,
     weightedTripleChunkShared 1200 300 452 (72 * 1200 * 300) (floorScaled (4 * 1200 + 5 * 452 - 3) (72 * 1200 * 300)) 296 3] := rfl

private theorem triple_eq :
    weightedTripleLower 1200 300 452 (72 * 1200 * 300) (floorScaled (4 * 1200 + 5 * 452 - 3) (72 * 1200 * 300)) = 512688644730 := by
  rw [weightedTripleLower_eq_chunksShared 1200 300 452 (72 * 1200 * 300) (floorScaled (4 * 1200 + 5 * 452 - 3) (72 * 1200 * 300)) tripleLens (by decide)]
  rw [tripleChunks]
  simp only [List.sum_cons, List.sum_nil, Nat.add_zero,
    Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCellData452.Original.Landau452TripleR1to154.Rows1.replay,
    Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCellData452.Original.Landau452TripleR1to154.Rows13.replay,
    Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCellData452.Original.Landau452TripleR1to154.Rows25.replay,
    Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCellData452.Original.Landau452TripleR1to154.Rows37.replay,
    Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCellData452.Original.Landau452TripleR1to154.Rows49.replay,
    Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCellData452.Original.Landau452TripleR1to154.Rows61.replay,
    Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCellData452.Original.Landau452TripleR1to154.Rows73.replay,
    Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCellData452.Original.Landau452TripleR1to154.Rows85.replay,
    Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCellData452.Original.Landau452TripleR1to154.Rows97.replay,
    Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCellData452.Original.Landau452TripleR1to154.Rows109.replay,
    Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCellData452.Original.Landau452TripleR1to154.Rows121.replay,
    Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCellData452.Original.Landau452TripleR1to154.Rows133.replay,
    Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCellData452.Original.Landau452TripleR1to154.Rows145.replay,
    Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCellData452.Original.Landau452TripleR155to232.Rows155.replay,
    Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCellData452.Original.Landau452TripleR155to232.Rows165.replay,
    Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCellData452.Original.Landau452TripleR155to232.Rows175.replay,
    Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCellData452.Original.Landau452TripleR155to232.Rows185.replay,
    Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCellData452.Original.Landau452TripleR155to232.Rows195.replay,
    Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCellData452.Original.Landau452TripleR155to232.Rows205.replay,
    Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCellData452.Original.Landau452TripleR155to232.Rows215.replay,
    Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCellData452.Original.Landau452TripleR155to232.Rows225.replay,
    Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCellData452.Original.Landau452TripleR233to299.Rows233.replay,
    Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCellData452.Original.Landau452TripleR233to299.Rows241.replay,
    Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCellData452.Original.Landau452TripleR233to299.Rows249.replay,
    Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCellData452.Original.Landau452TripleR233to299.Rows257.replay,
    Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCellData452.Original.Landau452TripleR233to299.Rows265.replay,
    Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCellData452.Original.Landau452TripleR233to299.Rows273.replay,
    Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCellData452.Original.Landau452TripleR233to299.Rows281.replay,
    Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCellData452.Original.Landau452TripleR233to299.Rows289.replay,
    Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCellData452.Original.Landau452TripleR233to299.Rows297.replay] <;> decide +kernel

private def tailLens : List ℕ := [10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10]

private theorem tailChunks :
    chunkSums (recursiveTailRowLowerFast (recursiveAlphaBounds 452 1200) 160) tailLens 0 =
    [recursiveTailChunkFast (recursiveAlphaBounds 452 1200) 160 0 10,
     recursiveTailChunkFast (recursiveAlphaBounds 452 1200) 160 10 10,
     recursiveTailChunkFast (recursiveAlphaBounds 452 1200) 160 20 10,
     recursiveTailChunkFast (recursiveAlphaBounds 452 1200) 160 30 10,
     recursiveTailChunkFast (recursiveAlphaBounds 452 1200) 160 40 10,
     recursiveTailChunkFast (recursiveAlphaBounds 452 1200) 160 50 10,
     recursiveTailChunkFast (recursiveAlphaBounds 452 1200) 160 60 10,
     recursiveTailChunkFast (recursiveAlphaBounds 452 1200) 160 70 10,
     recursiveTailChunkFast (recursiveAlphaBounds 452 1200) 160 80 10,
     recursiveTailChunkFast (recursiveAlphaBounds 452 1200) 160 90 10,
     recursiveTailChunkFast (recursiveAlphaBounds 452 1200) 160 100 10,
     recursiveTailChunkFast (recursiveAlphaBounds 452 1200) 160 110 10,
     recursiveTailChunkFast (recursiveAlphaBounds 452 1200) 160 120 10,
     recursiveTailChunkFast (recursiveAlphaBounds 452 1200) 160 130 10,
     recursiveTailChunkFast (recursiveAlphaBounds 452 1200) 160 140 10,
     recursiveTailChunkFast (recursiveAlphaBounds 452 1200) 160 150 10] := rfl

private theorem tail_eq :
    recursiveTailLower (recursiveAlphaBounds 452 1200) 160 = 399698537638 := by
  rw [← recursiveTailLowerFast_eq, recursiveTailLowerFast_eq_chunks (recursiveAlphaBounds 452 1200) 160 tailLens (by decide)]
  have hguard : 0 < (recursiveAlphaBounds 452 1200).gammaMin ∧ (recursiveAlphaBounds 452 1200).tauMax < (recursiveAlphaBounds 452 1200).aMin := by decide
  rw [if_pos hguard]
  rw [tailChunks]
  simp only [List.sum_cons, List.sum_nil, Nat.add_zero,
    Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCellData452.Original.Landau452TailR1to160.Rows1.replay,
    Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCellData452.Original.Landau452TailR1to160.Rows11.replay,
    Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCellData452.Original.Landau452TailR1to160.Rows21.replay,
    Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCellData452.Original.Landau452TailR1to160.Rows31.replay,
    Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCellData452.Original.Landau452TailR1to160.Rows41.replay,
    Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCellData452.Original.Landau452TailR1to160.Rows51.replay,
    Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCellData452.Original.Landau452TailR1to160.Rows61.replay,
    Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCellData452.Original.Landau452TailR1to160.Rows71.replay,
    Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCellData452.Original.Landau452TailR1to160.Rows81.replay,
    Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCellData452.Original.Landau452TailR1to160.Rows91.replay,
    Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCellData452.Original.Landau452TailR1to160.Rows101.replay,
    Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCellData452.Original.Landau452TailR1to160.Rows111.replay,
    Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCellData452.Original.Landau452TailR1to160.Rows121.replay,
    Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCellData452.Original.Landau452TailR1to160.Rows131.replay,
    Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCellData452.Original.Landau452TailR1to160.Rows141.replay,
    Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCellData452.Original.Landau452TailR1to160.Rows151.replay] <;> decide +kernel

set_option maxRecDepth 100000 in
private theorem cell_eq :
    recursiveCellData 1200 300 160 452 = ⟨649220083479, 399698537638, 614229479088⟩ := by
  dsimp only [recursiveCellData]
  have hcut : ¬(122 * 12 * 1200 ≤ 100 * (14 * 1200 + 452) ∨ 1200 ≤ 452 + 1) := by decide
  have hwidth : ¬(4 * 1200 + 5 * 452 - 3 = 0) := by decide
  rw [if_neg hcut, if_neg hwidth]
  rw [triple_eq, tail_eq] <;> decide +kernel

theorem cellData : Landau.recursiveCellData 1200 300 160 452 = ⟨649220083479, 399698537638, 614229479088⟩ := cell_eq

end Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCellData452.Original.LandauCertCell452.Assemble

end

theorem Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCellData452 : Landau.recursiveCellData 1200 300 160 452 = ⟨649220083479, 399698537638, 614229479088⟩ := Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCellData452.Original.LandauCertCell452.Assemble.cellData
