import Conjectures.EmberEdisonNumberTheory.Landau601TripleR253to264.SortedChunk
import Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCell1.ChunkReduction
import Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCellData442.TailLast
import Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCellData442.TripleHigh
import Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCellData442.TripleLow
import Conjectures.EmberEdisonNumberTheory.LandauRecursiveFastTail.FastTail
import Conjectures.EmberEdisonNumberTheory.LandauRecursiveSharedThresholdTriple.SharedTriple
import Mathlib
import Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCellData442.RecheckedRows1
import Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCellData442.RecheckedRows109
import Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCellData442.RecheckedRows121
import Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCellData442.RecheckedRows13
import Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCellData442.RecheckedRows133
import Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCellData442.RecheckedRows25
import Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCellData442.RecheckedRows37
import Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCellData442.RecheckedRows49
import Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCellData442.RecheckedRows61
import Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCellData442.RecheckedRows73
import Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCellData442.RecheckedRows85
import Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCellData442.RecheckedRows97

section

/-
SPDX-License-Identifier: Apache-2.0
Combine independent fixed-point certificates for one canonical grid cell.
https://github.com/CGandGameEngineLearner/landau-fourth-problem-1.323/blob/42cd8945093d9c82379dc9193b2e5fb6c8758c78/lean/Landau/HarmanRecursiveCertificate.lean
-/

namespace Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCellData442.Original.LandauCertCell442.Assemble

open Landau

private def tripleLens : List ℕ := [12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 11]

set_option maxRecDepth 100000 in
private theorem tripleChunks :
    chunkSums (fun index => weightedTripleRowTermShared 1200 300 442 (72 * 1200 * 300) (floorScaled (4 * 1200 + 5 * 442 - 3) (72 * 1200 * 300)) (index + 1)) tripleLens 0 =
    [weightedTripleChunkShared 1200 300 442 (72 * 1200 * 300) (floorScaled (4 * 1200 + 5 * 442 - 3) (72 * 1200 * 300)) 0 12,
     weightedTripleChunkShared 1200 300 442 (72 * 1200 * 300) (floorScaled (4 * 1200 + 5 * 442 - 3) (72 * 1200 * 300)) 12 12,
     weightedTripleChunkShared 1200 300 442 (72 * 1200 * 300) (floorScaled (4 * 1200 + 5 * 442 - 3) (72 * 1200 * 300)) 24 12,
     weightedTripleChunkShared 1200 300 442 (72 * 1200 * 300) (floorScaled (4 * 1200 + 5 * 442 - 3) (72 * 1200 * 300)) 36 12,
     weightedTripleChunkShared 1200 300 442 (72 * 1200 * 300) (floorScaled (4 * 1200 + 5 * 442 - 3) (72 * 1200 * 300)) 48 12,
     weightedTripleChunkShared 1200 300 442 (72 * 1200 * 300) (floorScaled (4 * 1200 + 5 * 442 - 3) (72 * 1200 * 300)) 60 12,
     weightedTripleChunkShared 1200 300 442 (72 * 1200 * 300) (floorScaled (4 * 1200 + 5 * 442 - 3) (72 * 1200 * 300)) 72 12,
     weightedTripleChunkShared 1200 300 442 (72 * 1200 * 300) (floorScaled (4 * 1200 + 5 * 442 - 3) (72 * 1200 * 300)) 84 12,
     weightedTripleChunkShared 1200 300 442 (72 * 1200 * 300) (floorScaled (4 * 1200 + 5 * 442 - 3) (72 * 1200 * 300)) 96 12,
     weightedTripleChunkShared 1200 300 442 (72 * 1200 * 300) (floorScaled (4 * 1200 + 5 * 442 - 3) (72 * 1200 * 300)) 108 12,
     weightedTripleChunkShared 1200 300 442 (72 * 1200 * 300) (floorScaled (4 * 1200 + 5 * 442 - 3) (72 * 1200 * 300)) 120 12,
     weightedTripleChunkShared 1200 300 442 (72 * 1200 * 300) (floorScaled (4 * 1200 + 5 * 442 - 3) (72 * 1200 * 300)) 132 12,
     weightedTripleChunkShared 1200 300 442 (72 * 1200 * 300) (floorScaled (4 * 1200 + 5 * 442 - 3) (72 * 1200 * 300)) 144 12,
     weightedTripleChunkShared 1200 300 442 (72 * 1200 * 300) (floorScaled (4 * 1200 + 5 * 442 - 3) (72 * 1200 * 300)) 156 12,
     weightedTripleChunkShared 1200 300 442 (72 * 1200 * 300) (floorScaled (4 * 1200 + 5 * 442 - 3) (72 * 1200 * 300)) 168 12,
     weightedTripleChunkShared 1200 300 442 (72 * 1200 * 300) (floorScaled (4 * 1200 + 5 * 442 - 3) (72 * 1200 * 300)) 180 12,
     weightedTripleChunkShared 1200 300 442 (72 * 1200 * 300) (floorScaled (4 * 1200 + 5 * 442 - 3) (72 * 1200 * 300)) 192 12,
     weightedTripleChunkShared 1200 300 442 (72 * 1200 * 300) (floorScaled (4 * 1200 + 5 * 442 - 3) (72 * 1200 * 300)) 204 12,
     weightedTripleChunkShared 1200 300 442 (72 * 1200 * 300) (floorScaled (4 * 1200 + 5 * 442 - 3) (72 * 1200 * 300)) 216 12,
     weightedTripleChunkShared 1200 300 442 (72 * 1200 * 300) (floorScaled (4 * 1200 + 5 * 442 - 3) (72 * 1200 * 300)) 228 12,
     weightedTripleChunkShared 1200 300 442 (72 * 1200 * 300) (floorScaled (4 * 1200 + 5 * 442 - 3) (72 * 1200 * 300)) 240 12,
     weightedTripleChunkShared 1200 300 442 (72 * 1200 * 300) (floorScaled (4 * 1200 + 5 * 442 - 3) (72 * 1200 * 300)) 252 12,
     weightedTripleChunkShared 1200 300 442 (72 * 1200 * 300) (floorScaled (4 * 1200 + 5 * 442 - 3) (72 * 1200 * 300)) 264 12,
     weightedTripleChunkShared 1200 300 442 (72 * 1200 * 300) (floorScaled (4 * 1200 + 5 * 442 - 3) (72 * 1200 * 300)) 276 12,
     weightedTripleChunkShared 1200 300 442 (72 * 1200 * 300) (floorScaled (4 * 1200 + 5 * 442 - 3) (72 * 1200 * 300)) 288 11] := rfl

set_option maxRecDepth 100000 in
private theorem triple_eq :
    weightedTripleLower 1200 300 442 (72 * 1200 * 300) (floorScaled (4 * 1200 + 5 * 442 - 3) (72 * 1200 * 300)) = 486085170093 := by
  rw [weightedTripleLower_eq_chunksShared 1200 300 442 (72 * 1200 * 300) (floorScaled (4 * 1200 + 5 * 442 - 3) (72 * 1200 * 300)) tripleLens (by decide)]
  rw [tripleChunks]
  simp only [List.sum_cons, List.sum_nil, Nat.add_zero,
    Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCellData442.Original.LandauCertCell442.RecheckedRows.Rows1.replay,
    Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCellData442.Original.LandauCertCell442.RecheckedRows.Rows13.replay,
    Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCellData442.Original.LandauCertCell442.RecheckedRows.Rows25.replay,
    Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCellData442.Original.LandauCertCell442.RecheckedRows.Rows37.replay,
    Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCellData442.Original.LandauCertCell442.RecheckedRows.Rows49.replay,
    Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCellData442.Original.LandauCertCell442.RecheckedRows.Rows61.replay,
    Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCellData442.Original.LandauCertCell442.RecheckedRows.Rows73.replay,
    Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCellData442.Original.LandauCertCell442.RecheckedRows.Rows85.replay,
    Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCellData442.Original.LandauCertCell442.RecheckedRows.Rows97.replay,
    Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCellData442.Original.LandauCertCell442.RecheckedRows.Rows109.replay,
    Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCellData442.Original.LandauCertCell442.RecheckedRows.Rows121.replay,
    Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCellData442.Original.LandauCertCell442.RecheckedRows.Rows133.replay,
    Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCellData442.Original.Landau442TripleR145to228.Rows145.replay,
    Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCellData442.Original.Landau442TripleR145to228.Rows157.replay,
    Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCellData442.Original.Landau442TripleR145to228.Rows169.replay,
    Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCellData442.Original.Landau442TripleR145to228.Rows181.replay,
    Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCellData442.Original.Landau442TripleR145to228.Rows193.replay,
    Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCellData442.Original.Landau442TripleR145to228.Rows205.replay,
    Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCellData442.Original.Landau442TripleR145to228.Rows217.replay,
    Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCellData442.Original.Landau442TripleR229to299.Rows229.replay,
    Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCellData442.Original.Landau442TripleR229to299.Rows241.replay,
    Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCellData442.Original.Landau442TripleR229to299.Rows253.replay,
    Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCellData442.Original.Landau442TripleR229to299.Rows265.replay,
    Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCellData442.Original.Landau442TripleR229to299.Rows277.replay,
    Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCellData442.Original.Landau442TripleR229to299.Rows289.replay] <;> decide +kernel

private def tailLens : List ℕ := [10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10]

set_option maxRecDepth 100000 in
private theorem tailChunks :
    chunkSums (recursiveTailRowLowerFast (recursiveAlphaBounds 442 1200) 160) tailLens 0 =
    [recursiveTailChunkFast (recursiveAlphaBounds 442 1200) 160 0 10,
     recursiveTailChunkFast (recursiveAlphaBounds 442 1200) 160 10 10,
     recursiveTailChunkFast (recursiveAlphaBounds 442 1200) 160 20 10,
     recursiveTailChunkFast (recursiveAlphaBounds 442 1200) 160 30 10,
     recursiveTailChunkFast (recursiveAlphaBounds 442 1200) 160 40 10,
     recursiveTailChunkFast (recursiveAlphaBounds 442 1200) 160 50 10,
     recursiveTailChunkFast (recursiveAlphaBounds 442 1200) 160 60 10,
     recursiveTailChunkFast (recursiveAlphaBounds 442 1200) 160 70 10,
     recursiveTailChunkFast (recursiveAlphaBounds 442 1200) 160 80 10,
     recursiveTailChunkFast (recursiveAlphaBounds 442 1200) 160 90 10,
     recursiveTailChunkFast (recursiveAlphaBounds 442 1200) 160 100 10,
     recursiveTailChunkFast (recursiveAlphaBounds 442 1200) 160 110 10,
     recursiveTailChunkFast (recursiveAlphaBounds 442 1200) 160 120 10,
     recursiveTailChunkFast (recursiveAlphaBounds 442 1200) 160 130 10,
     recursiveTailChunkFast (recursiveAlphaBounds 442 1200) 160 140 10,
     recursiveTailChunkFast (recursiveAlphaBounds 442 1200) 160 150 10] := rfl

set_option maxRecDepth 100000 in
private theorem tail_eq :
    recursiveTailLower (recursiveAlphaBounds 442 1200) 160 = 396063443584 := by
  rw [← recursiveTailLowerFast_eq, recursiveTailLowerFast_eq_chunks (recursiveAlphaBounds 442 1200) 160 tailLens (by decide)]
  have hguard : 0 < (recursiveAlphaBounds 442 1200).gammaMin ∧ (recursiveAlphaBounds 442 1200).tauMax < (recursiveAlphaBounds 442 1200).aMin := by decide
  rw [if_pos hguard]
  rw [tailChunks]
  simp only [List.sum_cons, List.sum_nil, Nat.add_zero,
    Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCellData442.Original.Landau442TailR1to160.Rows1.replay,
    Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCellData442.Original.Landau442TailR1to160.Rows11.replay,
    Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCellData442.Original.Landau442TailR1to160.Rows21.replay,
    Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCellData442.Original.Landau442TailR1to160.Rows31.replay,
    Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCellData442.Original.Landau442TailR1to160.Rows41.replay,
    Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCellData442.Original.Landau442TailR1to160.Rows51.replay,
    Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCellData442.Original.Landau442TailR1to160.Rows61.replay,
    Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCellData442.Original.Landau442TailR1to160.Rows71.replay,
    Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCellData442.Original.Landau442TailR1to160.Rows81.replay,
    Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCellData442.Original.Landau442TailR1to160.Rows91.replay,
    Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCellData442.Original.Landau442TailR1to160.Rows101.replay,
    Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCellData442.Original.Landau442TailR1to160.Rows111.replay,
    Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCellData442.Original.Landau442TailR1to160.Rows121.replay,
    Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCellData442.Original.Landau442TailR1to160.Rows131.replay,
    Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCellData442.Original.Landau442TailR1to160.Rows141.replay,
    Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCellData442.Original.Landau442TailR1to160.Rows151.replay] <;> decide +kernel

set_option maxRecDepth 100000 in
private theorem cell_eq :
    recursiveCellData 1200 300 160 442 = ⟨659208166804, 396063443584, 582019479357⟩ := by
  dsimp only [recursiveCellData]
  have hcut : ¬(122 * 12 * 1200 ≤ 100 * (14 * 1200 + 442) ∨ 1200 ≤ 442 + 1) := by decide
  have hwidth : ¬(4 * 1200 + 5 * 442 - 3 = 0) := by decide
  rw [if_neg hcut, if_neg hwidth]
  rw [triple_eq, tail_eq] <;> decide +kernel

theorem cellData : Landau.recursiveCellData 1200 300 160 442 = ⟨659208166804, 396063443584, 582019479357⟩ := cell_eq

end Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCellData442.Original.LandauCertCell442.Assemble

end

theorem Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCellData442 : Landau.recursiveCellData 1200 300 160 442 = ⟨659208166804, 396063443584, 582019479357⟩ := Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCellData442.Original.LandauCertCell442.Assemble.cellData
