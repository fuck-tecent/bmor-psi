import Conjectures.EmberEdisonNumberTheory.LandauRecursiveSharedThresholdTriple.SharedTriple
import Conjectures.EmberEdisonNumberTheory.LandauRecursiveFastTail.FastTail
import Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCell1.ChunkReduction
import Conjectures.EmberEdisonNumberTheory.Landau676TripleR1to4
import Conjectures.EmberEdisonNumberTheory.Landau676TripleR5to8
import Conjectures.EmberEdisonNumberTheory.Landau676TripleR9to12
import Conjectures.EmberEdisonNumberTheory.Landau676TripleR13to50
import Conjectures.EmberEdisonNumberTheory.Landau676TripleR51to84
import Conjectures.EmberEdisonNumberTheory.Landau676TripleR85to119
import Conjectures.EmberEdisonNumberTheory.Landau676TripleR120to150
import Conjectures.EmberEdisonNumberTheory.Landau676TripleR151to157
import Conjectures.EmberEdisonNumberTheory.Landau676TripleR158to181
import Conjectures.EmberEdisonNumberTheory.Landau676TripleR182to205
import Conjectures.EmberEdisonNumberTheory.Landau676TripleR206to232
import Conjectures.EmberEdisonNumberTheory.Landau676TripleR233to244
import Conjectures.EmberEdisonNumberTheory.Landau676TripleR245to256
import Conjectures.EmberEdisonNumberTheory.Landau676TripleR257to268
import Conjectures.EmberEdisonNumberTheory.Landau676TripleR269to280
import Conjectures.EmberEdisonNumberTheory.Landau676TripleR281to292
import Conjectures.EmberEdisonNumberTheory.Landau676TripleR293to299
import Conjectures.EmberEdisonNumberTheory.Landau676TailR1to40
import Conjectures.EmberEdisonNumberTheory.Landau676TailR41to80
import Conjectures.EmberEdisonNumberTheory.Landau676TailR81to120
import Conjectures.EmberEdisonNumberTheory.Landau676TailR121to160

/-
SPDX-License-Identifier: Apache-2.0
Combine independent fixed-point certificates for one canonical grid cell.
https://github.com/CGandGameEngineLearner/landau-fourth-problem-1.323/blob/42cd8945093d9c82379dc9193b2e5fb6c8758c78/lean/Landau/HarmanRecursiveCertificate.lean
-/

namespace Conjectures.EmberEdisonNumberTheory.LandauCertCell676.Assemble

open Landau

private def tripleLens : List ℕ := [2, 2, 2, 2, 2, 2, 8, 8, 8, 8, 6, 8, 8, 8, 8, 2, 7, 7, 7, 7, 7, 7, 7, 7, 7, 3, 3, 3, 1, 6, 6, 6, 6, 6, 6, 6, 6, 7, 7, 7, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 1]

private theorem tripleChunks :
    chunkSums (fun index => weightedTripleRowTermShared 1200 300 676 (72 * 1200 * 300) (floorScaled (4 * 1200 + 5 * 676 - 3) (72 * 1200 * 300)) (index + 1)) tripleLens 0 =
    [weightedTripleChunkShared 1200 300 676 (72 * 1200 * 300) (floorScaled (4 * 1200 + 5 * 676 - 3) (72 * 1200 * 300)) 0 2,
     weightedTripleChunkShared 1200 300 676 (72 * 1200 * 300) (floorScaled (4 * 1200 + 5 * 676 - 3) (72 * 1200 * 300)) 2 2,
     weightedTripleChunkShared 1200 300 676 (72 * 1200 * 300) (floorScaled (4 * 1200 + 5 * 676 - 3) (72 * 1200 * 300)) 4 2,
     weightedTripleChunkShared 1200 300 676 (72 * 1200 * 300) (floorScaled (4 * 1200 + 5 * 676 - 3) (72 * 1200 * 300)) 6 2,
     weightedTripleChunkShared 1200 300 676 (72 * 1200 * 300) (floorScaled (4 * 1200 + 5 * 676 - 3) (72 * 1200 * 300)) 8 2,
     weightedTripleChunkShared 1200 300 676 (72 * 1200 * 300) (floorScaled (4 * 1200 + 5 * 676 - 3) (72 * 1200 * 300)) 10 2,
     weightedTripleChunkShared 1200 300 676 (72 * 1200 * 300) (floorScaled (4 * 1200 + 5 * 676 - 3) (72 * 1200 * 300)) 12 8,
     weightedTripleChunkShared 1200 300 676 (72 * 1200 * 300) (floorScaled (4 * 1200 + 5 * 676 - 3) (72 * 1200 * 300)) 20 8,
     weightedTripleChunkShared 1200 300 676 (72 * 1200 * 300) (floorScaled (4 * 1200 + 5 * 676 - 3) (72 * 1200 * 300)) 28 8,
     weightedTripleChunkShared 1200 300 676 (72 * 1200 * 300) (floorScaled (4 * 1200 + 5 * 676 - 3) (72 * 1200 * 300)) 36 8,
     weightedTripleChunkShared 1200 300 676 (72 * 1200 * 300) (floorScaled (4 * 1200 + 5 * 676 - 3) (72 * 1200 * 300)) 44 6,
     weightedTripleChunkShared 1200 300 676 (72 * 1200 * 300) (floorScaled (4 * 1200 + 5 * 676 - 3) (72 * 1200 * 300)) 50 8,
     weightedTripleChunkShared 1200 300 676 (72 * 1200 * 300) (floorScaled (4 * 1200 + 5 * 676 - 3) (72 * 1200 * 300)) 58 8,
     weightedTripleChunkShared 1200 300 676 (72 * 1200 * 300) (floorScaled (4 * 1200 + 5 * 676 - 3) (72 * 1200 * 300)) 66 8,
     weightedTripleChunkShared 1200 300 676 (72 * 1200 * 300) (floorScaled (4 * 1200 + 5 * 676 - 3) (72 * 1200 * 300)) 74 8,
     weightedTripleChunkShared 1200 300 676 (72 * 1200 * 300) (floorScaled (4 * 1200 + 5 * 676 - 3) (72 * 1200 * 300)) 82 2,
     weightedTripleChunkShared 1200 300 676 (72 * 1200 * 300) (floorScaled (4 * 1200 + 5 * 676 - 3) (72 * 1200 * 300)) 84 7,
     weightedTripleChunkShared 1200 300 676 (72 * 1200 * 300) (floorScaled (4 * 1200 + 5 * 676 - 3) (72 * 1200 * 300)) 91 7,
     weightedTripleChunkShared 1200 300 676 (72 * 1200 * 300) (floorScaled (4 * 1200 + 5 * 676 - 3) (72 * 1200 * 300)) 98 7,
     weightedTripleChunkShared 1200 300 676 (72 * 1200 * 300) (floorScaled (4 * 1200 + 5 * 676 - 3) (72 * 1200 * 300)) 105 7,
     weightedTripleChunkShared 1200 300 676 (72 * 1200 * 300) (floorScaled (4 * 1200 + 5 * 676 - 3) (72 * 1200 * 300)) 112 7,
     weightedTripleChunkShared 1200 300 676 (72 * 1200 * 300) (floorScaled (4 * 1200 + 5 * 676 - 3) (72 * 1200 * 300)) 119 7,
     weightedTripleChunkShared 1200 300 676 (72 * 1200 * 300) (floorScaled (4 * 1200 + 5 * 676 - 3) (72 * 1200 * 300)) 126 7,
     weightedTripleChunkShared 1200 300 676 (72 * 1200 * 300) (floorScaled (4 * 1200 + 5 * 676 - 3) (72 * 1200 * 300)) 133 7,
     weightedTripleChunkShared 1200 300 676 (72 * 1200 * 300) (floorScaled (4 * 1200 + 5 * 676 - 3) (72 * 1200 * 300)) 140 7,
     weightedTripleChunkShared 1200 300 676 (72 * 1200 * 300) (floorScaled (4 * 1200 + 5 * 676 - 3) (72 * 1200 * 300)) 147 3,
     weightedTripleChunkShared 1200 300 676 (72 * 1200 * 300) (floorScaled (4 * 1200 + 5 * 676 - 3) (72 * 1200 * 300)) 150 3,
     weightedTripleChunkShared 1200 300 676 (72 * 1200 * 300) (floorScaled (4 * 1200 + 5 * 676 - 3) (72 * 1200 * 300)) 153 3,
     weightedTripleChunkShared 1200 300 676 (72 * 1200 * 300) (floorScaled (4 * 1200 + 5 * 676 - 3) (72 * 1200 * 300)) 156 1,
     weightedTripleChunkShared 1200 300 676 (72 * 1200 * 300) (floorScaled (4 * 1200 + 5 * 676 - 3) (72 * 1200 * 300)) 157 6,
     weightedTripleChunkShared 1200 300 676 (72 * 1200 * 300) (floorScaled (4 * 1200 + 5 * 676 - 3) (72 * 1200 * 300)) 163 6,
     weightedTripleChunkShared 1200 300 676 (72 * 1200 * 300) (floorScaled (4 * 1200 + 5 * 676 - 3) (72 * 1200 * 300)) 169 6,
     weightedTripleChunkShared 1200 300 676 (72 * 1200 * 300) (floorScaled (4 * 1200 + 5 * 676 - 3) (72 * 1200 * 300)) 175 6,
     weightedTripleChunkShared 1200 300 676 (72 * 1200 * 300) (floorScaled (4 * 1200 + 5 * 676 - 3) (72 * 1200 * 300)) 181 6,
     weightedTripleChunkShared 1200 300 676 (72 * 1200 * 300) (floorScaled (4 * 1200 + 5 * 676 - 3) (72 * 1200 * 300)) 187 6,
     weightedTripleChunkShared 1200 300 676 (72 * 1200 * 300) (floorScaled (4 * 1200 + 5 * 676 - 3) (72 * 1200 * 300)) 193 6,
     weightedTripleChunkShared 1200 300 676 (72 * 1200 * 300) (floorScaled (4 * 1200 + 5 * 676 - 3) (72 * 1200 * 300)) 199 6,
     weightedTripleChunkShared 1200 300 676 (72 * 1200 * 300) (floorScaled (4 * 1200 + 5 * 676 - 3) (72 * 1200 * 300)) 205 7,
     weightedTripleChunkShared 1200 300 676 (72 * 1200 * 300) (floorScaled (4 * 1200 + 5 * 676 - 3) (72 * 1200 * 300)) 212 7,
     weightedTripleChunkShared 1200 300 676 (72 * 1200 * 300) (floorScaled (4 * 1200 + 5 * 676 - 3) (72 * 1200 * 300)) 219 7,
     weightedTripleChunkShared 1200 300 676 (72 * 1200 * 300) (floorScaled (4 * 1200 + 5 * 676 - 3) (72 * 1200 * 300)) 226 6,
     weightedTripleChunkShared 1200 300 676 (72 * 1200 * 300) (floorScaled (4 * 1200 + 5 * 676 - 3) (72 * 1200 * 300)) 232 6,
     weightedTripleChunkShared 1200 300 676 (72 * 1200 * 300) (floorScaled (4 * 1200 + 5 * 676 - 3) (72 * 1200 * 300)) 238 6,
     weightedTripleChunkShared 1200 300 676 (72 * 1200 * 300) (floorScaled (4 * 1200 + 5 * 676 - 3) (72 * 1200 * 300)) 244 6,
     weightedTripleChunkShared 1200 300 676 (72 * 1200 * 300) (floorScaled (4 * 1200 + 5 * 676 - 3) (72 * 1200 * 300)) 250 6,
     weightedTripleChunkShared 1200 300 676 (72 * 1200 * 300) (floorScaled (4 * 1200 + 5 * 676 - 3) (72 * 1200 * 300)) 256 6,
     weightedTripleChunkShared 1200 300 676 (72 * 1200 * 300) (floorScaled (4 * 1200 + 5 * 676 - 3) (72 * 1200 * 300)) 262 6,
     weightedTripleChunkShared 1200 300 676 (72 * 1200 * 300) (floorScaled (4 * 1200 + 5 * 676 - 3) (72 * 1200 * 300)) 268 6,
     weightedTripleChunkShared 1200 300 676 (72 * 1200 * 300) (floorScaled (4 * 1200 + 5 * 676 - 3) (72 * 1200 * 300)) 274 6,
     weightedTripleChunkShared 1200 300 676 (72 * 1200 * 300) (floorScaled (4 * 1200 + 5 * 676 - 3) (72 * 1200 * 300)) 280 6,
     weightedTripleChunkShared 1200 300 676 (72 * 1200 * 300) (floorScaled (4 * 1200 + 5 * 676 - 3) (72 * 1200 * 300)) 286 6,
     weightedTripleChunkShared 1200 300 676 (72 * 1200 * 300) (floorScaled (4 * 1200 + 5 * 676 - 3) (72 * 1200 * 300)) 292 6,
     weightedTripleChunkShared 1200 300 676 (72 * 1200 * 300) (floorScaled (4 * 1200 + 5 * 676 - 3) (72 * 1200 * 300)) 298 1] := rfl

private theorem triple_eq :
    weightedTripleLower 1200 300 676 (72 * 1200 * 300) (floorScaled (4 * 1200 + 5 * 676 - 3) (72 * 1200 * 300)) = 1769224278687 := by
  rw [weightedTripleLower_eq_chunksShared 1200 300 676 (72 * 1200 * 300) (floorScaled (4 * 1200 + 5 * 676 - 3) (72 * 1200 * 300)) tripleLens (by decide)]
  rw [tripleChunks]
  simp only [List.sum_cons, List.sum_nil, Nat.add_zero,
    Conjectures.EmberEdisonNumberTheory.Landau676TripleR1to4.Rows1.replay,
    Conjectures.EmberEdisonNumberTheory.Landau676TripleR1to4.Rows3.replay,
    Conjectures.EmberEdisonNumberTheory.Landau676TripleR5to8.Rows5.replay,
    Conjectures.EmberEdisonNumberTheory.Landau676TripleR5to8.Rows7.replay,
    Conjectures.EmberEdisonNumberTheory.Landau676TripleR9to12.Rows9.replay,
    Conjectures.EmberEdisonNumberTheory.Landau676TripleR9to12.Rows11.replay,
    Conjectures.EmberEdisonNumberTheory.Landau676TripleR13to50.Rows13.replay,
    Conjectures.EmberEdisonNumberTheory.Landau676TripleR13to50.Rows21.replay,
    Conjectures.EmberEdisonNumberTheory.Landau676TripleR13to50.Rows29.replay,
    Conjectures.EmberEdisonNumberTheory.Landau676TripleR13to50.Rows37.replay,
    Conjectures.EmberEdisonNumberTheory.Landau676TripleR13to50.Rows45.replay,
    Conjectures.EmberEdisonNumberTheory.Landau676TripleR51to84.Rows51.replay,
    Conjectures.EmberEdisonNumberTheory.Landau676TripleR51to84.Rows59.replay,
    Conjectures.EmberEdisonNumberTheory.Landau676TripleR51to84.Rows67.replay,
    Conjectures.EmberEdisonNumberTheory.Landau676TripleR51to84.Rows75.replay,
    Conjectures.EmberEdisonNumberTheory.Landau676TripleR51to84.Rows83.replay,
    Conjectures.EmberEdisonNumberTheory.Landau676TripleR85to119.Rows85.replay,
    Conjectures.EmberEdisonNumberTheory.Landau676TripleR85to119.Rows92.replay,
    Conjectures.EmberEdisonNumberTheory.Landau676TripleR85to119.Rows99.replay,
    Conjectures.EmberEdisonNumberTheory.Landau676TripleR85to119.Rows106.replay,
    Conjectures.EmberEdisonNumberTheory.Landau676TripleR85to119.Rows113.replay,
    Conjectures.EmberEdisonNumberTheory.Landau676TripleR120to150.Rows120.replay,
    Conjectures.EmberEdisonNumberTheory.Landau676TripleR120to150.Rows127.replay,
    Conjectures.EmberEdisonNumberTheory.Landau676TripleR120to150.Rows134.replay,
    Conjectures.EmberEdisonNumberTheory.Landau676TripleR120to150.Rows141.replay,
    Conjectures.EmberEdisonNumberTheory.Landau676TripleR120to150.Rows148.replay,
    Conjectures.EmberEdisonNumberTheory.Landau676TripleR151to157.Rows151.replay,
    Conjectures.EmberEdisonNumberTheory.Landau676TripleR151to157.Rows154.replay,
    Conjectures.EmberEdisonNumberTheory.Landau676TripleR151to157.Rows157.replay,
    Conjectures.EmberEdisonNumberTheory.Landau676TripleR158to181.Rows158.replay,
    Conjectures.EmberEdisonNumberTheory.Landau676TripleR158to181.Rows164.replay,
    Conjectures.EmberEdisonNumberTheory.Landau676TripleR158to181.Rows170.replay,
    Conjectures.EmberEdisonNumberTheory.Landau676TripleR158to181.Rows176.replay,
    Conjectures.EmberEdisonNumberTheory.Landau676TripleR182to205.Rows182.replay,
    Conjectures.EmberEdisonNumberTheory.Landau676TripleR182to205.Rows188.replay,
    Conjectures.EmberEdisonNumberTheory.Landau676TripleR182to205.Rows194.replay,
    Conjectures.EmberEdisonNumberTheory.Landau676TripleR182to205.Rows200.replay,
    Conjectures.EmberEdisonNumberTheory.Landau676TripleR206to232.Rows206.replay,
    Conjectures.EmberEdisonNumberTheory.Landau676TripleR206to232.Rows213.replay,
    Conjectures.EmberEdisonNumberTheory.Landau676TripleR206to232.Rows220.replay,
    Conjectures.EmberEdisonNumberTheory.Landau676TripleR206to232.Rows227.replay,
    Conjectures.EmberEdisonNumberTheory.Landau676TripleR233to244.Rows233.replay,
    Conjectures.EmberEdisonNumberTheory.Landau676TripleR233to244.Rows239.replay,
    Conjectures.EmberEdisonNumberTheory.Landau676TripleR245to256.Rows245.replay,
    Conjectures.EmberEdisonNumberTheory.Landau676TripleR245to256.Rows251.replay,
    Conjectures.EmberEdisonNumberTheory.Landau676TripleR257to268.Rows257.replay,
    Conjectures.EmberEdisonNumberTheory.Landau676TripleR257to268.Rows263.replay,
    Conjectures.EmberEdisonNumberTheory.Landau676TripleR269to280.Rows269.replay,
    Conjectures.EmberEdisonNumberTheory.Landau676TripleR269to280.Rows275.replay,
    Conjectures.EmberEdisonNumberTheory.Landau676TripleR281to292.Rows281.replay,
    Conjectures.EmberEdisonNumberTheory.Landau676TripleR281to292.Rows287.replay,
    Conjectures.EmberEdisonNumberTheory.Landau676TripleR293to299.Rows293.replay,
    Conjectures.EmberEdisonNumberTheory.Landau676TripleR293to299.Rows299.replay] <;> decide +kernel

private def tailLens : List ℕ := [10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10]

private theorem tailChunks :
    chunkSums (recursiveTailRowLowerFast (recursiveAlphaBounds 676 1200) 160) tailLens 0 =
    [recursiveTailChunkFast (recursiveAlphaBounds 676 1200) 160 0 10,
     recursiveTailChunkFast (recursiveAlphaBounds 676 1200) 160 10 10,
     recursiveTailChunkFast (recursiveAlphaBounds 676 1200) 160 20 10,
     recursiveTailChunkFast (recursiveAlphaBounds 676 1200) 160 30 10,
     recursiveTailChunkFast (recursiveAlphaBounds 676 1200) 160 40 10,
     recursiveTailChunkFast (recursiveAlphaBounds 676 1200) 160 50 10,
     recursiveTailChunkFast (recursiveAlphaBounds 676 1200) 160 60 10,
     recursiveTailChunkFast (recursiveAlphaBounds 676 1200) 160 70 10,
     recursiveTailChunkFast (recursiveAlphaBounds 676 1200) 160 80 10,
     recursiveTailChunkFast (recursiveAlphaBounds 676 1200) 160 90 10,
     recursiveTailChunkFast (recursiveAlphaBounds 676 1200) 160 100 10,
     recursiveTailChunkFast (recursiveAlphaBounds 676 1200) 160 110 10,
     recursiveTailChunkFast (recursiveAlphaBounds 676 1200) 160 120 10,
     recursiveTailChunkFast (recursiveAlphaBounds 676 1200) 160 130 10,
     recursiveTailChunkFast (recursiveAlphaBounds 676 1200) 160 140 10,
     recursiveTailChunkFast (recursiveAlphaBounds 676 1200) 160 150 10] := rfl

private theorem tail_eq :
    recursiveTailLower (recursiveAlphaBounds 676 1200) 160 = 452059277837 := by
  rw [← recursiveTailLowerFast_eq, recursiveTailLowerFast_eq_chunks (recursiveAlphaBounds 676 1200) 160 tailLens (by decide)]
  have hguard : 0 < (recursiveAlphaBounds 676 1200).gammaMin ∧ (recursiveAlphaBounds 676 1200).tauMax < (recursiveAlphaBounds 676 1200).aMin := by decide
  rw [if_pos hguard]
  rw [tailChunks]
  simp only [List.sum_cons, List.sum_nil, Nat.add_zero,
    Conjectures.EmberEdisonNumberTheory.Landau676TailR1to40.Rows1.replay,
    Conjectures.EmberEdisonNumberTheory.Landau676TailR1to40.Rows11.replay,
    Conjectures.EmberEdisonNumberTheory.Landau676TailR1to40.Rows21.replay,
    Conjectures.EmberEdisonNumberTheory.Landau676TailR1to40.Rows31.replay,
    Conjectures.EmberEdisonNumberTheory.Landau676TailR41to80.Rows41.replay,
    Conjectures.EmberEdisonNumberTheory.Landau676TailR41to80.Rows51.replay,
    Conjectures.EmberEdisonNumberTheory.Landau676TailR41to80.Rows61.replay,
    Conjectures.EmberEdisonNumberTheory.Landau676TailR41to80.Rows71.replay,
    Conjectures.EmberEdisonNumberTheory.Landau676TailR81to120.Rows81.replay,
    Conjectures.EmberEdisonNumberTheory.Landau676TailR81to120.Rows91.replay,
    Conjectures.EmberEdisonNumberTheory.Landau676TailR81to120.Rows101.replay,
    Conjectures.EmberEdisonNumberTheory.Landau676TailR81to120.Rows111.replay,
    Conjectures.EmberEdisonNumberTheory.Landau676TailR121to160.Rows121.replay,
    Conjectures.EmberEdisonNumberTheory.Landau676TailR121to160.Rows131.replay,
    Conjectures.EmberEdisonNumberTheory.Landau676TailR121to160.Rows141.replay,
    Conjectures.EmberEdisonNumberTheory.Landau676TailR121to160.Rows151.replay] <;> decide +kernel

set_option maxRecDepth 100000 in
private theorem cell_eq :
    recursiveCellData 1200 300 160 676 = ⟨214517123385, 452059277837, 2147150242661⟩ := by
  dsimp only [recursiveCellData]
  have hcut : ¬(122 * 12 * 1200 ≤ 100 * (14 * 1200 + 676) ∨ 1200 ≤ 676 + 1) := by decide
  have hwidth : ¬(4 * 1200 + 5 * 676 - 3 = 0) := by decide
  rw [if_neg hcut, if_neg hwidth]
  rw [triple_eq, tail_eq] <;> decide +kernel

private theorem oneCellRange (start : ℕ) :
    recursiveCertificateDataRange 1200 300 160 start 1 =
      (let cell := recursiveCellData 1200 300 160 start
       ⟨0 + cell.saving, 0 + cell.tail, 0 + cell.a3, 0 + if 0 < cell.saving then 1 else 0⟩) := rfl

theorem result : Landau.recursiveCertificateDataRange 1200 300 160 676 1 = ⟨214517123385, 452059277837, 2147150242661, 1⟩ := by
  rw [oneCellRange, cell_eq] <;> decide +kernel

end Conjectures.EmberEdisonNumberTheory.LandauCertCell676.Assemble
