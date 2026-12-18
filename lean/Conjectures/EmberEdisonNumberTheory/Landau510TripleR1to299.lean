import Mathlib
import Conjectures.EmberEdisonNumberTheory.LandauRecursiveSharedThresholdTriple.SharedTriple
import Conjectures.EmberEdisonNumberTheory.Landau510TripleR1to299.Rows1
import Conjectures.EmberEdisonNumberTheory.Landau510TripleR1to299.Rows9
import Conjectures.EmberEdisonNumberTheory.Landau510TripleR1to299.Rows17
import Conjectures.EmberEdisonNumberTheory.Landau510TripleR1to299.Rows25
import Conjectures.EmberEdisonNumberTheory.Landau510TripleR1to299.Rows33
import Conjectures.EmberEdisonNumberTheory.Landau510TripleR1to299.Rows41
import Conjectures.EmberEdisonNumberTheory.Landau510TripleR1to299.Rows49
import Conjectures.EmberEdisonNumberTheory.Landau510TripleR1to299.Rows57
import Conjectures.EmberEdisonNumberTheory.Landau510TripleR1to299.Rows65
import Conjectures.EmberEdisonNumberTheory.Landau510TripleR1to299.Rows73
import Conjectures.EmberEdisonNumberTheory.Landau510TripleR1to299.Rows81
import Conjectures.EmberEdisonNumberTheory.Landau510TripleR1to299.Rows89
import Conjectures.EmberEdisonNumberTheory.Landau510TripleR1to299.Rows97
import Conjectures.EmberEdisonNumberTheory.Landau510TripleR1to299.Rows105
import Conjectures.EmberEdisonNumberTheory.Landau510TripleR1to299.Rows113
import Conjectures.EmberEdisonNumberTheory.Landau510TripleR1to299.Rows121
import Conjectures.EmberEdisonNumberTheory.Landau510TripleR1to299.Rows129
import Conjectures.EmberEdisonNumberTheory.Landau510TripleR1to299.Rows137
import Conjectures.EmberEdisonNumberTheory.Landau510TripleR1to299.Rows145
import Conjectures.EmberEdisonNumberTheory.Landau510TripleR1to299.Rows153
import Conjectures.EmberEdisonNumberTheory.Landau510TripleR1to299.Rows161
import Conjectures.EmberEdisonNumberTheory.Landau510TripleR1to299.Rows169
import Conjectures.EmberEdisonNumberTheory.Landau510TripleR1to299.Rows177
import Conjectures.EmberEdisonNumberTheory.Landau510TripleR1to299.Rows185
import Conjectures.EmberEdisonNumberTheory.Landau510TripleR1to299.Rows193
import Conjectures.EmberEdisonNumberTheory.Landau510TripleR1to299.Rows201
import Conjectures.EmberEdisonNumberTheory.Landau510TripleR1to299.Rows209
import Conjectures.EmberEdisonNumberTheory.Landau510TripleR1to299.Rows217
import Conjectures.EmberEdisonNumberTheory.Landau510TripleR1to299.Rows225
import Conjectures.EmberEdisonNumberTheory.Landau510TripleR1to299.Rows233
import Conjectures.EmberEdisonNumberTheory.Landau510TripleR1to299.Rows241
import Conjectures.EmberEdisonNumberTheory.Landau510TripleR1to299.Rows249
import Conjectures.EmberEdisonNumberTheory.Landau510TripleR1to299.Rows257
import Conjectures.EmberEdisonNumberTheory.Landau510TripleR1to299.Rows265
import Conjectures.EmberEdisonNumberTheory.Landau510TripleR1to299.Rows273
import Conjectures.EmberEdisonNumberTheory.Landau510TripleR1to299.Rows281
import Conjectures.EmberEdisonNumberTheory.Landau510TripleR1to299.Rows289
import Conjectures.EmberEdisonNumberTheory.Landau510TripleR1to299.Rows297

/-
SPDX-License-Identifier: Apache-2.0
Goldbach entry for the mathematics of CGandGameEngineLearner.
https://github.com/CGandGameEngineLearner/landau-fourth-problem-1.323/blob/42cd8945093d9c82379dc9193b2e5fb6c8758c78/lean/Landau/HarmanRecursiveCertificate.lean
-/

theorem Conjectures.EmberEdisonNumberTheory.Landau510TripleR1to299 : ((Landau.weightedTripleChunkShared 1200 300 510 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 510 - 3) (72 * 1200 * 300)) 0 8 = 53419973) ∧
  (Landau.weightedTripleChunkShared 1200 300 510 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 510 - 3) (72 * 1200 * 300)) 8 8 = 356920916) ∧
  (Landau.weightedTripleChunkShared 1200 300 510 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 510 - 3) (72 * 1200 * 300)) 16 8 = 963855429) ∧
  (Landau.weightedTripleChunkShared 1200 300 510 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 510 - 3) (72 * 1200 * 300)) 24 8 = 1804185491) ∧
  (Landau.weightedTripleChunkShared 1200 300 510 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 510 - 3) (72 * 1200 * 300)) 32 8 = 2784783880) ∧
  (Landau.weightedTripleChunkShared 1200 300 510 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 510 - 3) (72 * 1200 * 300)) 40 8 = 3874010697) ∧
  (Landau.weightedTripleChunkShared 1200 300 510 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 510 - 3) (72 * 1200 * 300)) 48 8 = 5049749171) ∧
  (Landau.weightedTripleChunkShared 1200 300 510 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 510 - 3) (72 * 1200 * 300)) 56 8 = 6287157618) ∧
  (Landau.weightedTripleChunkShared 1200 300 510 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 510 - 3) (72 * 1200 * 300)) 64 8 = 7565874652) ∧
  (Landau.weightedTripleChunkShared 1200 300 510 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 510 - 3) (72 * 1200 * 300)) 72 8 = 8869544407) ∧
  (Landau.weightedTripleChunkShared 1200 300 510 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 510 - 3) (72 * 1200 * 300)) 80 8 = 10184900558) ∧
  (Landau.weightedTripleChunkShared 1200 300 510 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 510 - 3) (72 * 1200 * 300)) 88 8 = 11454370814) ∧
  (Landau.weightedTripleChunkShared 1200 300 510 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 510 - 3) (72 * 1200 * 300)) 96 8 = 12564478358) ∧
  (Landau.weightedTripleChunkShared 1200 300 510 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 510 - 3) (72 * 1200 * 300)) 104 8 = 13500457937) ∧
  (Landau.weightedTripleChunkShared 1200 300 510 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 510 - 3) (72 * 1200 * 300)) 112 8 = 14260647154) ∧
  (Landau.weightedTripleChunkShared 1200 300 510 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 510 - 3) (72 * 1200 * 300)) 120 8 = 14840290557) ∧
  (Landau.weightedTripleChunkShared 1200 300 510 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 510 - 3) (72 * 1200 * 300)) 128 8 = 15495452750) ∧
  (Landau.weightedTripleChunkShared 1200 300 510 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 510 - 3) (72 * 1200 * 300)) 136 8 = 16991431272) ∧
  (Landau.weightedTripleChunkShared 1200 300 510 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 510 - 3) (72 * 1200 * 300)) 144 8 = 18503134451) ∧
  (Landau.weightedTripleChunkShared 1200 300 510 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 510 - 3) (72 * 1200 * 300)) 152 8 = 19940170670) ∧
  (Landau.weightedTripleChunkShared 1200 300 510 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 510 - 3) (72 * 1200 * 300)) 160 8 = 21305745193) ∧
  (Landau.weightedTripleChunkShared 1200 300 510 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 510 - 3) (72 * 1200 * 300)) 168 8 = 22603080539) ∧
  (Landau.weightedTripleChunkShared 1200 300 510 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 510 - 3) (72 * 1200 * 300)) 176 8 = 23835771594) ∧
  (Landau.weightedTripleChunkShared 1200 300 510 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 510 - 3) (72 * 1200 * 300)) 184 8 = 25007017819) ∧
  (Landau.weightedTripleChunkShared 1200 300 510 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 510 - 3) (72 * 1200 * 300)) 192 8 = 26120208483) ∧
  (Landau.weightedTripleChunkShared 1200 300 510 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 510 - 3) (72 * 1200 * 300)) 200 8 = 27178461321) ∧
  (Landau.weightedTripleChunkShared 1200 300 510 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 510 - 3) (72 * 1200 * 300)) 208 8 = 28184902491) ∧
  (Landau.weightedTripleChunkShared 1200 300 510 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 510 - 3) (72 * 1200 * 300)) 216 8 = 29142366162) ∧
  (Landau.weightedTripleChunkShared 1200 300 510 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 510 - 3) (72 * 1200 * 300)) 224 8 = 30053625963) ∧
  (Landau.weightedTripleChunkShared 1200 300 510 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 510 - 3) (72 * 1200 * 300)) 232 8 = 30921112253) ∧
  (Landau.weightedTripleChunkShared 1200 300 510 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 510 - 3) (72 * 1200 * 300)) 240 8 = 31711105669) ∧
  (Landau.weightedTripleChunkShared 1200 300 510 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 510 - 3) (72 * 1200 * 300)) 248 8 = 32404947652) ∧
  (Landau.weightedTripleChunkShared 1200 300 510 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 510 - 3) (72 * 1200 * 300)) 256 8 = 33155367756) ∧
  (Landau.weightedTripleChunkShared 1200 300 510 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 510 - 3) (72 * 1200 * 300)) 264 8 = 33807757459) ∧
  (Landau.weightedTripleChunkShared 1200 300 510 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 510 - 3) (72 * 1200 * 300)) 272 8 = 34362672467) ∧
  (Landau.weightedTripleChunkShared 1200 300 510 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 510 - 3) (72 * 1200 * 300)) 280 8 = 34862601351) ∧
  (Landau.weightedTripleChunkShared 1200 300 510 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 510 - 3) (72 * 1200 * 300)) 288 8 = 35310485131) ∧
  (Landau.weightedTripleChunkShared 1200 300 510 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 510 - 3) (72 * 1200 * 300)) 296 3 = 13346749667)) := by
  exact ⟨Conjectures.EmberEdisonNumberTheory.Landau510TripleR1to299.Rows1.replay, Conjectures.EmberEdisonNumberTheory.Landau510TripleR1to299.Rows9.replay, Conjectures.EmberEdisonNumberTheory.Landau510TripleR1to299.Rows17.replay, Conjectures.EmberEdisonNumberTheory.Landau510TripleR1to299.Rows25.replay, Conjectures.EmberEdisonNumberTheory.Landau510TripleR1to299.Rows33.replay, Conjectures.EmberEdisonNumberTheory.Landau510TripleR1to299.Rows41.replay, Conjectures.EmberEdisonNumberTheory.Landau510TripleR1to299.Rows49.replay, Conjectures.EmberEdisonNumberTheory.Landau510TripleR1to299.Rows57.replay, Conjectures.EmberEdisonNumberTheory.Landau510TripleR1to299.Rows65.replay, Conjectures.EmberEdisonNumberTheory.Landau510TripleR1to299.Rows73.replay, Conjectures.EmberEdisonNumberTheory.Landau510TripleR1to299.Rows81.replay, Conjectures.EmberEdisonNumberTheory.Landau510TripleR1to299.Rows89.replay, Conjectures.EmberEdisonNumberTheory.Landau510TripleR1to299.Rows97.replay, Conjectures.EmberEdisonNumberTheory.Landau510TripleR1to299.Rows105.replay, Conjectures.EmberEdisonNumberTheory.Landau510TripleR1to299.Rows113.replay, Conjectures.EmberEdisonNumberTheory.Landau510TripleR1to299.Rows121.replay, Conjectures.EmberEdisonNumberTheory.Landau510TripleR1to299.Rows129.replay, Conjectures.EmberEdisonNumberTheory.Landau510TripleR1to299.Rows137.replay, Conjectures.EmberEdisonNumberTheory.Landau510TripleR1to299.Rows145.replay, Conjectures.EmberEdisonNumberTheory.Landau510TripleR1to299.Rows153.replay, Conjectures.EmberEdisonNumberTheory.Landau510TripleR1to299.Rows161.replay, Conjectures.EmberEdisonNumberTheory.Landau510TripleR1to299.Rows169.replay, Conjectures.EmberEdisonNumberTheory.Landau510TripleR1to299.Rows177.replay, Conjectures.EmberEdisonNumberTheory.Landau510TripleR1to299.Rows185.replay, Conjectures.EmberEdisonNumberTheory.Landau510TripleR1to299.Rows193.replay, Conjectures.EmberEdisonNumberTheory.Landau510TripleR1to299.Rows201.replay, Conjectures.EmberEdisonNumberTheory.Landau510TripleR1to299.Rows209.replay, Conjectures.EmberEdisonNumberTheory.Landau510TripleR1to299.Rows217.replay, Conjectures.EmberEdisonNumberTheory.Landau510TripleR1to299.Rows225.replay, Conjectures.EmberEdisonNumberTheory.Landau510TripleR1to299.Rows233.replay, Conjectures.EmberEdisonNumberTheory.Landau510TripleR1to299.Rows241.replay, Conjectures.EmberEdisonNumberTheory.Landau510TripleR1to299.Rows249.replay, Conjectures.EmberEdisonNumberTheory.Landau510TripleR1to299.Rows257.replay, Conjectures.EmberEdisonNumberTheory.Landau510TripleR1to299.Rows265.replay, Conjectures.EmberEdisonNumberTheory.Landau510TripleR1to299.Rows273.replay, Conjectures.EmberEdisonNumberTheory.Landau510TripleR1to299.Rows281.replay, Conjectures.EmberEdisonNumberTheory.Landau510TripleR1to299.Rows289.replay, Conjectures.EmberEdisonNumberTheory.Landau510TripleR1to299.Rows297.replay⟩
