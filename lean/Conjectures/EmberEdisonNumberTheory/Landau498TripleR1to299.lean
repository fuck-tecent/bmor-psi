import Mathlib
import Conjectures.EmberEdisonNumberTheory.LandauRecursiveSharedThresholdTriple.SharedTriple
import Conjectures.EmberEdisonNumberTheory.Landau498TripleR1to299.Rows1
import Conjectures.EmberEdisonNumberTheory.Landau498TripleR1to299.Rows9
import Conjectures.EmberEdisonNumberTheory.Landau498TripleR1to299.Rows17
import Conjectures.EmberEdisonNumberTheory.Landau498TripleR1to299.Rows25
import Conjectures.EmberEdisonNumberTheory.Landau498TripleR1to299.Rows33
import Conjectures.EmberEdisonNumberTheory.Landau498TripleR1to299.Rows41
import Conjectures.EmberEdisonNumberTheory.Landau498TripleR1to299.Rows49
import Conjectures.EmberEdisonNumberTheory.Landau498TripleR1to299.Rows57
import Conjectures.EmberEdisonNumberTheory.Landau498TripleR1to299.Rows65
import Conjectures.EmberEdisonNumberTheory.Landau498TripleR1to299.Rows73
import Conjectures.EmberEdisonNumberTheory.Landau498TripleR1to299.Rows81
import Conjectures.EmberEdisonNumberTheory.Landau498TripleR1to299.Rows89
import Conjectures.EmberEdisonNumberTheory.Landau498TripleR1to299.Rows97
import Conjectures.EmberEdisonNumberTheory.Landau498TripleR1to299.Rows105
import Conjectures.EmberEdisonNumberTheory.Landau498TripleR1to299.Rows113
import Conjectures.EmberEdisonNumberTheory.Landau498TripleR1to299.Rows121
import Conjectures.EmberEdisonNumberTheory.Landau498TripleR1to299.Rows129
import Conjectures.EmberEdisonNumberTheory.Landau498TripleR1to299.Rows137
import Conjectures.EmberEdisonNumberTheory.Landau498TripleR1to299.Rows145
import Conjectures.EmberEdisonNumberTheory.Landau498TripleR1to299.Rows153
import Conjectures.EmberEdisonNumberTheory.Landau498TripleR1to299.Rows161
import Conjectures.EmberEdisonNumberTheory.Landau498TripleR1to299.Rows169
import Conjectures.EmberEdisonNumberTheory.Landau498TripleR1to299.Rows177
import Conjectures.EmberEdisonNumberTheory.Landau498TripleR1to299.Rows185
import Conjectures.EmberEdisonNumberTheory.Landau498TripleR1to299.Rows193
import Conjectures.EmberEdisonNumberTheory.Landau498TripleR1to299.Rows201
import Conjectures.EmberEdisonNumberTheory.Landau498TripleR1to299.Rows209
import Conjectures.EmberEdisonNumberTheory.Landau498TripleR1to299.Rows217
import Conjectures.EmberEdisonNumberTheory.Landau498TripleR1to299.Rows225
import Conjectures.EmberEdisonNumberTheory.Landau498TripleR1to299.Rows233
import Conjectures.EmberEdisonNumberTheory.Landau498TripleR1to299.Rows241
import Conjectures.EmberEdisonNumberTheory.Landau498TripleR1to299.Rows249
import Conjectures.EmberEdisonNumberTheory.Landau498TripleR1to299.Rows257
import Conjectures.EmberEdisonNumberTheory.Landau498TripleR1to299.Rows265
import Conjectures.EmberEdisonNumberTheory.Landau498TripleR1to299.Rows273
import Conjectures.EmberEdisonNumberTheory.Landau498TripleR1to299.Rows281
import Conjectures.EmberEdisonNumberTheory.Landau498TripleR1to299.Rows289
import Conjectures.EmberEdisonNumberTheory.Landau498TripleR1to299.Rows297

/-
SPDX-License-Identifier: Apache-2.0
Goldbach entry for the mathematics of CGandGameEngineLearner.
https://github.com/CGandGameEngineLearner/landau-fourth-problem-1.323/blob/42cd8945093d9c82379dc9193b2e5fb6c8758c78/lean/Landau/HarmanRecursiveCertificate.lean
-/

theorem Conjectures.EmberEdisonNumberTheory.Landau498TripleR1to299 : ((Landau.weightedTripleChunkShared 1200 300 498 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 498 - 3) (72 * 1200 * 300)) 0 8 = 48734906) ∧
  (Landau.weightedTripleChunkShared 1200 300 498 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 498 - 3) (72 * 1200 * 300)) 8 8 = 349781954) ∧
  (Landau.weightedTripleChunkShared 1200 300 498 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 498 - 3) (72 * 1200 * 300)) 16 8 = 916667549) ∧
  (Landau.weightedTripleChunkShared 1200 300 498 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 498 - 3) (72 * 1200 * 300)) 24 8 = 1664249637) ∧
  (Landau.weightedTripleChunkShared 1200 300 498 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 498 - 3) (72 * 1200 * 300)) 32 8 = 2557888394) ∧
  (Landau.weightedTripleChunkShared 1200 300 498 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 498 - 3) (72 * 1200 * 300)) 40 8 = 3563109487) ∧
  (Landau.weightedTripleChunkShared 1200 300 498 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 498 - 3) (72 * 1200 * 300)) 48 8 = 4651139933) ∧
  (Landau.weightedTripleChunkShared 1200 300 498 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 498 - 3) (72 * 1200 * 300)) 56 8 = 5798737421) ∧
  (Landau.weightedTripleChunkShared 1200 300 498 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 498 - 3) (72 * 1200 * 300)) 64 8 = 6987119733) ∧
  (Landau.weightedTripleChunkShared 1200 300 498 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 498 - 3) (72 * 1200 * 300)) 72 8 = 8201114099) ∧
  (Landau.weightedTripleChunkShared 1200 300 498 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 498 - 3) (72 * 1200 * 300)) 80 8 = 9423889606) ∧
  (Landau.weightedTripleChunkShared 1200 300 498 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 498 - 3) (72 * 1200 * 300)) 88 8 = 10560148941) ∧
  (Landau.weightedTripleChunkShared 1200 300 498 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 498 - 3) (72 * 1200 * 300)) 96 8 = 11532917706) ∧
  (Landau.weightedTripleChunkShared 1200 300 498 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 498 - 3) (72 * 1200 * 300)) 104 8 = 12339261933) ∧
  (Landau.weightedTripleChunkShared 1200 300 498 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 498 - 3) (72 * 1200 * 300)) 112 8 = 12976105634) ∧
  (Landau.weightedTripleChunkShared 1200 300 498 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 498 - 3) (72 * 1200 * 300)) 120 8 = 13457592698) ∧
  (Landau.weightedTripleChunkShared 1200 300 498 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 498 - 3) (72 * 1200 * 300)) 128 8 = 14601911403) ∧
  (Landau.weightedTripleChunkShared 1200 300 498 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 498 - 3) (72 * 1200 * 300)) 136 8 = 16072046150) ∧
  (Landau.weightedTripleChunkShared 1200 300 498 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 498 - 3) (72 * 1200 * 300)) 144 8 = 17472715151) ∧
  (Landau.weightedTripleChunkShared 1200 300 498 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 498 - 3) (72 * 1200 * 300)) 152 8 = 18806247538) ∧
  (Landau.weightedTripleChunkShared 1200 300 498 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 498 - 3) (72 * 1200 * 300)) 160 8 = 20075757701) ∧
  (Landau.weightedTripleChunkShared 1200 300 498 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 498 - 3) (72 * 1200 * 300)) 168 8 = 21283936441) ∧
  (Landau.weightedTripleChunkShared 1200 300 498 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 498 - 3) (72 * 1200 * 300)) 176 8 = 22433981224) ∧
  (Landau.weightedTripleChunkShared 1200 300 498 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 498 - 3) (72 * 1200 * 300)) 184 8 = 23528650486) ∧
  (Landau.weightedTripleChunkShared 1200 300 498 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 498 - 3) (72 * 1200 * 300)) 192 8 = 24570963379) ∧
  (Landau.weightedTripleChunkShared 1200 300 498 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 498 - 3) (72 * 1200 * 300)) 200 8 = 25563594289) ∧
  (Landau.weightedTripleChunkShared 1200 300 498 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 498 - 3) (72 * 1200 * 300)) 208 8 = 26509283113) ∧
  (Landau.weightedTripleChunkShared 1200 300 498 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 498 - 3) (72 * 1200 * 300)) 216 8 = 27410455671) ∧
  (Landau.weightedTripleChunkShared 1200 300 498 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 498 - 3) (72 * 1200 * 300)) 224 8 = 28269488042) ∧
  (Landau.weightedTripleChunkShared 1200 300 498 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 498 - 3) (72 * 1200 * 300)) 232 8 = 29088384942) ∧
  (Landau.weightedTripleChunkShared 1200 300 498 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 498 - 3) (72 * 1200 * 300)) 240 8 = 29839165117) ∧
  (Landau.weightedTripleChunkShared 1200 300 498 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 498 - 3) (72 * 1200 * 300)) 248 8 = 30562353430) ∧
  (Landau.weightedTripleChunkShared 1200 300 498 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 498 - 3) (72 * 1200 * 300)) 256 8 = 31221752929) ∧
  (Landau.weightedTripleChunkShared 1200 300 498 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 498 - 3) (72 * 1200 * 300)) 264 8 = 31805337310) ∧
  (Landau.weightedTripleChunkShared 1200 300 498 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 498 - 3) (72 * 1200 * 300)) 272 8 = 32333708016) ∧
  (Landau.weightedTripleChunkShared 1200 300 498 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 498 - 3) (72 * 1200 * 300)) 280 8 = 32809851850) ∧
  (Landau.weightedTripleChunkShared 1200 300 498 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 498 - 3) (72 * 1200 * 300)) 288 8 = 33236515445) ∧
  (Landau.weightedTripleChunkShared 1200 300 498 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 498 - 3) (72 * 1200 * 300)) 296 3 = 12564032857)) := by
  exact ⟨Conjectures.EmberEdisonNumberTheory.Landau498TripleR1to299.Rows1.replay, Conjectures.EmberEdisonNumberTheory.Landau498TripleR1to299.Rows9.replay, Conjectures.EmberEdisonNumberTheory.Landau498TripleR1to299.Rows17.replay, Conjectures.EmberEdisonNumberTheory.Landau498TripleR1to299.Rows25.replay, Conjectures.EmberEdisonNumberTheory.Landau498TripleR1to299.Rows33.replay, Conjectures.EmberEdisonNumberTheory.Landau498TripleR1to299.Rows41.replay, Conjectures.EmberEdisonNumberTheory.Landau498TripleR1to299.Rows49.replay, Conjectures.EmberEdisonNumberTheory.Landau498TripleR1to299.Rows57.replay, Conjectures.EmberEdisonNumberTheory.Landau498TripleR1to299.Rows65.replay, Conjectures.EmberEdisonNumberTheory.Landau498TripleR1to299.Rows73.replay, Conjectures.EmberEdisonNumberTheory.Landau498TripleR1to299.Rows81.replay, Conjectures.EmberEdisonNumberTheory.Landau498TripleR1to299.Rows89.replay, Conjectures.EmberEdisonNumberTheory.Landau498TripleR1to299.Rows97.replay, Conjectures.EmberEdisonNumberTheory.Landau498TripleR1to299.Rows105.replay, Conjectures.EmberEdisonNumberTheory.Landau498TripleR1to299.Rows113.replay, Conjectures.EmberEdisonNumberTheory.Landau498TripleR1to299.Rows121.replay, Conjectures.EmberEdisonNumberTheory.Landau498TripleR1to299.Rows129.replay, Conjectures.EmberEdisonNumberTheory.Landau498TripleR1to299.Rows137.replay, Conjectures.EmberEdisonNumberTheory.Landau498TripleR1to299.Rows145.replay, Conjectures.EmberEdisonNumberTheory.Landau498TripleR1to299.Rows153.replay, Conjectures.EmberEdisonNumberTheory.Landau498TripleR1to299.Rows161.replay, Conjectures.EmberEdisonNumberTheory.Landau498TripleR1to299.Rows169.replay, Conjectures.EmberEdisonNumberTheory.Landau498TripleR1to299.Rows177.replay, Conjectures.EmberEdisonNumberTheory.Landau498TripleR1to299.Rows185.replay, Conjectures.EmberEdisonNumberTheory.Landau498TripleR1to299.Rows193.replay, Conjectures.EmberEdisonNumberTheory.Landau498TripleR1to299.Rows201.replay, Conjectures.EmberEdisonNumberTheory.Landau498TripleR1to299.Rows209.replay, Conjectures.EmberEdisonNumberTheory.Landau498TripleR1to299.Rows217.replay, Conjectures.EmberEdisonNumberTheory.Landau498TripleR1to299.Rows225.replay, Conjectures.EmberEdisonNumberTheory.Landau498TripleR1to299.Rows233.replay, Conjectures.EmberEdisonNumberTheory.Landau498TripleR1to299.Rows241.replay, Conjectures.EmberEdisonNumberTheory.Landau498TripleR1to299.Rows249.replay, Conjectures.EmberEdisonNumberTheory.Landau498TripleR1to299.Rows257.replay, Conjectures.EmberEdisonNumberTheory.Landau498TripleR1to299.Rows265.replay, Conjectures.EmberEdisonNumberTheory.Landau498TripleR1to299.Rows273.replay, Conjectures.EmberEdisonNumberTheory.Landau498TripleR1to299.Rows281.replay, Conjectures.EmberEdisonNumberTheory.Landau498TripleR1to299.Rows289.replay, Conjectures.EmberEdisonNumberTheory.Landau498TripleR1to299.Rows297.replay⟩
