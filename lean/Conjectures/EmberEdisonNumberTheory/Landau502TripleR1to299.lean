import Mathlib
import Conjectures.EmberEdisonNumberTheory.LandauRecursiveSharedThresholdTriple.SharedTriple
import Conjectures.EmberEdisonNumberTheory.Landau502TripleR1to299.Rows1
import Conjectures.EmberEdisonNumberTheory.Landau502TripleR1to299.Rows9
import Conjectures.EmberEdisonNumberTheory.Landau502TripleR1to299.Rows17
import Conjectures.EmberEdisonNumberTheory.Landau502TripleR1to299.Rows25
import Conjectures.EmberEdisonNumberTheory.Landau502TripleR1to299.Rows33
import Conjectures.EmberEdisonNumberTheory.Landau502TripleR1to299.Rows41
import Conjectures.EmberEdisonNumberTheory.Landau502TripleR1to299.Rows49
import Conjectures.EmberEdisonNumberTheory.Landau502TripleR1to299.Rows57
import Conjectures.EmberEdisonNumberTheory.Landau502TripleR1to299.Rows65
import Conjectures.EmberEdisonNumberTheory.Landau502TripleR1to299.Rows73
import Conjectures.EmberEdisonNumberTheory.Landau502TripleR1to299.Rows81
import Conjectures.EmberEdisonNumberTheory.Landau502TripleR1to299.Rows89
import Conjectures.EmberEdisonNumberTheory.Landau502TripleR1to299.Rows97
import Conjectures.EmberEdisonNumberTheory.Landau502TripleR1to299.Rows105
import Conjectures.EmberEdisonNumberTheory.Landau502TripleR1to299.Rows113
import Conjectures.EmberEdisonNumberTheory.Landau502TripleR1to299.Rows121
import Conjectures.EmberEdisonNumberTheory.Landau502TripleR1to299.Rows129
import Conjectures.EmberEdisonNumberTheory.Landau502TripleR1to299.Rows137
import Conjectures.EmberEdisonNumberTheory.Landau502TripleR1to299.Rows145
import Conjectures.EmberEdisonNumberTheory.Landau502TripleR1to299.Rows153
import Conjectures.EmberEdisonNumberTheory.Landau502TripleR1to299.Rows161
import Conjectures.EmberEdisonNumberTheory.Landau502TripleR1to299.Rows169
import Conjectures.EmberEdisonNumberTheory.Landau502TripleR1to299.Rows177
import Conjectures.EmberEdisonNumberTheory.Landau502TripleR1to299.Rows185
import Conjectures.EmberEdisonNumberTheory.Landau502TripleR1to299.Rows193
import Conjectures.EmberEdisonNumberTheory.Landau502TripleR1to299.Rows201
import Conjectures.EmberEdisonNumberTheory.Landau502TripleR1to299.Rows209
import Conjectures.EmberEdisonNumberTheory.Landau502TripleR1to299.Rows217
import Conjectures.EmberEdisonNumberTheory.Landau502TripleR1to299.Rows225
import Conjectures.EmberEdisonNumberTheory.Landau502TripleR1to299.Rows233
import Conjectures.EmberEdisonNumberTheory.Landau502TripleR1to299.Rows241
import Conjectures.EmberEdisonNumberTheory.Landau502TripleR1to299.Rows249
import Conjectures.EmberEdisonNumberTheory.Landau502TripleR1to299.Rows257
import Conjectures.EmberEdisonNumberTheory.Landau502TripleR1to299.Rows265
import Conjectures.EmberEdisonNumberTheory.Landau502TripleR1to299.Rows273
import Conjectures.EmberEdisonNumberTheory.Landau502TripleR1to299.Rows281
import Conjectures.EmberEdisonNumberTheory.Landau502TripleR1to299.Rows289
import Conjectures.EmberEdisonNumberTheory.Landau502TripleR1to299.Rows297

/-
SPDX-License-Identifier: Apache-2.0
Goldbach entry for the mathematics of CGandGameEngineLearner.
https://github.com/CGandGameEngineLearner/landau-fourth-problem-1.323/blob/42cd8945093d9c82379dc9193b2e5fb6c8758c78/lean/Landau/HarmanRecursiveCertificate.lean
-/

theorem Conjectures.EmberEdisonNumberTheory.Landau502TripleR1to299 : ((Landau.weightedTripleChunkShared 1200 300 502 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 502 - 3) (72 * 1200 * 300)) 0 8 = 50243598) ∧
  (Landau.weightedTripleChunkShared 1200 300 502 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 502 - 3) (72 * 1200 * 300)) 8 8 = 349877396) ∧
  (Landau.weightedTripleChunkShared 1200 300 502 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 502 - 3) (72 * 1200 * 300)) 16 8 = 938039949) ∧
  (Landau.weightedTripleChunkShared 1200 300 502 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 502 - 3) (72 * 1200 * 300)) 24 8 = 1712806903) ∧
  (Landau.weightedTripleChunkShared 1200 300 502 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 502 - 3) (72 * 1200 * 300)) 32 8 = 2631315779) ∧
  (Landau.weightedTripleChunkShared 1200 300 502 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 502 - 3) (72 * 1200 * 300)) 40 8 = 3663566898) ∧
  (Landau.weightedTripleChunkShared 1200 300 502 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 502 - 3) (72 * 1200 * 300)) 48 8 = 4780012923) ∧
  (Landau.weightedTripleChunkShared 1200 300 502 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 502 - 3) (72 * 1200 * 300)) 56 8 = 5956734383) ∧
  (Landau.weightedTripleChunkShared 1200 300 502 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 502 - 3) (72 * 1200 * 300)) 64 8 = 7174436681) ∧
  (Landau.weightedTripleChunkShared 1200 300 502 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 502 - 3) (72 * 1200 * 300)) 72 8 = 8417562020) ∧
  (Landau.weightedTripleChunkShared 1200 300 502 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 502 - 3) (72 * 1200 * 300)) 80 8 = 9671439570) ∧
  (Landau.weightedTripleChunkShared 1200 300 502 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 502 - 3) (72 * 1200 * 300)) 88 8 = 10852724751) ∧
  (Landau.weightedTripleChunkShared 1200 300 502 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 502 - 3) (72 * 1200 * 300)) 96 8 = 11870397830) ∧
  (Landau.weightedTripleChunkShared 1200 300 502 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 502 - 3) (72 * 1200 * 300)) 104 8 = 12719178790) ∧
  (Landau.weightedTripleChunkShared 1200 300 502 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 502 - 3) (72 * 1200 * 300)) 112 8 = 13396496063) ∧
  (Landau.weightedTripleChunkShared 1200 300 502 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 502 - 3) (72 * 1200 * 300)) 120 8 = 13897016061) ∧
  (Landau.weightedTripleChunkShared 1200 300 502 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 502 - 3) (72 * 1200 * 300)) 128 8 = 14865608034) ∧
  (Landau.weightedTripleChunkShared 1200 300 502 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 502 - 3) (72 * 1200 * 300)) 136 8 = 16373899415) ∧
  (Landau.weightedTripleChunkShared 1200 300 502 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 502 - 3) (72 * 1200 * 300)) 144 8 = 17810545001) ∧
  (Landau.weightedTripleChunkShared 1200 300 502 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 502 - 3) (72 * 1200 * 300)) 152 8 = 19177695944) ∧
  (Landau.weightedTripleChunkShared 1200 300 502 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 502 - 3) (72 * 1200 * 300)) 160 8 = 20478389693) ∧
  (Landau.weightedTripleChunkShared 1200 300 502 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 502 - 3) (72 * 1200 * 300)) 168 8 = 21715492976) ∧
  (Landau.weightedTripleChunkShared 1200 300 502 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 502 - 3) (72 * 1200 * 300)) 176 8 = 22892364128) ∧
  (Landau.weightedTripleChunkShared 1200 300 502 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 502 - 3) (72 * 1200 * 300)) 184 8 = 24011905714) ∧
  (Landau.weightedTripleChunkShared 1200 300 502 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 502 - 3) (72 * 1200 * 300)) 192 8 = 25077266778) ∧
  (Landau.weightedTripleChunkShared 1200 300 502 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 502 - 3) (72 * 1200 * 300)) 200 8 = 26091249743) ∧
  (Landau.weightedTripleChunkShared 1200 300 502 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 502 - 3) (72 * 1200 * 300)) 208 8 = 27056726210) ∧
  (Landau.weightedTripleChunkShared 1200 300 502 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 502 - 3) (72 * 1200 * 300)) 216 8 = 27976246404) ∧
  (Landau.weightedTripleChunkShared 1200 300 502 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 502 - 3) (72 * 1200 * 300)) 224 8 = 28852334331) ∧
  (Landau.weightedTripleChunkShared 1200 300 502 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 502 - 3) (72 * 1200 * 300)) 232 8 = 29687121647) ∧
  (Landau.weightedTripleChunkShared 1200 300 502 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 502 - 3) (72 * 1200 * 300)) 240 8 = 30448637234) ∧
  (Landau.weightedTripleChunkShared 1200 300 502 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 502 - 3) (72 * 1200 * 300)) 248 8 = 31166232166) ∧
  (Landau.weightedTripleChunkShared 1200 300 502 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 502 - 3) (72 * 1200 * 300)) 256 8 = 31865086265) ∧
  (Landau.weightedTripleChunkShared 1200 300 502 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 502 - 3) (72 * 1200 * 300)) 264 8 = 32458402896) ∧
  (Landau.weightedTripleChunkShared 1200 300 502 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 502 - 3) (72 * 1200 * 300)) 272 8 = 32995531790) ∧
  (Landau.weightedTripleChunkShared 1200 300 502 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 502 - 3) (72 * 1200 * 300)) 280 8 = 33479529337) ∧
  (Landau.weightedTripleChunkShared 1200 300 502 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 502 - 3) (72 * 1200 * 300)) 288 8 = 33913205573) ∧
  (Landau.weightedTripleChunkShared 1200 300 502 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 502 - 3) (72 * 1200 * 300)) 296 3 = 12819437996)) := by
  exact ⟨Conjectures.EmberEdisonNumberTheory.Landau502TripleR1to299.Rows1.replay, Conjectures.EmberEdisonNumberTheory.Landau502TripleR1to299.Rows9.replay, Conjectures.EmberEdisonNumberTheory.Landau502TripleR1to299.Rows17.replay, Conjectures.EmberEdisonNumberTheory.Landau502TripleR1to299.Rows25.replay, Conjectures.EmberEdisonNumberTheory.Landau502TripleR1to299.Rows33.replay, Conjectures.EmberEdisonNumberTheory.Landau502TripleR1to299.Rows41.replay, Conjectures.EmberEdisonNumberTheory.Landau502TripleR1to299.Rows49.replay, Conjectures.EmberEdisonNumberTheory.Landau502TripleR1to299.Rows57.replay, Conjectures.EmberEdisonNumberTheory.Landau502TripleR1to299.Rows65.replay, Conjectures.EmberEdisonNumberTheory.Landau502TripleR1to299.Rows73.replay, Conjectures.EmberEdisonNumberTheory.Landau502TripleR1to299.Rows81.replay, Conjectures.EmberEdisonNumberTheory.Landau502TripleR1to299.Rows89.replay, Conjectures.EmberEdisonNumberTheory.Landau502TripleR1to299.Rows97.replay, Conjectures.EmberEdisonNumberTheory.Landau502TripleR1to299.Rows105.replay, Conjectures.EmberEdisonNumberTheory.Landau502TripleR1to299.Rows113.replay, Conjectures.EmberEdisonNumberTheory.Landau502TripleR1to299.Rows121.replay, Conjectures.EmberEdisonNumberTheory.Landau502TripleR1to299.Rows129.replay, Conjectures.EmberEdisonNumberTheory.Landau502TripleR1to299.Rows137.replay, Conjectures.EmberEdisonNumberTheory.Landau502TripleR1to299.Rows145.replay, Conjectures.EmberEdisonNumberTheory.Landau502TripleR1to299.Rows153.replay, Conjectures.EmberEdisonNumberTheory.Landau502TripleR1to299.Rows161.replay, Conjectures.EmberEdisonNumberTheory.Landau502TripleR1to299.Rows169.replay, Conjectures.EmberEdisonNumberTheory.Landau502TripleR1to299.Rows177.replay, Conjectures.EmberEdisonNumberTheory.Landau502TripleR1to299.Rows185.replay, Conjectures.EmberEdisonNumberTheory.Landau502TripleR1to299.Rows193.replay, Conjectures.EmberEdisonNumberTheory.Landau502TripleR1to299.Rows201.replay, Conjectures.EmberEdisonNumberTheory.Landau502TripleR1to299.Rows209.replay, Conjectures.EmberEdisonNumberTheory.Landau502TripleR1to299.Rows217.replay, Conjectures.EmberEdisonNumberTheory.Landau502TripleR1to299.Rows225.replay, Conjectures.EmberEdisonNumberTheory.Landau502TripleR1to299.Rows233.replay, Conjectures.EmberEdisonNumberTheory.Landau502TripleR1to299.Rows241.replay, Conjectures.EmberEdisonNumberTheory.Landau502TripleR1to299.Rows249.replay, Conjectures.EmberEdisonNumberTheory.Landau502TripleR1to299.Rows257.replay, Conjectures.EmberEdisonNumberTheory.Landau502TripleR1to299.Rows265.replay, Conjectures.EmberEdisonNumberTheory.Landau502TripleR1to299.Rows273.replay, Conjectures.EmberEdisonNumberTheory.Landau502TripleR1to299.Rows281.replay, Conjectures.EmberEdisonNumberTheory.Landau502TripleR1to299.Rows289.replay, Conjectures.EmberEdisonNumberTheory.Landau502TripleR1to299.Rows297.replay⟩
