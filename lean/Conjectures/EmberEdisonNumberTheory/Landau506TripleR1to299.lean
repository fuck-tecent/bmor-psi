import Mathlib
import Conjectures.EmberEdisonNumberTheory.LandauRecursiveSharedThresholdTriple.SharedTriple
import Conjectures.EmberEdisonNumberTheory.Landau506TripleR1to299.Rows1
import Conjectures.EmberEdisonNumberTheory.Landau506TripleR1to299.Rows9
import Conjectures.EmberEdisonNumberTheory.Landau506TripleR1to299.Rows17
import Conjectures.EmberEdisonNumberTheory.Landau506TripleR1to299.Rows25
import Conjectures.EmberEdisonNumberTheory.Landau506TripleR1to299.Rows33
import Conjectures.EmberEdisonNumberTheory.Landau506TripleR1to299.Rows41
import Conjectures.EmberEdisonNumberTheory.Landau506TripleR1to299.Rows49
import Conjectures.EmberEdisonNumberTheory.Landau506TripleR1to299.Rows57
import Conjectures.EmberEdisonNumberTheory.Landau506TripleR1to299.Rows65
import Conjectures.EmberEdisonNumberTheory.Landau506TripleR1to299.Rows73
import Conjectures.EmberEdisonNumberTheory.Landau506TripleR1to299.Rows81
import Conjectures.EmberEdisonNumberTheory.Landau506TripleR1to299.Rows89
import Conjectures.EmberEdisonNumberTheory.Landau506TripleR1to299.Rows97
import Conjectures.EmberEdisonNumberTheory.Landau506TripleR1to299.Rows105
import Conjectures.EmberEdisonNumberTheory.Landau506TripleR1to299.Rows113
import Conjectures.EmberEdisonNumberTheory.Landau506TripleR1to299.Rows121
import Conjectures.EmberEdisonNumberTheory.Landau506TripleR1to299.Rows129
import Conjectures.EmberEdisonNumberTheory.Landau506TripleR1to299.Rows137
import Conjectures.EmberEdisonNumberTheory.Landau506TripleR1to299.Rows145
import Conjectures.EmberEdisonNumberTheory.Landau506TripleR1to299.Rows153
import Conjectures.EmberEdisonNumberTheory.Landau506TripleR1to299.Rows161
import Conjectures.EmberEdisonNumberTheory.Landau506TripleR1to299.Rows169
import Conjectures.EmberEdisonNumberTheory.Landau506TripleR1to299.Rows177
import Conjectures.EmberEdisonNumberTheory.Landau506TripleR1to299.Rows185
import Conjectures.EmberEdisonNumberTheory.Landau506TripleR1to299.Rows193
import Conjectures.EmberEdisonNumberTheory.Landau506TripleR1to299.Rows201
import Conjectures.EmberEdisonNumberTheory.Landau506TripleR1to299.Rows209
import Conjectures.EmberEdisonNumberTheory.Landau506TripleR1to299.Rows217
import Conjectures.EmberEdisonNumberTheory.Landau506TripleR1to299.Rows225
import Conjectures.EmberEdisonNumberTheory.Landau506TripleR1to299.Rows233
import Conjectures.EmberEdisonNumberTheory.Landau506TripleR1to299.Rows241
import Conjectures.EmberEdisonNumberTheory.Landau506TripleR1to299.Rows249
import Conjectures.EmberEdisonNumberTheory.Landau506TripleR1to299.Rows257
import Conjectures.EmberEdisonNumberTheory.Landau506TripleR1to299.Rows265
import Conjectures.EmberEdisonNumberTheory.Landau506TripleR1to299.Rows273
import Conjectures.EmberEdisonNumberTheory.Landau506TripleR1to299.Rows281
import Conjectures.EmberEdisonNumberTheory.Landau506TripleR1to299.Rows289
import Conjectures.EmberEdisonNumberTheory.Landau506TripleR1to299.Rows297

/-
SPDX-License-Identifier: Apache-2.0
Goldbach entry for the mathematics of CGandGameEngineLearner.
https://github.com/CGandGameEngineLearner/landau-fourth-problem-1.323/blob/42cd8945093d9c82379dc9193b2e5fb6c8758c78/lean/Landau/HarmanRecursiveCertificate.lean
-/

theorem Conjectures.EmberEdisonNumberTheory.Landau506TripleR1to299 : ((Landau.weightedTripleChunkShared 1200 300 506 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 506 - 3) (72 * 1200 * 300)) 0 8 = 51804822) ∧
  (Landau.weightedTripleChunkShared 1200 300 506 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 506 - 3) (72 * 1200 * 300)) 8 8 = 351530365) ∧
  (Landau.weightedTripleChunkShared 1200 300 506 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 506 - 3) (72 * 1200 * 300)) 16 8 = 953660891) ∧
  (Landau.weightedTripleChunkShared 1200 300 506 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 506 - 3) (72 * 1200 * 300)) 24 8 = 1760606406) ∧
  (Landau.weightedTripleChunkShared 1200 300 506 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 506 - 3) (72 * 1200 * 300)) 32 8 = 2707095421) ∧
  (Landau.weightedTripleChunkShared 1200 300 506 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 506 - 3) (72 * 1200 * 300)) 40 8 = 3767179710) ∧
  (Landau.weightedTripleChunkShared 1200 300 506 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 506 - 3) (72 * 1200 * 300)) 48 8 = 4912857961) ∧
  (Landau.weightedTripleChunkShared 1200 300 506 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 506 - 3) (72 * 1200 * 300)) 56 8 = 6119513265) ∧
  (Landau.weightedTripleChunkShared 1200 300 506 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 506 - 3) (72 * 1200 * 300)) 64 8 = 7367324667) ∧
  (Landau.weightedTripleChunkShared 1200 300 506 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 506 - 3) (72 * 1200 * 300)) 72 8 = 8640340008) ∧
  (Landau.weightedTripleChunkShared 1200 300 506 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 506 - 3) (72 * 1200 * 300)) 80 8 = 9924965283) ∧
  (Landau.weightedTripleChunkShared 1200 300 506 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 506 - 3) (72 * 1200 * 300)) 88 8 = 11150772128) ∧
  (Landau.weightedTripleChunkShared 1200 300 506 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 506 - 3) (72 * 1200 * 300)) 96 8 = 12214220911) ∧
  (Landau.weightedTripleChunkShared 1200 300 506 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 506 - 3) (72 * 1200 * 300)) 104 8 = 13106202551) ∧
  (Landau.weightedTripleChunkShared 1200 300 506 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 506 - 3) (72 * 1200 * 300)) 112 8 = 13824637935) ∧
  (Landau.weightedTripleChunkShared 1200 300 506 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 506 - 3) (72 * 1200 * 300)) 120 8 = 14364376740) ∧
  (Landau.weightedTripleChunkShared 1200 300 506 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 506 - 3) (72 * 1200 * 300)) 128 8 = 15153094405) ∧
  (Landau.weightedTripleChunkShared 1200 300 506 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 506 - 3) (72 * 1200 * 300)) 136 8 = 16680381086) ∧
  (Landau.weightedTripleChunkShared 1200 300 506 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 506 - 3) (72 * 1200 * 300)) 144 8 = 18154089777) ∧
  (Landau.weightedTripleChunkShared 1200 300 506 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 506 - 3) (72 * 1200 * 300)) 152 8 = 19555740790) ∧
  (Landau.weightedTripleChunkShared 1200 300 506 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 506 - 3) (72 * 1200 * 300)) 160 8 = 20888445571) ∧
  (Landau.weightedTripleChunkShared 1200 300 506 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 506 - 3) (72 * 1200 * 300)) 168 8 = 22155249464) ∧
  (Landau.weightedTripleChunkShared 1200 300 506 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 506 - 3) (72 * 1200 * 300)) 176 8 = 23359661179) ∧
  (Landau.weightedTripleChunkShared 1200 300 506 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 506 - 3) (72 * 1200 * 300)) 184 8 = 24504734683) ∧
  (Landau.weightedTripleChunkShared 1200 300 506 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 506 - 3) (72 * 1200 * 300)) 192 8 = 25593724911) ∧
  (Landau.weightedTripleChunkShared 1200 300 506 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 506 - 3) (72 * 1200 * 300)) 200 8 = 26629582847) ∧
  (Landau.weightedTripleChunkShared 1200 300 506 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 506 - 3) (72 * 1200 * 300)) 208 8 = 27615305243) ∧
  (Landau.weightedTripleChunkShared 1200 300 506 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 506 - 3) (72 * 1200 * 300)) 216 8 = 28553591219) ∧
  (Landau.weightedTripleChunkShared 1200 300 506 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 506 - 3) (72 * 1200 * 300)) 224 8 = 29447082004) ∧
  (Landau.weightedTripleChunkShared 1200 300 506 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 506 - 3) (72 * 1200 * 300)) 232 8 = 30298071078) ∧
  (Landau.weightedTripleChunkShared 1200 300 506 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 506 - 3) (72 * 1200 * 300)) 240 8 = 31072471260) ∧
  (Landau.weightedTripleChunkShared 1200 300 506 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 506 - 3) (72 * 1200 * 300)) 248 8 = 31777771287) ∧
  (Landau.weightedTripleChunkShared 1200 300 506 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 506 - 3) (72 * 1200 * 300)) 256 8 = 32513025358) ∧
  (Landau.weightedTripleChunkShared 1200 300 506 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 506 - 3) (72 * 1200 * 300)) 264 8 = 33125898582) ∧
  (Landau.weightedTripleChunkShared 1200 300 506 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 506 - 3) (72 * 1200 * 300)) 272 8 = 33671877907) ∧
  (Landau.weightedTripleChunkShared 1200 300 506 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 506 - 3) (72 * 1200 * 300)) 280 8 = 34163805996) ∧
  (Landau.weightedTripleChunkShared 1200 300 506 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 506 - 3) (72 * 1200 * 300)) 288 8 = 34604557677) ∧
  (Landau.weightedTripleChunkShared 1200 300 506 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 506 - 3) (72 * 1200 * 300)) 296 3 = 13080354928)) := by
  exact ⟨Conjectures.EmberEdisonNumberTheory.Landau506TripleR1to299.Rows1.replay, Conjectures.EmberEdisonNumberTheory.Landau506TripleR1to299.Rows9.replay, Conjectures.EmberEdisonNumberTheory.Landau506TripleR1to299.Rows17.replay, Conjectures.EmberEdisonNumberTheory.Landau506TripleR1to299.Rows25.replay, Conjectures.EmberEdisonNumberTheory.Landau506TripleR1to299.Rows33.replay, Conjectures.EmberEdisonNumberTheory.Landau506TripleR1to299.Rows41.replay, Conjectures.EmberEdisonNumberTheory.Landau506TripleR1to299.Rows49.replay, Conjectures.EmberEdisonNumberTheory.Landau506TripleR1to299.Rows57.replay, Conjectures.EmberEdisonNumberTheory.Landau506TripleR1to299.Rows65.replay, Conjectures.EmberEdisonNumberTheory.Landau506TripleR1to299.Rows73.replay, Conjectures.EmberEdisonNumberTheory.Landau506TripleR1to299.Rows81.replay, Conjectures.EmberEdisonNumberTheory.Landau506TripleR1to299.Rows89.replay, Conjectures.EmberEdisonNumberTheory.Landau506TripleR1to299.Rows97.replay, Conjectures.EmberEdisonNumberTheory.Landau506TripleR1to299.Rows105.replay, Conjectures.EmberEdisonNumberTheory.Landau506TripleR1to299.Rows113.replay, Conjectures.EmberEdisonNumberTheory.Landau506TripleR1to299.Rows121.replay, Conjectures.EmberEdisonNumberTheory.Landau506TripleR1to299.Rows129.replay, Conjectures.EmberEdisonNumberTheory.Landau506TripleR1to299.Rows137.replay, Conjectures.EmberEdisonNumberTheory.Landau506TripleR1to299.Rows145.replay, Conjectures.EmberEdisonNumberTheory.Landau506TripleR1to299.Rows153.replay, Conjectures.EmberEdisonNumberTheory.Landau506TripleR1to299.Rows161.replay, Conjectures.EmberEdisonNumberTheory.Landau506TripleR1to299.Rows169.replay, Conjectures.EmberEdisonNumberTheory.Landau506TripleR1to299.Rows177.replay, Conjectures.EmberEdisonNumberTheory.Landau506TripleR1to299.Rows185.replay, Conjectures.EmberEdisonNumberTheory.Landau506TripleR1to299.Rows193.replay, Conjectures.EmberEdisonNumberTheory.Landau506TripleR1to299.Rows201.replay, Conjectures.EmberEdisonNumberTheory.Landau506TripleR1to299.Rows209.replay, Conjectures.EmberEdisonNumberTheory.Landau506TripleR1to299.Rows217.replay, Conjectures.EmberEdisonNumberTheory.Landau506TripleR1to299.Rows225.replay, Conjectures.EmberEdisonNumberTheory.Landau506TripleR1to299.Rows233.replay, Conjectures.EmberEdisonNumberTheory.Landau506TripleR1to299.Rows241.replay, Conjectures.EmberEdisonNumberTheory.Landau506TripleR1to299.Rows249.replay, Conjectures.EmberEdisonNumberTheory.Landau506TripleR1to299.Rows257.replay, Conjectures.EmberEdisonNumberTheory.Landau506TripleR1to299.Rows265.replay, Conjectures.EmberEdisonNumberTheory.Landau506TripleR1to299.Rows273.replay, Conjectures.EmberEdisonNumberTheory.Landau506TripleR1to299.Rows281.replay, Conjectures.EmberEdisonNumberTheory.Landau506TripleR1to299.Rows289.replay, Conjectures.EmberEdisonNumberTheory.Landau506TripleR1to299.Rows297.replay⟩
