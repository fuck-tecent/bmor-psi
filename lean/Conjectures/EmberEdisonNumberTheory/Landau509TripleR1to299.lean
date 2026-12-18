import Mathlib
import Conjectures.EmberEdisonNumberTheory.LandauRecursiveSharedThresholdTriple.SharedTriple
import Conjectures.EmberEdisonNumberTheory.Landau509TripleR1to299.Rows1
import Conjectures.EmberEdisonNumberTheory.Landau509TripleR1to299.Rows9
import Conjectures.EmberEdisonNumberTheory.Landau509TripleR1to299.Rows17
import Conjectures.EmberEdisonNumberTheory.Landau509TripleR1to299.Rows25
import Conjectures.EmberEdisonNumberTheory.Landau509TripleR1to299.Rows33
import Conjectures.EmberEdisonNumberTheory.Landau509TripleR1to299.Rows41
import Conjectures.EmberEdisonNumberTheory.Landau509TripleR1to299.Rows49
import Conjectures.EmberEdisonNumberTheory.Landau509TripleR1to299.Rows57
import Conjectures.EmberEdisonNumberTheory.Landau509TripleR1to299.Rows65
import Conjectures.EmberEdisonNumberTheory.Landau509TripleR1to299.Rows73
import Conjectures.EmberEdisonNumberTheory.Landau509TripleR1to299.Rows81
import Conjectures.EmberEdisonNumberTheory.Landau509TripleR1to299.Rows89
import Conjectures.EmberEdisonNumberTheory.Landau509TripleR1to299.Rows97
import Conjectures.EmberEdisonNumberTheory.Landau509TripleR1to299.Rows105
import Conjectures.EmberEdisonNumberTheory.Landau509TripleR1to299.Rows113
import Conjectures.EmberEdisonNumberTheory.Landau509TripleR1to299.Rows121
import Conjectures.EmberEdisonNumberTheory.Landau509TripleR1to299.Rows129
import Conjectures.EmberEdisonNumberTheory.Landau509TripleR1to299.Rows137
import Conjectures.EmberEdisonNumberTheory.Landau509TripleR1to299.Rows145
import Conjectures.EmberEdisonNumberTheory.Landau509TripleR1to299.Rows153
import Conjectures.EmberEdisonNumberTheory.Landau509TripleR1to299.Rows161
import Conjectures.EmberEdisonNumberTheory.Landau509TripleR1to299.Rows169
import Conjectures.EmberEdisonNumberTheory.Landau509TripleR1to299.Rows177
import Conjectures.EmberEdisonNumberTheory.Landau509TripleR1to299.Rows185
import Conjectures.EmberEdisonNumberTheory.Landau509TripleR1to299.Rows193
import Conjectures.EmberEdisonNumberTheory.Landau509TripleR1to299.Rows201
import Conjectures.EmberEdisonNumberTheory.Landau509TripleR1to299.Rows209
import Conjectures.EmberEdisonNumberTheory.Landau509TripleR1to299.Rows217
import Conjectures.EmberEdisonNumberTheory.Landau509TripleR1to299.Rows225
import Conjectures.EmberEdisonNumberTheory.Landau509TripleR1to299.Rows233
import Conjectures.EmberEdisonNumberTheory.Landau509TripleR1to299.Rows241
import Conjectures.EmberEdisonNumberTheory.Landau509TripleR1to299.Rows249
import Conjectures.EmberEdisonNumberTheory.Landau509TripleR1to299.Rows257
import Conjectures.EmberEdisonNumberTheory.Landau509TripleR1to299.Rows265
import Conjectures.EmberEdisonNumberTheory.Landau509TripleR1to299.Rows273
import Conjectures.EmberEdisonNumberTheory.Landau509TripleR1to299.Rows281
import Conjectures.EmberEdisonNumberTheory.Landau509TripleR1to299.Rows289
import Conjectures.EmberEdisonNumberTheory.Landau509TripleR1to299.Rows297

/-
SPDX-License-Identifier: Apache-2.0
Goldbach entry for the mathematics of CGandGameEngineLearner.
https://github.com/CGandGameEngineLearner/landau-fourth-problem-1.323/blob/42cd8945093d9c82379dc9193b2e5fb6c8758c78/lean/Landau/HarmanRecursiveCertificate.lean
-/

theorem Conjectures.EmberEdisonNumberTheory.Landau509TripleR1to299 : ((Landau.weightedTripleChunkShared 1200 300 509 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 509 - 3) (72 * 1200 * 300)) 0 8 = 53011245) ∧
  (Landau.weightedTripleChunkShared 1200 300 509 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 509 - 3) (72 * 1200 * 300)) 8 8 = 355235424) ∧
  (Landau.weightedTripleChunkShared 1200 300 509 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 509 - 3) (72 * 1200 * 300)) 16 8 = 961669237) ∧
  (Landau.weightedTripleChunkShared 1200 300 509 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 509 - 3) (72 * 1200 * 300)) 24 8 = 1793752919) ∧
  (Landau.weightedTripleChunkShared 1200 300 509 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 509 - 3) (72 * 1200 * 300)) 32 8 = 2765331350) ∧
  (Landau.weightedTripleChunkShared 1200 300 509 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 509 - 3) (72 * 1200 * 300)) 40 8 = 3847011675) ∧
  (Landau.weightedTripleChunkShared 1200 300 509 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 509 - 3) (72 * 1200 * 300)) 48 8 = 5015161065) ∧
  (Landau.weightedTripleChunkShared 1200 300 509 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 509 - 3) (72 * 1200 * 300)) 56 8 = 6244808346) ∧
  (Landau.weightedTripleChunkShared 1200 300 509 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 509 - 3) (72 * 1200 * 300)) 64 8 = 7515728489) ∧
  (Landau.weightedTripleChunkShared 1200 300 509 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 509 - 3) (72 * 1200 * 300)) 72 8 = 8811667371) ∧
  (Landau.weightedTripleChunkShared 1200 300 509 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 509 - 3) (72 * 1200 * 300)) 80 8 = 10119329974) ∧
  (Landau.weightedTripleChunkShared 1200 300 509 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 509 - 3) (72 * 1200 * 300)) 88 8 = 11377963432) ∧
  (Landau.weightedTripleChunkShared 1200 300 509 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 509 - 3) (72 * 1200 * 300)) 96 8 = 12476334731) ∧
  (Landau.weightedTripleChunkShared 1200 300 509 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 509 - 3) (72 * 1200 * 300)) 104 8 = 13401240258) ∧
  (Landau.weightedTripleChunkShared 1200 300 509 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 509 - 3) (72 * 1200 * 300)) 112 8 = 14150925389) ∧
  (Landau.weightedTripleChunkShared 1200 300 509 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 509 - 3) (72 * 1200 * 300)) 120 8 = 14720543313) ∧
  (Landau.weightedTripleChunkShared 1200 300 509 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 509 - 3) (72 * 1200 * 300)) 128 8 = 15416446366) ∧
  (Landau.weightedTripleChunkShared 1200 300 509 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 509 - 3) (72 * 1200 * 300)) 136 8 = 16931057300) ∧
  (Landau.weightedTripleChunkShared 1200 300 509 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 509 - 3) (72 * 1200 * 300)) 144 8 = 18431177474) ∧
  (Landau.weightedTripleChunkShared 1200 300 509 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 509 - 3) (72 * 1200 * 300)) 152 8 = 19857424795) ∧
  (Landau.weightedTripleChunkShared 1200 300 509 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 509 - 3) (72 * 1200 * 300)) 160 8 = 21212997382) ∧
  (Landau.weightedTripleChunkShared 1200 300 509 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 509 - 3) (72 * 1200 * 300)) 168 8 = 22501056031) ∧
  (Landau.weightedTripleChunkShared 1200 300 509 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 509 - 3) (72 * 1200 * 300)) 176 8 = 23725184327) ∧
  (Landau.weightedTripleChunkShared 1200 300 509 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 509 - 3) (72 * 1200 * 300)) 184 8 = 24888524828) ∧
  (Landau.weightedTripleChunkShared 1200 300 509 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 509 - 3) (72 * 1200 * 300)) 192 8 = 25994435397) ∧
  (Landau.weightedTripleChunkShared 1200 300 509 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 509 - 3) (72 * 1200 * 300)) 200 8 = 27045967843) ∧
  (Landau.weightedTripleChunkShared 1200 300 509 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 509 - 3) (72 * 1200 * 300)) 208 8 = 28046205810) ∧
  (Landau.weightedTripleChunkShared 1200 300 509 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 509 - 3) (72 * 1200 * 300)) 216 8 = 28997947064) ∧
  (Landau.weightedTripleChunkShared 1200 300 509 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 509 - 3) (72 * 1200 * 300)) 224 8 = 29903911404) ∧
  (Landau.weightedTripleChunkShared 1200 300 509 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 509 - 3) (72 * 1200 * 300)) 232 8 = 30766492981) ∧
  (Landau.weightedTripleChunkShared 1200 300 509 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 509 - 3) (72 * 1200 * 300)) 240 8 = 31553424094) ∧
  (Landau.weightedTripleChunkShared 1200 300 509 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 509 - 3) (72 * 1200 * 300)) 248 8 = 32248861307) ∧
  (Landau.weightedTripleChunkShared 1200 300 509 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 509 - 3) (72 * 1200 * 300)) 256 8 = 32995970488) ∧
  (Landau.weightedTripleChunkShared 1200 300 509 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 509 - 3) (72 * 1200 * 300)) 264 8 = 33636096071) ∧
  (Landau.weightedTripleChunkShared 1200 300 509 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 509 - 3) (72 * 1200 * 300)) 272 8 = 34188771163) ∧
  (Landau.weightedTripleChunkShared 1200 300 509 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 509 - 3) (72 * 1200 * 300)) 280 8 = 34686695049) ∧
  (Landau.weightedTripleChunkShared 1200 300 509 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 509 - 3) (72 * 1200 * 300)) 288 8 = 35132792083) ∧
  (Landau.weightedTripleChunkShared 1200 300 509 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 509 - 3) (72 * 1200 * 300)) 296 3 = 13279696029)) := by
  exact ⟨Conjectures.EmberEdisonNumberTheory.Landau509TripleR1to299.Rows1.replay, Conjectures.EmberEdisonNumberTheory.Landau509TripleR1to299.Rows9.replay, Conjectures.EmberEdisonNumberTheory.Landau509TripleR1to299.Rows17.replay, Conjectures.EmberEdisonNumberTheory.Landau509TripleR1to299.Rows25.replay, Conjectures.EmberEdisonNumberTheory.Landau509TripleR1to299.Rows33.replay, Conjectures.EmberEdisonNumberTheory.Landau509TripleR1to299.Rows41.replay, Conjectures.EmberEdisonNumberTheory.Landau509TripleR1to299.Rows49.replay, Conjectures.EmberEdisonNumberTheory.Landau509TripleR1to299.Rows57.replay, Conjectures.EmberEdisonNumberTheory.Landau509TripleR1to299.Rows65.replay, Conjectures.EmberEdisonNumberTheory.Landau509TripleR1to299.Rows73.replay, Conjectures.EmberEdisonNumberTheory.Landau509TripleR1to299.Rows81.replay, Conjectures.EmberEdisonNumberTheory.Landau509TripleR1to299.Rows89.replay, Conjectures.EmberEdisonNumberTheory.Landau509TripleR1to299.Rows97.replay, Conjectures.EmberEdisonNumberTheory.Landau509TripleR1to299.Rows105.replay, Conjectures.EmberEdisonNumberTheory.Landau509TripleR1to299.Rows113.replay, Conjectures.EmberEdisonNumberTheory.Landau509TripleR1to299.Rows121.replay, Conjectures.EmberEdisonNumberTheory.Landau509TripleR1to299.Rows129.replay, Conjectures.EmberEdisonNumberTheory.Landau509TripleR1to299.Rows137.replay, Conjectures.EmberEdisonNumberTheory.Landau509TripleR1to299.Rows145.replay, Conjectures.EmberEdisonNumberTheory.Landau509TripleR1to299.Rows153.replay, Conjectures.EmberEdisonNumberTheory.Landau509TripleR1to299.Rows161.replay, Conjectures.EmberEdisonNumberTheory.Landau509TripleR1to299.Rows169.replay, Conjectures.EmberEdisonNumberTheory.Landau509TripleR1to299.Rows177.replay, Conjectures.EmberEdisonNumberTheory.Landau509TripleR1to299.Rows185.replay, Conjectures.EmberEdisonNumberTheory.Landau509TripleR1to299.Rows193.replay, Conjectures.EmberEdisonNumberTheory.Landau509TripleR1to299.Rows201.replay, Conjectures.EmberEdisonNumberTheory.Landau509TripleR1to299.Rows209.replay, Conjectures.EmberEdisonNumberTheory.Landau509TripleR1to299.Rows217.replay, Conjectures.EmberEdisonNumberTheory.Landau509TripleR1to299.Rows225.replay, Conjectures.EmberEdisonNumberTheory.Landau509TripleR1to299.Rows233.replay, Conjectures.EmberEdisonNumberTheory.Landau509TripleR1to299.Rows241.replay, Conjectures.EmberEdisonNumberTheory.Landau509TripleR1to299.Rows249.replay, Conjectures.EmberEdisonNumberTheory.Landau509TripleR1to299.Rows257.replay, Conjectures.EmberEdisonNumberTheory.Landau509TripleR1to299.Rows265.replay, Conjectures.EmberEdisonNumberTheory.Landau509TripleR1to299.Rows273.replay, Conjectures.EmberEdisonNumberTheory.Landau509TripleR1to299.Rows281.replay, Conjectures.EmberEdisonNumberTheory.Landau509TripleR1to299.Rows289.replay, Conjectures.EmberEdisonNumberTheory.Landau509TripleR1to299.Rows297.replay⟩
