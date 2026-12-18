import Mathlib
import Conjectures.EmberEdisonNumberTheory.LandauRecursiveSharedThresholdTriple.SharedTriple
import Conjectures.EmberEdisonNumberTheory.Landau504TripleR1to299.Rows1
import Conjectures.EmberEdisonNumberTheory.Landau504TripleR1to299.Rows9
import Conjectures.EmberEdisonNumberTheory.Landau504TripleR1to299.Rows17
import Conjectures.EmberEdisonNumberTheory.Landau504TripleR1to299.Rows25
import Conjectures.EmberEdisonNumberTheory.Landau504TripleR1to299.Rows33
import Conjectures.EmberEdisonNumberTheory.Landau504TripleR1to299.Rows41
import Conjectures.EmberEdisonNumberTheory.Landau504TripleR1to299.Rows49
import Conjectures.EmberEdisonNumberTheory.Landau504TripleR1to299.Rows57
import Conjectures.EmberEdisonNumberTheory.Landau504TripleR1to299.Rows65
import Conjectures.EmberEdisonNumberTheory.Landau504TripleR1to299.Rows73
import Conjectures.EmberEdisonNumberTheory.Landau504TripleR1to299.Rows81
import Conjectures.EmberEdisonNumberTheory.Landau504TripleR1to299.Rows89
import Conjectures.EmberEdisonNumberTheory.Landau504TripleR1to299.Rows97
import Conjectures.EmberEdisonNumberTheory.Landau504TripleR1to299.Rows105
import Conjectures.EmberEdisonNumberTheory.Landau504TripleR1to299.Rows113
import Conjectures.EmberEdisonNumberTheory.Landau504TripleR1to299.Rows121
import Conjectures.EmberEdisonNumberTheory.Landau504TripleR1to299.Rows129
import Conjectures.EmberEdisonNumberTheory.Landau504TripleR1to299.Rows137
import Conjectures.EmberEdisonNumberTheory.Landau504TripleR1to299.Rows145
import Conjectures.EmberEdisonNumberTheory.Landau504TripleR1to299.Rows153
import Conjectures.EmberEdisonNumberTheory.Landau504TripleR1to299.Rows161
import Conjectures.EmberEdisonNumberTheory.Landau504TripleR1to299.Rows169
import Conjectures.EmberEdisonNumberTheory.Landau504TripleR1to299.Rows177
import Conjectures.EmberEdisonNumberTheory.Landau504TripleR1to299.Rows185
import Conjectures.EmberEdisonNumberTheory.Landau504TripleR1to299.Rows193
import Conjectures.EmberEdisonNumberTheory.Landau504TripleR1to299.Rows201
import Conjectures.EmberEdisonNumberTheory.Landau504TripleR1to299.Rows209
import Conjectures.EmberEdisonNumberTheory.Landau504TripleR1to299.Rows217
import Conjectures.EmberEdisonNumberTheory.Landau504TripleR1to299.Rows225
import Conjectures.EmberEdisonNumberTheory.Landau504TripleR1to299.Rows233
import Conjectures.EmberEdisonNumberTheory.Landau504TripleR1to299.Rows241
import Conjectures.EmberEdisonNumberTheory.Landau504TripleR1to299.Rows249
import Conjectures.EmberEdisonNumberTheory.Landau504TripleR1to299.Rows257
import Conjectures.EmberEdisonNumberTheory.Landau504TripleR1to299.Rows265
import Conjectures.EmberEdisonNumberTheory.Landau504TripleR1to299.Rows273
import Conjectures.EmberEdisonNumberTheory.Landau504TripleR1to299.Rows281
import Conjectures.EmberEdisonNumberTheory.Landau504TripleR1to299.Rows289
import Conjectures.EmberEdisonNumberTheory.Landau504TripleR1to299.Rows297

/-
SPDX-License-Identifier: Apache-2.0
Goldbach entry for the mathematics of CGandGameEngineLearner.
https://github.com/CGandGameEngineLearner/landau-fourth-problem-1.323/blob/42cd8945093d9c82379dc9193b2e5fb6c8758c78/lean/Landau/HarmanRecursiveCertificate.lean
-/

theorem Conjectures.EmberEdisonNumberTheory.Landau504TripleR1to299 : ((Landau.weightedTripleChunkShared 1200 300 504 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 504 - 3) (72 * 1200 * 300)) 0 8 = 51017677) ∧
  (Landau.weightedTripleChunkShared 1200 300 504 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 504 - 3) (72 * 1200 * 300)) 8 8 = 350342783) ∧
  (Landau.weightedTripleChunkShared 1200 300 504 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 504 - 3) (72 * 1200 * 300)) 16 8 = 946586199) ∧
  (Landau.weightedTripleChunkShared 1200 300 504 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 504 - 3) (72 * 1200 * 300)) 24 8 = 1737052815) ∧
  (Landau.weightedTripleChunkShared 1200 300 504 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 504 - 3) (72 * 1200 * 300)) 32 8 = 2668914741) ∧
  (Landau.weightedTripleChunkShared 1200 300 504 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 504 - 3) (72 * 1200 * 300)) 40 8 = 3714983695) ∧
  (Landau.weightedTripleChunkShared 1200 300 504 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 504 - 3) (72 * 1200 * 300)) 48 8 = 4845945699) ∧
  (Landau.weightedTripleChunkShared 1200 300 504 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 504 - 3) (72 * 1200 * 300)) 56 8 = 6037535054) ∧
  (Landau.weightedTripleChunkShared 1200 300 504 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 504 - 3) (72 * 1200 * 300)) 64 8 = 7270195689) ∧
  (Landau.weightedTripleChunkShared 1200 300 504 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 504 - 3) (72 * 1200 * 300)) 72 8 = 8528173765) ∧
  (Landau.weightedTripleChunkShared 1200 300 504 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 504 - 3) (72 * 1200 * 300)) 80 8 = 9797457438) ∧
  (Landau.weightedTripleChunkShared 1200 300 504 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 504 - 3) (72 * 1200 * 300)) 88 8 = 11001085871) ∧
  (Landau.weightedTripleChunkShared 1200 300 504 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 504 - 3) (72 * 1200 * 300)) 96 8 = 12041534939) ∧
  (Landau.weightedTripleChunkShared 1200 300 504 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 504 - 3) (72 * 1200 * 300)) 104 8 = 12911822105) ∧
  (Landau.weightedTripleChunkShared 1200 300 504 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 504 - 3) (72 * 1200 * 300)) 112 8 = 13609618279) ∧
  (Landau.weightedTripleChunkShared 1200 300 504 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 504 - 3) (72 * 1200 * 300)) 120 8 = 14129652415) ∧
  (Landau.weightedTripleChunkShared 1200 300 504 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 504 - 3) (72 * 1200 * 300)) 128 8 = 14970992080) ∧
  (Landau.weightedTripleChunkShared 1200 300 504 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 504 - 3) (72 * 1200 * 300)) 136 8 = 16492725076) ∧
  (Landau.weightedTripleChunkShared 1200 300 504 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 504 - 3) (72 * 1200 * 300)) 144 8 = 17951699655) ∧
  (Landau.weightedTripleChunkShared 1200 300 504 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 504 - 3) (72 * 1200 * 300)) 152 8 = 19339613517) ∧
  (Landau.weightedTripleChunkShared 1200 300 504 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 504 - 3) (72 * 1200 * 300)) 160 8 = 20659505309) ∧
  (Landau.weightedTripleChunkShared 1200 300 504 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 504 - 3) (72 * 1200 * 300)) 168 8 = 21914379965) ∧
  (Landau.weightedTripleChunkShared 1200 300 504 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 504 - 3) (72 * 1200 * 300)) 176 8 = 23107693439) ∧
  (Landau.weightedTripleChunkShared 1200 300 504 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 504 - 3) (72 * 1200 * 300)) 184 8 = 24242446706) ∧
  (Landau.weightedTripleChunkShared 1200 300 504 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 504 - 3) (72 * 1200 * 300)) 192 8 = 25321840092) ∧
  (Landau.weightedTripleChunkShared 1200 300 504 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 504 - 3) (72 * 1200 * 300)) 200 8 = 26348782467) ∧
  (Landau.weightedTripleChunkShared 1200 300 504 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 504 - 3) (72 * 1200 * 300)) 208 8 = 27326224025) ∧
  (Landau.weightedTripleChunkShared 1200 300 504 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 504 - 3) (72 * 1200 * 300)) 216 8 = 28256810011) ∧
  (Landau.weightedTripleChunkShared 1200 300 504 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 504 - 3) (72 * 1200 * 300)) 224 8 = 29143146733) ∧
  (Landau.weightedTripleChunkShared 1200 300 504 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 504 - 3) (72 * 1200 * 300)) 232 8 = 29987475462) ∧
  (Landau.weightedTripleChunkShared 1200 300 504 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 504 - 3) (72 * 1200 * 300)) 240 8 = 30759170018) ∧
  (Landau.weightedTripleChunkShared 1200 300 504 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 504 - 3) (72 * 1200 * 300)) 248 8 = 31470690623) ∧
  (Landau.weightedTripleChunkShared 1200 300 504 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 504 - 3) (72 * 1200 * 300)) 256 8 = 32189871421) ∧
  (Landau.weightedTripleChunkShared 1200 300 504 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 504 - 3) (72 * 1200 * 300)) 264 8 = 32790410742) ∧
  (Landau.weightedTripleChunkShared 1200 300 504 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 504 - 3) (72 * 1200 * 300)) 272 8 = 33331955298) ∧
  (Landau.weightedTripleChunkShared 1200 300 504 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 504 - 3) (72 * 1200 * 300)) 280 8 = 33819910329) ∧
  (Landau.weightedTripleChunkShared 1200 300 504 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 504 - 3) (72 * 1200 * 300)) 288 8 = 34257118098) ∧
  (Landau.weightedTripleChunkShared 1200 300 504 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 504 - 3) (72 * 1200 * 300)) 296 3 = 12949233844)) := by
  exact ⟨Conjectures.EmberEdisonNumberTheory.Landau504TripleR1to299.Rows1.replay, Conjectures.EmberEdisonNumberTheory.Landau504TripleR1to299.Rows9.replay, Conjectures.EmberEdisonNumberTheory.Landau504TripleR1to299.Rows17.replay, Conjectures.EmberEdisonNumberTheory.Landau504TripleR1to299.Rows25.replay, Conjectures.EmberEdisonNumberTheory.Landau504TripleR1to299.Rows33.replay, Conjectures.EmberEdisonNumberTheory.Landau504TripleR1to299.Rows41.replay, Conjectures.EmberEdisonNumberTheory.Landau504TripleR1to299.Rows49.replay, Conjectures.EmberEdisonNumberTheory.Landau504TripleR1to299.Rows57.replay, Conjectures.EmberEdisonNumberTheory.Landau504TripleR1to299.Rows65.replay, Conjectures.EmberEdisonNumberTheory.Landau504TripleR1to299.Rows73.replay, Conjectures.EmberEdisonNumberTheory.Landau504TripleR1to299.Rows81.replay, Conjectures.EmberEdisonNumberTheory.Landau504TripleR1to299.Rows89.replay, Conjectures.EmberEdisonNumberTheory.Landau504TripleR1to299.Rows97.replay, Conjectures.EmberEdisonNumberTheory.Landau504TripleR1to299.Rows105.replay, Conjectures.EmberEdisonNumberTheory.Landau504TripleR1to299.Rows113.replay, Conjectures.EmberEdisonNumberTheory.Landau504TripleR1to299.Rows121.replay, Conjectures.EmberEdisonNumberTheory.Landau504TripleR1to299.Rows129.replay, Conjectures.EmberEdisonNumberTheory.Landau504TripleR1to299.Rows137.replay, Conjectures.EmberEdisonNumberTheory.Landau504TripleR1to299.Rows145.replay, Conjectures.EmberEdisonNumberTheory.Landau504TripleR1to299.Rows153.replay, Conjectures.EmberEdisonNumberTheory.Landau504TripleR1to299.Rows161.replay, Conjectures.EmberEdisonNumberTheory.Landau504TripleR1to299.Rows169.replay, Conjectures.EmberEdisonNumberTheory.Landau504TripleR1to299.Rows177.replay, Conjectures.EmberEdisonNumberTheory.Landau504TripleR1to299.Rows185.replay, Conjectures.EmberEdisonNumberTheory.Landau504TripleR1to299.Rows193.replay, Conjectures.EmberEdisonNumberTheory.Landau504TripleR1to299.Rows201.replay, Conjectures.EmberEdisonNumberTheory.Landau504TripleR1to299.Rows209.replay, Conjectures.EmberEdisonNumberTheory.Landau504TripleR1to299.Rows217.replay, Conjectures.EmberEdisonNumberTheory.Landau504TripleR1to299.Rows225.replay, Conjectures.EmberEdisonNumberTheory.Landau504TripleR1to299.Rows233.replay, Conjectures.EmberEdisonNumberTheory.Landau504TripleR1to299.Rows241.replay, Conjectures.EmberEdisonNumberTheory.Landau504TripleR1to299.Rows249.replay, Conjectures.EmberEdisonNumberTheory.Landau504TripleR1to299.Rows257.replay, Conjectures.EmberEdisonNumberTheory.Landau504TripleR1to299.Rows265.replay, Conjectures.EmberEdisonNumberTheory.Landau504TripleR1to299.Rows273.replay, Conjectures.EmberEdisonNumberTheory.Landau504TripleR1to299.Rows281.replay, Conjectures.EmberEdisonNumberTheory.Landau504TripleR1to299.Rows289.replay, Conjectures.EmberEdisonNumberTheory.Landau504TripleR1to299.Rows297.replay⟩
