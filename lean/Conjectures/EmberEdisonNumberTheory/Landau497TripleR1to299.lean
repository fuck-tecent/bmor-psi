import Mathlib
import Conjectures.EmberEdisonNumberTheory.LandauRecursiveSharedThresholdTriple.SharedTriple
import Conjectures.EmberEdisonNumberTheory.Landau497TripleR1to299.Rows1
import Conjectures.EmberEdisonNumberTheory.Landau497TripleR1to299.Rows9
import Conjectures.EmberEdisonNumberTheory.Landau497TripleR1to299.Rows17
import Conjectures.EmberEdisonNumberTheory.Landau497TripleR1to299.Rows25
import Conjectures.EmberEdisonNumberTheory.Landau497TripleR1to299.Rows33
import Conjectures.EmberEdisonNumberTheory.Landau497TripleR1to299.Rows41
import Conjectures.EmberEdisonNumberTheory.Landau497TripleR1to299.Rows49
import Conjectures.EmberEdisonNumberTheory.Landau497TripleR1to299.Rows57
import Conjectures.EmberEdisonNumberTheory.Landau497TripleR1to299.Rows65
import Conjectures.EmberEdisonNumberTheory.Landau497TripleR1to299.Rows73
import Conjectures.EmberEdisonNumberTheory.Landau497TripleR1to299.Rows81
import Conjectures.EmberEdisonNumberTheory.Landau497TripleR1to299.Rows89
import Conjectures.EmberEdisonNumberTheory.Landau497TripleR1to299.Rows97
import Conjectures.EmberEdisonNumberTheory.Landau497TripleR1to299.Rows105
import Conjectures.EmberEdisonNumberTheory.Landau497TripleR1to299.Rows113
import Conjectures.EmberEdisonNumberTheory.Landau497TripleR1to299.Rows121
import Conjectures.EmberEdisonNumberTheory.Landau497TripleR1to299.Rows129
import Conjectures.EmberEdisonNumberTheory.Landau497TripleR1to299.Rows137
import Conjectures.EmberEdisonNumberTheory.Landau497TripleR1to299.Rows145
import Conjectures.EmberEdisonNumberTheory.Landau497TripleR1to299.Rows153
import Conjectures.EmberEdisonNumberTheory.Landau497TripleR1to299.Rows161
import Conjectures.EmberEdisonNumberTheory.Landau497TripleR1to299.Rows169
import Conjectures.EmberEdisonNumberTheory.Landau497TripleR1to299.Rows177
import Conjectures.EmberEdisonNumberTheory.Landau497TripleR1to299.Rows185
import Conjectures.EmberEdisonNumberTheory.Landau497TripleR1to299.Rows193
import Conjectures.EmberEdisonNumberTheory.Landau497TripleR1to299.Rows201
import Conjectures.EmberEdisonNumberTheory.Landau497TripleR1to299.Rows209
import Conjectures.EmberEdisonNumberTheory.Landau497TripleR1to299.Rows217
import Conjectures.EmberEdisonNumberTheory.Landau497TripleR1to299.Rows225
import Conjectures.EmberEdisonNumberTheory.Landau497TripleR1to299.Rows233
import Conjectures.EmberEdisonNumberTheory.Landau497TripleR1to299.Rows241
import Conjectures.EmberEdisonNumberTheory.Landau497TripleR1to299.Rows249
import Conjectures.EmberEdisonNumberTheory.Landau497TripleR1to299.Rows257
import Conjectures.EmberEdisonNumberTheory.Landau497TripleR1to299.Rows265
import Conjectures.EmberEdisonNumberTheory.Landau497TripleR1to299.Rows273
import Conjectures.EmberEdisonNumberTheory.Landau497TripleR1to299.Rows281
import Conjectures.EmberEdisonNumberTheory.Landau497TripleR1to299.Rows289
import Conjectures.EmberEdisonNumberTheory.Landau497TripleR1to299.Rows297

/-
SPDX-License-Identifier: Apache-2.0
Goldbach entry for the mathematics of CGandGameEngineLearner.
https://github.com/CGandGameEngineLearner/landau-fourth-problem-1.323/blob/42cd8945093d9c82379dc9193b2e5fb6c8758c78/lean/Landau/HarmanRecursiveCertificate.lean
-/

theorem Conjectures.EmberEdisonNumberTheory.Landau497TripleR1to299 : ((Landau.weightedTripleChunkShared 1200 300 497 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 497 - 3) (72 * 1200 * 300)) 0 8 = 48414753) ∧
  (Landau.weightedTripleChunkShared 1200 300 497 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 497 - 3) (72 * 1200 * 300)) 8 8 = 349666766) ∧
  (Landau.weightedTripleChunkShared 1200 300 497 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 497 - 3) (72 * 1200 * 300)) 16 8 = 910568125) ∧
  (Landau.weightedTripleChunkShared 1200 300 497 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 497 - 3) (72 * 1200 * 300)) 24 8 = 1652327168) ∧
  (Landau.weightedTripleChunkShared 1200 300 497 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 497 - 3) (72 * 1200 * 300)) 32 8 = 2539895535) ∧
  (Landau.weightedTripleChunkShared 1200 300 497 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 497 - 3) (72 * 1200 * 300)) 40 8 = 3538483967) ∧
  (Landau.weightedTripleChunkShared 1200 300 497 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 497 - 3) (72 * 1200 * 300)) 48 8 = 4619537728) ∧
  (Landau.weightedTripleChunkShared 1200 300 497 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 497 - 3) (72 * 1200 * 300)) 56 8 = 5759980642) ∧
  (Landau.weightedTripleChunkShared 1200 300 497 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 497 - 3) (72 * 1200 * 300)) 64 8 = 6941156402) ∧
  (Landau.weightedTripleChunkShared 1200 300 497 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 497 - 3) (72 * 1200 * 300)) 72 8 = 8147987019) ∧
  (Landau.weightedTripleChunkShared 1200 300 497 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 497 - 3) (72 * 1200 * 300)) 80 8 = 9362905303) ∧
  (Landau.weightedTripleChunkShared 1200 300 497 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 497 - 3) (72 * 1200 * 300)) 88 8 = 10487853837) ∧
  (Landau.weightedTripleChunkShared 1200 300 497 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 497 - 3) (72 * 1200 * 300)) 96 8 = 11449543055) ∧
  (Landau.weightedTripleChunkShared 1200 300 497 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 497 - 3) (72 * 1200 * 300)) 104 8 = 12245378624) ∧
  (Landau.weightedTripleChunkShared 1200 300 497 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 497 - 3) (72 * 1200 * 300)) 112 8 = 12872206902) ∧
  (Landau.weightedTripleChunkShared 1200 300 497 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 497 - 3) (72 * 1200 * 300)) 120 8 = 13363277432) ∧
  (Landau.weightedTripleChunkShared 1200 300 497 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 497 - 3) (72 * 1200 * 300)) 128 8 = 14554172006) ∧
  (Landau.weightedTripleChunkShared 1200 300 497 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 497 - 3) (72 * 1200 * 300)) 136 8 = 16012901875) ∧
  (Landau.weightedTripleChunkShared 1200 300 497 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 497 - 3) (72 * 1200 * 300)) 144 8 = 17402900285) ∧
  (Landau.weightedTripleChunkShared 1200 300 497 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 497 - 3) (72 * 1200 * 300)) 152 8 = 18726472940) ∧
  (Landau.weightedTripleChunkShared 1200 300 497 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 497 - 3) (72 * 1200 * 300)) 160 8 = 19986764729) ∧
  (Landau.weightedTripleChunkShared 1200 300 497 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 497 - 3) (72 * 1200 * 300)) 168 8 = 21186415217) ∧
  (Landau.weightedTripleChunkShared 1200 300 497 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 497 - 3) (72 * 1200 * 300)) 176 8 = 22328564856) ∧
  (Landau.weightedTripleChunkShared 1200 300 497 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 497 - 3) (72 * 1200 * 300)) 184 8 = 23415938685) ∧
  (Landau.weightedTripleChunkShared 1200 300 497 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 497 - 3) (72 * 1200 * 300)) 192 8 = 24451508859) ∧
  (Landau.weightedTripleChunkShared 1200 300 497 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 497 - 3) (72 * 1200 * 300)) 200 8 = 25437901608) ∧
  (Landau.weightedTripleChunkShared 1200 300 497 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 497 - 3) (72 * 1200 * 300)) 208 8 = 26377824698) ∧
  (Landau.weightedTripleChunkShared 1200 300 497 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 497 - 3) (72 * 1200 * 300)) 216 8 = 27273653367) ∧
  (Landau.weightedTripleChunkShared 1200 300 497 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 497 - 3) (72 * 1200 * 300)) 224 8 = 28127718853) ∧
  (Landau.weightedTripleChunkShared 1200 300 497 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 497 - 3) (72 * 1200 * 300)) 232 8 = 28941989051) ∧
  (Landau.weightedTripleChunkShared 1200 300 497 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 497 - 3) (72 * 1200 * 300)) 240 8 = 29690912079) ∧
  (Landau.weightedTripleChunkShared 1200 300 497 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 497 - 3) (72 * 1200 * 300)) 248 8 = 30411690444) ∧
  (Landau.weightedTripleChunkShared 1200 300 497 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 497 - 3) (72 * 1200 * 300)) 256 8 = 31063169570) ∧
  (Landau.weightedTripleChunkShared 1200 300 497 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 497 - 3) (72 * 1200 * 300)) 264 8 = 31644339645) ∧
  (Landau.weightedTripleChunkShared 1200 300 497 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 497 - 3) (72 * 1200 * 300)) 272 8 = 32170536799) ∧
  (Landau.weightedTripleChunkShared 1200 300 497 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 497 - 3) (72 * 1200 * 300)) 280 8 = 32644730684) ∧
  (Landau.weightedTripleChunkShared 1200 300 497 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 497 - 3) (72 * 1200 * 300)) 288 8 = 33069652308) ∧
  (Landau.weightedTripleChunkShared 1200 300 497 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 497 - 3) (72 * 1200 * 300)) 296 3 = 12501050047)) := by
  exact ⟨Conjectures.EmberEdisonNumberTheory.Landau497TripleR1to299.Rows1.replay, Conjectures.EmberEdisonNumberTheory.Landau497TripleR1to299.Rows9.replay, Conjectures.EmberEdisonNumberTheory.Landau497TripleR1to299.Rows17.replay, Conjectures.EmberEdisonNumberTheory.Landau497TripleR1to299.Rows25.replay, Conjectures.EmberEdisonNumberTheory.Landau497TripleR1to299.Rows33.replay, Conjectures.EmberEdisonNumberTheory.Landau497TripleR1to299.Rows41.replay, Conjectures.EmberEdisonNumberTheory.Landau497TripleR1to299.Rows49.replay, Conjectures.EmberEdisonNumberTheory.Landau497TripleR1to299.Rows57.replay, Conjectures.EmberEdisonNumberTheory.Landau497TripleR1to299.Rows65.replay, Conjectures.EmberEdisonNumberTheory.Landau497TripleR1to299.Rows73.replay, Conjectures.EmberEdisonNumberTheory.Landau497TripleR1to299.Rows81.replay, Conjectures.EmberEdisonNumberTheory.Landau497TripleR1to299.Rows89.replay, Conjectures.EmberEdisonNumberTheory.Landau497TripleR1to299.Rows97.replay, Conjectures.EmberEdisonNumberTheory.Landau497TripleR1to299.Rows105.replay, Conjectures.EmberEdisonNumberTheory.Landau497TripleR1to299.Rows113.replay, Conjectures.EmberEdisonNumberTheory.Landau497TripleR1to299.Rows121.replay, Conjectures.EmberEdisonNumberTheory.Landau497TripleR1to299.Rows129.replay, Conjectures.EmberEdisonNumberTheory.Landau497TripleR1to299.Rows137.replay, Conjectures.EmberEdisonNumberTheory.Landau497TripleR1to299.Rows145.replay, Conjectures.EmberEdisonNumberTheory.Landau497TripleR1to299.Rows153.replay, Conjectures.EmberEdisonNumberTheory.Landau497TripleR1to299.Rows161.replay, Conjectures.EmberEdisonNumberTheory.Landau497TripleR1to299.Rows169.replay, Conjectures.EmberEdisonNumberTheory.Landau497TripleR1to299.Rows177.replay, Conjectures.EmberEdisonNumberTheory.Landau497TripleR1to299.Rows185.replay, Conjectures.EmberEdisonNumberTheory.Landau497TripleR1to299.Rows193.replay, Conjectures.EmberEdisonNumberTheory.Landau497TripleR1to299.Rows201.replay, Conjectures.EmberEdisonNumberTheory.Landau497TripleR1to299.Rows209.replay, Conjectures.EmberEdisonNumberTheory.Landau497TripleR1to299.Rows217.replay, Conjectures.EmberEdisonNumberTheory.Landau497TripleR1to299.Rows225.replay, Conjectures.EmberEdisonNumberTheory.Landau497TripleR1to299.Rows233.replay, Conjectures.EmberEdisonNumberTheory.Landau497TripleR1to299.Rows241.replay, Conjectures.EmberEdisonNumberTheory.Landau497TripleR1to299.Rows249.replay, Conjectures.EmberEdisonNumberTheory.Landau497TripleR1to299.Rows257.replay, Conjectures.EmberEdisonNumberTheory.Landau497TripleR1to299.Rows265.replay, Conjectures.EmberEdisonNumberTheory.Landau497TripleR1to299.Rows273.replay, Conjectures.EmberEdisonNumberTheory.Landau497TripleR1to299.Rows281.replay, Conjectures.EmberEdisonNumberTheory.Landau497TripleR1to299.Rows289.replay, Conjectures.EmberEdisonNumberTheory.Landau497TripleR1to299.Rows297.replay⟩
