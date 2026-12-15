import Mathlib
import Conjectures.EmberEdisonNumberTheory.LandauRecursiveSharedThresholdTriple.SharedTriple
import Conjectures.EmberEdisonNumberTheory.Landau501TripleR1to299.Rows1
import Conjectures.EmberEdisonNumberTheory.Landau501TripleR1to299.Rows9
import Conjectures.EmberEdisonNumberTheory.Landau501TripleR1to299.Rows17
import Conjectures.EmberEdisonNumberTheory.Landau501TripleR1to299.Rows25
import Conjectures.EmberEdisonNumberTheory.Landau501TripleR1to299.Rows33
import Conjectures.EmberEdisonNumberTheory.Landau501TripleR1to299.Rows41
import Conjectures.EmberEdisonNumberTheory.Landau501TripleR1to299.Rows49
import Conjectures.EmberEdisonNumberTheory.Landau501TripleR1to299.Rows57
import Conjectures.EmberEdisonNumberTheory.Landau501TripleR1to299.Rows65
import Conjectures.EmberEdisonNumberTheory.Landau501TripleR1to299.Rows73
import Conjectures.EmberEdisonNumberTheory.Landau501TripleR1to299.Rows81
import Conjectures.EmberEdisonNumberTheory.Landau501TripleR1to299.Rows89
import Conjectures.EmberEdisonNumberTheory.Landau501TripleR1to299.Rows97
import Conjectures.EmberEdisonNumberTheory.Landau501TripleR1to299.Rows105
import Conjectures.EmberEdisonNumberTheory.Landau501TripleR1to299.Rows113
import Conjectures.EmberEdisonNumberTheory.Landau501TripleR1to299.Rows121
import Conjectures.EmberEdisonNumberTheory.Landau501TripleR1to299.Rows129
import Conjectures.EmberEdisonNumberTheory.Landau501TripleR1to299.Rows137
import Conjectures.EmberEdisonNumberTheory.Landau501TripleR1to299.Rows145
import Conjectures.EmberEdisonNumberTheory.Landau501TripleR1to299.Rows153
import Conjectures.EmberEdisonNumberTheory.Landau501TripleR1to299.Rows161
import Conjectures.EmberEdisonNumberTheory.Landau501TripleR1to299.Rows169
import Conjectures.EmberEdisonNumberTheory.Landau501TripleR1to299.Rows177
import Conjectures.EmberEdisonNumberTheory.Landau501TripleR1to299.Rows185
import Conjectures.EmberEdisonNumberTheory.Landau501TripleR1to299.Rows193
import Conjectures.EmberEdisonNumberTheory.Landau501TripleR1to299.Rows201
import Conjectures.EmberEdisonNumberTheory.Landau501TripleR1to299.Rows209
import Conjectures.EmberEdisonNumberTheory.Landau501TripleR1to299.Rows217
import Conjectures.EmberEdisonNumberTheory.Landau501TripleR1to299.Rows225
import Conjectures.EmberEdisonNumberTheory.Landau501TripleR1to299.Rows233
import Conjectures.EmberEdisonNumberTheory.Landau501TripleR1to299.Rows241
import Conjectures.EmberEdisonNumberTheory.Landau501TripleR1to299.Rows249
import Conjectures.EmberEdisonNumberTheory.Landau501TripleR1to299.Rows257
import Conjectures.EmberEdisonNumberTheory.Landau501TripleR1to299.Rows265
import Conjectures.EmberEdisonNumberTheory.Landau501TripleR1to299.Rows273
import Conjectures.EmberEdisonNumberTheory.Landau501TripleR1to299.Rows281
import Conjectures.EmberEdisonNumberTheory.Landau501TripleR1to299.Rows289
import Conjectures.EmberEdisonNumberTheory.Landau501TripleR1to299.Rows297

/-
SPDX-License-Identifier: Apache-2.0
Goldbach entry for the mathematics of CGandGameEngineLearner.
https://github.com/CGandGameEngineLearner/landau-fourth-problem-1.323/blob/42cd8945093d9c82379dc9193b2e5fb6c8758c78/lean/Landau/HarmanRecursiveCertificate.lean
-/

theorem Conjectures.EmberEdisonNumberTheory.Landau501TripleR1to299 : ((Landau.weightedTripleChunkShared 1200 300 501 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 501 - 3) (72 * 1200 * 300)) 0 8 = 49862009) ∧
  (Landau.weightedTripleChunkShared 1200 300 501 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 501 - 3) (72 * 1200 * 300)) 8 8 = 349801497) ∧
  (Landau.weightedTripleChunkShared 1200 300 501 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 501 - 3) (72 * 1200 * 300)) 16 8 = 933251109) ∧
  (Landau.weightedTripleChunkShared 1200 300 501 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 501 - 3) (72 * 1200 * 300)) 24 8 = 1700613800) ∧
  (Landau.weightedTripleChunkShared 1200 300 501 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 501 - 3) (72 * 1200 * 300)) 32 8 = 2612764269) ∧
  (Landau.weightedTripleChunkShared 1200 300 501 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 501 - 3) (72 * 1200 * 300)) 40 8 = 3638192483) ∧
  (Landau.weightedTripleChunkShared 1200 300 501 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 501 - 3) (72 * 1200 * 300)) 48 8 = 4747468659) ∧
  (Landau.weightedTripleChunkShared 1200 300 501 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 501 - 3) (72 * 1200 * 300)) 56 8 = 5916844286) ∧
  (Landau.weightedTripleChunkShared 1200 300 501 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 501 - 3) (72 * 1200 * 300)) 64 8 = 7127153983) ∧
  (Landau.weightedTripleChunkShared 1200 300 501 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 501 - 3) (72 * 1200 * 300)) 72 8 = 8362936958) ∧
  (Landau.weightedTripleChunkShared 1200 300 501 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 501 - 3) (72 * 1200 * 300)) 80 8 = 9609095811) ∧
  (Landau.weightedTripleChunkShared 1200 300 501 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 501 - 3) (72 * 1200 * 300)) 88 8 = 10779162951) ∧
  (Landau.weightedTripleChunkShared 1200 300 501 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 501 - 3) (72 * 1200 * 300)) 96 8 = 11785533236) ∧
  (Landau.weightedTripleChunkShared 1200 300 501 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 501 - 3) (72 * 1200 * 300)) 104 8 = 12623650226) ∧
  (Landau.weightedTripleChunkShared 1200 300 501 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 501 - 3) (72 * 1200 * 300)) 112 8 = 13290787836) ∧
  (Landau.weightedTripleChunkShared 1200 300 501 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 501 - 3) (72 * 1200 * 300)) 120 8 = 13781659996) ∧
  (Landau.weightedTripleChunkShared 1200 300 501 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 501 - 3) (72 * 1200 * 300)) 128 8 = 14817715355) ∧
  (Landau.weightedTripleChunkShared 1200 300 501 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 501 - 3) (72 * 1200 * 300)) 136 8 = 16314434412) ∧
  (Landau.weightedTripleChunkShared 1200 300 501 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 501 - 3) (72 * 1200 * 300)) 144 8 = 17740096609) ∧
  (Landau.weightedTripleChunkShared 1200 300 501 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 501 - 3) (72 * 1200 * 300)) 152 8 = 19097009697) ∧
  (Landau.weightedTripleChunkShared 1200 300 501 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 501 - 3) (72 * 1200 * 300)) 160 8 = 20388231970) ∧
  (Landau.weightedTripleChunkShared 1200 300 501 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 501 - 3) (72 * 1200 * 300)) 168 8 = 21616572315) ∧
  (Landau.weightedTripleChunkShared 1200 300 501 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 501 - 3) (72 * 1200 * 300)) 176 8 = 22785341154) ∧
  (Landau.weightedTripleChunkShared 1200 300 501 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 501 - 3) (72 * 1200 * 300)) 184 8 = 23897396516) ∧
  (Landau.weightedTripleChunkShared 1200 300 501 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 501 - 3) (72 * 1200 * 300)) 192 8 = 24955838320) ∧
  (Landau.weightedTripleChunkShared 1200 300 501 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 501 - 3) (72 * 1200 * 300)) 200 8 = 25963432971) ∧
  (Landau.weightedTripleChunkShared 1200 300 501 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 501 - 3) (72 * 1200 * 300)) 208 8 = 26923003572) ∧
  (Landau.weightedTripleChunkShared 1200 300 501 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 501 - 3) (72 * 1200 * 300)) 216 8 = 27837068105) ∧
  (Landau.weightedTripleChunkShared 1200 300 501 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 501 - 3) (72 * 1200 * 300)) 224 8 = 28708089661) ∧
  (Landau.weightedTripleChunkShared 1200 300 501 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 501 - 3) (72 * 1200 * 300)) 232 8 = 29538160404) ∧
  (Landau.weightedTripleChunkShared 1200 300 501 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 501 - 3) (72 * 1200 * 300)) 240 8 = 30297378454) ∧
  (Landau.weightedTripleChunkShared 1200 300 501 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 501 - 3) (72 * 1200 * 300)) 248 8 = 31016528686) ∧
  (Landau.weightedTripleChunkShared 1200 300 501 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 501 - 3) (72 * 1200 * 300)) 256 8 = 31703219977) ∧
  (Landau.weightedTripleChunkShared 1200 300 501 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 501 - 3) (72 * 1200 * 300)) 264 8 = 32294098090) ∧
  (Landau.weightedTripleChunkShared 1200 300 501 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 501 - 3) (72 * 1200 * 300)) 272 8 = 32829033086) ∧
  (Landau.weightedTripleChunkShared 1200 300 501 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 501 - 3) (72 * 1200 * 300)) 280 8 = 33311063845) ∧
  (Landau.weightedTripleChunkShared 1200 300 501 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 501 - 3) (72 * 1200 * 300)) 288 8 = 33742984442) ∧
  (Landau.weightedTripleChunkShared 1200 300 501 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 501 - 3) (72 * 1200 * 300)) 296 3 = 12755193011)) := by
  exact ⟨Conjectures.EmberEdisonNumberTheory.Landau501TripleR1to299.Rows1.replay, Conjectures.EmberEdisonNumberTheory.Landau501TripleR1to299.Rows9.replay, Conjectures.EmberEdisonNumberTheory.Landau501TripleR1to299.Rows17.replay, Conjectures.EmberEdisonNumberTheory.Landau501TripleR1to299.Rows25.replay, Conjectures.EmberEdisonNumberTheory.Landau501TripleR1to299.Rows33.replay, Conjectures.EmberEdisonNumberTheory.Landau501TripleR1to299.Rows41.replay, Conjectures.EmberEdisonNumberTheory.Landau501TripleR1to299.Rows49.replay, Conjectures.EmberEdisonNumberTheory.Landau501TripleR1to299.Rows57.replay, Conjectures.EmberEdisonNumberTheory.Landau501TripleR1to299.Rows65.replay, Conjectures.EmberEdisonNumberTheory.Landau501TripleR1to299.Rows73.replay, Conjectures.EmberEdisonNumberTheory.Landau501TripleR1to299.Rows81.replay, Conjectures.EmberEdisonNumberTheory.Landau501TripleR1to299.Rows89.replay, Conjectures.EmberEdisonNumberTheory.Landau501TripleR1to299.Rows97.replay, Conjectures.EmberEdisonNumberTheory.Landau501TripleR1to299.Rows105.replay, Conjectures.EmberEdisonNumberTheory.Landau501TripleR1to299.Rows113.replay, Conjectures.EmberEdisonNumberTheory.Landau501TripleR1to299.Rows121.replay, Conjectures.EmberEdisonNumberTheory.Landau501TripleR1to299.Rows129.replay, Conjectures.EmberEdisonNumberTheory.Landau501TripleR1to299.Rows137.replay, Conjectures.EmberEdisonNumberTheory.Landau501TripleR1to299.Rows145.replay, Conjectures.EmberEdisonNumberTheory.Landau501TripleR1to299.Rows153.replay, Conjectures.EmberEdisonNumberTheory.Landau501TripleR1to299.Rows161.replay, Conjectures.EmberEdisonNumberTheory.Landau501TripleR1to299.Rows169.replay, Conjectures.EmberEdisonNumberTheory.Landau501TripleR1to299.Rows177.replay, Conjectures.EmberEdisonNumberTheory.Landau501TripleR1to299.Rows185.replay, Conjectures.EmberEdisonNumberTheory.Landau501TripleR1to299.Rows193.replay, Conjectures.EmberEdisonNumberTheory.Landau501TripleR1to299.Rows201.replay, Conjectures.EmberEdisonNumberTheory.Landau501TripleR1to299.Rows209.replay, Conjectures.EmberEdisonNumberTheory.Landau501TripleR1to299.Rows217.replay, Conjectures.EmberEdisonNumberTheory.Landau501TripleR1to299.Rows225.replay, Conjectures.EmberEdisonNumberTheory.Landau501TripleR1to299.Rows233.replay, Conjectures.EmberEdisonNumberTheory.Landau501TripleR1to299.Rows241.replay, Conjectures.EmberEdisonNumberTheory.Landau501TripleR1to299.Rows249.replay, Conjectures.EmberEdisonNumberTheory.Landau501TripleR1to299.Rows257.replay, Conjectures.EmberEdisonNumberTheory.Landau501TripleR1to299.Rows265.replay, Conjectures.EmberEdisonNumberTheory.Landau501TripleR1to299.Rows273.replay, Conjectures.EmberEdisonNumberTheory.Landau501TripleR1to299.Rows281.replay, Conjectures.EmberEdisonNumberTheory.Landau501TripleR1to299.Rows289.replay, Conjectures.EmberEdisonNumberTheory.Landau501TripleR1to299.Rows297.replay⟩
