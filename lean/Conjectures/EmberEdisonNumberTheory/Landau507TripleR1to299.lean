import Mathlib
import Conjectures.EmberEdisonNumberTheory.LandauRecursiveSharedThresholdTriple.SharedTriple
import Conjectures.EmberEdisonNumberTheory.Landau507TripleR1to299.Rows1
import Conjectures.EmberEdisonNumberTheory.Landau507TripleR1to299.Rows9
import Conjectures.EmberEdisonNumberTheory.Landau507TripleR1to299.Rows17
import Conjectures.EmberEdisonNumberTheory.Landau507TripleR1to299.Rows25
import Conjectures.EmberEdisonNumberTheory.Landau507TripleR1to299.Rows33
import Conjectures.EmberEdisonNumberTheory.Landau507TripleR1to299.Rows41
import Conjectures.EmberEdisonNumberTheory.Landau507TripleR1to299.Rows49
import Conjectures.EmberEdisonNumberTheory.Landau507TripleR1to299.Rows57
import Conjectures.EmberEdisonNumberTheory.Landau507TripleR1to299.Rows65
import Conjectures.EmberEdisonNumberTheory.Landau507TripleR1to299.Rows73
import Conjectures.EmberEdisonNumberTheory.Landau507TripleR1to299.Rows81
import Conjectures.EmberEdisonNumberTheory.Landau507TripleR1to299.Rows89
import Conjectures.EmberEdisonNumberTheory.Landau507TripleR1to299.Rows97
import Conjectures.EmberEdisonNumberTheory.Landau507TripleR1to299.Rows105
import Conjectures.EmberEdisonNumberTheory.Landau507TripleR1to299.Rows113
import Conjectures.EmberEdisonNumberTheory.Landau507TripleR1to299.Rows121
import Conjectures.EmberEdisonNumberTheory.Landau507TripleR1to299.Rows129
import Conjectures.EmberEdisonNumberTheory.Landau507TripleR1to299.Rows137
import Conjectures.EmberEdisonNumberTheory.Landau507TripleR1to299.Rows145
import Conjectures.EmberEdisonNumberTheory.Landau507TripleR1to299.Rows153
import Conjectures.EmberEdisonNumberTheory.Landau507TripleR1to299.Rows161
import Conjectures.EmberEdisonNumberTheory.Landau507TripleR1to299.Rows169
import Conjectures.EmberEdisonNumberTheory.Landau507TripleR1to299.Rows177
import Conjectures.EmberEdisonNumberTheory.Landau507TripleR1to299.Rows185
import Conjectures.EmberEdisonNumberTheory.Landau507TripleR1to299.Rows193
import Conjectures.EmberEdisonNumberTheory.Landau507TripleR1to299.Rows201
import Conjectures.EmberEdisonNumberTheory.Landau507TripleR1to299.Rows209
import Conjectures.EmberEdisonNumberTheory.Landau507TripleR1to299.Rows217
import Conjectures.EmberEdisonNumberTheory.Landau507TripleR1to299.Rows225
import Conjectures.EmberEdisonNumberTheory.Landau507TripleR1to299.Rows233
import Conjectures.EmberEdisonNumberTheory.Landau507TripleR1to299.Rows241
import Conjectures.EmberEdisonNumberTheory.Landau507TripleR1to299.Rows249
import Conjectures.EmberEdisonNumberTheory.Landau507TripleR1to299.Rows257
import Conjectures.EmberEdisonNumberTheory.Landau507TripleR1to299.Rows265
import Conjectures.EmberEdisonNumberTheory.Landau507TripleR1to299.Rows273
import Conjectures.EmberEdisonNumberTheory.Landau507TripleR1to299.Rows281
import Conjectures.EmberEdisonNumberTheory.Landau507TripleR1to299.Rows289
import Conjectures.EmberEdisonNumberTheory.Landau507TripleR1to299.Rows297

/-
SPDX-License-Identifier: Apache-2.0
Goldbach entry for the mathematics of CGandGameEngineLearner.
https://github.com/CGandGameEngineLearner/landau-fourth-problem-1.323/blob/42cd8945093d9c82379dc9193b2e5fb6c8758c78/lean/Landau/HarmanRecursiveCertificate.lean
-/

theorem Conjectures.EmberEdisonNumberTheory.Landau507TripleR1to299 : ((Landau.weightedTripleChunkShared 1200 300 507 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 507 - 3) (72 * 1200 * 300)) 0 8 = 52203372) ∧
  (Landau.weightedTripleChunkShared 1200 300 507 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 507 - 3) (72 * 1200 * 300)) 8 8 = 352518763) ∧
  (Landau.weightedTripleChunkShared 1200 300 507 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 507 - 3) (72 * 1200 * 300)) 16 8 = 956627751) ∧
  (Landau.weightedTripleChunkShared 1200 300 507 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 507 - 3) (72 * 1200 * 300)) 24 8 = 1771950887) ∧
  (Landau.weightedTripleChunkShared 1200 300 507 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 507 - 3) (72 * 1200 * 300)) 32 8 = 2726407050) ∧
  (Landau.weightedTripleChunkShared 1200 300 507 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 507 - 3) (72 * 1200 * 300)) 40 8 = 3793574041) ∧
  (Landau.weightedTripleChunkShared 1200 300 507 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 507 - 3) (72 * 1200 * 300)) 48 8 = 4946686472) ∧
  (Landau.weightedTripleChunkShared 1200 300 507 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 507 - 3) (72 * 1200 * 300)) 56 8 = 6160949926) ∧
  (Landau.weightedTripleChunkShared 1200 300 507 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 507 - 3) (72 * 1200 * 300)) 64 8 = 7416409719) ∧
  (Landau.weightedTripleChunkShared 1200 300 507 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 507 - 3) (72 * 1200 * 300)) 72 8 = 8697013675) ∧
  (Landau.weightedTripleChunkShared 1200 300 507 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 507 - 3) (72 * 1200 * 300)) 80 8 = 9989309714) ∧
  (Landau.weightedTripleChunkShared 1200 300 507 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 507 - 3) (72 * 1200 * 300)) 88 8 = 11226136194) ∧
  (Landau.weightedTripleChunkShared 1200 300 507 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 507 - 3) (72 * 1200 * 300)) 96 8 = 12301159018) ∧
  (Landau.weightedTripleChunkShared 1200 300 507 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 507 - 3) (72 * 1200 * 300)) 104 8 = 13204061493) ∧
  (Landau.weightedTripleChunkShared 1200 300 507 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 507 - 3) (72 * 1200 * 300)) 112 8 = 13932869162) ∧
  (Landau.weightedTripleChunkShared 1200 300 507 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 507 - 3) (72 * 1200 * 300)) 120 8 = 14482518884) ∧
  (Landau.weightedTripleChunkShared 1200 300 507 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 507 - 3) (72 * 1200 * 300)) 128 8 = 15221198154) ∧
  (Landau.weightedTripleChunkShared 1200 300 507 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 507 - 3) (72 * 1200 * 300)) 136 8 = 16740214474) ∧
  (Landau.weightedTripleChunkShared 1200 300 507 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 507 - 3) (72 * 1200 * 300)) 144 8 = 18225330668) ∧
  (Landau.weightedTripleChunkShared 1200 300 507 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 507 - 3) (72 * 1200 * 300)) 152 8 = 19637588910) ∧
  (Landau.weightedTripleChunkShared 1200 300 507 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 507 - 3) (72 * 1200 * 300)) 160 8 = 20980108946) ∧
  (Landau.weightedTripleChunkShared 1200 300 507 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 507 - 3) (72 * 1200 * 300)) 168 8 = 22256008517) ∧
  (Landau.weightedTripleChunkShared 1200 300 507 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 507 - 3) (72 * 1200 * 300)) 176 8 = 23468839936) ∧
  (Landau.weightedTripleChunkShared 1200 300 507 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 507 - 3) (72 * 1200 * 300)) 184 8 = 24621684655) ∧
  (Landau.weightedTripleChunkShared 1200 300 507 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 507 - 3) (72 * 1200 * 300)) 192 8 = 25717833439) ∧
  (Landau.weightedTripleChunkShared 1200 300 507 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 507 - 3) (72 * 1200 * 300)) 200 8 = 26760303439) ∧
  (Landau.weightedTripleChunkShared 1200 300 507 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 507 - 3) (72 * 1200 * 300)) 208 8 = 27752132192) ∧
  (Landau.weightedTripleChunkShared 1200 300 507 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 507 - 3) (72 * 1200 * 300)) 216 8 = 28696056178) ∧
  (Landau.weightedTripleChunkShared 1200 300 507 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 507 - 3) (72 * 1200 * 300)) 224 8 = 29594760686) ∧
  (Landau.weightedTripleChunkShared 1200 300 507 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 507 - 3) (72 * 1200 * 300)) 232 8 = 30450592393) ∧
  (Landau.weightedTripleChunkShared 1200 300 507 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 507 - 3) (72 * 1200 * 300)) 240 8 = 31227769167) ∧
  (Landau.weightedTripleChunkShared 1200 300 507 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 507 - 3) (72 * 1200 * 300)) 248 8 = 31931322339) ∧
  (Landau.weightedTripleChunkShared 1200 300 507 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 507 - 3) (72 * 1200 * 300)) 256 8 = 32674068867) ∧
  (Landau.weightedTripleChunkShared 1200 300 507 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 507 - 3) (72 * 1200 * 300)) 264 8 = 33294960433) ∧
  (Landau.weightedTripleChunkShared 1200 300 507 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 507 - 3) (72 * 1200 * 300)) 272 8 = 33843164281) ∧
  (Landau.weightedTripleChunkShared 1200 300 507 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 507 - 3) (72 * 1200 * 300)) 280 8 = 34337084703) ∧
  (Landau.weightedTripleChunkShared 1200 300 507 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 507 - 3) (72 * 1200 * 300)) 288 8 = 34779612934) ∧
  (Landau.weightedTripleChunkShared 1200 300 507 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 507 - 3) (72 * 1200 * 300)) 296 3 = 13146417229)) := by
  exact ⟨Conjectures.EmberEdisonNumberTheory.Landau507TripleR1to299.Rows1.replay, Conjectures.EmberEdisonNumberTheory.Landau507TripleR1to299.Rows9.replay, Conjectures.EmberEdisonNumberTheory.Landau507TripleR1to299.Rows17.replay, Conjectures.EmberEdisonNumberTheory.Landau507TripleR1to299.Rows25.replay, Conjectures.EmberEdisonNumberTheory.Landau507TripleR1to299.Rows33.replay, Conjectures.EmberEdisonNumberTheory.Landau507TripleR1to299.Rows41.replay, Conjectures.EmberEdisonNumberTheory.Landau507TripleR1to299.Rows49.replay, Conjectures.EmberEdisonNumberTheory.Landau507TripleR1to299.Rows57.replay, Conjectures.EmberEdisonNumberTheory.Landau507TripleR1to299.Rows65.replay, Conjectures.EmberEdisonNumberTheory.Landau507TripleR1to299.Rows73.replay, Conjectures.EmberEdisonNumberTheory.Landau507TripleR1to299.Rows81.replay, Conjectures.EmberEdisonNumberTheory.Landau507TripleR1to299.Rows89.replay, Conjectures.EmberEdisonNumberTheory.Landau507TripleR1to299.Rows97.replay, Conjectures.EmberEdisonNumberTheory.Landau507TripleR1to299.Rows105.replay, Conjectures.EmberEdisonNumberTheory.Landau507TripleR1to299.Rows113.replay, Conjectures.EmberEdisonNumberTheory.Landau507TripleR1to299.Rows121.replay, Conjectures.EmberEdisonNumberTheory.Landau507TripleR1to299.Rows129.replay, Conjectures.EmberEdisonNumberTheory.Landau507TripleR1to299.Rows137.replay, Conjectures.EmberEdisonNumberTheory.Landau507TripleR1to299.Rows145.replay, Conjectures.EmberEdisonNumberTheory.Landau507TripleR1to299.Rows153.replay, Conjectures.EmberEdisonNumberTheory.Landau507TripleR1to299.Rows161.replay, Conjectures.EmberEdisonNumberTheory.Landau507TripleR1to299.Rows169.replay, Conjectures.EmberEdisonNumberTheory.Landau507TripleR1to299.Rows177.replay, Conjectures.EmberEdisonNumberTheory.Landau507TripleR1to299.Rows185.replay, Conjectures.EmberEdisonNumberTheory.Landau507TripleR1to299.Rows193.replay, Conjectures.EmberEdisonNumberTheory.Landau507TripleR1to299.Rows201.replay, Conjectures.EmberEdisonNumberTheory.Landau507TripleR1to299.Rows209.replay, Conjectures.EmberEdisonNumberTheory.Landau507TripleR1to299.Rows217.replay, Conjectures.EmberEdisonNumberTheory.Landau507TripleR1to299.Rows225.replay, Conjectures.EmberEdisonNumberTheory.Landau507TripleR1to299.Rows233.replay, Conjectures.EmberEdisonNumberTheory.Landau507TripleR1to299.Rows241.replay, Conjectures.EmberEdisonNumberTheory.Landau507TripleR1to299.Rows249.replay, Conjectures.EmberEdisonNumberTheory.Landau507TripleR1to299.Rows257.replay, Conjectures.EmberEdisonNumberTheory.Landau507TripleR1to299.Rows265.replay, Conjectures.EmberEdisonNumberTheory.Landau507TripleR1to299.Rows273.replay, Conjectures.EmberEdisonNumberTheory.Landau507TripleR1to299.Rows281.replay, Conjectures.EmberEdisonNumberTheory.Landau507TripleR1to299.Rows289.replay, Conjectures.EmberEdisonNumberTheory.Landau507TripleR1to299.Rows297.replay⟩
