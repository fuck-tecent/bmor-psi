import Mathlib
import Conjectures.EmberEdisonNumberTheory.LandauRecursiveSharedThresholdTriple.SharedTriple
import Conjectures.EmberEdisonNumberTheory.Landau505TripleR1to299.Rows1
import Conjectures.EmberEdisonNumberTheory.Landau505TripleR1to299.Rows9
import Conjectures.EmberEdisonNumberTheory.Landau505TripleR1to299.Rows17
import Conjectures.EmberEdisonNumberTheory.Landau505TripleR1to299.Rows25
import Conjectures.EmberEdisonNumberTheory.Landau505TripleR1to299.Rows33
import Conjectures.EmberEdisonNumberTheory.Landau505TripleR1to299.Rows41
import Conjectures.EmberEdisonNumberTheory.Landau505TripleR1to299.Rows49
import Conjectures.EmberEdisonNumberTheory.Landau505TripleR1to299.Rows57
import Conjectures.EmberEdisonNumberTheory.Landau505TripleR1to299.Rows65
import Conjectures.EmberEdisonNumberTheory.Landau505TripleR1to299.Rows73
import Conjectures.EmberEdisonNumberTheory.Landau505TripleR1to299.Rows81
import Conjectures.EmberEdisonNumberTheory.Landau505TripleR1to299.Rows89
import Conjectures.EmberEdisonNumberTheory.Landau505TripleR1to299.Rows97
import Conjectures.EmberEdisonNumberTheory.Landau505TripleR1to299.Rows105
import Conjectures.EmberEdisonNumberTheory.Landau505TripleR1to299.Rows113
import Conjectures.EmberEdisonNumberTheory.Landau505TripleR1to299.Rows121
import Conjectures.EmberEdisonNumberTheory.Landau505TripleR1to299.Rows129
import Conjectures.EmberEdisonNumberTheory.Landau505TripleR1to299.Rows137
import Conjectures.EmberEdisonNumberTheory.Landau505TripleR1to299.Rows145
import Conjectures.EmberEdisonNumberTheory.Landau505TripleR1to299.Rows153
import Conjectures.EmberEdisonNumberTheory.Landau505TripleR1to299.Rows161
import Conjectures.EmberEdisonNumberTheory.Landau505TripleR1to299.Rows169
import Conjectures.EmberEdisonNumberTheory.Landau505TripleR1to299.Rows177
import Conjectures.EmberEdisonNumberTheory.Landau505TripleR1to299.Rows185
import Conjectures.EmberEdisonNumberTheory.Landau505TripleR1to299.Rows193
import Conjectures.EmberEdisonNumberTheory.Landau505TripleR1to299.Rows201
import Conjectures.EmberEdisonNumberTheory.Landau505TripleR1to299.Rows209
import Conjectures.EmberEdisonNumberTheory.Landau505TripleR1to299.Rows217
import Conjectures.EmberEdisonNumberTheory.Landau505TripleR1to299.Rows225
import Conjectures.EmberEdisonNumberTheory.Landau505TripleR1to299.Rows233
import Conjectures.EmberEdisonNumberTheory.Landau505TripleR1to299.Rows241
import Conjectures.EmberEdisonNumberTheory.Landau505TripleR1to299.Rows249
import Conjectures.EmberEdisonNumberTheory.Landau505TripleR1to299.Rows257
import Conjectures.EmberEdisonNumberTheory.Landau505TripleR1to299.Rows265
import Conjectures.EmberEdisonNumberTheory.Landau505TripleR1to299.Rows273
import Conjectures.EmberEdisonNumberTheory.Landau505TripleR1to299.Rows281
import Conjectures.EmberEdisonNumberTheory.Landau505TripleR1to299.Rows289
import Conjectures.EmberEdisonNumberTheory.Landau505TripleR1to299.Rows297

/-
SPDX-License-Identifier: Apache-2.0
Goldbach entry for the mathematics of CGandGameEngineLearner.
https://github.com/CGandGameEngineLearner/landau-fourth-problem-1.323/blob/42cd8945093d9c82379dc9193b2e5fb6c8758c78/lean/Landau/HarmanRecursiveCertificate.lean
-/

theorem Conjectures.EmberEdisonNumberTheory.Landau505TripleR1to299 : ((Landau.weightedTripleChunkShared 1200 300 505 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 505 - 3) (72 * 1200 * 300)) 0 8 = 51409600) ∧
  (Landau.weightedTripleChunkShared 1200 300 505 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 505 - 3) (72 * 1200 * 300)) 8 8 = 350818204) ∧
  (Landau.weightedTripleChunkShared 1200 300 505 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 505 - 3) (72 * 1200 * 300)) 16 8 = 950328146) ∧
  (Landau.weightedTripleChunkShared 1200 300 505 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 505 - 3) (72 * 1200 * 300)) 24 8 = 1748955886) ∧
  (Landau.weightedTripleChunkShared 1200 300 505 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 505 - 3) (72 * 1200 * 300)) 32 8 = 2687931740) ∧
  (Landau.weightedTripleChunkShared 1200 300 505 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 505 - 3) (72 * 1200 * 300)) 40 8 = 3740983483) ∧
  (Landau.weightedTripleChunkShared 1200 300 505 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 505 - 3) (72 * 1200 * 300)) 48 8 = 4879278385) ∧
  (Landau.weightedTripleChunkShared 1200 300 505 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 505 - 3) (72 * 1200 * 300)) 56 8 = 6078375777) ∧
  (Landau.weightedTripleChunkShared 1200 300 505 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 505 - 3) (72 * 1200 * 300)) 64 8 = 7318587572) ∧
  (Landau.weightedTripleChunkShared 1200 300 505 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 505 - 3) (72 * 1200 * 300)) 72 8 = 8584061058) ∧
  (Landau.weightedTripleChunkShared 1200 300 505 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 505 - 3) (72 * 1200 * 300)) 80 8 = 9861019939) ∧
  (Landau.weightedTripleChunkShared 1200 300 505 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 505 - 3) (72 * 1200 * 300)) 88 8 = 11075755348) ∧
  (Landau.weightedTripleChunkShared 1200 300 505 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 505 - 3) (72 * 1200 * 300)) 96 8 = 12127679358) ∧
  (Landau.weightedTripleChunkShared 1200 300 505 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 505 - 3) (72 * 1200 * 300)) 104 8 = 13008788335) ∧
  (Landau.weightedTripleChunkShared 1200 300 505 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 505 - 3) (72 * 1200 * 300)) 112 8 = 13716886237) ∧
  (Landau.weightedTripleChunkShared 1200 300 505 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 505 - 3) (72 * 1200 * 300)) 120 8 = 14246747333) ∧
  (Landau.weightedTripleChunkShared 1200 300 505 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 505 - 3) (72 * 1200 * 300)) 128 8 = 15094878339) ∧
  (Landau.weightedTripleChunkShared 1200 300 505 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 505 - 3) (72 * 1200 * 300)) 136 8 = 16620379059) ∧
  (Landau.weightedTripleChunkShared 1200 300 505 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 505 - 3) (72 * 1200 * 300)) 144 8 = 18082762329) ∧
  (Landau.weightedTripleChunkShared 1200 300 505 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 505 - 3) (72 * 1200 * 300)) 152 8 = 19473900659) ∧
  (Landau.weightedTripleChunkShared 1200 300 505 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 505 - 3) (72 * 1200 * 300)) 160 8 = 20796865718) ∧
  (Landau.weightedTripleChunkShared 1200 300 505 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 505 - 3) (72 * 1200 * 300)) 168 8 = 22054657457) ∧
  (Landau.weightedTripleChunkShared 1200 300 505 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 505 - 3) (72 * 1200 * 300)) 176 8 = 23250737103) ∧
  (Landau.weightedTripleChunkShared 1200 300 505 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 505 - 3) (72 * 1200 * 300)) 184 8 = 24388103637) ∧
  (Landau.weightedTripleChunkShared 1200 300 505 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 505 - 3) (72 * 1200 * 300)) 192 8 = 25469986214) ∧
  (Landau.weightedTripleChunkShared 1200 300 505 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 505 - 3) (72 * 1200 * 300)) 200 8 = 26499284558) ∧
  (Landau.weightedTripleChunkShared 1200 300 505 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 505 - 3) (72 * 1200 * 300)) 208 8 = 27478952292) ∧
  (Landau.weightedTripleChunkShared 1200 300 505 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 505 - 3) (72 * 1200 * 300)) 216 8 = 28411637307) ∧
  (Landau.weightedTripleChunkShared 1200 300 505 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 505 - 3) (72 * 1200 * 300)) 224 8 = 29299952397) ∧
  (Landau.weightedTripleChunkShared 1200 300 505 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 505 - 3) (72 * 1200 * 300)) 232 8 = 30146123810) ∧
  (Landau.weightedTripleChunkShared 1200 300 505 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 505 - 3) (72 * 1200 * 300)) 240 8 = 30917769014) ∧
  (Landau.weightedTripleChunkShared 1200 300 505 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 505 - 3) (72 * 1200 * 300)) 248 8 = 31624840587) ∧
  (Landau.weightedTripleChunkShared 1200 300 505 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 505 - 3) (72 * 1200 * 300)) 256 8 = 32351660423) ∧
  (Landau.weightedTripleChunkShared 1200 300 505 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 505 - 3) (72 * 1200 * 300)) 264 8 = 32957717086) ∧
  (Landau.weightedTripleChunkShared 1200 300 505 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 505 - 3) (72 * 1200 * 300)) 272 8 = 33501476643) ∧
  (Landau.weightedTripleChunkShared 1200 300 505 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 505 - 3) (72 * 1200 * 300)) 280 8 = 33991416264) ∧
  (Landau.weightedTripleChunkShared 1200 300 505 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 505 - 3) (72 * 1200 * 300)) 288 8 = 34430394450) ∧
  (Landau.weightedTripleChunkShared 1200 300 505 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 505 - 3) (72 * 1200 * 300)) 296 3 = 13014627774)) := by
  exact ⟨Conjectures.EmberEdisonNumberTheory.Landau505TripleR1to299.Rows1.replay, Conjectures.EmberEdisonNumberTheory.Landau505TripleR1to299.Rows9.replay, Conjectures.EmberEdisonNumberTheory.Landau505TripleR1to299.Rows17.replay, Conjectures.EmberEdisonNumberTheory.Landau505TripleR1to299.Rows25.replay, Conjectures.EmberEdisonNumberTheory.Landau505TripleR1to299.Rows33.replay, Conjectures.EmberEdisonNumberTheory.Landau505TripleR1to299.Rows41.replay, Conjectures.EmberEdisonNumberTheory.Landau505TripleR1to299.Rows49.replay, Conjectures.EmberEdisonNumberTheory.Landau505TripleR1to299.Rows57.replay, Conjectures.EmberEdisonNumberTheory.Landau505TripleR1to299.Rows65.replay, Conjectures.EmberEdisonNumberTheory.Landau505TripleR1to299.Rows73.replay, Conjectures.EmberEdisonNumberTheory.Landau505TripleR1to299.Rows81.replay, Conjectures.EmberEdisonNumberTheory.Landau505TripleR1to299.Rows89.replay, Conjectures.EmberEdisonNumberTheory.Landau505TripleR1to299.Rows97.replay, Conjectures.EmberEdisonNumberTheory.Landau505TripleR1to299.Rows105.replay, Conjectures.EmberEdisonNumberTheory.Landau505TripleR1to299.Rows113.replay, Conjectures.EmberEdisonNumberTheory.Landau505TripleR1to299.Rows121.replay, Conjectures.EmberEdisonNumberTheory.Landau505TripleR1to299.Rows129.replay, Conjectures.EmberEdisonNumberTheory.Landau505TripleR1to299.Rows137.replay, Conjectures.EmberEdisonNumberTheory.Landau505TripleR1to299.Rows145.replay, Conjectures.EmberEdisonNumberTheory.Landau505TripleR1to299.Rows153.replay, Conjectures.EmberEdisonNumberTheory.Landau505TripleR1to299.Rows161.replay, Conjectures.EmberEdisonNumberTheory.Landau505TripleR1to299.Rows169.replay, Conjectures.EmberEdisonNumberTheory.Landau505TripleR1to299.Rows177.replay, Conjectures.EmberEdisonNumberTheory.Landau505TripleR1to299.Rows185.replay, Conjectures.EmberEdisonNumberTheory.Landau505TripleR1to299.Rows193.replay, Conjectures.EmberEdisonNumberTheory.Landau505TripleR1to299.Rows201.replay, Conjectures.EmberEdisonNumberTheory.Landau505TripleR1to299.Rows209.replay, Conjectures.EmberEdisonNumberTheory.Landau505TripleR1to299.Rows217.replay, Conjectures.EmberEdisonNumberTheory.Landau505TripleR1to299.Rows225.replay, Conjectures.EmberEdisonNumberTheory.Landau505TripleR1to299.Rows233.replay, Conjectures.EmberEdisonNumberTheory.Landau505TripleR1to299.Rows241.replay, Conjectures.EmberEdisonNumberTheory.Landau505TripleR1to299.Rows249.replay, Conjectures.EmberEdisonNumberTheory.Landau505TripleR1to299.Rows257.replay, Conjectures.EmberEdisonNumberTheory.Landau505TripleR1to299.Rows265.replay, Conjectures.EmberEdisonNumberTheory.Landau505TripleR1to299.Rows273.replay, Conjectures.EmberEdisonNumberTheory.Landau505TripleR1to299.Rows281.replay, Conjectures.EmberEdisonNumberTheory.Landau505TripleR1to299.Rows289.replay, Conjectures.EmberEdisonNumberTheory.Landau505TripleR1to299.Rows297.replay⟩
