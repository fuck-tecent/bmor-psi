import Conjectures.EmberEdisonNumberTheory.Landau601TripleR253to264.SortedChunk

/-
SPDX-License-Identifier: Apache-2.0
Independent kernel replay of one consecutive three-prime range.
https://github.com/CGandGameEngineLearner/landau-fourth-problem-1.323/blob/42cd8945093d9c82379dc9193b2e5fb6c8758c78/lean/Landau/HarmanRecursiveCertificate.lean
-/

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private theorem value :
    Landau.weightedTripleChunkSortedSweep 1200 300 601 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 601 - 3) (72 * 1200 * 300)) 252 12 = 78227383310 := by
  decide +kernel

theorem Conjectures.EmberEdisonNumberTheory.Landau601TripleR253to264.Rows253.replay : Landau.weightedTripleChunkShared 1200 300 601 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 601 - 3) (72 * 1200 * 300)) 252 12 = 78227383310 := by
  exact (Landau.weightedTripleChunkSortedSweep_eq_shared 1200 300 601 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 601 - 3) (72 * 1200 * 300)) 252 12).symm.trans value
