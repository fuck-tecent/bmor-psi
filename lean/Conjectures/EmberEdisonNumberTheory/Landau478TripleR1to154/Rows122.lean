import Conjectures.EmberEdisonNumberTheory.Landau601TripleR253to264.SortedChunk

/-
SPDX-License-Identifier: Apache-2.0
Kernel check using the equal evaluator with merged sorted endpoints.
https://github.com/CGandGameEngineLearner/landau-fourth-problem-1.323/blob/42cd8945093d9c82379dc9193b2e5fb6c8758c78/lean/Landau/HarmanRecursiveCertificate.lean
-/

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private theorem rowSum :
    Landau.weightedTripleChunkSortedSweep 1200 300 478 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 478 - 3) (72 * 1200 * 300)) 121 11 = 17064183144 := by
  decide +kernel

theorem Conjectures.EmberEdisonNumberTheory.Landau478TripleR1to154.Rows122.replay :
    Landau.weightedTripleChunkShared 1200 300 478 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 478 - 3) (72 * 1200 * 300)) 121 11 = 17064183144 := by
  exact (Landau.weightedTripleChunkSortedSweep_eq_shared 1200 300 478 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 478 - 3) (72 * 1200 * 300)) 121 11).symm.trans rowSum
