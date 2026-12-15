import Conjectures.EmberEdisonNumberTheory.Landau601TripleR253to264.SortedChunk

/-
SPDX-License-Identifier: Apache-2.0
Kernel check using the equal evaluator with merged sorted endpoints.
https://github.com/CGandGameEngineLearner/landau-fourth-problem-1.323/blob/42cd8945093d9c82379dc9193b2e5fb6c8758c78/lean/Landau/HarmanRecursiveCertificate.lean
-/

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private theorem rowSum :
    Landau.weightedTripleChunkSortedSweep 1200 300 450 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 450 - 3) (72 * 1200 * 300)) 192 12 = 29085904806 := by
  decide +kernel

theorem Conjectures.EmberEdisonNumberTheory.Landau450TripleR145to228.Rows193.replay :
    Landau.weightedTripleChunkShared 1200 300 450 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 450 - 3) (72 * 1200 * 300)) 192 12 = 29085904806 := by
  exact (Landau.weightedTripleChunkSortedSweep_eq_shared 1200 300 450 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 450 - 3) (72 * 1200 * 300)) 192 12).symm.trans rowSum
