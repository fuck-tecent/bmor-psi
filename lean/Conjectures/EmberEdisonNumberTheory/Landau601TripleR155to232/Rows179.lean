import Conjectures.EmberEdisonNumberTheory.LandauRecursiveClippedThresholds.ClippedThresholds

/-
SPDX-License-Identifier: Apache-2.0
Kernel check using the equal evaluator with merged sorted endpoints.
https://github.com/CGandGameEngineLearner/landau-fourth-problem-1.323/blob/42cd8945093d9c82379dc9193b2e5fb6c8758c78/lean/Landau/HarmanRecursiveCertificate.lean
-/

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private theorem rowSum :
    Landau.weightedTripleChunkPruned 1200 300 601 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 601 - 3) (72 * 1200 * 300)) 178 8 = 38612418618 := by
  decide +kernel

theorem Conjectures.EmberEdisonNumberTheory.Landau601TripleR155to232.Rows179.replay :
    Landau.weightedTripleChunkShared 1200 300 601 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 601 - 3) (72 * 1200 * 300)) 178 8 = 38612418618 := by
  exact (Landau.weightedTripleChunkPruned_eq_shared 1200 300 601 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 601 - 3) (72 * 1200 * 300)) 178 8).symm.trans rowSum
