import Conjectures.EmberEdisonNumberTheory.LandauRecursiveCompactEndpoints.CompactEndpoints

/-
SPDX-License-Identifier: Apache-2.0
Kernel check using the equal evaluator with merged sorted endpoints.
https://github.com/CGandGameEngineLearner/landau-fourth-problem-1.323/blob/42cd8945093d9c82379dc9193b2e5fb6c8758c78/lean/Landau/HarmanRecursiveCertificate.lean
-/

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private theorem rowSum :
    Landau.weightedTripleChunkCompact 1200 300 463 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 463 - 3) (72 * 1200 * 300)) 288 11 = 38414589780 := by
  decide +kernel

theorem Conjectures.EmberEdisonNumberTheory.Landau463TripleR229to299.Rows289.replay :
    Landau.weightedTripleChunkShared 1200 300 463 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 463 - 3) (72 * 1200 * 300)) 288 11 = 38414589780 := by
  exact (Landau.weightedTripleChunkCompact_eq_shared 1200 300 463 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 463 - 3) (72 * 1200 * 300)) 288 11).symm.trans rowSum
