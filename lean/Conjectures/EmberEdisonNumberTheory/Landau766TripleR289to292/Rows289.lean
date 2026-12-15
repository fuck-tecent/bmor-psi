import Conjectures.EmberEdisonNumberTheory.LandauRecursiveClippedThresholds.ClippedThresholds

/-
SPDX-License-Identifier: Apache-2.0
Kernel replay using the equivalent clipped-threshold evaluator.
https://github.com/CGandGameEngineLearner/landau-fourth-problem-1.323/blob/42cd8945093d9c82379dc9193b2e5fb6c8758c78/lean/Landau/HarmanRecursiveCertificate.lean
-/

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private theorem accelerated :
    Landau.weightedTripleChunkPruned 1200 300 766 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 766 - 3) (72 * 1200 * 300)) 288 4 = 65974402487 := by
  decide +kernel

theorem Conjectures.EmberEdisonNumberTheory.Landau766TripleR289to292.Rows289.replay :
    Landau.weightedTripleChunkShared 1200 300 766 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 766 - 3) (72 * 1200 * 300)) 288 4 = 65974402487 := by
  exact (Landau.weightedTripleChunkPruned_eq_shared 1200 300 766 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 766 - 3) (72 * 1200 * 300)) 288 4).symm.trans accelerated
