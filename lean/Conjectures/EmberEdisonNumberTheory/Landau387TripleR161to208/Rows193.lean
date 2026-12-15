import Conjectures.EmberEdisonNumberTheory.LandauRecursiveSharedThresholdTriple.SharedTriple

/-
SPDX-License-Identifier: Apache-2.0
Kernel check of one consecutive row range of the canonical grid.
https://github.com/CGandGameEngineLearner/landau-fourth-problem-1.323/blob/42cd8945093d9c82379dc9193b2e5fb6c8758c78/lean/Landau/HarmanRecursiveCertificate.lean
-/

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem Conjectures.EmberEdisonNumberTheory.Landau387TripleR161to208.Rows193.replay :
    Landau.weightedTripleChunkShared 1200 300 387 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 387 - 3) (72 * 1200 * 300)) 192 8 = 13796909493 := by
  decide +kernel
