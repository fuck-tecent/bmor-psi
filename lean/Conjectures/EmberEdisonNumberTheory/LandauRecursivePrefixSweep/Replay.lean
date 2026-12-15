import Conjectures.EmberEdisonNumberTheory.LandauRecursivePrefixSweep.SweepChunk

/-
SPDX-License-Identifier: Apache-2.0
Kernel replay of the fixed-point three-prime computation.
https://github.com/CGandGameEngineLearner/landau-fourth-problem-1.323/blob/42cd8945093d9c82379dc9193b2e5fb6c8758c78/lean/Landau/HarmanRecursiveCertificate.lean
-/

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem Conjectures.EmberEdisonNumberTheory.LandauRecursivePrefixSweep.Replay.exact_value :
    Landau.weightedTripleChunkSweep 1200 300 601 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 601 - 3) (72 * 1200 * 300)) 240 12 = 76345551443 := by
  decide +kernel
