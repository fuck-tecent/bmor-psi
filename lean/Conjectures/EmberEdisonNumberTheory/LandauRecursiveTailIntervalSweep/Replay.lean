import Conjectures.EmberEdisonNumberTheory.LandauRecursiveTailIntervalSweep.TailSweep

/-
SPDX-License-Identifier: Apache-2.0
Kernel replay of one recursive tail row range.
https://github.com/CGandGameEngineLearner/landau-fourth-problem-1.323/blob/42cd8945093d9c82379dc9193b2e5fb6c8758c78/lean/Landau/HarmanRecursiveCertificate.lean
-/

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem Conjectures.EmberEdisonNumberTheory.LandauRecursiveTailIntervalSweep.Replay.exact_value :
    Landau.recursiveTailChunkSweep (Landau.recursiveAlphaBounds 766 1200) 160 120 16 = 0 := by
  decide +kernel
