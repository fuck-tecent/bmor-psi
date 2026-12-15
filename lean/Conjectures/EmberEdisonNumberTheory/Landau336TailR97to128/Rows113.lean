import Conjectures.EmberEdisonNumberTheory.LandauRecursiveFastTail.FastTail

/-
SPDX-License-Identifier: Apache-2.0
Kernel check of one consecutive row range of the canonical grid.
https://github.com/CGandGameEngineLearner/landau-fourth-problem-1.323/blob/42cd8945093d9c82379dc9193b2e5fb6c8758c78/lean/Landau/HarmanRecursiveCertificate.lean
-/

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem Conjectures.EmberEdisonNumberTheory.Landau336TailR97to128.Rows113.replay :
    Landau.recursiveTailChunkFast (Landau.recursiveAlphaBounds 336 1200) 160 112 8 = 2445544108 := by
  decide +kernel
