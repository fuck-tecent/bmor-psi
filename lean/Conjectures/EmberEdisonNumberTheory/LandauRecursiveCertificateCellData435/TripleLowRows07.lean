import Conjectures.EmberEdisonNumberTheory.LandauRecursiveSharedThresholdTriple.SharedTriple
import Mathlib

section

/-
SPDX-License-Identifier: Apache-2.0
Kernel check of one consecutive row range of the canonical grid.
https://github.com/CGandGameEngineLearner/landau-fourth-problem-1.323/blob/42cd8945093d9c82379dc9193b2e5fb6c8758c78/lean/Landau/HarmanRecursiveCertificate.lean
-/

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCellData435.Original.Landau435TripleR145to228.Rows217.replay :
    Landau.weightedTripleChunkShared 1200 300 435 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 435 - 3) (72 * 1200 * 300)) 216 12 = 29966117440 := by
  decide +kernel

end
