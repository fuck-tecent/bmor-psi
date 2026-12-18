import Conjectures.EmberEdisonNumberTheory.LandauRecursiveCompactEndpoints.CompactEndpoints
import Conjectures.EmberEdisonNumberTheory.LandauRecursiveSharedThresholdTriple.SharedTriple
import Mathlib

section

/-
SPDX-License-Identifier: Apache-2.0
Kernel check using the equal evaluator with merged sorted endpoints.
https://github.com/CGandGameEngineLearner/landau-fourth-problem-1.323/blob/42cd8945093d9c82379dc9193b2e5fb6c8758c78/lean/Landau/HarmanRecursiveCertificate.lean
-/

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private theorem rowSum1 :
    Landau.weightedTripleChunkCompact 1200 300 454 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 454 - 3) (72 * 1200 * 300)) 240 8 = 23862301406 := by
  decide +kernel

theorem Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCellData454.Original.Landau454TripleR233to299.Rows241.replay :
    Landau.weightedTripleChunkShared 1200 300 454 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 454 - 3) (72 * 1200 * 300)) 240 8 = 23862301406 := by
  exact (Landau.weightedTripleChunkCompact_eq_shared 1200 300 454 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 454 - 3) (72 * 1200 * 300)) 240 8).symm.trans rowSum1

end

section

/-
SPDX-License-Identifier: Apache-2.0
Kernel check using the equal evaluator with merged sorted endpoints.
https://github.com/CGandGameEngineLearner/landau-fourth-problem-1.323/blob/42cd8945093d9c82379dc9193b2e5fb6c8758c78/lean/Landau/HarmanRecursiveCertificate.lean
-/

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private theorem rowSum2 :
    Landau.weightedTripleChunkCompact 1200 300 454 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 454 - 3) (72 * 1200 * 300)) 248 8 = 24444370208 := by
  decide +kernel

theorem Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCellData454.Original.Landau454TripleR233to299.Rows249.replay :
    Landau.weightedTripleChunkShared 1200 300 454 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 454 - 3) (72 * 1200 * 300)) 248 8 = 24444370208 := by
  exact (Landau.weightedTripleChunkCompact_eq_shared 1200 300 454 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 454 - 3) (72 * 1200 * 300)) 248 8).symm.trans rowSum2

end

section

/-
SPDX-License-Identifier: Apache-2.0
Kernel check using the equal evaluator with merged sorted endpoints.
https://github.com/CGandGameEngineLearner/landau-fourth-problem-1.323/blob/42cd8945093d9c82379dc9193b2e5fb6c8758c78/lean/Landau/HarmanRecursiveCertificate.lean
-/

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private theorem rowSum3 :
    Landau.weightedTripleChunkCompact 1200 300 454 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 454 - 3) (72 * 1200 * 300)) 256 8 = 24975699749 := by
  decide +kernel

theorem Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCellData454.Original.Landau454TripleR233to299.Rows257.replay :
    Landau.weightedTripleChunkShared 1200 300 454 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 454 - 3) (72 * 1200 * 300)) 256 8 = 24975699749 := by
  exact (Landau.weightedTripleChunkCompact_eq_shared 1200 300 454 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 454 - 3) (72 * 1200 * 300)) 256 8).symm.trans rowSum3

end
