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
    Landau.weightedTripleChunkCompact 1200 300 454 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 454 - 3) (72 * 1200 * 300)) 288 8 = 26644976530 := by
  decide +kernel

theorem Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCellData454.Original.Landau454TripleR233to299.Rows289.replay :
    Landau.weightedTripleChunkShared 1200 300 454 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 454 - 3) (72 * 1200 * 300)) 288 8 = 26644976530 := by
  exact (Landau.weightedTripleChunkCompact_eq_shared 1200 300 454 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 454 - 3) (72 * 1200 * 300)) 288 8).symm.trans rowSum1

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
    Landau.weightedTripleChunkCompact 1200 300 454 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 454 - 3) (72 * 1200 * 300)) 296 3 = 10074976480 := by
  decide +kernel

theorem Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCellData454.Original.Landau454TripleR233to299.Rows297.replay :
    Landau.weightedTripleChunkShared 1200 300 454 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 454 - 3) (72 * 1200 * 300)) 296 3 = 10074976480 := by
  exact (Landau.weightedTripleChunkCompact_eq_shared 1200 300 454 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 454 - 3) (72 * 1200 * 300)) 296 3).symm.trans rowSum2

end
