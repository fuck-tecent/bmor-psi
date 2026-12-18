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
    Landau.weightedTripleChunkCompact 1200 300 453 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 453 - 3) (72 * 1200 * 300)) 240 8 = 23741426624 := by
  decide +kernel

theorem Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCellData453.Original.Landau453TripleR233to299.Rows241.replay :
    Landau.weightedTripleChunkShared 1200 300 453 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 453 - 3) (72 * 1200 * 300)) 240 8 = 23741426624 := by
  exact (Landau.weightedTripleChunkCompact_eq_shared 1200 300 453 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 453 - 3) (72 * 1200 * 300)) 240 8).symm.trans rowSum1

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
    Landau.weightedTripleChunkCompact 1200 300 453 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 453 - 3) (72 * 1200 * 300)) 248 8 = 24320914970 := by
  decide +kernel

theorem Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCellData453.Original.Landau453TripleR233to299.Rows249.replay :
    Landau.weightedTripleChunkShared 1200 300 453 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 453 - 3) (72 * 1200 * 300)) 248 8 = 24320914970 := by
  exact (Landau.weightedTripleChunkCompact_eq_shared 1200 300 453 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 453 - 3) (72 * 1200 * 300)) 248 8).symm.trans rowSum2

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
    Landau.weightedTripleChunkCompact 1200 300 453 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 453 - 3) (72 * 1200 * 300)) 256 8 = 24849895322 := by
  decide +kernel

theorem Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCellData453.Original.Landau453TripleR233to299.Rows257.replay :
    Landau.weightedTripleChunkShared 1200 300 453 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 453 - 3) (72 * 1200 * 300)) 256 8 = 24849895322 := by
  exact (Landau.weightedTripleChunkCompact_eq_shared 1200 300 453 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 453 - 3) (72 * 1200 * 300)) 256 8).symm.trans rowSum3

end
