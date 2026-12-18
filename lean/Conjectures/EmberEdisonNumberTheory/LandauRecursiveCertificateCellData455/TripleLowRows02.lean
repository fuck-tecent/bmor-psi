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
    Landau.weightedTripleChunkCompact 1200 300 455 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 455 - 3) (72 * 1200 * 300)) 36 12 = 3691908663 := by
  decide +kernel

theorem Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCellData455.Original.Landau455TripleR1to154.Rows37.replay :
    Landau.weightedTripleChunkShared 1200 300 455 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 455 - 3) (72 * 1200 * 300)) 36 12 = 3691908663 := by
  exact (Landau.weightedTripleChunkCompact_eq_shared 1200 300 455 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 455 - 3) (72 * 1200 * 300)) 36 12).symm.trans rowSum1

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
    Landau.weightedTripleChunkCompact 1200 300 455 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 455 - 3) (72 * 1200 * 300)) 48 12 = 5549349752 := by
  decide +kernel

theorem Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCellData455.Original.Landau455TripleR1to154.Rows49.replay :
    Landau.weightedTripleChunkShared 1200 300 455 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 455 - 3) (72 * 1200 * 300)) 48 12 = 5549349752 := by
  exact (Landau.weightedTripleChunkCompact_eq_shared 1200 300 455 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 455 - 3) (72 * 1200 * 300)) 48 12).symm.trans rowSum2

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
    Landau.weightedTripleChunkCompact 1200 300 455 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 455 - 3) (72 * 1200 * 300)) 60 12 = 7570172193 := by
  decide +kernel

theorem Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCellData455.Original.Landau455TripleR1to154.Rows61.replay :
    Landau.weightedTripleChunkShared 1200 300 455 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 455 - 3) (72 * 1200 * 300)) 60 12 = 7570172193 := by
  exact (Landau.weightedTripleChunkCompact_eq_shared 1200 300 455 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 455 - 3) (72 * 1200 * 300)) 60 12).symm.trans rowSum3

end
