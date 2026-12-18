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
    Landau.weightedTripleChunkCompact 1200 300 452 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 452 - 3) (72 * 1200 * 300)) 184 10 = 23364069103 := by
  decide +kernel

theorem Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCellData452.Original.Landau452TripleR155to232.Rows185.replay :
    Landau.weightedTripleChunkShared 1200 300 452 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 452 - 3) (72 * 1200 * 300)) 184 10 = 23364069103 := by
  exact (Landau.weightedTripleChunkCompact_eq_shared 1200 300 452 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 452 - 3) (72 * 1200 * 300)) 184 10).symm.trans rowSum1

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
    Landau.weightedTripleChunkCompact 1200 300 452 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 452 - 3) (72 * 1200 * 300)) 194 10 = 24618582794 := by
  decide +kernel

theorem Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCellData452.Original.Landau452TripleR155to232.Rows195.replay :
    Landau.weightedTripleChunkShared 1200 300 452 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 452 - 3) (72 * 1200 * 300)) 194 10 = 24618582794 := by
  exact (Landau.weightedTripleChunkCompact_eq_shared 1200 300 452 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 452 - 3) (72 * 1200 * 300)) 194 10).symm.trans rowSum2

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
    Landau.weightedTripleChunkCompact 1200 300 452 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 452 - 3) (72 * 1200 * 300)) 204 10 = 25808022099 := by
  decide +kernel

theorem Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCellData452.Original.Landau452TripleR155to232.Rows205.replay :
    Landau.weightedTripleChunkShared 1200 300 452 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 452 - 3) (72 * 1200 * 300)) 204 10 = 25808022099 := by
  exact (Landau.weightedTripleChunkCompact_eq_shared 1200 300 452 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 452 - 3) (72 * 1200 * 300)) 204 10).symm.trans rowSum3

end
