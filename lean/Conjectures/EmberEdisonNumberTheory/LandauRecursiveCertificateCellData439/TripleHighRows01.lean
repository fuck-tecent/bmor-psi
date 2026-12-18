import Conjectures.EmberEdisonNumberTheory.Landau601TripleR253to264.SortedChunk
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
    Landau.weightedTripleChunkSortedSweep 1200 300 439 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 439 - 3) (72 * 1200 * 300)) 228 12 = 32041654941 := by
  decide +kernel

theorem Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCellData439.Original.Landau439TripleR229to299.Rows229.replay :
    Landau.weightedTripleChunkShared 1200 300 439 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 439 - 3) (72 * 1200 * 300)) 228 12 = 32041654941 := by
  exact (Landau.weightedTripleChunkSortedSweep_eq_shared 1200 300 439 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 439 - 3) (72 * 1200 * 300)) 228 12).symm.trans rowSum1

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
    Landau.weightedTripleChunkSortedSweep 1200 300 439 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 439 - 3) (72 * 1200 * 300)) 240 12 = 33376614180 := by
  decide +kernel

theorem Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCellData439.Original.Landau439TripleR229to299.Rows241.replay :
    Landau.weightedTripleChunkShared 1200 300 439 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 439 - 3) (72 * 1200 * 300)) 240 12 = 33376614180 := by
  exact (Landau.weightedTripleChunkSortedSweep_eq_shared 1200 300 439 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 439 - 3) (72 * 1200 * 300)) 240 12).symm.trans rowSum2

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
    Landau.weightedTripleChunkSortedSweep 1200 300 439 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 439 - 3) (72 * 1200 * 300)) 252 12 = 34547666756 := by
  decide +kernel

theorem Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCellData439.Original.Landau439TripleR229to299.Rows253.replay :
    Landau.weightedTripleChunkShared 1200 300 439 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 439 - 3) (72 * 1200 * 300)) 252 12 = 34547666756 := by
  exact (Landau.weightedTripleChunkSortedSweep_eq_shared 1200 300 439 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 439 - 3) (72 * 1200 * 300)) 252 12).symm.trans rowSum3

end
