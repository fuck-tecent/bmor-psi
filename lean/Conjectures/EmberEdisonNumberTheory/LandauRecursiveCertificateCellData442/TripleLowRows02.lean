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
    Landau.weightedTripleChunkSortedSweep 1200 300 442 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 442 - 3) (72 * 1200 * 300)) 180 12 = 26167233995 := by
  decide +kernel

theorem Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCellData442.Original.Landau442TripleR145to228.Rows181.replay :
    Landau.weightedTripleChunkShared 1200 300 442 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 442 - 3) (72 * 1200 * 300)) 180 12 = 26167233995 := by
  exact (Landau.weightedTripleChunkSortedSweep_eq_shared 1200 300 442 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 442 - 3) (72 * 1200 * 300)) 180 12).symm.trans rowSum1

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
    Landau.weightedTripleChunkSortedSweep 1200 300 442 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 442 - 3) (72 * 1200 * 300)) 192 12 = 27901261333 := by
  decide +kernel

theorem Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCellData442.Original.Landau442TripleR145to228.Rows193.replay :
    Landau.weightedTripleChunkShared 1200 300 442 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 442 - 3) (72 * 1200 * 300)) 192 12 = 27901261333 := by
  exact (Landau.weightedTripleChunkSortedSweep_eq_shared 1200 300 442 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 442 - 3) (72 * 1200 * 300)) 192 12).symm.trans rowSum2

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
    Landau.weightedTripleChunkSortedSweep 1200 300 442 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 442 - 3) (72 * 1200 * 300)) 204 12 = 29529748317 := by
  decide +kernel

theorem Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCellData442.Original.Landau442TripleR145to228.Rows205.replay :
    Landau.weightedTripleChunkShared 1200 300 442 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 442 - 3) (72 * 1200 * 300)) 204 12 = 29529748317 := by
  exact (Landau.weightedTripleChunkSortedSweep_eq_shared 1200 300 442 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 442 - 3) (72 * 1200 * 300)) 204 12).symm.trans rowSum3

end
