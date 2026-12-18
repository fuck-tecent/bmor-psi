import Conjectures.EmberEdisonNumberTheory.Landau601TripleR253to264.SortedChunk
import Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCell1.ChunkReduction
import Conjectures.EmberEdisonNumberTheory.LandauRecursiveFastTail.FastTail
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
private theorem rowSum :
    Landau.weightedTripleChunkSortedSweep 1200 300 441 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 441 - 3) (72 * 1200 * 300)) 108 12 = 13153534595 := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCellData441.Original.LandauCertCell441.RecheckedRows.Rows109.replay :
    Landau.weightedTripleChunkShared 1200 300 441 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 441 - 3) (72 * 1200 * 300)) 108 12 = 13153534595 := by
  exact (Landau.weightedTripleChunkSortedSweep_eq_shared 1200 300 441 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 441 - 3) (72 * 1200 * 300)) 108 12).symm.trans rowSum

end
