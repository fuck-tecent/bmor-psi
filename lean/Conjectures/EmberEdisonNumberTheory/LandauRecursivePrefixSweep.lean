import Mathlib
import Conjectures.EmberEdisonNumberTheory.LandauRecursiveSharedThresholdTriple.SharedTriple
import Conjectures.EmberEdisonNumberTheory.LandauRecursivePrefixSweep.Replay

/-
SPDX-License-Identifier: Apache-2.0
Goldbach entry for the mathematics of CGandGameEngineLearner.
https://github.com/CGandGameEngineLearner/landau-fourth-problem-1.323/blob/42cd8945093d9c82379dc9193b2e5fb6c8758c78/lean/Landau/HarmanRecursiveCertificate.lean
-/

theorem Conjectures.EmberEdisonNumberTheory.LandauRecursivePrefixSweep : (Landau.weightedTripleChunkShared 1200 300 601 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 601 - 3) (72 * 1200 * 300)) 240 12 = 76345551443) := by
  exact (Landau.weightedTripleChunkSweep_eq_shared 1200 300 601 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 601 - 3) (72 * 1200 * 300)) 240 12).symm.trans Conjectures.EmberEdisonNumberTheory.LandauRecursivePrefixSweep.Replay.exact_value
