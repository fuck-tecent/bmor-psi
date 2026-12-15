import Mathlib
import Conjectures.EmberEdisonNumberTheory.LandauRecursiveSharedThresholdTriple.SharedTriple
import Conjectures.EmberEdisonNumberTheory.Landau368TripleR1to48.Rows1
import Conjectures.EmberEdisonNumberTheory.Landau368TripleR1to48.Rows17
import Conjectures.EmberEdisonNumberTheory.Landau368TripleR1to48.Rows33

/-
SPDX-License-Identifier: Apache-2.0
Goldbach entry for the mathematics of CGandGameEngineLearner.
https://github.com/CGandGameEngineLearner/landau-fourth-problem-1.323/blob/42cd8945093d9c82379dc9193b2e5fb6c8758c78/lean/Landau/HarmanRecursiveCertificate.lean
-/

theorem Conjectures.EmberEdisonNumberTheory.Landau368TripleR1to48 : ((Landau.weightedTripleChunkShared 1200 300 368 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 368 - 3) (72 * 1200 * 300)) 0 16 = 164611065) ∧
  (Landau.weightedTripleChunkShared 1200 300 368 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 368 - 3) (72 * 1200 * 300)) 16 16 = 1046391775) ∧
  (Landau.weightedTripleChunkShared 1200 300 368 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 368 - 3) (72 * 1200 * 300)) 32 16 = 2551977958)) := by
  exact ⟨Conjectures.EmberEdisonNumberTheory.Landau368TripleR1to48.Rows1.replay, Conjectures.EmberEdisonNumberTheory.Landau368TripleR1to48.Rows17.replay, Conjectures.EmberEdisonNumberTheory.Landau368TripleR1to48.Rows33.replay⟩
