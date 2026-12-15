import Mathlib
import Conjectures.EmberEdisonNumberTheory.LandauRecursiveSharedThresholdTriple.SharedTriple
import Conjectures.EmberEdisonNumberTheory.Landau368TripleR225to272.Rows225
import Conjectures.EmberEdisonNumberTheory.Landau368TripleR225to272.Rows241
import Conjectures.EmberEdisonNumberTheory.Landau368TripleR225to272.Rows257

/-
SPDX-License-Identifier: Apache-2.0
Goldbach entry for the mathematics of CGandGameEngineLearner.
https://github.com/CGandGameEngineLearner/landau-fourth-problem-1.323/blob/42cd8945093d9c82379dc9193b2e5fb6c8758c78/lean/Landau/HarmanRecursiveCertificate.lean
-/

theorem Conjectures.EmberEdisonNumberTheory.Landau368TripleR225to272 : ((Landau.weightedTripleChunkShared 1200 300 368 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 368 - 3) (72 * 1200 * 300)) 224 16 = 29580562555) ∧
  (Landau.weightedTripleChunkShared 1200 300 368 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 368 - 3) (72 * 1200 * 300)) 240 16 = 31280987284) ∧
  (Landau.weightedTripleChunkShared 1200 300 368 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 368 - 3) (72 * 1200 * 300)) 256 16 = 32701003107)) := by
  exact ⟨Conjectures.EmberEdisonNumberTheory.Landau368TripleR225to272.Rows225.replay, Conjectures.EmberEdisonNumberTheory.Landau368TripleR225to272.Rows241.replay, Conjectures.EmberEdisonNumberTheory.Landau368TripleR225to272.Rows257.replay⟩
