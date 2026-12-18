import Mathlib
import Conjectures.EmberEdisonNumberTheory.LandauRecursiveSharedThresholdTriple.SharedTriple
import Conjectures.EmberEdisonNumberTheory.Landau676TripleR245to256.Rows245
import Conjectures.EmberEdisonNumberTheory.Landau676TripleR245to256.Rows251

/-
SPDX-License-Identifier: Apache-2.0
Goldbach entry for the mathematics of CGandGameEngineLearner.
https://github.com/CGandGameEngineLearner/landau-fourth-problem-1.323/blob/42cd8945093d9c82379dc9193b2e5fb6c8758c78/lean/Landau/HarmanRecursiveCertificate.lean
-/

theorem Conjectures.EmberEdisonNumberTheory.Landau676TripleR245to256 : ((Landau.weightedTripleChunkShared 1200 300 676 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 676 - 3) (72 * 1200 * 300)) 244 6 = 57126204744) ∧
  (Landau.weightedTripleChunkShared 1200 300 676 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 676 - 3) (72 * 1200 * 300)) 250 6 = 57999299219)) := by
  exact ⟨Conjectures.EmberEdisonNumberTheory.Landau676TripleR245to256.Rows245.replay, Conjectures.EmberEdisonNumberTheory.Landau676TripleR245to256.Rows251.replay⟩
