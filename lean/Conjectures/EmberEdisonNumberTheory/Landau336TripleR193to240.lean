import Mathlib
import Conjectures.EmberEdisonNumberTheory.LandauRecursiveSharedThresholdTriple.SharedTriple
import Conjectures.EmberEdisonNumberTheory.Landau336TripleR193to240.Rows193
import Conjectures.EmberEdisonNumberTheory.Landau336TripleR193to240.Rows209
import Conjectures.EmberEdisonNumberTheory.Landau336TripleR193to240.Rows225

/-
SPDX-License-Identifier: Apache-2.0
Goldbach entry for the mathematics of CGandGameEngineLearner.
https://github.com/CGandGameEngineLearner/landau-fourth-problem-1.323/blob/42cd8945093d9c82379dc9193b2e5fb6c8758c78/lean/Landau/HarmanRecursiveCertificate.lean
-/

theorem Conjectures.EmberEdisonNumberTheory.Landau336TripleR193to240 : ((Landau.weightedTripleChunkShared 1200 300 336 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 336 - 3) (72 * 1200 * 300)) 192 16 = 21621799949) ∧
  (Landau.weightedTripleChunkShared 1200 300 336 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 336 - 3) (72 * 1200 * 300)) 208 16 = 23460754201) ∧
  (Landau.weightedTripleChunkShared 1200 300 336 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 336 - 3) (72 * 1200 * 300)) 224 16 = 25159352405)) := by
  exact ⟨Conjectures.EmberEdisonNumberTheory.Landau336TripleR193to240.Rows193.replay, Conjectures.EmberEdisonNumberTheory.Landau336TripleR193to240.Rows209.replay, Conjectures.EmberEdisonNumberTheory.Landau336TripleR193to240.Rows225.replay⟩
