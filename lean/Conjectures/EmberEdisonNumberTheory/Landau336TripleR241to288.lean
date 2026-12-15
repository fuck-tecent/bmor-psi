import Mathlib
import Conjectures.EmberEdisonNumberTheory.LandauRecursiveSharedThresholdTriple.SharedTriple
import Conjectures.EmberEdisonNumberTheory.Landau336TripleR241to288.Rows241
import Conjectures.EmberEdisonNumberTheory.Landau336TripleR241to288.Rows257
import Conjectures.EmberEdisonNumberTheory.Landau336TripleR241to288.Rows273

/-
SPDX-License-Identifier: Apache-2.0
Goldbach entry for the mathematics of CGandGameEngineLearner.
https://github.com/CGandGameEngineLearner/landau-fourth-problem-1.323/blob/42cd8945093d9c82379dc9193b2e5fb6c8758c78/lean/Landau/HarmanRecursiveCertificate.lean
-/

theorem Conjectures.EmberEdisonNumberTheory.Landau336TripleR241to288 : ((Landau.weightedTripleChunkShared 1200 300 336 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 336 - 3) (72 * 1200 * 300)) 240 16 = 26605846559) ∧
  (Landau.weightedTripleChunkShared 1200 300 336 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 336 - 3) (72 * 1200 * 300)) 256 16 = 27811093238) ∧
  (Landau.weightedTripleChunkShared 1200 300 336 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 336 - 3) (72 * 1200 * 300)) 272 16 = 28796386933)) := by
  exact ⟨Conjectures.EmberEdisonNumberTheory.Landau336TripleR241to288.Rows241.replay, Conjectures.EmberEdisonNumberTheory.Landau336TripleR241to288.Rows257.replay, Conjectures.EmberEdisonNumberTheory.Landau336TripleR241to288.Rows273.replay⟩
