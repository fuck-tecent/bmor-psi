import Mathlib
import Conjectures.EmberEdisonNumberTheory.LandauRecursiveFastWeightedTriple.FasterCoveringWeight
import Conjectures.EmberEdisonNumberTheory.Landau350TripleR65to112.Rows65
import Conjectures.EmberEdisonNumberTheory.Landau350TripleR65to112.Rows81
import Conjectures.EmberEdisonNumberTheory.Landau350TripleR65to112.Rows97

/-
SPDX-License-Identifier: Apache-2.0
Goldbach entry for the mathematics of CGandGameEngineLearner.
https://github.com/CGandGameEngineLearner/landau-fourth-problem-1.323/blob/42cd8945093d9c82379dc9193b2e5fb6c8758c78/lean/Landau/HarmanRecursiveCertificate.lean
-/

theorem Conjectures.EmberEdisonNumberTheory.Landau350TripleR65to112 : ((Landau.weightedTripleChunkFast 1200 300 350 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 350 - 3) (72 * 1200 * 300)) 64 16 = 5112004722) ∧
  (Landau.weightedTripleChunkFast 1200 300 350 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 350 - 3) (72 * 1200 * 300)) 80 16 = 7633768344) ∧
  (Landau.weightedTripleChunkFast 1200 300 350 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 350 - 3) (72 * 1200 * 300)) 96 16 = 10107554438)) := by
  exact ⟨Conjectures.EmberEdisonNumberTheory.Landau350TripleR65to112.Rows65.replay, Conjectures.EmberEdisonNumberTheory.Landau350TripleR65to112.Rows81.replay, Conjectures.EmberEdisonNumberTheory.Landau350TripleR65to112.Rows97.replay⟩
