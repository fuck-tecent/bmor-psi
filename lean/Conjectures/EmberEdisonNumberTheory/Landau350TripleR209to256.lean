import Mathlib
import Conjectures.EmberEdisonNumberTheory.LandauRecursiveFastWeightedTriple.FasterCoveringWeight
import Conjectures.EmberEdisonNumberTheory.Landau350TripleR209to256.Rows209
import Conjectures.EmberEdisonNumberTheory.Landau350TripleR209to256.Rows225
import Conjectures.EmberEdisonNumberTheory.Landau350TripleR209to256.Rows241

/-
SPDX-License-Identifier: Apache-2.0
Goldbach entry for the mathematics of CGandGameEngineLearner.
https://github.com/CGandGameEngineLearner/landau-fourth-problem-1.323/blob/42cd8945093d9c82379dc9193b2e5fb6c8758c78/lean/Landau/HarmanRecursiveCertificate.lean
-/

theorem Conjectures.EmberEdisonNumberTheory.Landau350TripleR209to256 : ((Landau.weightedTripleChunkFast 1200 300 350 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 350 - 3) (72 * 1200 * 300)) 208 16 = 25192415513) ∧
  (Landau.weightedTripleChunkFast 1200 300 350 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 350 - 3) (72 * 1200 * 300)) 224 16 = 27006923060) ∧
  (Landau.weightedTripleChunkFast 1200 300 350 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 350 - 3) (72 * 1200 * 300)) 240 16 = 28560817553)) := by
  exact ⟨Conjectures.EmberEdisonNumberTheory.Landau350TripleR209to256.Rows209.replay, Conjectures.EmberEdisonNumberTheory.Landau350TripleR209to256.Rows225.replay, Conjectures.EmberEdisonNumberTheory.Landau350TripleR209to256.Rows241.replay⟩
