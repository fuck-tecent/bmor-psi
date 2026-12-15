import Mathlib
import Conjectures.EmberEdisonNumberTheory.LandauRecursiveFastWeightedTriple.FasterCoveringWeight
import Conjectures.EmberEdisonNumberTheory.Landau350TripleR257to295.Rows257
import Conjectures.EmberEdisonNumberTheory.Landau350TripleR257to295.Rows273
import Conjectures.EmberEdisonNumberTheory.Landau350TripleR257to295.Rows289

/-
SPDX-License-Identifier: Apache-2.0
Goldbach entry for the mathematics of CGandGameEngineLearner.
https://github.com/CGandGameEngineLearner/landau-fourth-problem-1.323/blob/42cd8945093d9c82379dc9193b2e5fb6c8758c78/lean/Landau/HarmanRecursiveCertificate.lean
-/

theorem Conjectures.EmberEdisonNumberTheory.Landau350TripleR257to295 : ((Landau.weightedTripleChunkFast 1200 300 350 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 350 - 3) (72 * 1200 * 300)) 256 16 = 29857021654) ∧
  (Landau.weightedTripleChunkFast 1200 300 350 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 350 - 3) (72 * 1200 * 300)) 272 16 = 30918766720) ∧
  (Landau.weightedTripleChunkFast 1200 300 350 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 350 - 3) (72 * 1200 * 300)) 288 7 = 13805379270)) := by
  exact ⟨Conjectures.EmberEdisonNumberTheory.Landau350TripleR257to295.Rows257.replay, Conjectures.EmberEdisonNumberTheory.Landau350TripleR257to295.Rows273.replay, Conjectures.EmberEdisonNumberTheory.Landau350TripleR257to295.Rows289.replay⟩
