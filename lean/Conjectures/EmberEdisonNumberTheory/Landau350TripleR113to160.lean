import Mathlib
import Conjectures.EmberEdisonNumberTheory.LandauRecursiveFastWeightedTriple.FasterCoveringWeight
import Conjectures.EmberEdisonNumberTheory.Landau350TripleR113to160.Rows113
import Conjectures.EmberEdisonNumberTheory.Landau350TripleR113to160.Rows129
import Conjectures.EmberEdisonNumberTheory.Landau350TripleR113to160.Rows145

/-
SPDX-License-Identifier: Apache-2.0
Goldbach entry for the mathematics of CGandGameEngineLearner.
https://github.com/CGandGameEngineLearner/landau-fourth-problem-1.323/blob/42cd8945093d9c82379dc9193b2e5fb6c8758c78/lean/Landau/HarmanRecursiveCertificate.lean
-/

theorem Conjectures.EmberEdisonNumberTheory.Landau350TripleR113to160 : ((Landau.weightedTripleChunkFast 1200 300 350 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 350 - 3) (72 * 1200 * 300)) 112 16 = 12489541064) ∧
  (Landau.weightedTripleChunkFast 1200 300 350 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 350 - 3) (72 * 1200 * 300)) 128 16 = 14767529724) ∧
  (Landau.weightedTripleChunkFast 1200 300 350 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 350 - 3) (72 * 1200 * 300)) 144 16 = 16973016534)) := by
  exact ⟨Conjectures.EmberEdisonNumberTheory.Landau350TripleR113to160.Rows113.replay, Conjectures.EmberEdisonNumberTheory.Landau350TripleR113to160.Rows129.replay, Conjectures.EmberEdisonNumberTheory.Landau350TripleR113to160.Rows145.replay⟩
