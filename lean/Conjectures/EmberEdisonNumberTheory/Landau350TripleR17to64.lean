import Mathlib
import Conjectures.EmberEdisonNumberTheory.LandauRecursiveFastWeightedTriple.FasterCoveringWeight
import Conjectures.EmberEdisonNumberTheory.Landau350TripleR17to64.Rows17
import Conjectures.EmberEdisonNumberTheory.Landau350TripleR17to64.Rows33
import Conjectures.EmberEdisonNumberTheory.Landau350TripleR17to64.Rows49

/-
SPDX-License-Identifier: Apache-2.0
Goldbach entry for the mathematics of CGandGameEngineLearner.
https://github.com/CGandGameEngineLearner/landau-fourth-problem-1.323/blob/42cd8945093d9c82379dc9193b2e5fb6c8758c78/lean/Landau/HarmanRecursiveCertificate.lean
-/

theorem Conjectures.EmberEdisonNumberTheory.Landau350TripleR17to64 : ((Landau.weightedTripleChunkFast 1200 300 350 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 350 - 3) (72 * 1200 * 300)) 16 16 = 928059701) ∧
  (Landau.weightedTripleChunkFast 1200 300 350 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 350 - 3) (72 * 1200 * 300)) 32 16 = 2266874623) ∧
  (Landau.weightedTripleChunkFast 1200 300 350 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 350 - 3) (72 * 1200 * 300)) 48 16 = 3633251902)) := by
  exact ⟨Conjectures.EmberEdisonNumberTheory.Landau350TripleR17to64.Rows17.replay, Conjectures.EmberEdisonNumberTheory.Landau350TripleR17to64.Rows33.replay, Conjectures.EmberEdisonNumberTheory.Landau350TripleR17to64.Rows49.replay⟩
