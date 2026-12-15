import Mathlib
import Conjectures.EmberEdisonNumberTheory.LandauRecursiveSharedThresholdTriple.SharedTriple
import Conjectures.EmberEdisonNumberTheory.Landau336TripleR49to96.Rows49
import Conjectures.EmberEdisonNumberTheory.Landau336TripleR49to96.Rows65
import Conjectures.EmberEdisonNumberTheory.Landau336TripleR49to96.Rows81

/-
SPDX-License-Identifier: Apache-2.0
Goldbach entry for the mathematics of CGandGameEngineLearner.
https://github.com/CGandGameEngineLearner/landau-fourth-problem-1.323/blob/42cd8945093d9c82379dc9193b2e5fb6c8758c78/lean/Landau/HarmanRecursiveCertificate.lean
-/

theorem Conjectures.EmberEdisonNumberTheory.Landau336TripleR49to96 : ((Landau.weightedTripleChunkShared 1200 300 336 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 336 - 3) (72 * 1200 * 300)) 48 16 = 3122335287) ∧
  (Landau.weightedTripleChunkShared 1200 300 336 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 336 - 3) (72 * 1200 * 300)) 64 16 = 4952202029) ∧
  (Landau.weightedTripleChunkShared 1200 300 336 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 336 - 3) (72 * 1200 * 300)) 80 16 = 7212729962)) := by
  exact ⟨Conjectures.EmberEdisonNumberTheory.Landau336TripleR49to96.Rows49.replay, Conjectures.EmberEdisonNumberTheory.Landau336TripleR49to96.Rows65.replay, Conjectures.EmberEdisonNumberTheory.Landau336TripleR49to96.Rows81.replay⟩
