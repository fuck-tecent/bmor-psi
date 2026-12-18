import Mathlib
import Conjectures.EmberEdisonNumberTheory.LandauRecursiveSharedThresholdTriple.SharedTriple
import Conjectures.EmberEdisonNumberTheory.Landau676TripleR182to205.Rows182
import Conjectures.EmberEdisonNumberTheory.Landau676TripleR182to205.Rows188
import Conjectures.EmberEdisonNumberTheory.Landau676TripleR182to205.Rows194
import Conjectures.EmberEdisonNumberTheory.Landau676TripleR182to205.Rows200

/-
SPDX-License-Identifier: Apache-2.0
Goldbach entry for the mathematics of CGandGameEngineLearner.
https://github.com/CGandGameEngineLearner/landau-fourth-problem-1.323/blob/42cd8945093d9c82379dc9193b2e5fb6c8758c78/lean/Landau/HarmanRecursiveCertificate.lean
-/

theorem Conjectures.EmberEdisonNumberTheory.Landau676TripleR182to205 : ((Landau.weightedTripleChunkShared 1200 300 676 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 676 - 3) (72 * 1200 * 300)) 181 6 = 44534213081) ∧
  (Landau.weightedTripleChunkShared 1200 300 676 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 676 - 3) (72 * 1200 * 300)) 187 6 = 45877736822) ∧
  (Landau.weightedTripleChunkShared 1200 300 676 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 676 - 3) (72 * 1200 * 300)) 193 6 = 47363510028) ∧
  (Landau.weightedTripleChunkShared 1200 300 676 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 676 - 3) (72 * 1200 * 300)) 199 6 = 48771573382)) := by
  exact ⟨Conjectures.EmberEdisonNumberTheory.Landau676TripleR182to205.Rows182.replay, Conjectures.EmberEdisonNumberTheory.Landau676TripleR182to205.Rows188.replay, Conjectures.EmberEdisonNumberTheory.Landau676TripleR182to205.Rows194.replay, Conjectures.EmberEdisonNumberTheory.Landau676TripleR182to205.Rows200.replay⟩
