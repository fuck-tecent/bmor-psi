import Mathlib
import Conjectures.EmberEdisonNumberTheory.LandauRecursiveSharedThresholdTriple.SharedTriple
import Conjectures.EmberEdisonNumberTheory.Landau766TripleR271to284.Rows271
import Conjectures.EmberEdisonNumberTheory.Landau766TripleR271to284.Rows275
import Conjectures.EmberEdisonNumberTheory.Landau766TripleR271to284.Rows279
import Conjectures.EmberEdisonNumberTheory.Landau766TripleR271to284.Rows283

/-
SPDX-License-Identifier: Apache-2.0
Goldbach entry for the mathematics of CGandGameEngineLearner.
https://github.com/CGandGameEngineLearner/landau-fourth-problem-1.323/blob/42cd8945093d9c82379dc9193b2e5fb6c8758c78/lean/Landau/HarmanRecursiveCertificate.lean
-/

theorem Conjectures.EmberEdisonNumberTheory.Landau766TripleR271to284 : ((Landau.weightedTripleChunkShared 1200 300 766 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 766 - 3) (72 * 1200 * 300)) 270 4 = 66226339542) ∧
  (Landau.weightedTripleChunkShared 1200 300 766 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 766 - 3) (72 * 1200 * 300)) 274 4 = 66168033886) ∧
  (Landau.weightedTripleChunkShared 1200 300 766 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 766 - 3) (72 * 1200 * 300)) 278 4 = 66109620567) ∧
  (Landau.weightedTripleChunkShared 1200 300 766 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 766 - 3) (72 * 1200 * 300)) 282 2 = 33033403034)) := by
  exact ⟨Conjectures.EmberEdisonNumberTheory.Landau766TripleR271to284.Rows271.replay, Conjectures.EmberEdisonNumberTheory.Landau766TripleR271to284.Rows275.replay, Conjectures.EmberEdisonNumberTheory.Landau766TripleR271to284.Rows279.replay, Conjectures.EmberEdisonNumberTheory.Landau766TripleR271to284.Rows283.replay⟩
