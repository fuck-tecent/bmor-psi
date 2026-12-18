import Mathlib
import Conjectures.EmberEdisonNumberTheory.LandauRecursiveSharedThresholdTriple.SharedTriple
import Conjectures.EmberEdisonNumberTheory.Landau676TripleR151to157.Rows151
import Conjectures.EmberEdisonNumberTheory.Landau676TripleR151to157.Rows154
import Conjectures.EmberEdisonNumberTheory.Landau676TripleR151to157.Rows157

/-
SPDX-License-Identifier: Apache-2.0
Goldbach entry for the mathematics of CGandGameEngineLearner.
https://github.com/CGandGameEngineLearner/landau-fourth-problem-1.323/blob/42cd8945093d9c82379dc9193b2e5fb6c8758c78/lean/Landau/HarmanRecursiveCertificate.lean
-/

theorem Conjectures.EmberEdisonNumberTheory.Landau676TripleR151to157 : ((Landau.weightedTripleChunkShared 1200 300 676 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 676 - 3) (72 * 1200 * 300)) 150 3 = 20403181557) ∧
  (Landau.weightedTripleChunkShared 1200 300 676 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 676 - 3) (72 * 1200 * 300)) 153 3 = 20663145025) ∧
  (Landau.weightedTripleChunkShared 1200 300 676 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 676 - 3) (72 * 1200 * 300)) 156 1 = 6942239093)) := by
  exact ⟨Conjectures.EmberEdisonNumberTheory.Landau676TripleR151to157.Rows151.replay, Conjectures.EmberEdisonNumberTheory.Landau676TripleR151to157.Rows154.replay, Conjectures.EmberEdisonNumberTheory.Landau676TripleR151to157.Rows157.replay⟩
