import Mathlib
import Conjectures.EmberEdisonNumberTheory.LandauRecursiveSharedThresholdTriple.SharedTriple
import Conjectures.EmberEdisonNumberTheory.Landau676TripleR85to119.Rows85
import Conjectures.EmberEdisonNumberTheory.Landau676TripleR85to119.Rows92
import Conjectures.EmberEdisonNumberTheory.Landau676TripleR85to119.Rows99
import Conjectures.EmberEdisonNumberTheory.Landau676TripleR85to119.Rows106
import Conjectures.EmberEdisonNumberTheory.Landau676TripleR85to119.Rows113

/-
SPDX-License-Identifier: Apache-2.0
Goldbach entry for the mathematics of CGandGameEngineLearner.
https://github.com/CGandGameEngineLearner/landau-fourth-problem-1.323/blob/42cd8945093d9c82379dc9193b2e5fb6c8758c78/lean/Landau/HarmanRecursiveCertificate.lean
-/

theorem Conjectures.EmberEdisonNumberTheory.Landau676TripleR85to119 : ((Landau.weightedTripleChunkShared 1200 300 676 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 676 - 3) (72 * 1200 * 300)) 84 7 = 26229522614) ∧
  (Landau.weightedTripleChunkShared 1200 300 676 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 676 - 3) (72 * 1200 * 300)) 91 7 = 28860286283) ∧
  (Landau.weightedTripleChunkShared 1200 300 676 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 676 - 3) (72 * 1200 * 300)) 98 7 = 31530341048) ∧
  (Landau.weightedTripleChunkShared 1200 300 676 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 676 - 3) (72 * 1200 * 300)) 105 7 = 34236374792) ∧
  (Landau.weightedTripleChunkShared 1200 300 676 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 676 - 3) (72 * 1200 * 300)) 112 7 = 36895640784)) := by
  exact ⟨Conjectures.EmberEdisonNumberTheory.Landau676TripleR85to119.Rows85.replay, Conjectures.EmberEdisonNumberTheory.Landau676TripleR85to119.Rows92.replay, Conjectures.EmberEdisonNumberTheory.Landau676TripleR85to119.Rows99.replay, Conjectures.EmberEdisonNumberTheory.Landau676TripleR85to119.Rows106.replay, Conjectures.EmberEdisonNumberTheory.Landau676TripleR85to119.Rows113.replay⟩
