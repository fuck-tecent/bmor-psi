import Mathlib
import Conjectures.EmberEdisonNumberTheory.LandauRecursiveSharedThresholdTriple.SharedTriple
import Conjectures.EmberEdisonNumberTheory.Landau676TripleR158to181.Rows158
import Conjectures.EmberEdisonNumberTheory.Landau676TripleR158to181.Rows164
import Conjectures.EmberEdisonNumberTheory.Landau676TripleR158to181.Rows170
import Conjectures.EmberEdisonNumberTheory.Landau676TripleR158to181.Rows176

/-
SPDX-License-Identifier: Apache-2.0
Goldbach entry for the mathematics of CGandGameEngineLearner.
https://github.com/CGandGameEngineLearner/landau-fourth-problem-1.323/blob/42cd8945093d9c82379dc9193b2e5fb6c8758c78/lean/Landau/HarmanRecursiveCertificate.lean
-/

theorem Conjectures.EmberEdisonNumberTheory.Landau676TripleR158to181 : ((Landau.weightedTripleChunkShared 1200 300 676 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 676 - 3) (72 * 1200 * 300)) 157 6 = 42175476895) ∧
  (Landau.weightedTripleChunkShared 1200 300 676 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 676 - 3) (72 * 1200 * 300)) 163 6 = 42959306910) ∧
  (Landau.weightedTripleChunkShared 1200 300 676 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 676 - 3) (72 * 1200 * 300)) 169 6 = 43593050199) ∧
  (Landau.weightedTripleChunkShared 1200 300 676 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 676 - 3) (72 * 1200 * 300)) 175 6 = 44079864991)) := by
  exact ⟨Conjectures.EmberEdisonNumberTheory.Landau676TripleR158to181.Rows158.replay, Conjectures.EmberEdisonNumberTheory.Landau676TripleR158to181.Rows164.replay, Conjectures.EmberEdisonNumberTheory.Landau676TripleR158to181.Rows170.replay, Conjectures.EmberEdisonNumberTheory.Landau676TripleR158to181.Rows176.replay⟩
