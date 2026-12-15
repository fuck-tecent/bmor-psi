import Mathlib
import Conjectures.EmberEdisonNumberTheory.LandauRecursiveFastWeightedTriple.FasterCoveringWeight
import Conjectures.EmberEdisonNumberTheory.Landau350TripleR161to208.Rows161
import Conjectures.EmberEdisonNumberTheory.Landau350TripleR161to208.Rows177
import Conjectures.EmberEdisonNumberTheory.Landau350TripleR161to208.Rows193

/-
SPDX-License-Identifier: Apache-2.0
Goldbach entry for the mathematics of CGandGameEngineLearner.
https://github.com/CGandGameEngineLearner/landau-fourth-problem-1.323/blob/42cd8945093d9c82379dc9193b2e5fb6c8758c78/lean/Landau/HarmanRecursiveCertificate.lean
-/

theorem Conjectures.EmberEdisonNumberTheory.Landau350TripleR161to208 : ((Landau.weightedTripleChunkFast 1200 300 350 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 350 - 3) (72 * 1200 * 300)) 160 16 = 19128697315) ∧
  (Landau.weightedTripleChunkFast 1200 300 350 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 350 - 3) (72 * 1200 * 300)) 176 16 = 21222415735) ∧
  (Landau.weightedTripleChunkFast 1200 300 350 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 350 - 3) (72 * 1200 * 300)) 192 16 = 23245513531)) := by
  exact ⟨Conjectures.EmberEdisonNumberTheory.Landau350TripleR161to208.Rows161.replay, Conjectures.EmberEdisonNumberTheory.Landau350TripleR161to208.Rows177.replay, Conjectures.EmberEdisonNumberTheory.Landau350TripleR161to208.Rows193.replay⟩
