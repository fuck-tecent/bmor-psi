import Mathlib
import Conjectures.EmberEdisonNumberTheory.LandauRecursiveFastTail.FastTail
import Conjectures.EmberEdisonNumberTheory.Landau676TailR121to160.Rows121
import Conjectures.EmberEdisonNumberTheory.Landau676TailR121to160.Rows131
import Conjectures.EmberEdisonNumberTheory.Landau676TailR121to160.Rows141
import Conjectures.EmberEdisonNumberTheory.Landau676TailR121to160.Rows151

/-
SPDX-License-Identifier: Apache-2.0
Goldbach entry for the mathematics of CGandGameEngineLearner.
https://github.com/CGandGameEngineLearner/landau-fourth-problem-1.323/blob/42cd8945093d9c82379dc9193b2e5fb6c8758c78/lean/Landau/HarmanRecursiveCertificate.lean
-/

theorem Conjectures.EmberEdisonNumberTheory.Landau676TailR121to160 : ((Landau.recursiveTailChunkFast (Landau.recursiveAlphaBounds 676 1200) 160 120 10 = 0) ∧
  (Landau.recursiveTailChunkFast (Landau.recursiveAlphaBounds 676 1200) 160 130 10 = 0) ∧
  (Landau.recursiveTailChunkFast (Landau.recursiveAlphaBounds 676 1200) 160 140 10 = 0) ∧
  (Landau.recursiveTailChunkFast (Landau.recursiveAlphaBounds 676 1200) 160 150 10 = 0)) := by
  exact ⟨Conjectures.EmberEdisonNumberTheory.Landau676TailR121to160.Rows121.replay, Conjectures.EmberEdisonNumberTheory.Landau676TailR121to160.Rows131.replay, Conjectures.EmberEdisonNumberTheory.Landau676TailR121to160.Rows141.replay, Conjectures.EmberEdisonNumberTheory.Landau676TailR121to160.Rows151.replay⟩
