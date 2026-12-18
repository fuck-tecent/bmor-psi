import Mathlib
import Conjectures.EmberEdisonNumberTheory.LandauRecursiveFastTail.FastTail
import Conjectures.EmberEdisonNumberTheory.Landau676TailR81to120.Rows81
import Conjectures.EmberEdisonNumberTheory.Landau676TailR81to120.Rows91
import Conjectures.EmberEdisonNumberTheory.Landau676TailR81to120.Rows101
import Conjectures.EmberEdisonNumberTheory.Landau676TailR81to120.Rows111

/-
SPDX-License-Identifier: Apache-2.0
Goldbach entry for the mathematics of CGandGameEngineLearner.
https://github.com/CGandGameEngineLearner/landau-fourth-problem-1.323/blob/42cd8945093d9c82379dc9193b2e5fb6c8758c78/lean/Landau/HarmanRecursiveCertificate.lean
-/

theorem Conjectures.EmberEdisonNumberTheory.Landau676TailR81to120 : ((Landau.recursiveTailChunkFast (Landau.recursiveAlphaBounds 676 1200) 160 80 10 = 0) ∧
  (Landau.recursiveTailChunkFast (Landau.recursiveAlphaBounds 676 1200) 160 90 10 = 0) ∧
  (Landau.recursiveTailChunkFast (Landau.recursiveAlphaBounds 676 1200) 160 100 10 = 0) ∧
  (Landau.recursiveTailChunkFast (Landau.recursiveAlphaBounds 676 1200) 160 110 10 = 0)) := by
  exact ⟨Conjectures.EmberEdisonNumberTheory.Landau676TailR81to120.Rows81.replay, Conjectures.EmberEdisonNumberTheory.Landau676TailR81to120.Rows91.replay, Conjectures.EmberEdisonNumberTheory.Landau676TailR81to120.Rows101.replay, Conjectures.EmberEdisonNumberTheory.Landau676TailR81to120.Rows111.replay⟩
