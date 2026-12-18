import Mathlib
import Conjectures.EmberEdisonNumberTheory.LandauRecursiveFastTail.FastTail
import Conjectures.EmberEdisonNumberTheory.Landau676TailR41to80.Rows41
import Conjectures.EmberEdisonNumberTheory.Landau676TailR41to80.Rows51
import Conjectures.EmberEdisonNumberTheory.Landau676TailR41to80.Rows61
import Conjectures.EmberEdisonNumberTheory.Landau676TailR41to80.Rows71

/-
SPDX-License-Identifier: Apache-2.0
Goldbach entry for the mathematics of CGandGameEngineLearner.
https://github.com/CGandGameEngineLearner/landau-fourth-problem-1.323/blob/42cd8945093d9c82379dc9193b2e5fb6c8758c78/lean/Landau/HarmanRecursiveCertificate.lean
-/

theorem Conjectures.EmberEdisonNumberTheory.Landau676TailR41to80 : ((Landau.recursiveTailChunkFast (Landau.recursiveAlphaBounds 676 1200) 160 40 10 = 46359929260) ∧
  (Landau.recursiveTailChunkFast (Landau.recursiveAlphaBounds 676 1200) 160 50 10 = 27004492200) ∧
  (Landau.recursiveTailChunkFast (Landau.recursiveAlphaBounds 676 1200) 160 60 10 = 6680597167) ∧
  (Landau.recursiveTailChunkFast (Landau.recursiveAlphaBounds 676 1200) 160 70 10 = 0)) := by
  exact ⟨Conjectures.EmberEdisonNumberTheory.Landau676TailR41to80.Rows41.replay, Conjectures.EmberEdisonNumberTheory.Landau676TailR41to80.Rows51.replay, Conjectures.EmberEdisonNumberTheory.Landau676TailR41to80.Rows61.replay, Conjectures.EmberEdisonNumberTheory.Landau676TailR41to80.Rows71.replay⟩
