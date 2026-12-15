import Mathlib
import Conjectures.EmberEdisonNumberTheory.LandauRecursiveFastTail.FastTail
import Conjectures.EmberEdisonNumberTheory.Landau368TailR65to96.Rows65
import Conjectures.EmberEdisonNumberTheory.Landau368TailR65to96.Rows73
import Conjectures.EmberEdisonNumberTheory.Landau368TailR65to96.Rows81
import Conjectures.EmberEdisonNumberTheory.Landau368TailR65to96.Rows89

/-
SPDX-License-Identifier: Apache-2.0
Goldbach entry for the mathematics of CGandGameEngineLearner.
https://github.com/CGandGameEngineLearner/landau-fourth-problem-1.323/blob/42cd8945093d9c82379dc9193b2e5fb6c8758c78/lean/Landau/HarmanRecursiveCertificate.lean
-/

theorem Conjectures.EmberEdisonNumberTheory.Landau368TailR65to96 : ((Landau.recursiveTailChunkFast (Landau.recursiveAlphaBounds 368 1200) 160 64 8 = 21185202364) ∧
  (Landau.recursiveTailChunkFast (Landau.recursiveAlphaBounds 368 1200) 160 72 8 = 17480855722) ∧
  (Landau.recursiveTailChunkFast (Landau.recursiveAlphaBounds 368 1200) 160 80 8 = 13806139551) ∧
  (Landau.recursiveTailChunkFast (Landau.recursiveAlphaBounds 368 1200) 160 88 8 = 10043329486)) := by
  exact ⟨Conjectures.EmberEdisonNumberTheory.Landau368TailR65to96.Rows65.replay, Conjectures.EmberEdisonNumberTheory.Landau368TailR65to96.Rows73.replay, Conjectures.EmberEdisonNumberTheory.Landau368TailR65to96.Rows81.replay, Conjectures.EmberEdisonNumberTheory.Landau368TailR65to96.Rows89.replay⟩
