import Mathlib
import Conjectures.EmberEdisonNumberTheory.LandauRecursiveFastTail.FastTail
import Conjectures.EmberEdisonNumberTheory.Landau350TailR73to104.Rows73
import Conjectures.EmberEdisonNumberTheory.Landau350TailR73to104.Rows81
import Conjectures.EmberEdisonNumberTheory.Landau350TailR73to104.Rows89
import Conjectures.EmberEdisonNumberTheory.Landau350TailR73to104.Rows97

/-
SPDX-License-Identifier: Apache-2.0
Goldbach entry for the mathematics of CGandGameEngineLearner.
https://github.com/CGandGameEngineLearner/landau-fourth-problem-1.323/blob/42cd8945093d9c82379dc9193b2e5fb6c8758c78/lean/Landau/HarmanRecursiveCertificate.lean
-/

theorem Conjectures.EmberEdisonNumberTheory.Landau350TailR73to104 : ((Landau.recursiveTailChunkFast (Landau.recursiveAlphaBounds 350 1200) 160 72 8 = 17890576873) ∧
  (Landau.recursiveTailChunkFast (Landau.recursiveAlphaBounds 350 1200) 160 80 8 = 14592397462) ∧
  (Landau.recursiveTailChunkFast (Landau.recursiveAlphaBounds 350 1200) 160 88 8 = 11195550578) ∧
  (Landau.recursiveTailChunkFast (Landau.recursiveAlphaBounds 350 1200) 160 96 8 = 7763624735)) := by
  exact ⟨Conjectures.EmberEdisonNumberTheory.Landau350TailR73to104.Rows73.replay, Conjectures.EmberEdisonNumberTheory.Landau350TailR73to104.Rows81.replay, Conjectures.EmberEdisonNumberTheory.Landau350TailR73to104.Rows89.replay, Conjectures.EmberEdisonNumberTheory.Landau350TailR73to104.Rows97.replay⟩
