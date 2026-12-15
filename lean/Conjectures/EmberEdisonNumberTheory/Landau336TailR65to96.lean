import Mathlib
import Conjectures.EmberEdisonNumberTheory.LandauRecursiveFastTail.FastTail
import Conjectures.EmberEdisonNumberTheory.Landau336TailR65to96.Rows65
import Conjectures.EmberEdisonNumberTheory.Landau336TailR65to96.Rows73
import Conjectures.EmberEdisonNumberTheory.Landau336TailR65to96.Rows81
import Conjectures.EmberEdisonNumberTheory.Landau336TailR65to96.Rows89

/-
SPDX-License-Identifier: Apache-2.0
Goldbach entry for the mathematics of CGandGameEngineLearner.
https://github.com/CGandGameEngineLearner/landau-fourth-problem-1.323/blob/42cd8945093d9c82379dc9193b2e5fb6c8758c78/lean/Landau/HarmanRecursiveCertificate.lean
-/

theorem Conjectures.EmberEdisonNumberTheory.Landau336TailR65to96 : ((Landau.recursiveTailChunkFast (Landau.recursiveAlphaBounds 336 1200) 160 64 8 = 21132274140) ∧
  (Landau.recursiveTailChunkFast (Landau.recursiveAlphaBounds 336 1200) 160 72 8 = 18110978095) ∧
  (Landau.recursiveTailChunkFast (Landau.recursiveAlphaBounds 336 1200) 160 80 8 = 15011695653) ∧
  (Landau.recursiveTailChunkFast (Landau.recursiveAlphaBounds 336 1200) 160 88 8 = 11913235996)) := by
  exact ⟨Conjectures.EmberEdisonNumberTheory.Landau336TailR65to96.Rows65.replay, Conjectures.EmberEdisonNumberTheory.Landau336TailR65to96.Rows73.replay, Conjectures.EmberEdisonNumberTheory.Landau336TailR65to96.Rows81.replay, Conjectures.EmberEdisonNumberTheory.Landau336TailR65to96.Rows89.replay⟩
