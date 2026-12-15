import Mathlib
import Conjectures.EmberEdisonNumberTheory.LandauRecursiveFastTail.FastTail
import Conjectures.EmberEdisonNumberTheory.Landau350TailR105to136.Rows105
import Conjectures.EmberEdisonNumberTheory.Landau350TailR105to136.Rows113
import Conjectures.EmberEdisonNumberTheory.Landau350TailR105to136.Rows121
import Conjectures.EmberEdisonNumberTheory.Landau350TailR105to136.Rows129

/-
SPDX-License-Identifier: Apache-2.0
Goldbach entry for the mathematics of CGandGameEngineLearner.
https://github.com/CGandGameEngineLearner/landau-fourth-problem-1.323/blob/42cd8945093d9c82379dc9193b2e5fb6c8758c78/lean/Landau/HarmanRecursiveCertificate.lean
-/

theorem Conjectures.EmberEdisonNumberTheory.Landau350TailR105to136 : ((Landau.recursiveTailChunkFast (Landau.recursiveAlphaBounds 350 1200) 160 104 8 = 4246453764) ∧
  (Landau.recursiveTailChunkFast (Landau.recursiveAlphaBounds 350 1200) 160 112 8 = 848044904) ∧
  (Landau.recursiveTailChunkFast (Landau.recursiveAlphaBounds 350 1200) 160 120 8 = 0) ∧
  (Landau.recursiveTailChunkFast (Landau.recursiveAlphaBounds 350 1200) 160 128 8 = 0)) := by
  exact ⟨Conjectures.EmberEdisonNumberTheory.Landau350TailR105to136.Rows105.replay, Conjectures.EmberEdisonNumberTheory.Landau350TailR105to136.Rows113.replay, Conjectures.EmberEdisonNumberTheory.Landau350TailR105to136.Rows121.replay, Conjectures.EmberEdisonNumberTheory.Landau350TailR105to136.Rows129.replay⟩
