import Mathlib
import Conjectures.EmberEdisonNumberTheory.LandauRecursiveFastTail.FastTail
import Conjectures.EmberEdisonNumberTheory.Landau511TailR97to160.Rows97
import Conjectures.EmberEdisonNumberTheory.Landau511TailR97to160.Rows105
import Conjectures.EmberEdisonNumberTheory.Landau511TailR97to160.Rows113
import Conjectures.EmberEdisonNumberTheory.Landau511TailR97to160.Rows121
import Conjectures.EmberEdisonNumberTheory.Landau511TailR97to160.Rows129
import Conjectures.EmberEdisonNumberTheory.Landau511TailR97to160.Rows137
import Conjectures.EmberEdisonNumberTheory.Landau511TailR97to160.Rows145
import Conjectures.EmberEdisonNumberTheory.Landau511TailR97to160.Rows153

/-
SPDX-License-Identifier: Apache-2.0
Goldbach entry for the mathematics of CGandGameEngineLearner.
https://github.com/CGandGameEngineLearner/landau-fourth-problem-1.323/blob/42cd8945093d9c82379dc9193b2e5fb6c8758c78/lean/Landau/HarmanRecursiveCertificate.lean
-/

theorem Conjectures.EmberEdisonNumberTheory.Landau511TailR97to160 : ((Landau.recursiveTailChunkFast (Landau.recursiveAlphaBounds 511 1200) 160 96 8 = 0) ∧
  (Landau.recursiveTailChunkFast (Landau.recursiveAlphaBounds 511 1200) 160 104 8 = 0) ∧
  (Landau.recursiveTailChunkFast (Landau.recursiveAlphaBounds 511 1200) 160 112 8 = 0) ∧
  (Landau.recursiveTailChunkFast (Landau.recursiveAlphaBounds 511 1200) 160 120 8 = 0) ∧
  (Landau.recursiveTailChunkFast (Landau.recursiveAlphaBounds 511 1200) 160 128 8 = 0) ∧
  (Landau.recursiveTailChunkFast (Landau.recursiveAlphaBounds 511 1200) 160 136 8 = 0) ∧
  (Landau.recursiveTailChunkFast (Landau.recursiveAlphaBounds 511 1200) 160 144 8 = 0) ∧
  (Landau.recursiveTailChunkFast (Landau.recursiveAlphaBounds 511 1200) 160 152 8 = 0)) := by
  exact ⟨Conjectures.EmberEdisonNumberTheory.Landau511TailR97to160.Rows97.replay, Conjectures.EmberEdisonNumberTheory.Landau511TailR97to160.Rows105.replay, Conjectures.EmberEdisonNumberTheory.Landau511TailR97to160.Rows113.replay, Conjectures.EmberEdisonNumberTheory.Landau511TailR97to160.Rows121.replay, Conjectures.EmberEdisonNumberTheory.Landau511TailR97to160.Rows129.replay, Conjectures.EmberEdisonNumberTheory.Landau511TailR97to160.Rows137.replay, Conjectures.EmberEdisonNumberTheory.Landau511TailR97to160.Rows145.replay, Conjectures.EmberEdisonNumberTheory.Landau511TailR97to160.Rows153.replay⟩
