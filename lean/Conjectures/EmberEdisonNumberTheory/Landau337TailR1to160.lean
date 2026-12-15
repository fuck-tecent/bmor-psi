import Mathlib
import Conjectures.EmberEdisonNumberTheory.LandauRecursiveFastTail.FastTail
import Conjectures.EmberEdisonNumberTheory.Landau337TailR1to160.Rows1
import Conjectures.EmberEdisonNumberTheory.Landau337TailR1to160.Rows9
import Conjectures.EmberEdisonNumberTheory.Landau337TailR1to160.Rows17
import Conjectures.EmberEdisonNumberTheory.Landau337TailR1to160.Rows25
import Conjectures.EmberEdisonNumberTheory.Landau337TailR1to160.Rows33
import Conjectures.EmberEdisonNumberTheory.Landau337TailR1to160.Rows41
import Conjectures.EmberEdisonNumberTheory.Landau337TailR1to160.Rows49
import Conjectures.EmberEdisonNumberTheory.Landau337TailR1to160.Rows57
import Conjectures.EmberEdisonNumberTheory.Landau337TailR1to160.Rows65
import Conjectures.EmberEdisonNumberTheory.Landau337TailR1to160.Rows73
import Conjectures.EmberEdisonNumberTheory.Landau337TailR1to160.Rows81
import Conjectures.EmberEdisonNumberTheory.Landau337TailR1to160.Rows89
import Conjectures.EmberEdisonNumberTheory.Landau337TailR1to160.Rows97
import Conjectures.EmberEdisonNumberTheory.Landau337TailR1to160.Rows105
import Conjectures.EmberEdisonNumberTheory.Landau337TailR1to160.Rows113
import Conjectures.EmberEdisonNumberTheory.Landau337TailR1to160.Rows121
import Conjectures.EmberEdisonNumberTheory.Landau337TailR1to160.Rows129
import Conjectures.EmberEdisonNumberTheory.Landau337TailR1to160.Rows137
import Conjectures.EmberEdisonNumberTheory.Landau337TailR1to160.Rows145
import Conjectures.EmberEdisonNumberTheory.Landau337TailR1to160.Rows153

/-
SPDX-License-Identifier: Apache-2.0
Goldbach entry for the mathematics of CGandGameEngineLearner.
https://github.com/CGandGameEngineLearner/landau-fourth-problem-1.323/blob/42cd8945093d9c82379dc9193b2e5fb6c8758c78/lean/Landau/HarmanRecursiveCertificate.lean
-/

theorem Conjectures.EmberEdisonNumberTheory.Landau337TailR1to160 : ((Landau.recursiveTailChunkFast (Landau.recursiveAlphaBounds 337 1200) 160 0 8 = 45345692902) ∧
  (Landau.recursiveTailChunkFast (Landau.recursiveAlphaBounds 337 1200) 160 8 8 = 42329654478) ∧
  (Landau.recursiveTailChunkFast (Landau.recursiveAlphaBounds 337 1200) 160 16 8 = 39298777368) ∧
  (Landau.recursiveTailChunkFast (Landau.recursiveAlphaBounds 337 1200) 160 24 8 = 36320575379) ∧
  (Landau.recursiveTailChunkFast (Landau.recursiveAlphaBounds 337 1200) 160 32 8 = 33268151436) ∧
  (Landau.recursiveTailChunkFast (Landau.recursiveAlphaBounds 337 1200) 160 40 8 = 30240222698) ∧
  (Landau.recursiveTailChunkFast (Landau.recursiveAlphaBounds 337 1200) 160 48 8 = 27206105239) ∧
  (Landau.recursiveTailChunkFast (Landau.recursiveAlphaBounds 337 1200) 160 56 8 = 24206326594) ∧
  (Landau.recursiveTailChunkFast (Landau.recursiveAlphaBounds 337 1200) 160 64 8 = 21130477327) ∧
  (Landau.recursiveTailChunkFast (Landau.recursiveAlphaBounds 337 1200) 160 72 8 = 18092444145) ∧
  (Landau.recursiveTailChunkFast (Landau.recursiveAlphaBounds 337 1200) 160 80 8 = 15017287311) ∧
  (Landau.recursiveTailChunkFast (Landau.recursiveAlphaBounds 337 1200) 160 88 8 = 11860431536) ∧
  (Landau.recursiveTailChunkFast (Landau.recursiveAlphaBounds 337 1200) 160 96 8 = 8770866587) ∧
  (Landau.recursiveTailChunkFast (Landau.recursiveAlphaBounds 337 1200) 160 104 8 = 5568326708) ∧
  (Landau.recursiveTailChunkFast (Landau.recursiveAlphaBounds 337 1200) 160 112 8 = 2202675501) ∧
  (Landau.recursiveTailChunkFast (Landau.recursiveAlphaBounds 337 1200) 160 120 8 = 55655676) ∧
  (Landau.recursiveTailChunkFast (Landau.recursiveAlphaBounds 337 1200) 160 128 8 = 0) ∧
  (Landau.recursiveTailChunkFast (Landau.recursiveAlphaBounds 337 1200) 160 136 8 = 0) ∧
  (Landau.recursiveTailChunkFast (Landau.recursiveAlphaBounds 337 1200) 160 144 8 = 0) ∧
  (Landau.recursiveTailChunkFast (Landau.recursiveAlphaBounds 337 1200) 160 152 8 = 0)) := by
  exact ⟨Conjectures.EmberEdisonNumberTheory.Landau337TailR1to160.Rows1.replay, Conjectures.EmberEdisonNumberTheory.Landau337TailR1to160.Rows9.replay, Conjectures.EmberEdisonNumberTheory.Landau337TailR1to160.Rows17.replay, Conjectures.EmberEdisonNumberTheory.Landau337TailR1to160.Rows25.replay, Conjectures.EmberEdisonNumberTheory.Landau337TailR1to160.Rows33.replay, Conjectures.EmberEdisonNumberTheory.Landau337TailR1to160.Rows41.replay, Conjectures.EmberEdisonNumberTheory.Landau337TailR1to160.Rows49.replay, Conjectures.EmberEdisonNumberTheory.Landau337TailR1to160.Rows57.replay, Conjectures.EmberEdisonNumberTheory.Landau337TailR1to160.Rows65.replay, Conjectures.EmberEdisonNumberTheory.Landau337TailR1to160.Rows73.replay, Conjectures.EmberEdisonNumberTheory.Landau337TailR1to160.Rows81.replay, Conjectures.EmberEdisonNumberTheory.Landau337TailR1to160.Rows89.replay, Conjectures.EmberEdisonNumberTheory.Landau337TailR1to160.Rows97.replay, Conjectures.EmberEdisonNumberTheory.Landau337TailR1to160.Rows105.replay, Conjectures.EmberEdisonNumberTheory.Landau337TailR1to160.Rows113.replay, Conjectures.EmberEdisonNumberTheory.Landau337TailR1to160.Rows121.replay, Conjectures.EmberEdisonNumberTheory.Landau337TailR1to160.Rows129.replay, Conjectures.EmberEdisonNumberTheory.Landau337TailR1to160.Rows137.replay, Conjectures.EmberEdisonNumberTheory.Landau337TailR1to160.Rows145.replay, Conjectures.EmberEdisonNumberTheory.Landau337TailR1to160.Rows153.replay⟩
