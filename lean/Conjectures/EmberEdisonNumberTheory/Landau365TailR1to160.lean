import Mathlib
import Conjectures.EmberEdisonNumberTheory.LandauRecursiveFastTail.FastTail
import Conjectures.EmberEdisonNumberTheory.Landau365TailR1to160.Rows1
import Conjectures.EmberEdisonNumberTheory.Landau365TailR1to160.Rows11
import Conjectures.EmberEdisonNumberTheory.Landau365TailR1to160.Rows21
import Conjectures.EmberEdisonNumberTheory.Landau365TailR1to160.Rows31
import Conjectures.EmberEdisonNumberTheory.Landau365TailR1to160.Rows41
import Conjectures.EmberEdisonNumberTheory.Landau365TailR1to160.Rows51
import Conjectures.EmberEdisonNumberTheory.Landau365TailR1to160.Rows61
import Conjectures.EmberEdisonNumberTheory.Landau365TailR1to160.Rows71
import Conjectures.EmberEdisonNumberTheory.Landau365TailR1to160.Rows81
import Conjectures.EmberEdisonNumberTheory.Landau365TailR1to160.Rows91
import Conjectures.EmberEdisonNumberTheory.Landau365TailR1to160.Rows101
import Conjectures.EmberEdisonNumberTheory.Landau365TailR1to160.Rows111
import Conjectures.EmberEdisonNumberTheory.Landau365TailR1to160.Rows121
import Conjectures.EmberEdisonNumberTheory.Landau365TailR1to160.Rows131
import Conjectures.EmberEdisonNumberTheory.Landau365TailR1to160.Rows141
import Conjectures.EmberEdisonNumberTheory.Landau365TailR1to160.Rows151

/-
SPDX-License-Identifier: Apache-2.0
Goldbach entry for the mathematics of CGandGameEngineLearner.
https://github.com/CGandGameEngineLearner/landau-fourth-problem-1.323/blob/42cd8945093d9c82379dc9193b2e5fb6c8758c78/lean/Landau/HarmanRecursiveCertificate.lean
-/

theorem Conjectures.EmberEdisonNumberTheory.Landau365TailR1to160 : ((Landau.recursiveTailChunkFast (Landau.recursiveAlphaBounds 365 1200) 160 0 10 = 61574290561) ∧
  (Landau.recursiveTailChunkFast (Landau.recursiveAlphaBounds 365 1200) 160 10 10 = 56019500018) ∧
  (Landau.recursiveTailChunkFast (Landau.recursiveAlphaBounds 365 1200) 160 20 10 = 50494228219) ∧
  (Landau.recursiveTailChunkFast (Landau.recursiveAlphaBounds 365 1200) 160 30 10 = 44933919580) ∧
  (Landau.recursiveTailChunkFast (Landau.recursiveAlphaBounds 365 1200) 160 40 10 = 39341904995) ∧
  (Landau.recursiveTailChunkFast (Landau.recursiveAlphaBounds 365 1200) 160 50 10 = 33804875622) ∧
  (Landau.recursiveTailChunkFast (Landau.recursiveAlphaBounds 365 1200) 160 60 10 = 28165672892) ∧
  (Landau.recursiveTailChunkFast (Landau.recursiveAlphaBounds 365 1200) 160 70 10 = 22554228979) ∧
  (Landau.recursiveTailChunkFast (Landau.recursiveAlphaBounds 365 1200) 160 80 10 = 16832530370) ∧
  (Landau.recursiveTailChunkFast (Landau.recursiveAlphaBounds 365 1200) 160 90 10 = 10993821059) ∧
  (Landau.recursiveTailChunkFast (Landau.recursiveAlphaBounds 365 1200) 160 100 10 = 5060432544) ∧
  (Landau.recursiveTailChunkFast (Landau.recursiveAlphaBounds 365 1200) 160 110 10 = 332410186) ∧
  (Landau.recursiveTailChunkFast (Landau.recursiveAlphaBounds 365 1200) 160 120 10 = 0) ∧
  (Landau.recursiveTailChunkFast (Landau.recursiveAlphaBounds 365 1200) 160 130 10 = 0) ∧
  (Landau.recursiveTailChunkFast (Landau.recursiveAlphaBounds 365 1200) 160 140 10 = 0) ∧
  (Landau.recursiveTailChunkFast (Landau.recursiveAlphaBounds 365 1200) 160 150 10 = 0)) := by
  exact ⟨Conjectures.EmberEdisonNumberTheory.Landau365TailR1to160.Rows1.replay, Conjectures.EmberEdisonNumberTheory.Landau365TailR1to160.Rows11.replay, Conjectures.EmberEdisonNumberTheory.Landau365TailR1to160.Rows21.replay, Conjectures.EmberEdisonNumberTheory.Landau365TailR1to160.Rows31.replay, Conjectures.EmberEdisonNumberTheory.Landau365TailR1to160.Rows41.replay, Conjectures.EmberEdisonNumberTheory.Landau365TailR1to160.Rows51.replay, Conjectures.EmberEdisonNumberTheory.Landau365TailR1to160.Rows61.replay, Conjectures.EmberEdisonNumberTheory.Landau365TailR1to160.Rows71.replay, Conjectures.EmberEdisonNumberTheory.Landau365TailR1to160.Rows81.replay, Conjectures.EmberEdisonNumberTheory.Landau365TailR1to160.Rows91.replay, Conjectures.EmberEdisonNumberTheory.Landau365TailR1to160.Rows101.replay, Conjectures.EmberEdisonNumberTheory.Landau365TailR1to160.Rows111.replay, Conjectures.EmberEdisonNumberTheory.Landau365TailR1to160.Rows121.replay, Conjectures.EmberEdisonNumberTheory.Landau365TailR1to160.Rows131.replay, Conjectures.EmberEdisonNumberTheory.Landau365TailR1to160.Rows141.replay, Conjectures.EmberEdisonNumberTheory.Landau365TailR1to160.Rows151.replay⟩
