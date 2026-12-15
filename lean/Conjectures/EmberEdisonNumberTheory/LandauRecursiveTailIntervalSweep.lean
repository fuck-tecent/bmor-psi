import Mathlib
import Conjectures.EmberEdisonNumberTheory.LandauRecursiveFastTail.FastTail
import Conjectures.EmberEdisonNumberTheory.LandauRecursiveTailIntervalSweep.Replay

/-
SPDX-License-Identifier: Apache-2.0
Goldbach entry for the mathematics of CGandGameEngineLearner.
https://github.com/CGandGameEngineLearner/landau-fourth-problem-1.323/blob/42cd8945093d9c82379dc9193b2e5fb6c8758c78/lean/Landau/HarmanRecursiveCertificate.lean
-/

theorem Conjectures.EmberEdisonNumberTheory.LandauRecursiveTailIntervalSweep : (Landau.recursiveTailChunkFast (Landau.recursiveAlphaBounds 766 1200) 160 120 16 = 0) := by
  exact (Landau.recursiveTailChunkSweep_eq (Landau.recursiveAlphaBounds 766 1200) 160 120 16).symm.trans Conjectures.EmberEdisonNumberTheory.LandauRecursiveTailIntervalSweep.Replay.exact_value
