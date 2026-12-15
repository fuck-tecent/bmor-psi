import Mathlib
import Conjectures.EmberEdisonNumberTheory.LandauRecursivePrefixSweep.PrefixSweep
import Conjectures.EmberEdisonNumberTheory.LandauRecursiveSortedEndpointSweep.SortedEndpoints

/-
SPDX-License-Identifier: Apache-2.0
Goldbach entry for the mathematics of CGandGameEngineLearner.
https://github.com/CGandGameEngineLearner/landau-fourth-problem-1.323/blob/42cd8945093d9c82379dc9193b2e5fb6c8758c78/lean/Landau/HarmanRecursiveCertificate.lean
-/

theorem Conjectures.EmberEdisonNumberTheory.LandauRecursiveSortedEndpointSweep : (∀ (L : ℕ) (thr init : List Landau.WeightedInterval), Landau.ChainCommonLeft L thr →
    ∃ ends : List ℕ, ends.Pairwise (· ≤ ·) ∧
      ends.Perm ((thr ++ init).flatMap fun x => [x.lo, x.hi]) ∧
      ends = Landau.sortNatsFuel ((thr ++ init).flatMap fun x => [x.lo, x.hi])) := by
  intro L thr init h
  refine ⟨Landau.sortedEndpointsSweep L thr init, ?_, ?_, Landau.sortedEndpointsSweep_eq L thr init h⟩
  · rw [Landau.sortedEndpointsSweep_eq L thr init h]
    apply Landau.sortNatsFuel_sorted
  · rw [Landau.sortedEndpointsSweep_eq L thr init h]
    exact Landau.sortNatsFuel_perm _
