import Conjectures.EmberEdisonNumberTheory.SuzukiUpperRosserDensity.MathlibNt.SieveTheory.LinearSieve.Suzuki_SuzukiLemma147LowerFiniteFactor

/-
SPDX-License-Identifier: Apache-2.0
Copyright 2026 UyNewNas.
https://github.com/subfish-zhou/goldbach-lean
Source MathlibNt.SieveTheory.LinearSieve.Suzuki.SuzukiFiniteSourceLayerEvenLimit (cached source closure from the current migration snapshot).
Adapted for Goldbach Proofs.
-/

open scoped Classical BigOperators ENNReal
open Finset

namespace MathlibNt.SieveTheory

open LinearSieve SwitchingPrinciple SuzukiFiniteContinuousLayers

noncomputable def suzukiEvenSourceLowerPartialSum (m : ℕ) (s : ℝ) : ℝ :=
  ∑ k ∈ Finset.range m, suzukiLayer 1 2 (2 * (k + 1)) s

theorem suzukiEvenSourceLowerPartialSum_eq_finiteSourceLayer (m : ℕ) (s : ℝ) :
    suzukiEvenSourceLowerPartialSum m s = finiteSourceLayer 1 2 (2 * m) s := by
  exact (finiteSourceLayer_two_mul_eq_sum_evenLayers m s).symm

theorem suzukiLayer_one_two_even_nonneg {s : ℝ} (hs : 2 ≤ s) (k : ℕ) :
    0 ≤ suzukiLayer 1 2 (2 * (k + 1)) s := by
  apply suzukiLayer_one_nonneg_on_parityDomain (by norm_num : (1 : ℝ) < 2)
  simp [suzukiParityDomainOne,
    SuzukiFiniteContinuousLayers.KappaOneModel.parityDomain, hs]

end MathlibNt.SieveTheory
