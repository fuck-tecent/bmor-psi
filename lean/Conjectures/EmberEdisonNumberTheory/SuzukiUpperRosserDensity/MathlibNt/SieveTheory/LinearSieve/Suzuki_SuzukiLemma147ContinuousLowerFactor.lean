import Conjectures.EmberEdisonNumberTheory.SuzukiUpperRosserDensity.MathlibNt.SieveTheory.LinearSieve.Suzuki_SuzukiLowerSieveFactorFirstIntervalIdentity

/-
SPDX-License-Identifier: Apache-2.0
Copyright 2026 UyNewNas.
https://github.com/subfish-zhou/goldbach-lean
Source MathlibNt.SieveTheory.LinearSieve.Suzuki.SuzukiLemma147ContinuousLowerFactor (cached source closure from the current migration snapshot).
Adapted for Goldbach Proofs.
-/

open scoped Classical BigOperators Interval
open Finset

namespace MathlibNt.SieveTheory

open LinearSieve SwitchingPrinciple SuzukiFiniteContinuousLayers
open SwitchingPrinciple.SuzukiLemma144Equation1410
open SwitchingPrinciple.SuzukiLemma144KappaOne

theorem finiteSourceLayer_adaptive_le_suzukiProposition118SourceTMinus
    {H : Section13HatLayers} (hH : Section13HatSourceContract H)
    {α : Type*} (carrier : Finset α) {s : ℝ} (hs : 2 ≤ s) :
    finiteSourceLayer 1 2 (2 * (carrier.card + 1)) s ≤
      suzukiProposition118SourceTMinus s := by
  rw [finiteSourceLayer_two_mul_eq_sum_evenLayers]
  unfold suzukiProposition118SourceTMinus
  exact
    (summable_suzukiProposition118SourceTMinus_of_sourceContract hH hs).sum_le_tsum
      (Finset.range (carrier.card + 1))
      (fun k _ => suzukiLayer_one_two_even_nonneg hs k)

end MathlibNt.SieveTheory
