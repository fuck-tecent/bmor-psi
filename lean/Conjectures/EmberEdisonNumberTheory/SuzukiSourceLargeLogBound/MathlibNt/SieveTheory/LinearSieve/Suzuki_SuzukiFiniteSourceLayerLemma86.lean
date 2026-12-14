import Conjectures.EmberEdisonNumberTheory.SuzukiSourceLargeLogBound.MathlibNt.SieveTheory.LinearSieve.Suzuki_SuzukiFiniteSourceLayerProp93

/-
SPDX-License-Identifier: Apache-2.0
Copyright 2026 UyNewNas.
https://github.com/subfish-zhou/goldbach-lean
Source MathlibNt.SieveTheory.LinearSieve.Suzuki.SuzukiFiniteSourceLayerLemma86 (cached source closure from the current migration snapshot).
Adapted for Goldbach Proofs.
-/

namespace MathlibNt.SieveTheory.SuzukiFiniteContinuousLayers

open Set

noncomputable section

private theorem suzukiParityDomainOne_upperClosed {β : ℝ} {N : ℕ} :
    ∀ {x y : ℝ}, x ∈ suzukiParityDomainOne β N → x ≤ y →
      y ∈ suzukiParityDomainOne β N := by
  intro x y hx hxy
  by_cases hpar : N % 2 = 1
  · simp [suzukiParityDomainOne, KappaOneModel.parityDomain, hpar] at hx ⊢
    exact hx.trans_le hxy
  · have hzero : N % 2 = 0 := by omega
    simp [suzukiParityDomainOne, KappaOneModel.parityDomain, hzero] at hx ⊢
    exact hx.trans hxy

noncomputable def finiteSourceLayerOneClamp
    (β : ℝ) (N : ℕ) (s : ℝ) (t : ℝ) : ℝ :=
  finiteSourceLayer 1 β N (max s t)

@[simp] theorem finiteSourceLayerOneClamp_eq_of_le
    (β : ℝ) (N : ℕ) {s t : ℝ} (hst : s ≤ t) :
    finiteSourceLayerOneClamp β N s t = finiteSourceLayer 1 β N t := by
  simp [finiteSourceLayerOneClamp, max_eq_right hst]

theorem finiteSourceLayerOneClamp_continuous
    {β s : ℝ} (hβ : 1 < β) (N : ℕ)
    (hsdom : s ∈ suzukiParityDomainOne β N) :
    Continuous (finiteSourceLayerOneClamp β N s) := by
  unfold finiteSourceLayerOneClamp
  apply (finiteSourceLayer_continuousOn_parityDomain hβ N).comp_continuous
    (continuous_const.max continuous_id)
  intro t
  exact suzukiParityDomainOne_upperClosed hsdom (le_max_left s t)

end
end MathlibNt.SieveTheory.SuzukiFiniteContinuousLayers

namespace MathlibNt.SieveTheory.SwitchingPrinciple

open MeasureTheory intervalIntegral
open SuzukiFiniteContinuousLayers

end MathlibNt.SieveTheory.SwitchingPrinciple
