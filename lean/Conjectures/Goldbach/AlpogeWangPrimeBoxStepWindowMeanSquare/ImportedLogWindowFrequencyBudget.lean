import Mathlib

-- SPDX-License-Identifier: Apache-2.0
-- Upstream source: AlpogeWangPrimeBoxLogWindowFrequencyBudget
-- Goldbach-Proofs main commit 4ae8577879f14cba64677fc1cb6b31a630b6b7a7; author team109.
-- Original source SHA256 31bad81e09607a243e2b7ec3537203e7b084ce4365ab73034e064e38d7a30078.
-- Adapted with task-local names.

open Set MeasureTheory
namespace StepWindowOwnedWangWindowBudget

noncomputable def arm (a c t : ℝ) := (Ici a).indicator (fun x : ℝ => x^(-2:ℝ)) (t+c)
noncomputable def both (a c t : ℝ) := arm a c t + arm a c (-t)

lemma measure (a c : ℝ) (ha : 0 < a) : Integrable (both a c) ∧ (∫ t, both a c t) = 2/a := by
  let f := (Ici a).indicator (fun x : ℝ => x^(-2:ℝ))
  have hi : Integrable f := by
    apply (integrable_indicator_iff measurableSet_Ici).mpr
    rw [integrableOn_Ici_iff_integrableOn_Ioi]
    exact integrableOn_Ioi_rpow_of_lt (by norm_num) ha
  have hv : (∫ t, f t) = 1/a := by
    dsimp only [f]
    rw [integral_indicator measurableSet_Ici,integral_Ici_eq_integral_Ioi,
      integral_Ioi_rpow_of_lt (by norm_num) ha]
    norm_num [Real.rpow_neg_one]
  have hu : Integrable (arm a c) := (measurePreserving_add_right volume c).integrable_comp_of_integrable hi
  have hn : Integrable (fun t : ℝ => arm a c (-t)) := (Measure.measurePreserving_neg _).integrable_comp_of_integrable hu
  have hu' : (∫ t, arm a c t) = 1/a := (integral_add_right_eq_self f c).trans hv
  refine ⟨hu.add hn,?_⟩
  change (∫ t, arm a c t + arm a c (-t)) = _
  rw [integral_add hu hn,integral_neg_eq_self,hu']; ring

lemma arm_nonneg (a c t : ℝ) (ha : 0 < a) : 0 ≤ arm a c t := by
  classical
  simp only [arm,Set.indicator_apply]; split_ifs with h
  · exact Real.rpow_nonneg (ha.trans_le h).le _
  · rfl

lemma major (a c t : ℝ) (ha : 0 < a) (ht : a ≤ |t|+c) :
    1/(|t|+c)^2 ≤ both a c t := by
  have h (z : ℝ) (hz : a ≤ z+c) : arm a c z = 1/(z+c)^2 := by
    simp only [arm,indicator_of_mem (show z+c ∈ Ici a from hz)]
    rw [Real.rpow_neg (ha.trans_le hz).le]; norm_num [one_div]
  dsimp only [both]
  rcases le_total 0 t with hp|hp
  · rw [abs_of_nonneg hp] at ht ⊢
    linarith [h t ht,arm_nonneg a c (-t) ha]
  · rw [abs_of_nonpos hp] at ht ⊢
    linarith [h (-t) ht,arm_nonneg a c t ha]
end StepWindowOwnedWangWindowBudget
open StepWindowOwnedWangWindowBudget

theorem Conjectures.Goldbach.StepWindowOwnedLogWindowFrequencyBudget : (by
  classical
  exact
    ∀ (F : ℝ → ℂ) (K : ℝ → ℝ) (b H A B T : ℝ),
      Continuous F → 0 ≤ b → 0 < H → 0 ≤ A → 0 ≤ B → 0 ≤ T →
      MeasureTheory.Integrable K → (∀ t, 0 ≤ K t ∧ K t ≤ b^2) →
      (∫ t : ℝ, K t) = b →
      (∀ t : ℝ, H < |t| → K t ≤ 1/|t|^2) →
      (∀ t : ℝ, ‖F t‖ ≤ T) →
      (∀ t : ℝ, |t| ≤ H → ‖F t‖ ≤ A+B/(1+|t|)) →
      MeasureTheory.Integrable (fun t : ℝ => ‖F t‖^2*K t) ∧
      (∫ t : ℝ, ‖F t‖^2*K t) ≤ 2*A^2*b + 4*B^2*b^2 + 2*T^2/H) := by
  intro F K b H A B T hF hb hH hA hB hT hK hbound hint htail hsup hlocal
  let f := fun t : ℝ => ‖F t‖^2*K t
  have hi : Integrable f := by
    apply (hK.const_mul (T^2)).mono' ((hF.norm.pow 2).aestronglyMeasurable.mul hK.aestronglyMeasurable)
    filter_upwards with t
    change ‖‖F t‖^2*K t‖ ≤ _
    rw [Real.norm_eq_abs,abs_of_nonneg (mul_nonneg (sq_nonneg _) (hbound t).1)]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) (hsup t) 2) (hbound t).1
  have hM := StepWindowOwnedWangWindowBudget.measure 1 1 (by norm_num)
  have hN := StepWindowOwnedWangWindowBudget.measure H 0 hH
  have hc := hK.const_mul (2*A^2)
  have hm := hM.1.const_mul (2*B^2*b^2)
  have hn := hN.1.const_mul (T^2)
  refine ⟨hi,?_⟩
  have pt (t : ℝ) : f t ≤ 2*A^2*K t + (2*B^2*b^2)*both 1 1 t + T^2*both H 0 t := by
    have hk := hbound t
    have m0 : 0 ≤ both 1 1 t := add_nonneg (arm_nonneg _ _ _ (by norm_num)) (arm_nonneg _ _ _ (by norm_num))
    have n0 : 0 ≤ both H 0 t := add_nonneg (arm_nonneg _ _ _ hH) (arm_nonneg _ _ _ hH)
    change ‖F t‖^2*K t ≤ _
    by_cases ht : |t| ≤ H
    · have s := pow_le_pow_left₀ (norm_nonneg _) (hlocal t ht) 2
      have base : ‖F t‖^2 ≤ 2*A^2+2*(B/(1+|t|))^2 := by nlinarith [sq_nonneg (A-B/(1+|t|))]
      have m := major 1 1 t (by norm_num) (by linarith [abs_nonneg t])
      rw [add_comm |t| 1] at m
      calc
        _ ≤ (2*A^2+2*(B/(1+|t|))^2)*K t := mul_le_mul_of_nonneg_right base hk.1
        _ ≤ 2*A^2*K t+2*(B/(1+|t|))^2*b^2 := by rw [add_mul]; gcongr; exact hk.2
        _ ≤ _ := by
          have := mul_le_mul_of_nonneg_left m (show 0 ≤ 2*B^2*b^2 by positivity)
          have := mul_nonneg (sq_nonneg T) n0
          rw [div_pow]
          linear_combination (norm := (ring_nf; norm_num)) ‹2*B^2*b^2*(1/(1+|t|)^2) ≤ _› + ‹0 ≤ T^2*both H 0 t›
    · have h := major H 0 t hH (by simpa using (lt_of_not_ge ht).le)
      simp only [add_zero] at h
      have s := mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) (hsup t) 2) ((htail t (lt_of_not_ge ht)).trans h) hk.1 (sq_nonneg _)
      linarith [mul_nonneg (show 0 ≤ 2*A^2 by positivity) hk.1,mul_nonneg (show 0 ≤ 2*B^2*b^2 by positivity) m0]
  have res := integral_mono hi ((hc.add hm).add hn) pt
  change (∫ t, f t) ≤ _
  apply res.trans_eq
  simp only [Pi.add_apply]
  have hcm : Integrable (fun t => 2*A^2*K t+(2*B^2*b^2)*both 1 1 t) := hc.add hm
  rw [integral_add hcm hn]
  rw [integral_add hc hm]
  simp only [integral_const_mul,hint,hM.2,hN.2]
  ring
