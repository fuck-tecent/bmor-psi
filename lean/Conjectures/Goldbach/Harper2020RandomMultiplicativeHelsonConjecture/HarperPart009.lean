import Conjectures.Goldbach.Harper2020RandomMultiplicativeHelsonConjecture.HarperPart005
import Conjectures.Goldbach.Harper2020RandomMultiplicativeHelsonConjecture.HarperPart006
import Conjectures.Goldbach.Harper2020RandomMultiplicativeHelsonConjecture.HarperPart008
import Mathlib.Analysis.Complex.ExponentialBounds

/- Copyright (c) 2026 Christopher Atherfold, Maxim Gerspach, Jad Hamdan.
Released under the Apache License, Version 2.0 (repository LICENSE).
Source: https://github.com/MaximGerspach/low-moments-extended-rademacher
Revision cc21674259519107483483117f4e7fc042c5ad7b. Adapted to the 4.36 library. -/

/- Source: RMF.EulerProduct.TwoPointTiltLaw -/
section HarperUnit49
open MeasureTheory

namespace RMF

variable {a₁ a₂ w : ℂ}

lemma abs_two_localLog_add_le {z : ℂ} (hz : ‖z‖ = 1) (h₁ : ‖a₁‖ ≤ 1 / 5)
    (h₂ : ‖a₂‖ ≤ 1 / 5) :
    |2 * localLog a₁ z + 2 * localLog a₂ z| ≤ 22 / 5 * (‖a₁‖ + ‖a₂‖) := by
  have hb₁ := abs_le.1 (abs_localLog_le_of_norm_le hz h₁)
  have hb₂ := abs_le.1 (abs_localLog_le_of_norm_le hz h₂)
  exact abs_le.2 ⟨by linarith [hb₁.1, hb₂.1], by linarith [hb₁.2, hb₂.2]⟩

lemma abs_exp_two_localLog_add_sub_le {z : ℂ} (hz : ‖z‖ = 1)
    (hA : ‖a₁‖ + ‖a₂‖ ≤ 1 / 5) :
    |Real.exp (2 * localLog a₁ z + 2 * localLog a₂ z)
        - (1 + 2 * (z * a₁).re + 2 * (z * a₂).re)| ≤ 32 * (‖a₁‖ + ‖a₂‖) ^ 2 := by
  have hn₁ : (0 : ℝ) ≤ ‖a₁‖ := norm_nonneg a₁
  have hn₂ : (0 : ℝ) ≤ ‖a₂‖ := norm_nonneg a₂
  have hg : |2 * localLog a₁ z + 2 * localLog a₂ z| ≤ 22 / 5 * (‖a₁‖ + ‖a₂‖) :=
    abs_two_localLog_add_le hz (by linarith) (by linarith)
  have hg1 : |2 * localLog a₁ z + 2 * localLog a₂ z| ≤ 1 := le_trans hg (by linarith)
  have hexp := abs_le.1 (Real.abs_exp_sub_one_sub_id_le hg1)
  have hr₁ := abs_le.1 (abs_localLog_sub_re_le hz (show ‖a₁‖ ≤ 1 / 5 by linarith))
  have hr₂ := abs_le.1 (abs_localLog_sub_re_le hz (show ‖a₂‖ ≤ 1 / 5 by linarith))
  have hgsq : (2 * localLog a₁ z + 2 * localLog a₂ z) ^ 2
      ≤ (22 / 5) ^ 2 * (‖a₁‖ + ‖a₂‖) ^ 2 := by
    nlinarith [sq_abs (2 * localLog a₁ z + 2 * localLog a₂ z),
      abs_nonneg (2 * localLog a₁ z + 2 * localLog a₂ z)]
  have hsq : ‖a₁‖ ^ 2 + ‖a₂‖ ^ 2 ≤ (‖a₁‖ + ‖a₂‖) ^ 2 := by nlinarith
  refine abs_le.2 ⟨?_, ?_⟩ <;>
    nlinarith [hexp.1, hexp.2, hr₁.1, hr₁.2, hr₂.1, hr₂.2, hgsq, hsq]

lemma abs_exp_two_localLog_add_sub_one_le {z : ℂ} (hz : ‖z‖ = 1)
    (hA : ‖a₁‖ + ‖a₂‖ ≤ 1 / 5) :
    |Real.exp (2 * localLog a₁ z + 2 * localLog a₂ z) - 1| ≤ 44 / 5 * (‖a₁‖ + ‖a₂‖) := by
  have hn₁ : (0 : ℝ) ≤ ‖a₁‖ := norm_nonneg a₁
  have hn₂ : (0 : ℝ) ≤ ‖a₂‖ := norm_nonneg a₂
  have hg : |2 * localLog a₁ z + 2 * localLog a₂ z| ≤ 22 / 5 * (‖a₁‖ + ‖a₂‖) :=
    abs_two_localLog_add_le hz (by linarith) (by linarith)
  have hgle := abs_le.1 hg
  have hg1 : |2 * localLog a₁ z + 2 * localLog a₂ z| ≤ 1 := le_trans hg (by linarith)
  have hexp := abs_le.1 (Real.abs_exp_sub_one_sub_id_le hg1)
  have hgsq : (2 * localLog a₁ z + 2 * localLog a₂ z) ^ 2 ≤ 22 / 5 * (‖a₁‖ + ‖a₂‖) := by
    nlinarith [sq_abs (2 * localLog a₁ z + 2 * localLog a₂ z),
      abs_nonneg (2 * localLog a₁ z + 2 * localLog a₂ z)]
  exact abs_le.2 ⟨by linarith [hexp.1, hgle.1], by linarith [hexp.2, hgle.2]⟩

lemma one_third_le_exp_two_localLog_add {z : ℂ} (hz : ‖z‖ = 1)
    (hA : ‖a₁‖ + ‖a₂‖ ≤ 1 / 5) :
    1 / 3 ≤ Real.exp (2 * localLog a₁ z + 2 * localLog a₂ z) := by
  have hn₁ : (0 : ℝ) ≤ ‖a₁‖ := norm_nonneg a₁
  have hn₂ : (0 : ℝ) ≤ ‖a₂‖ := norm_nonneg a₂
  have hg : |2 * localLog a₁ z + 2 * localLog a₂ z| ≤ 22 / 5 * (‖a₁‖ + ‖a₂‖) :=
    abs_two_localLog_add_le hz (by linarith) (by linarith)
  have hg1 : -1 ≤ 2 * localLog a₁ z + 2 * localLog a₂ z :=
    (abs_le.1 (le_trans hg (by linarith : 22 / 5 * (‖a₁‖ + ‖a₂‖) ≤ 1))).1
  have hpos : (0 : ℝ) < Real.exp 1 := Real.exp_pos 1
  have h9 : Real.exp 1 < 2.7182818286 := Real.exp_one_lt_d9
  have hinv : (1 : ℝ) / 3 ≤ (Real.exp 1)⁻¹ := by
    have hmul : (Real.exp 1)⁻¹ * Real.exp 1 = 1 := inv_mul_cancel₀ hpos.ne'
    nlinarith [inv_pos.2 hpos]
  calc (1 : ℝ) / 3 ≤ (Real.exp 1)⁻¹ := hinv
    _ = Real.exp (-1 : ℝ) := by rw [Real.exp_neg]
    _ ≤ Real.exp (2 * localLog a₁ z + 2 * localLog a₂ z) := Real.exp_le_exp.2 hg1

lemma exp_two_localLog_add_le_three {z : ℂ} (hz : ‖z‖ = 1)
    (hA : ‖a₁‖ + ‖a₂‖ ≤ 1 / 5) :
    Real.exp (2 * localLog a₁ z + 2 * localLog a₂ z) ≤ 3 := by
  have hn₁ : (0 : ℝ) ≤ ‖a₁‖ := norm_nonneg a₁
  have hn₂ : (0 : ℝ) ≤ ‖a₂‖ := norm_nonneg a₂
  have hg : |2 * localLog a₁ z + 2 * localLog a₂ z| ≤ 22 / 5 * (‖a₁‖ + ‖a₂‖) :=
    abs_two_localLog_add_le hz (by linarith) (by linarith)
  have hg1 : 2 * localLog a₁ z + 2 * localLog a₂ z ≤ 1 :=
    (abs_le.1 (le_trans hg (by linarith : 22 / 5 * (‖a₁‖ + ‖a₂‖) ≤ 1))).2
  have h9 : Real.exp 1 < 2.7182818286 := Real.exp_one_lt_d9
  linarith [Real.exp_le_exp.2 hg1]

lemma abs_localLog_mul_exp_sub_one_sub_re_le {z : ℂ} (hz : ‖z‖ = 1)
    (hA : ‖a₁‖ + ‖a₂‖ ≤ 1 / 5) (hw : ‖w‖ ≤ 1 / 5) :
    |localLog w z * (Real.exp (2 * localLog a₁ z + 2 * localLog a₂ z) - 1)
        - (z * w).re * (2 * (z * a₁).re + 2 * (z * a₂).re)|
      ≤ 53 * ‖w‖ ^ 2 * (‖a₁‖ + ‖a₂‖) + 32 * ‖w‖ * (‖a₁‖ + ‖a₂‖) ^ 2 := by
  have hn₁ : (0 : ℝ) ≤ ‖a₁‖ := norm_nonneg a₁
  have hn₂ : (0 : ℝ) ≤ ‖a₂‖ := norm_nonneg a₂
  have hw0 : (0 : ℝ) ≤ ‖w‖ := norm_nonneg w
  have hL := abs_localLog_sub_re_le hz hw
  have hE1 := abs_exp_two_localLog_add_sub_one_le hz hA
  have hE2 := abs_exp_two_localLog_add_sub_le hz hA
  have hre : |(z * w).re| ≤ ‖w‖ :=
    (Complex.abs_re_le_norm _).trans_eq (by rw [norm_mul, hz, one_mul])
  have hsplit : localLog w z * (Real.exp (2 * localLog a₁ z + 2 * localLog a₂ z) - 1)
      - (z * w).re * (2 * (z * a₁).re + 2 * (z * a₂).re)
      = (localLog w z - (z * w).re)
          * (Real.exp (2 * localLog a₁ z + 2 * localLog a₂ z) - 1)
        + (z * w).re * ((Real.exp (2 * localLog a₁ z + 2 * localLog a₂ z)
            - (1 + 2 * (z * a₁).re + 2 * (z * a₂).re))) := by ring
  rw [hsplit]
  refine le_trans (abs_add_le _ _) ?_
  rw [abs_mul, abs_mul]
  have h1 : |localLog w z - (z * w).re|
      * |Real.exp (2 * localLog a₁ z + 2 * localLog a₂ z) - 1|
      ≤ 6 * ‖w‖ ^ 2 * (44 / 5 * (‖a₁‖ + ‖a₂‖)) :=
    mul_le_mul hL hE1 (abs_nonneg _) (by positivity)
  have h2 : |(z * w).re| * |Real.exp (2 * localLog a₁ z + 2 * localLog a₂ z)
        - (1 + 2 * (z * a₁).re + 2 * (z * a₂).re)|
      ≤ ‖w‖ * (32 * (‖a₁‖ + ‖a₂‖) ^ 2) :=
    mul_le_mul hre hE2 (abs_nonneg _) hw0
  nlinarith

lemma integrable_exp_two_localLog_add (hA : ‖a₁‖ + ‖a₂‖ ≤ 1 / 5) :
    Integrable (fun z => Real.exp (2 * localLog a₁ z + 2 * localLog a₂ z)) steinhausLaw := by
  refine integrable_of_norm_le_steinhausLaw ?_ 3 ?_
  · exact ((((measurable_localLog a₁).const_mul 2).add
      ((measurable_localLog a₂).const_mul 2)).exp).aestronglyMeasurable
  · filter_upwards [norm_eq_one_steinhausLaw] with z hz
    rw [Real.norm_eq_abs, abs_of_nonneg (Real.exp_nonneg _)]
    exact exp_two_localLog_add_le_three hz hA

lemma integrable_localLog_steinhausLaw (hw : ‖w‖ ≤ 1 / 5) :
    Integrable (localLog w) steinhausLaw := by
  refine integrable_of_norm_le_steinhausLaw (measurable_localLog w).aestronglyMeasurable
    (11 / 5 * ‖w‖) ?_
  filter_upwards [norm_eq_one_steinhausLaw] with z hz
  rw [Real.norm_eq_abs]
  exact abs_localLog_le_of_norm_le hz hw

lemma integrable_localLog_mul_exp_sub_one (hA : ‖a₁‖ + ‖a₂‖ ≤ 1 / 5) (hw : ‖w‖ ≤ 1 / 5) :
    Integrable (fun z => localLog w z
      * (Real.exp (2 * localLog a₁ z + 2 * localLog a₂ z) - 1)) steinhausLaw := by
  refine integrable_of_norm_le_steinhausLaw ?_ (11 / 5 * ‖w‖ * 4) ?_
  · exact ((measurable_localLog w).mul
      (((((measurable_localLog a₁).const_mul 2).add
        ((measurable_localLog a₂).const_mul 2)).exp).sub
          measurable_const)).aestronglyMeasurable
  · filter_upwards [norm_eq_one_steinhausLaw] with z hz
    rw [Real.norm_eq_abs, abs_mul]
    have h1 := abs_localLog_le_of_norm_le hz hw
    have h2 := exp_two_localLog_add_le_three hz hA
    have h3 : (0 : ℝ) ≤ Real.exp (2 * localLog a₁ z + 2 * localLog a₂ z) := Real.exp_nonneg _
    have h4 : |Real.exp (2 * localLog a₁ z + 2 * localLog a₂ z) - 1| ≤ 4 :=
      abs_le.2 ⟨by linarith, by linarith⟩
    nlinarith [abs_nonneg (localLog w z), norm_nonneg w]

lemma abs_integral_exp_two_localLog_add_sub_one_le (hA : ‖a₁‖ + ‖a₂‖ ≤ 1 / 5) :
    |(∫ z, Real.exp (2 * localLog a₁ z + 2 * localLog a₂ z) ∂steinhausLaw) - 1|
      ≤ 32 * (‖a₁‖ + ‖a₂‖) ^ 2 := by
  have hre : ∀ c : ℂ, Integrable (fun z : ℂ => (z * c).re) steinhausLaw := fun c =>
    integrable_of_norm_le_steinhausLaw (by fun_prop) ‖c‖ (by
      filter_upwards [norm_eq_one_steinhausLaw] with z hz
      rw [Real.norm_eq_abs]
      exact (Complex.abs_re_le_norm _).trans_eq (by rw [norm_mul, hz, one_mul]))
  have hE := integrable_exp_two_localLog_add (a₁ := a₁) (a₂ := a₂) hA
  have hzero : ∀ c : ℂ, (∫ z : ℂ, 2 * (z * c).re ∂steinhausLaw) = 0 := by
    intro c
    rw [integral_const_mul, integral_re_mul_steinhausLaw, mul_zero]
  have hi0 : Integrable (fun z : ℂ => (1 : ℝ) + 2 * (z * a₁).re) steinhausLaw :=
    (integrable_const 1).add ((hre a₁).const_mul 2)
  have hi1 : Integrable
      (fun z : ℂ => (1 : ℝ) + 2 * (z * a₁).re + 2 * (z * a₂).re) steinhausLaw :=
    hi0.add ((hre a₂).const_mul 2)
  have e1 : (∫ z : ℂ, ((1 : ℝ) + 2 * (z * a₁).re + 2 * (z * a₂).re) ∂steinhausLaw)
      = (∫ z : ℂ, ((1 : ℝ) + 2 * (z * a₁).re) ∂steinhausLaw)
        + ∫ z : ℂ, 2 * (z * a₂).re ∂steinhausLaw :=
    integral_add hi0 ((hre a₂).const_mul 2)
  have e2 : (∫ z : ℂ, ((1 : ℝ) + 2 * (z * a₁).re) ∂steinhausLaw)
      = (∫ _ : ℂ, (1 : ℝ) ∂steinhausLaw) + ∫ z : ℂ, 2 * (z * a₁).re ∂steinhausLaw :=
    integral_add (integrable_const 1) ((hre a₁).const_mul 2)
  have hint1 : (∫ z : ℂ, ((1 : ℝ) + 2 * (z * a₁).re + 2 * (z * a₂).re) ∂steinhausLaw)
      = 1 := by
    rw [e1, e2, hzero a₁, hzero a₂]
    simp
  have hsplit : (∫ z, (Real.exp (2 * localLog a₁ z + 2 * localLog a₂ z)
        - (1 + 2 * (z * a₁).re + 2 * (z * a₂).re)) ∂steinhausLaw)
      = (∫ z, Real.exp (2 * localLog a₁ z + 2 * localLog a₂ z) ∂steinhausLaw) - 1 := by
    rw [integral_sub hE hi1, hint1]
  rw [← hsplit]
  have hbd : ‖∫ z, (Real.exp (2 * localLog a₁ z + 2 * localLog a₂ z)
      - (1 + 2 * (z * a₁).re + 2 * (z * a₂).re)) ∂steinhausLaw‖
      ≤ 32 * (‖a₁‖ + ‖a₂‖) ^ 2 * steinhausLaw.real Set.univ := by
    refine norm_integral_le_of_norm_le_const ?_
    filter_upwards [norm_eq_one_steinhausLaw] with z hz
    rw [Real.norm_eq_abs]
    exact abs_exp_two_localLog_add_sub_le hz hA
  rw [probReal_univ, mul_one, Real.norm_eq_abs] at hbd
  exact hbd

lemma one_third_le_integral_exp_two_localLog_add (hA : ‖a₁‖ + ‖a₂‖ ≤ 1 / 5) :
    1 / 3 ≤ ∫ z, Real.exp (2 * localLog a₁ z + 2 * localLog a₂ z) ∂steinhausLaw := by
  have hE := integrable_exp_two_localLog_add (a₁ := a₁) (a₂ := a₂) hA
  have h : (∫ _ : ℂ, (1 / 3 : ℝ) ∂steinhausLaw)
      ≤ ∫ z, Real.exp (2 * localLog a₁ z + 2 * localLog a₂ z) ∂steinhausLaw := by
    refine integral_mono_ae (integrable_const _) hE ?_
    filter_upwards [norm_eq_one_steinhausLaw] with z hz
    exact one_third_le_exp_two_localLog_add hz hA
  simpa using h

lemma abs_integral_localLog_mul_exp_sub_le (hA : ‖a₁‖ + ‖a₂‖ ≤ 1 / 5) (hw : ‖w‖ ≤ 1 / 5) :
    |(∫ z, localLog w z * Real.exp (2 * localLog a₁ z + 2 * localLog a₂ z) ∂steinhausLaw)
        - ((w * (starRingEnd ℂ) a₁).re + (w * (starRingEnd ℂ) a₂).re)|
      ≤ 53 * ‖w‖ ^ 2 * (‖a₁‖ + ‖a₂‖) + 32 * ‖w‖ * (‖a₁‖ + ‖a₂‖) ^ 2 := by
  have hprod : ∀ c : ℂ, Integrable (fun z : ℂ => (z * w).re * (z * c).re) steinhausLaw :=
    fun c => integrable_of_norm_le_steinhausLaw (by fun_prop) (‖w‖ * ‖c‖) (by
      filter_upwards [norm_eq_one_steinhausLaw] with z hz
      have e₀ : |(z * w).re| ≤ ‖w‖ :=
        (Complex.abs_re_le_norm _).trans_eq (by rw [norm_mul, hz, one_mul])
      have e₁ : |(z * c).re| ≤ ‖c‖ :=
        (Complex.abs_re_le_norm _).trans_eq (by rw [norm_mul, hz, one_mul])
      rw [Real.norm_eq_abs, abs_mul]
      exact mul_le_mul e₀ e₁ (abs_nonneg _) (norm_nonneg w))
  
  have hcross : Integrable (fun z : ℂ => (z * w).re * (2 * (z * a₁).re + 2 * (z * a₂).re))
      steinhausLaw := by
    have hrw : (fun z : ℂ => (z * w).re * (2 * (z * a₁).re + 2 * (z * a₂).re))
        = fun z : ℂ => 2 * ((z * w).re * (z * a₁).re) + 2 * ((z * w).re * (z * a₂).re) := by
      funext z; ring
    rw [hrw]
    exact ((hprod a₁).const_mul 2).add ((hprod a₂).const_mul 2)
  have hmain : (∫ z, (z * w).re * (2 * (z * a₁).re + 2 * (z * a₂).re) ∂steinhausLaw)
      = (w * (starRingEnd ℂ) a₁).re + (w * (starRingEnd ℂ) a₂).re := by
    have hrw : (fun z : ℂ => (z * w).re * (2 * (z * a₁).re + 2 * (z * a₂).re))
        = fun z : ℂ => 2 * ((z * w).re * (z * a₁).re) + 2 * ((z * w).re * (z * a₂).re) := by
      funext z; ring
    rw [hrw]
    have e1 : (∫ z : ℂ, (2 * ((z * w).re * (z * a₁).re)
          + 2 * ((z * w).re * (z * a₂).re)) ∂steinhausLaw)
        = (∫ z : ℂ, 2 * ((z * w).re * (z * a₁).re) ∂steinhausLaw)
          + ∫ z : ℂ, 2 * ((z * w).re * (z * a₂).re) ∂steinhausLaw :=
      integral_add ((hprod a₁).const_mul 2) ((hprod a₂).const_mul 2)
    rw [e1, integral_const_mul, integral_const_mul, integral_re_mul_mul_re_steinhausLaw,
      integral_re_mul_mul_re_steinhausLaw]
    ring
  
  have hzero : (∫ z, localLog w z ∂steinhausLaw) = 0 :=
    integral_localLog_eq_zero (by linarith [norm_nonneg w])
  have hcent := integrable_localLog_mul_exp_sub_one (a₁ := a₁) (a₂ := a₂) (w := w) hA hw
  have hL := integrable_localLog_steinhausLaw (w := w) hw
  have hdecomp : (∫ z, localLog w z
        * Real.exp (2 * localLog a₁ z + 2 * localLog a₂ z) ∂steinhausLaw)
      = ∫ z, localLog w z
        * (Real.exp (2 * localLog a₁ z + 2 * localLog a₂ z) - 1) ∂steinhausLaw := by
    have hrw : (fun z => localLog w z * Real.exp (2 * localLog a₁ z + 2 * localLog a₂ z))
        = fun z => localLog w z
            * (Real.exp (2 * localLog a₁ z + 2 * localLog a₂ z) - 1) + localLog w z := by
      funext z; ring
    rw [hrw]
    have e2 : (∫ z : ℂ, (localLog w z
          * (Real.exp (2 * localLog a₁ z + 2 * localLog a₂ z) - 1) + localLog w z)
          ∂steinhausLaw)
        = (∫ z : ℂ, localLog w z
            * (Real.exp (2 * localLog a₁ z + 2 * localLog a₂ z) - 1) ∂steinhausLaw)
          + ∫ z : ℂ, localLog w z ∂steinhausLaw := integral_add hcent hL
    rw [e2, hzero, add_zero]
  rw [hdecomp, ← hmain, ← integral_sub hcent hcross]
  have hbd : ‖∫ z, (localLog w z
      * (Real.exp (2 * localLog a₁ z + 2 * localLog a₂ z) - 1)
      - (z * w).re * (2 * (z * a₁).re + 2 * (z * a₂).re)) ∂steinhausLaw‖
      ≤ (53 * ‖w‖ ^ 2 * (‖a₁‖ + ‖a₂‖) + 32 * ‖w‖ * (‖a₁‖ + ‖a₂‖) ^ 2)
        * steinhausLaw.real Set.univ := by
    refine norm_integral_le_of_norm_le_const ?_
    filter_upwards [norm_eq_one_steinhausLaw] with z hz
    rw [Real.norm_eq_abs]
    exact abs_localLog_mul_exp_sub_one_sub_re_le hz hA hw
  rw [probReal_univ, mul_one, Real.norm_eq_abs] at hbd
  exact hbd

theorem abs_integral_localLog_tilted_pair_sub_le (hA : ‖a₁‖ + ‖a₂‖ ≤ 1 / 5)
    (hw : ‖w‖ ≤ 1 / 5) :
    |(∫ z, localLog w z
          ∂(steinhausLaw.tilted fun z => 2 * localLog a₁ z + 2 * localLog a₂ z))
        - ((w * (starRingEnd ℂ) a₁).re + (w * (starRingEnd ℂ) a₂).re)|
      ≤ 160 * ‖w‖ ^ 2 * (‖a₁‖ + ‖a₂‖) + 120 * ‖w‖ * (‖a₁‖ + ‖a₂‖) ^ 2 := by
  have hn₁ : (0 : ℝ) ≤ ‖a₁‖ := norm_nonneg a₁
  have hn₂ : (0 : ℝ) ≤ ‖a₂‖ := norm_nonneg a₂
  have hw0 : (0 : ℝ) ≤ ‖w‖ := norm_nonneg w
  obtain ⟨Z, hZdef⟩ : ∃ Z : ℝ,
      Z = ∫ z, Real.exp (2 * localLog a₁ z + 2 * localLog a₂ z) ∂steinhausLaw := ⟨_, rfl⟩
  obtain ⟨N, hNdef⟩ : ∃ N : ℝ, N = ∫ z, localLog w z
      * Real.exp (2 * localLog a₁ z + 2 * localLog a₂ z) ∂steinhausLaw := ⟨_, rfl⟩
  obtain ⟨M, hMdef⟩ : ∃ M : ℝ,
      M = (w * (starRingEnd ℂ) a₁).re + (w * (starRingEnd ℂ) a₂).re := ⟨_, rfl⟩
  have hZ3 : 1 / 3 ≤ Z := by
    rw [hZdef]; exact one_third_le_integral_exp_two_localLog_add hA
  have hZ1 : |Z - 1| ≤ 32 * (‖a₁‖ + ‖a₂‖) ^ 2 := by
    rw [hZdef]; exact abs_integral_exp_two_localLog_add_sub_one_le hA
  have hN : |N - M| ≤ 53 * ‖w‖ ^ 2 * (‖a₁‖ + ‖a₂‖) + 32 * ‖w‖ * (‖a₁‖ + ‖a₂‖) ^ 2 := by
    rw [hNdef, hMdef]; exact abs_integral_localLog_mul_exp_sub_le hA hw
  have hM : |M| ≤ ‖w‖ * (‖a₁‖ + ‖a₂‖) := by
    have e₁ : |(w * (starRingEnd ℂ) a₁).re| ≤ ‖w‖ * ‖a₁‖ := by
      refine (Complex.abs_re_le_norm _).trans_eq ?_
      rw [norm_mul, Complex.norm_conj]
    have e₂ : |(w * (starRingEnd ℂ) a₂).re| ≤ ‖w‖ * ‖a₂‖ := by
      refine (Complex.abs_re_le_norm _).trans_eq ?_
      rw [norm_mul, Complex.norm_conj]
    have h₁ := abs_le.1 e₁
    have h₂ := abs_le.1 e₂
    rw [hMdef]
    exact abs_le.2 ⟨by nlinarith, by nlinarith⟩
  
  have hquot : (∫ z, localLog w z
        ∂(steinhausLaw.tilted fun z => 2 * localLog a₁ z + 2 * localLog a₂ z)) = N / Z := by
    rw [hNdef, hZdef, integral_tilted, ← integral_div]
    refine integral_congr_ae (Filter.Eventually.of_forall fun z => ?_)
    simp only [smul_eq_mul]
    ring
  rw [hquot, ← hMdef]
  
  have hZpos : (0 : ℝ) < Z := by linarith
  have hrw : N / Z - M = (N - M * Z) / Z := by field_simp
  rw [hrw, abs_div, abs_of_pos hZpos, div_le_iff₀ hZpos]
  have hMZ : |M * (Z - 1)| ≤ ‖w‖ * (‖a₁‖ + ‖a₂‖) * (32 * (‖a₁‖ + ‖a₂‖) ^ 2) := by
    rw [abs_mul]
    exact mul_le_mul hM hZ1 (abs_nonneg _) (by positivity)
  have hB0 : (0 : ℝ)
      ≤ 160 * ‖w‖ ^ 2 * (‖a₁‖ + ‖a₂‖) + 120 * ‖w‖ * (‖a₁‖ + ‖a₂‖) ^ 2 := by positivity
  have hBZ : (160 * ‖w‖ ^ 2 * (‖a₁‖ + ‖a₂‖) + 120 * ‖w‖ * (‖a₁‖ + ‖a₂‖) ^ 2) * (1 / 3)
      ≤ (160 * ‖w‖ ^ 2 * (‖a₁‖ + ‖a₂‖) + 120 * ‖w‖ * (‖a₁‖ + ‖a₂‖) ^ 2) * Z :=
    mul_le_mul_of_nonneg_left hZ3 hB0
  have hA0 : (0 : ℝ) ≤ ‖a₁‖ + ‖a₂‖ := by linarith
  have hprod : (0 : ℝ) ≤ ‖w‖ * ((‖a₁‖ + ‖a₂‖) * (‖a₁‖ + ‖a₂‖)) :=
    mul_nonneg hw0 (mul_nonneg hA0 hA0)
  have hcube : ‖w‖ * (‖a₁‖ + ‖a₂‖) * (32 * (‖a₁‖ + ‖a₂‖) ^ 2)
      ≤ 32 / 5 * (‖w‖ * (‖a₁‖ + ‖a₂‖) ^ 2) := by
    nlinarith [mul_nonneg hprod (sub_nonneg.2 hA)]
  have h1 := abs_le.1 hN
  have h2 := abs_le.1 hMZ
  exact abs_le.2 ⟨by nlinarith [h1.1, h2.2], by nlinarith [h1.2, h2.1]⟩

lemma isProbabilityMeasure_tilted_localLog_pair (hA : ‖a₁‖ + ‖a₂‖ ≤ 1 / 5) :
    IsProbabilityMeasure (steinhausLaw.tilted fun z => 2 * localLog a₁ z + 2 * localLog a₂ z) :=
  isProbabilityMeasure_tilted (integrable_exp_two_localLog_add hA)

lemma ae_norm_eq_one_tilted_pair :
    ∀ᵐ z ∂(steinhausLaw.tilted fun z => 2 * localLog a₁ z + 2 * localLog a₂ z), ‖z‖ = 1 :=
  (tilted_absolutelyContinuous steinhausLaw _) norm_eq_one_steinhausLaw

theorem abs_integral_localLog_sq_tilted_pair_sub_le (hA : ‖a₁‖ + ‖a₂‖ ≤ 1 / 5)
    (hw : ‖w‖ ≤ 1 / 5) :
    |(∫ z, localLog w z ^ 2
          ∂(steinhausLaw.tilted fun z => 2 * localLog a₁ z + 2 * localLog a₂ z)) - ‖w‖ ^ 2 / 2|
      ≤ 20 * ‖w‖ ^ 3 + 240 * ‖w‖ ^ 2 * (‖a₁‖ + ‖a₂‖) := by
  have hn₁ : ‖a₁‖ ≤ 1 / 5 := by linarith [norm_nonneg a₂]
  have hn₂ : ‖a₂‖ ≤ 1 / 5 := by linarith [norm_nonneg a₁]
  have hlt₁ : ‖a₁‖ < 1 := by linarith
  have hw0 : (0 : ℝ) ≤ ‖w‖ := norm_nonneg w
  
  have hsplit : (steinhausLaw.tilted fun z => 2 * localLog a₁ z + 2 * localLog a₂ z)
      = (steinhausLaw.tilted fun z => 2 * localLog a₁ z).tilted
          (fun z => 2 * localLog a₂ z) := by
    rw [tilted_tilted (integrable_exp_two_localLog hlt₁)]
    rfl
  have hprob := isProbabilityMeasure_tilted_localLog hlt₁
  
  have hg : ∀ᵐ z ∂(steinhausLaw.tilted fun z => 2 * localLog a₁ z),
      |2 * localLog a₂ z| ≤ 22 / 5 * ‖a₂‖ := by
    filter_upwards [ae_abs_localLog_le_tilted (a := a₁) hn₂] with z hz
    rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
    linarith
  have hf : ∀ᵐ z ∂(steinhausLaw.tilted fun z => 2 * localLog a₁ z),
      |localLog w z ^ 2| ≤ 121 / 25 * ‖w‖ ^ 2 := by
    filter_upwards [ae_abs_localLog_le_tilted (a := a₁) hw] with z hz
    rw [abs_pow]
    nlinarith [abs_nonneg (localLog w z)]
  have hpert := abs_integral_tilted_sub_integral_le (by positivity)
    (by linarith : 22 / 5 * ‖a₂‖ ≤ 1) (by positivity)
    ((measurable_localLog a₂).const_mul 2).aestronglyMeasurable
    ((measurable_localLog w).pow_const 2).aestronglyMeasurable hg hf
  have hone := abs_integral_localLog_sq_tilted_sub_le hlt₁ hw
  
  have he : 4 * Real.exp 1 ≤ 11 := by
    have := Real.exp_one_lt_d9
    linarith
  have hprod : (0 : ℝ) ≤ 22 / 5 * ‖a₂‖ * (121 / 25 * ‖w‖ ^ 2) := by positivity
  have hpert' : |(∫ z, localLog w z ^ 2
        ∂((steinhausLaw.tilted fun z => 2 * localLog a₁ z).tilted
          fun z => 2 * localLog a₂ z))
      - ∫ z, localLog w z ^ 2 ∂(steinhausLaw.tilted fun z => 2 * localLog a₁ z)|
      ≤ 11 * (22 / 5 * ‖a₂‖) * (121 / 25 * ‖w‖ ^ 2) := by
    refine hpert.trans ?_
    nlinarith [hprod]
  rw [hsplit]
  have h1 := abs_le.1 hpert'
  have h2 := abs_le.1 hone
  have hsq₁ : ‖a₁‖ ^ 2 ≤ 1 / 5 * ‖a₁‖ := by nlinarith [norm_nonneg a₁]
  refine abs_le.2 ⟨by nlinarith [h1.1, h2.1, norm_nonneg a₁, norm_nonneg a₂],
    by nlinarith [h1.2, h2.2, norm_nonneg a₁, norm_nonneg a₂]⟩

theorem integral_abs_localLog_cube_tilted_pair_le (hA : ‖a₁‖ + ‖a₂‖ ≤ 1 / 5)
    (hw : ‖w‖ ≤ 1 / 5) :
    (∫ z, |localLog w z| ^ 3 ∂(steinhausLaw.tilted fun z => 2 * localLog a₁ z + 2 * localLog a₂ z))
      ≤ (11 / 5 : ℝ) ^ 3 * ‖w‖ ^ 3 := by
  have hprob := isProbabilityMeasure_tilted_localLog_pair hA
  have hm : Measurable fun z : ℂ => |localLog w z| ^ 3 := by
    simp only [← Real.norm_eq_abs]
    exact ((measurable_localLog w).norm).pow_const 3
  have hpt : ∀ᵐ z ∂(steinhausLaw.tilted fun z => 2 * localLog a₁ z + 2 * localLog a₂ z),
      |localLog w z| ^ 3 ≤ (11 / 5 : ℝ) ^ 3 * ‖w‖ ^ 3 := by
    filter_upwards [ae_norm_eq_one_tilted_pair (a₁ := a₁) (a₂ := a₂)] with z hz
    calc |localLog w z| ^ 3 ≤ (11 / 5 * ‖w‖) ^ 3 :=
          pow_le_pow_left₀ (abs_nonneg _) (abs_localLog_le_of_norm_le hz hw) 3
      _ = (11 / 5 : ℝ) ^ 3 * ‖w‖ ^ 3 := by ring
  calc (∫ z, |localLog w z| ^ 3
        ∂(steinhausLaw.tilted fun z => 2 * localLog a₁ z + 2 * localLog a₂ z))
      ≤ ∫ _z : ℂ, (11 / 5 : ℝ) ^ 3 * ‖w‖ ^ 3
        ∂(steinhausLaw.tilted fun z => 2 * localLog a₁ z + 2 * localLog a₂ z) :=
        integral_mono_of_nonneg (.of_forall fun _ => by positivity) (integrable_const _) hpt
    _ = (11 / 5 : ℝ) ^ 3 * ‖w‖ ^ 3 := by simp

theorem abs_integral_localLog_mul_tilted_pair_sub_le {w₁ w₂ : ℂ}
    (hA : ‖a₁‖ + ‖a₂‖ ≤ 1 / 5) (h₁ : ‖w₁‖ ≤ 1 / 5) (h₂ : ‖w₂‖ ≤ 1 / 5) :
    |(∫ z, localLog w₁ z * localLog w₂ z
          ∂(steinhausLaw.tilted fun z => 2 * localLog a₁ z + 2 * localLog a₂ z))
        - (w₁ * (starRingEnd ℂ) w₂).re / 2|
      ≤ 20 * (‖w₁‖ ^ 3 + ‖w₂‖ ^ 3) + 240 * (‖w₁‖ * ‖w₂‖) * (‖a₁‖ + ‖a₂‖) := by
  have hn₁ : ‖a₁‖ ≤ 1 / 5 := by linarith [norm_nonneg a₂]
  have hn₂ : ‖a₂‖ ≤ 1 / 5 := by linarith [norm_nonneg a₁]
  have hg : ∀ᵐ z ∂steinhausLaw, |2 * localLog a₁ z + 2 * localLog a₂ z|
      ≤ 22 / 5 * (‖a₁‖ + ‖a₂‖) := by
    filter_upwards [norm_eq_one_steinhausLaw] with z hz
    exact abs_two_localLog_add_le hz hn₁ hn₂
  have hf : ∀ᵐ z ∂steinhausLaw, |localLog w₁ z * localLog w₂ z|
      ≤ 121 / 25 * (‖w₁‖ * ‖w₂‖) := by
    filter_upwards [norm_eq_one_steinhausLaw] with z hz
    rw [abs_mul]
    exact (mul_le_mul (abs_localLog_le_of_norm_le hz h₁) (abs_localLog_le_of_norm_le hz h₂)
      (abs_nonneg _) (by positivity)).trans_eq (by ring)
  have hpert := abs_integral_tilted_sub_integral_le (by positivity)
    (by linarith : 22 / 5 * (‖a₁‖ + ‖a₂‖) ≤ 1) (by positivity)
    (((measurable_localLog a₁).const_mul 2).add
      ((measurable_localLog a₂).const_mul 2)).aestronglyMeasurable
    ((measurable_localLog w₁).mul (measurable_localLog w₂)).aestronglyMeasurable hg hf
  
  have he : 4 * Real.exp 1 ≤ 11 := by
    have := Real.exp_one_lt_d9
    linarith
  have hprod : (0 : ℝ) ≤ (‖a₁‖ + ‖a₂‖) * (‖w₁‖ * ‖w₂‖) := by positivity
  have hbound : |(∫ z, localLog w₁ z * localLog w₂ z
        ∂(steinhausLaw.tilted fun z => 2 * localLog a₁ z + 2 * localLog a₂ z))
      - ∫ z, localLog w₁ z * localLog w₂ z ∂steinhausLaw|
      ≤ 240 * (‖w₁‖ * ‖w₂‖) * (‖a₁‖ + ‖a₂‖) := by
    refine hpert.trans ?_
    nlinarith [hprod, mul_nonneg (sub_nonneg.2 he) hprod]
  have hone := abs_integral_localLog_mul_sub_le h₁ h₂
  have hb1 := abs_le.1 hbound
  have hb2 := abs_le.1 hone
  exact abs_le.2 ⟨by linarith, by linarith⟩

lemma integrable_localLog_tilted_pair (hA : ‖a₁‖ + ‖a₂‖ ≤ 1 / 5) (hw : ‖w‖ ≤ 1 / 5) :
    Integrable (localLog w)
      (steinhausLaw.tilted fun z => 2 * localLog a₁ z + 2 * localLog a₂ z) := by
  have hprob := isProbabilityMeasure_tilted_localLog_pair hA
  refine (integrable_const (11 / 5 * ‖w‖)).mono'
    (measurable_localLog w).aestronglyMeasurable ?_
  filter_upwards [ae_norm_eq_one_tilted_pair (a₁ := a₁) (a₂ := a₂)] with z hz
  rw [Real.norm_eq_abs]
  exact abs_localLog_le_of_norm_le hz hw

end RMF
end HarperUnit49

/- Source: RMF.Probability.ProbabilityResult2 -/
section HarperUnit50
open MeasureTheory ProbabilityTheory Real
open scoped ENNReal NNReal

namespace RMF

variable {Ω : Type*} [MeasurableSpace Ω] {G : ℕ → Ω → ℝ} {v : ℕ → ℝ≥0} {μ : Measure Ω}
variable [IsProbabilityMeasure μ]

lemma sum_inv_sq_Icc_le_sub (n : ℕ) (hn : 1 ≤ n) :
    ∑ k ∈ Finset.Icc 1 n, (1 : ℝ) / (k : ℝ) ^ 2 ≤ 2 - 1 / (n : ℝ) := by
  induction n, hn using Nat.le_induction with
  | base => norm_num
  | succ n hn ih =>
      rw [Finset.sum_Icc_succ_top (by omega)]
      have hn0 : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
      have hstep : (1 : ℝ) / ((n : ℝ) + 1) ^ 2 ≤ 1 / (n : ℝ) - 1 / ((n : ℝ) + 1) := by
        rw [div_sub_div _ _ (ne_of_gt hn0) (by positivity),
          div_le_div_iff₀ (by positivity) (by positivity)]
        nlinarith
      push_cast
      linarith

lemma sum_inv_sq_Icc_le_two (n : ℕ) :
    ∑ k ∈ Finset.Icc 1 n, (1 : ℝ) / (k : ℝ) ^ 2 ≤ 2 := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · norm_num
  · have hn0 : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
    have hinv : (0 : ℝ) < 1 / (n : ℝ) := by positivity
    linarith [sum_inv_sq_Icc_le_sub n hn]

def bandEvent (G : ℕ → Ω → ℝ) (a B : ℝ) (hf g : ℕ → ℝ) (n : ℕ) : Set Ω :=
  {ω | ∀ j, 1 ≤ j → j ≤ n → g j ≤ walk G j ω ∧ walk G j ω ≤ min a (B * j) + hf j}

def upperEvent (G : ℕ → Ω → ℝ) (a : ℝ) (hf : ℕ → ℝ) (n : ℕ) : Set Ω :=
  {ω | ∀ j, 1 ≤ j → j ≤ n → walk G j ω ≤ a + hf j}

omit [MeasurableSpace Ω] [IsProbabilityMeasure μ] in

lemma bandEvent_subset_upperEvent (G : ℕ → Ω → ℝ) (a B : ℝ) (hf g : ℕ → ℝ) (n : ℕ) :
    bandEvent G a B hf g n ⊆ upperEvent G a hf n := fun _ hω j hj1 hjn =>
  le_trans (hω j hj1 hjn).2 (by linarith [min_le_left a (B * (j : ℝ))])

theorem IsGaussianWalk.measure_bandEvent_le (h : IsGaussianWalk G v μ) {vmin vmax : ℝ}
    (hv : VarBracket v vmin vmax)
    {a B : ℝ} (ha : 1000 ≤ a) {n : ℕ} (hn : 1 ≤ n)
    (hbig : 2 * Real.log n ^ 20 ≤ (n : ℝ)) (hbig2 : 2 * Real.log n ^ 8 ≤ (n : ℝ) * vmin)
    {hf g : ℕ → ℝ} (hhf : ∀ j, 1 ≤ j → j ≤ n → hf j ≤ 10 * Real.log j) :
    (μ (bandEvent G a B hf g n)).toReal ≤ result1Const vmin vmax * min 1 (a / √(n : ℝ)) :=
  le_trans
    (ENNReal.toReal_mono (measure_ne_top _ _)
      (measure_mono (bandEvent_subset_upperEvent G a B hf g n)))
    (h.measure_forall_le_le hv ha hn hbig hbig2 hhf)

def badSet (G : ℕ → Ω → ℝ) (β : ℕ → ℝ) (T : ℝ) (k n : ℕ) : Set Ω :=
  {ω | T ≤ |walk G k ω|} ∩ {ω | ∀ j, k < j → j ≤ n → walk G j ω ≤ β j}

theorem IsGaussianWalk.measure_badSet_eq (h : IsGaussianWalk G v μ) (β : ℕ → ℝ) (T : ℝ)
    (k n : ℕ) :
    μ (badSet G β T k n)
      = ∫⁻ u in {u : ℝ | T ≤ |u|},
          μ {ω | ∀ i, 1 ≤ i → i ≤ n - k →
              walk (fun m => G (m + k)) i ω ≤ β (k + i) - u} ∂(μ.map (walk G k)) := by
  have hA : MeasurableSet {u : ℝ | T ≤ |u|} :=
    measurableSet_le measurable_const continuous_abs.measurable
  have hE : MeasurableSet {q : ℝ × (ℕ → ℝ) | q.2 ∈ suffixSet β k n (fun _ => q.1)} := by
    have hrw : {q : ℝ × (ℕ → ℝ) | q.2 ∈ suffixSet β k n (fun _ => q.1)}
        = ⋂ j ∈ Set.Ioc k n, {q : ℝ × (ℕ → ℝ) | q.2 j ≤ β j - q.1} := by
      ext q
      simp only [suffixSet, Set.mem_setOf_eq, Set.mem_iInter, Set.mem_Ioc]
      exact ⟨fun hq j hj => hq j hj.1 hj.2, fun hq j h1 h2 => hq j ⟨h1, h2⟩⟩
    rw [hrw]
    exact MeasurableSet.biInter (Set.to_countable _) fun j _ =>
      measurableSet_le ((measurable_pi_apply j).comp measurable_snd)
        (measurable_const.sub measurable_fst)
  have key := h.measure_endpoint_inter_block k n
    (E := fun u => suffixSet β k n (fun _ => u)) hA hE
  have hsuf : {ω | (blockSums k n fun i => G i ω) ∈ suffixSet β k n (fun _ => walk G k ω)}
      = {ω | ∀ j, k < j → j ≤ n → walk G j ω ≤ β j} := by
    ext ω
    simp only [suffixSet, Set.mem_setOf_eq]
    constructor
    · intro hq j hkj hjn
      have := hq j hkj hjn
      rw [blockSums_comp G hkj.le hjn ω] at this
      linarith
    · intro hq j hkj hjn
      rw [blockSums_comp G hkj.le hjn ω]
      linarith [hq j hkj hjn]
  have hpre : {ω | walk G k ω ∈ {u : ℝ | T ≤ |u|}} = {ω | T ≤ |walk G k ω|} := rfl
  rw [hsuf, hpre] at key
  rw [badSet, key]
  refine lintegral_congr fun u => congrArg μ ?_
  exact suffixSet_eq_shift G β (fun _ => u)

theorem IsGaussianWalk.measure_shift_barrier_le (h : IsGaussianWalk G v μ) {vmin vmax : ℝ}
    (hv : VarBracket v vmin vmax)
    {a : ℝ} (ha : 1000 ≤ a) {k n : ℕ} (hk : 1 ≤ k) (hkn : 2 * k ≤ n)
    (hbig : 4 * Real.log n ^ 20 ≤ (n : ℝ)) (hbig2 : 4 * Real.log n ^ 8 ≤ (n : ℝ) * vmin)
    {hf : ℕ → ℝ} (hhf : ∀ j, 1 ≤ j → j ≤ n → hf j ≤ 10 * Real.log j) (u : ℝ) :
    (μ {ω | ∀ i, 1 ≤ i → i ≤ n - k →
        walk (fun m => G (m + k)) i ω ≤ (a + hf (k + i)) - u}).toReal
      ≤ result1Const vmin vmax
          * min 1 ((a + |u| + 10 * Real.log ((k : ℝ) + 1)) / √(((n - k : ℕ)) : ℝ)) := by
  obtain ⟨hvmin, hlo, hhi⟩ := hv
  have hkln : k ≤ n := by omega
  have hm : 1 ≤ n - k := by omega
  have hmn : n - k ≤ n := by omega
  have hkR : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hmR : (1 : ℝ) ≤ ((n - k : ℕ) : ℝ) := by exact_mod_cast hm
  have hnR : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (le_trans hm hmn)
  
  have hhalf : (n : ℝ) / 2 ≤ ((n - k : ℕ) : ℝ) := by
    have hcast : ((n - k : ℕ) : ℝ) = (n : ℝ) - (k : ℝ) := Nat.cast_sub hkln
    have hkn2 : 2 * (k : ℝ) ≤ (n : ℝ) := by exact_mod_cast hkn
    rw [hcast]; linarith
  
  have hlogm : Real.log ((n - k : ℕ) : ℝ) ≤ Real.log n :=
    Real.log_le_log (by linarith) (by exact_mod_cast hmn)
  have hlogm0 : (0 : ℝ) ≤ Real.log ((n - k : ℕ) : ℝ) := Real.log_nonneg hmR
  have hbigm : 2 * Real.log ((n - k : ℕ) : ℝ) ^ 20 ≤ ((n - k : ℕ) : ℝ) := by
    have := pow_le_pow_left₀ hlogm0 hlogm 20
    linarith
  have hbig2m : 2 * Real.log ((n - k : ℕ) : ℝ) ^ 8 ≤ ((n - k : ℕ) : ℝ) * vmin := by
    have h8 := pow_le_pow_left₀ hlogm0 hlogm 8
    have hvm : (n : ℝ) / 2 * vmin ≤ ((n - k : ℕ) : ℝ) * vmin :=
      mul_le_mul_of_nonneg_right hhalf hvmin.le
    linarith
  
  have hc0 : (0 : ℝ) ≤ 10 * Real.log ((k : ℝ) + 1) := by
    have h1 : (1 : ℝ) ≤ (k : ℝ) + 1 := by linarith
    linarith [Real.log_nonneg h1]
  have hu0 : (0 : ℝ) ≤ |u| := abs_nonneg u
  have ha' : (1000 : ℝ) ≤ a + |u| + 10 * Real.log ((k : ℝ) + 1) := by linarith
  have hsub : {ω | ∀ i, 1 ≤ i → i ≤ n - k →
        walk (fun t => G (t + k)) i ω ≤ (a + hf (k + i)) - u}
      ⊆ {ω | ∀ i, 1 ≤ i → i ≤ n - k →
        walk (fun t => G (t + k)) i ω
          ≤ (a + |u| + 10 * Real.log ((k : ℝ) + 1))
              + (hf (k + i) - 10 * Real.log ((k : ℝ) + 1))} := by
    intro ω hω i hi1 hi
    have := hω i hi1 hi
    linarith [neg_abs_le u]
  refine le_trans (ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono hsub)) ?_
  
  have hhf' : ∀ i, 1 ≤ i → i ≤ n - k →
      hf (k + i) - 10 * Real.log ((k : ℝ) + 1) ≤ 10 * Real.log i := by
    intro i hi1 hi
    have hiR : (1 : ℝ) ≤ (i : ℝ) := by exact_mod_cast hi1
    have hki : k + i ≤ n := by omega
    have hbase := hhf (k + i) (by omega) hki
    have hcast : ((k + i : ℕ) : ℝ) = (k : ℝ) + (i : ℝ) := by push_cast; ring
    rw [hcast] at hbase
    have hprod : (k : ℝ) + (i : ℝ) ≤ ((k : ℝ) + 1) * (i : ℝ) := by nlinarith
    have hlog : Real.log ((k : ℝ) + (i : ℝ)) ≤ Real.log (((k : ℝ) + 1) * (i : ℝ)) :=
      Real.log_le_log (by linarith) hprod
    rw [Real.log_mul (by linarith) (by linarith)] at hlog
    linarith
  exact (h.shift k).measure_forall_le_le ⟨hvmin, fun i => hlo (i + k), fun i => hhi (i + k)⟩
    ha' hm hbigm hbig2m hhf'

theorem IsGaussianWalk.measure_shift_barrier_le_weight (h : IsGaussianWalk G v μ) {vmin vmax : ℝ}
    (hv : VarBracket v vmin vmax)
    {a : ℝ} (ha : 1000 ≤ a) {k n : ℕ} (hk : 1 ≤ k) (hkn : 2 * k ≤ n)
    (hbig : 4 * Real.log n ^ 20 ≤ (n : ℝ)) (hbig2 : 4 * Real.log n ^ 8 ≤ (n : ℝ) * vmin)
    {hf : ℕ → ℝ} (hhf : ∀ j, 1 ≤ j → j ≤ n → hf j ≤ 10 * Real.log j) (u : ℝ) :
    (μ {ω | ∀ i, 1 ≤ i → i ≤ n - k →
        walk (fun m => G (m + k)) i ω ≤ (a + hf (k + i)) - u}).toReal
      ≤ result1Const vmin vmax * √2 * (1 + 10 * Real.log ((k : ℝ) + 1))
          * min 1 (a / √(n : ℝ)) * (1 + |u|) := by
  obtain ⟨hvmin, hlo, hhi⟩ := hv
  have hkln : k ≤ n := by omega
  have hm : 1 ≤ n - k := by omega
  have hmR : (1 : ℝ) ≤ ((n - k : ℕ) : ℝ) := by exact_mod_cast hm
  have hnR : (1 : ℝ) ≤ (n : ℝ) := by
    have : (1 : ℕ) ≤ n := by omega
    exact_mod_cast this
  have hsm : (0 : ℝ) < √(((n - k : ℕ)) : ℝ) := Real.sqrt_pos.2 (by linarith)
  have hsn : (0 : ℝ) < √(n : ℝ) := Real.sqrt_pos.2 (by linarith)
  have ha0 : (0 : ℝ) < a := by linarith
  have hu0 : (0 : ℝ) ≤ |u| := abs_nonneg u
  have hc0 : (0 : ℝ) ≤ 10 * Real.log ((k : ℝ) + 1) := by
    have hk1 : (1 : ℝ) ≤ (k : ℝ) + 1 := by
      have : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
      linarith
    linarith [Real.log_nonneg hk1]
  have hs2 : (1 : ℝ) ≤ √2 := Real.one_le_sqrt.2 (by norm_num)
  have hmin0 : (0 : ℝ) ≤ min 1 (a / √(n : ℝ)) := le_min zero_le_one (by positivity)
  have hA1 : (1 : ℝ) ≤ result1Const vmin vmax := one_le_result1Const vmin vmax
  
  have hhalf : (n : ℝ) / 2 ≤ ((n - k : ℕ) : ℝ) := by
    have hcast : ((n - k : ℕ) : ℝ) = (n : ℝ) - (k : ℝ) := Nat.cast_sub hkln
    have hkn2 : 2 * (k : ℝ) ≤ (n : ℝ) := by exact_mod_cast hkn
    rw [hcast]; linarith
  have hsq : √(n : ℝ) ≤ √2 * √(((n - k : ℕ)) : ℝ) := by
    rw [← Real.sqrt_mul (by norm_num)]
    exact Real.sqrt_le_sqrt (by linarith)
  have hstep1 : a / √(((n - k : ℕ)) : ℝ) ≤ √2 * (a / √(n : ℝ)) := by
    rw [div_le_iff₀ hsm]
    have hkey : a * √(n : ℝ) ≤ a * (√2 * √(((n - k : ℕ)) : ℝ)) :=
      mul_le_mul_of_nonneg_left hsq ha0.le
    rw [mul_comm (√2) (a / √(n : ℝ)), div_mul_eq_mul_div, div_mul_eq_mul_div,
      le_div_iff₀ hsn]
    nlinarith
  
  have hlam1 : (1 : ℝ) ≤ (a + |u| + 10 * Real.log ((k : ℝ) + 1)) / a := by
    rw [le_div_iff₀ ha0]; linarith
  have hlam0 : (0 : ℝ) ≤ (a + |u| + 10 * Real.log ((k : ℝ) + 1)) / a := by linarith
  have hrw : (a + |u| + 10 * Real.log ((k : ℝ) + 1)) / √(((n - k : ℕ)) : ℝ)
      = ((a + |u| + 10 * Real.log ((k : ℝ) + 1)) / a) * (a / √(((n - k : ℕ)) : ℝ)) := by
    field_simp
  have hlam2 : (a + |u| + 10 * Real.log ((k : ℝ) + 1)) / a
      ≤ (1 + 10 * Real.log ((k : ℝ) + 1)) * (1 + |u|) := by
    rw [div_le_iff₀ ha0]
    nlinarith [mul_nonneg hc0 hu0, mul_nonneg hc0 (by linarith : (0 : ℝ) ≤ a - 1),
      mul_nonneg hu0 (by linarith : (0 : ℝ) ≤ a - 1)]
  have hchain : min 1 ((a + |u| + 10 * Real.log ((k : ℝ) + 1)) / √(((n - k : ℕ)) : ℝ))
      ≤ (1 + 10 * Real.log ((k : ℝ) + 1)) * (1 + |u|) * (√2 * min 1 (a / √(n : ℝ))) := by
    rw [hrw]
    calc min 1 ((a + |u| + 10 * Real.log ((k : ℝ) + 1)) / a * (a / √(((n - k : ℕ)) : ℝ)))
        ≤ (a + |u| + 10 * Real.log ((k : ℝ) + 1)) / a * min 1 (a / √(((n - k : ℕ)) : ℝ)) :=
          min_one_mul_le hlam1
      _ ≤ (a + |u| + 10 * Real.log ((k : ℝ) + 1)) / a * (√2 * min 1 (a / √(n : ℝ))) :=
          mul_le_mul_of_nonneg_left
            (le_trans (min_le_min le_rfl hstep1) (min_one_mul_le hs2)) hlam0
      _ ≤ (1 + 10 * Real.log ((k : ℝ) + 1)) * (1 + |u|) * (√2 * min 1 (a / √(n : ℝ))) :=
          mul_le_mul_of_nonneg_right hlam2 (by positivity)
  refine le_trans (h.measure_shift_barrier_le ⟨hvmin, hlo, hhi⟩ ha hk hkn hbig hbig2 hhf u) ?_
  calc result1Const vmin vmax
        * min 1 ((a + |u| + 10 * Real.log ((k : ℝ) + 1)) / √(((n - k : ℕ)) : ℝ))
      ≤ result1Const vmin vmax
          * ((1 + 10 * Real.log ((k : ℝ) + 1)) * (1 + |u|) * (√2 * min 1 (a / √(n : ℝ)))) :=
        mul_le_mul_of_nonneg_left hchain (by linarith)
    _ = result1Const vmin vmax * √2 * (1 + 10 * Real.log ((k : ℝ) + 1))
          * min 1 (a / √(n : ℝ)) * (1 + |u|) := by ring

noncomputable def result2StepConst (vmin vmax : ℝ) : ℝ :=
  5376 * √2 * result1Const vmin vmax * absMomentConst 8 * vmax ^ 4

lemma result2StepConst_nonneg (vmin vmax : ℝ) : 0 ≤ result2StepConst vmin vmax := by
  have hA1 : (1 : ℝ) ≤ result1Const vmin vmax := one_le_result1Const vmin vmax
  have hC8 : (0 : ℝ) ≤ absMomentConst 8 := absMomentConst_nonneg 8
  rw [result2StepConst]
  positivity

theorem IsGaussianWalk.measure_badSet_le (h : IsGaussianWalk G v μ) {vmin vmax : ℝ}
    (hv : VarBracket v vmin vmax)
    {a B : ℝ} (ha : 1000 ≤ a) (hB : 20 ≤ B) {k n : ℕ} (hk : 1 ≤ k) (hkn : 2 * k ≤ n)
    (hbig : 4 * Real.log n ^ 20 ≤ (n : ℝ)) (hbig2 : 4 * Real.log n ^ 8 ≤ (n : ℝ) * vmin)
    {hf : ℕ → ℝ} (hhf : ∀ j, 1 ≤ j → j ≤ n → hf j ≤ 10 * Real.log j) :
    (μ (badSet G (fun j => a + hf j) (B * (k : ℝ) / 2) k n)).toReal
      ≤ result2StepConst vmin vmax * min 1 (a / √(n : ℝ)) / (B ^ 7 * (k : ℝ) ^ 2) := by
  obtain ⟨hvmin, hlo, hhi⟩ := hv
  have hvmax : (0 : ℝ) < vmax := lt_of_lt_of_le hvmin ((hlo 0).trans (hhi 0))
  have hkR : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hnR : (1 : ℝ) ≤ (n : ℝ) := by
    have : (1 : ℕ) ≤ n := by omega
    exact_mod_cast this
  have hsn : (0 : ℝ) < √(n : ℝ) := Real.sqrt_pos.2 (by linarith)
  have ha0 : (0 : ℝ) < a := by linarith
  have hB0 : (0 : ℝ) < B := by linarith
  have hT1 : (1 : ℝ) ≤ B * (k : ℝ) / 2 := by nlinarith
  have hs2 : (1 : ℝ) ≤ √2 := Real.one_le_sqrt.2 (by norm_num)
  have hC8 : (0 : ℝ) ≤ absMomentConst 8 := absMomentConst_nonneg 8
  have hA1 : (1 : ℝ) ≤ result1Const vmin vmax := one_le_result1Const vmin vmax
  have hmin0 : (0 : ℝ) ≤ min 1 (a / √(n : ℝ)) := le_min zero_le_one (by positivity)
  have hc0 : (0 : ℝ) ≤ 10 * Real.log ((k : ℝ) + 1) := by
    have hk1 : (1 : ℝ) ≤ (k : ℝ) + 1 := by linarith
    linarith [Real.log_nonneg hk1]
  
  have hW0 : (0 : ℝ) ≤ result1Const vmin vmax * √2 * (1 + 10 * Real.log ((k : ℝ) + 1))
      * min 1 (a / √(n : ℝ)) := by
    have h1 : (0 : ℝ) ≤ result1Const vmin vmax * √2 := by positivity
    have h2 : (0 : ℝ) ≤ result1Const vmin vmax * √2 * (1 + 10 * Real.log ((k : ℝ) + 1)) :=
      mul_nonneg h1 (by linarith)
    exact mul_nonneg h2 hmin0
  
  have hV0 : (0 : ℝ) ≤ ((∑ mm ∈ Finset.range k, v mm : ℝ≥0) : ℝ) := NNReal.coe_nonneg _
  have hV : ((∑ mm ∈ Finset.range k, v mm : ℝ≥0) : ℝ) ≤ (k : ℝ) * vmax := by
    push_cast
    calc ∑ mm ∈ Finset.range k, (v mm : ℝ) ≤ ∑ _mm ∈ Finset.range k, vmax :=
          Finset.sum_le_sum fun mm _ => hhi mm
      _ = (k : ℝ) * vmax := by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  
  have hpt : ∀ u : ℝ, μ {ω | ∀ i, 1 ≤ i → i ≤ n - k →
      walk (fun mm => G (mm + k)) i ω ≤ (a + hf (k + i)) - u}
      ≤ ENNReal.ofReal (result1Const vmin vmax * √2 * (1 + 10 * Real.log ((k : ℝ) + 1))
            * min 1 (a / √(n : ℝ)))
          * ENNReal.ofReal (1 + |u|) := by
    intro u
    rw [← ENNReal.ofReal_mul hW0]
    exact (ENNReal.le_ofReal_iff_toReal_le (measure_ne_top _ _)
      (mul_nonneg hW0 (by positivity))).2
      (h.measure_shift_barrier_le_weight ⟨hvmin, hlo, hhi⟩ ha hk hkn hbig hbig2 hhf u)
  
  have hmain : μ (badSet G (fun j => a + hf j) (B * (k : ℝ) / 2) k n)
      ≤ ENNReal.ofReal ((result1Const vmin vmax * √2 * (1 + 10 * Real.log ((k : ℝ) + 1))
            * min 1 (a / √(n : ℝ)))
          * (2 * absMomentConst 8 * ((∑ mm ∈ Finset.range k, v mm : ℝ≥0) : ℝ) ^ 4
              / (B * (k : ℝ) / 2) ^ 7)) := by
    rw [h.measure_badSet_eq, h.map_walk k]
    calc ∫⁻ u in {u : ℝ | B * (k : ℝ) / 2 ≤ |u|},
            μ {ω | ∀ i, 1 ≤ i → i ≤ n - k →
              walk (fun mm => G (mm + k)) i ω ≤ (a + hf (k + i)) - u}
            ∂(gaussianReal 0 (∑ mm ∈ Finset.range k, v mm))
        ≤ ∫⁻ _u in {u : ℝ | B * (k : ℝ) / 2 ≤ |u|},
            ENNReal.ofReal (result1Const vmin vmax * √2
                * (1 + 10 * Real.log ((k : ℝ) + 1)) * min 1 (a / √(n : ℝ)))
              * ENNReal.ofReal (1 + |_u|)
            ∂(gaussianReal 0 (∑ mm ∈ Finset.range k, v mm)) := lintegral_mono hpt
      _ = ENNReal.ofReal (result1Const vmin vmax * √2
              * (1 + 10 * Real.log ((k : ℝ) + 1)) * min 1 (a / √(n : ℝ)))
            * ∫⁻ u in {u : ℝ | B * (k : ℝ) / 2 ≤ |u|}, ENNReal.ofReal (1 + |u|)
              ∂(gaussianReal 0 (∑ mm ∈ Finset.range k, v mm)) :=
          lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
      _ ≤ ENNReal.ofReal (result1Const vmin vmax * √2
              * (1 + 10 * Real.log ((k : ℝ) + 1)) * min 1 (a / √(n : ℝ)))
            * ENNReal.ofReal (2 * absMomentConst 8
                * ((∑ mm ∈ Finset.range k, v mm : ℝ≥0) : ℝ) ^ 4
                / (B * (k : ℝ) / 2) ^ 7) := by
          gcongr
          exact lintegral_tail_one_add_abs_le _ hT1
      _ = _ := (ENNReal.ofReal_mul hW0).symm
  refine le_trans (ENNReal.toReal_le_of_le_ofReal (by positivity) hmain) ?_
  
  have hkey : (1 + 10 * Real.log ((k : ℝ) + 1))
      * ((∑ mm ∈ Finset.range k, v mm : ℝ≥0) : ℝ) ^ 4
      ≤ 21 * (k : ℝ) * ((k : ℝ) ^ 4 * vmax ^ 4) := by
    have hlogk : Real.log ((k : ℝ) + 1) ≤ (k : ℝ) := by
      have := Real.log_le_sub_one_of_pos (by linarith : (0 : ℝ) < (k : ℝ) + 1)
      linarith
    have hcle : 1 + 10 * Real.log ((k : ℝ) + 1) ≤ 21 * (k : ℝ) := by linarith
    have h4 : ((∑ mm ∈ Finset.range k, v mm : ℝ≥0) : ℝ) ^ 4 ≤ ((k : ℝ) * vmax) ^ 4 :=
      pow_le_pow_left₀ hV0 hV 4
    have h4' : ((k : ℝ) * vmax) ^ 4 = (k : ℝ) ^ 4 * vmax ^ 4 := by ring
    rw [h4'] at h4
    have hpow0 : (0 : ℝ) ≤ (k : ℝ) ^ 4 * vmax ^ 4 := by positivity
    calc (1 + 10 * Real.log ((k : ℝ) + 1))
          * ((∑ mm ∈ Finset.range k, v mm : ℝ≥0) : ℝ) ^ 4
        ≤ (1 + 10 * Real.log ((k : ℝ) + 1)) * ((k : ℝ) ^ 4 * vmax ^ 4) :=
          mul_le_mul_of_nonneg_left h4 (by linarith)
      _ ≤ 21 * (k : ℝ) * ((k : ℝ) ^ 4 * vmax ^ 4) := mul_le_mul_of_nonneg_right hcle hpow0
  have hAsn : (0 : ℝ) ≤ result1Const vmin vmax * √2 * min 1 (a / √(n : ℝ)) := by
    have : (0 : ℝ) ≤ result1Const vmin vmax * √2 := by positivity
    exact mul_nonneg this hmin0
  have hT7 : (0 : ℝ) < (B * (k : ℝ) / 2) ^ 7 := by positivity
  rw [show (result1Const vmin vmax * √2 * (1 + 10 * Real.log ((k : ℝ) + 1))
        * min 1 (a / √(n : ℝ)))
      * (2 * absMomentConst 8 * ((∑ mm ∈ Finset.range k, v mm : ℝ≥0) : ℝ) ^ 4
          / (B * (k : ℝ) / 2) ^ 7)
      = (result1Const vmin vmax * √2 * min 1 (a / √(n : ℝ))) * (2 * absMomentConst 8)
        * ((1 + 10 * Real.log ((k : ℝ) + 1))
            * ((∑ mm ∈ Finset.range k, v mm : ℝ≥0) : ℝ) ^ 4) / (B * (k : ℝ) / 2) ^ 7 from by
    ring]
  rw [div_le_div_iff₀ hT7 (by positivity), result2StepConst]
  have hmul : (result1Const vmin vmax * √2 * min 1 (a / √(n : ℝ))) * (2 * absMomentConst 8)
      * ((1 + 10 * Real.log ((k : ℝ) + 1))
          * ((∑ mm ∈ Finset.range k, v mm : ℝ≥0) : ℝ) ^ 4)
      ≤ (result1Const vmin vmax * √2 * min 1 (a / √(n : ℝ))) * (2 * absMomentConst 8)
        * (21 * (k : ℝ) * ((k : ℝ) ^ 4 * vmax ^ 4)) :=
    mul_le_mul_of_nonneg_left hkey (by positivity)
  have hBk : (0 : ℝ) < B ^ 7 * (k : ℝ) ^ 2 := by positivity
  have hrest : (result1Const vmin vmax * √2 * min 1 (a / √(n : ℝ))) * (2 * absMomentConst 8)
        * (21 * (k : ℝ) * ((k : ℝ) ^ 4 * vmax ^ 4)) * (B ^ 7 * (k : ℝ) ^ 2)
      = 5376 * √2 * result1Const vmin vmax * absMomentConst 8 * vmax ^ 4
          * min 1 (a / √(n : ℝ)) * (B * (k : ℝ) / 2) ^ 7 := by
    field_simp
    ring
  calc (result1Const vmin vmax * √2 * min 1 (a / √(n : ℝ))) * (2 * absMomentConst 8)
        * ((1 + 10 * Real.log ((k : ℝ) + 1))
            * ((∑ mm ∈ Finset.range k, v mm : ℝ≥0) : ℝ) ^ 4) * (B ^ 7 * (k : ℝ) ^ 2)
      ≤ (result1Const vmin vmax * √2 * min 1 (a / √(n : ℝ))) * (2 * absMomentConst 8)
          * (21 * (k : ℝ) * ((k : ℝ) ^ 4 * vmax ^ 4)) * (B ^ 7 * (k : ℝ) ^ 2) :=
        mul_le_mul_of_nonneg_right hmul hBk.le
    _ = _ := hrest

theorem IsGaussianWalk.measure_badSet_le_tail (h : IsGaussianWalk G v μ) (β : ℕ → ℝ) {T : ℝ}
    (hT : 1 ≤ T) (k n : ℕ) :
    (μ (badSet G β T k n)).toReal
      ≤ 2 * absMomentConst 8 * ((∑ mm ∈ Finset.range k, v mm : ℝ≥0) : ℝ) ^ 4 / T ^ 7 := by
  have hC8 : (0 : ℝ) ≤ absMomentConst 8 := absMomentConst_nonneg 8
  have hV0 : (0 : ℝ) ≤ ((∑ mm ∈ Finset.range k, v mm : ℝ≥0) : ℝ) := NNReal.coe_nonneg _
  have hT0 : (0 : ℝ) < T := by linarith
  have hA : MeasurableSet {u : ℝ | T ≤ |u|} :=
    measurableSet_le measurable_const continuous_abs.measurable
  have hstep : μ (badSet G β T k n)
      ≤ ENNReal.ofReal (2 * absMomentConst 8
          * ((∑ mm ∈ Finset.range k, v mm : ℝ≥0) : ℝ) ^ 4 / T ^ 7) := by
    calc μ (badSet G β T k n) ≤ μ {ω | T ≤ |walk G k ω|} := measure_mono Set.inter_subset_left
      _ = (μ.map (walk G k)) {u : ℝ | T ≤ |u|} := by
          rw [Measure.map_apply (h.measurable_walk k) hA]; rfl
      _ = gaussianReal 0 (∑ mm ∈ Finset.range k, v mm) {u : ℝ | T ≤ |u|} := by rw [h.map_walk k]
      _ = ∫⁻ _u in {u : ℝ | T ≤ |u|}, 1
            ∂(gaussianReal 0 (∑ mm ∈ Finset.range k, v mm)) := (setLIntegral_one _).symm
      _ ≤ ∫⁻ u in {u : ℝ | T ≤ |u|}, ENNReal.ofReal (1 + |u|)
            ∂(gaussianReal 0 (∑ mm ∈ Finset.range k, v mm)) := by
          refine lintegral_mono fun u => ?_
          rw [show (1 : ℝ≥0∞) = ENNReal.ofReal 1 by simp]
          exact ENNReal.ofReal_le_ofReal (by linarith [abs_nonneg u])
      _ ≤ _ := lintegral_tail_one_add_abs_le _ hT
  exact ENNReal.toReal_le_of_le_ofReal (by positivity) hstep

theorem IsGaussianWalk.measure_badSet_le_uniform (h : IsGaussianWalk G v μ) {vmin vmax : ℝ}
    (hv : VarBracket v vmin vmax)
    {a B : ℝ} (ha : 1000 ≤ a) (hB : 20 ≤ B) {k n : ℕ} (hk : 1 ≤ k) (hkn : k ≤ n)
    (hbig : 4 * Real.log n ^ 20 ≤ (n : ℝ)) (hbig2 : 4 * Real.log n ^ 8 ≤ (n : ℝ) * vmin)
    {hf : ℕ → ℝ} (hhf : ∀ j, 1 ≤ j → j ≤ n → hf j ≤ 10 * Real.log j) :
    (μ (badSet G (fun j => a + hf j) (B * (k : ℝ) / 2) k n)).toReal
      ≤ result2StepConst vmin vmax * min 1 (a / √(n : ℝ)) / (B ^ 7 * (k : ℝ) ^ 2) := by
  obtain ⟨hvmin, hlo, hhi⟩ := hv
  rcases le_or_gt (2 * k) n with h2 | h2
  · exact h.measure_badSet_le ⟨hvmin, hlo, hhi⟩ ha hB hk h2 hbig hbig2 hhf
  
  have hvmax : (0 : ℝ) < vmax := lt_of_lt_of_le hvmin ((hlo 0).trans (hhi 0))
  have hkR : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hnR : (1 : ℝ) ≤ (n : ℝ) := by
    have : (1 : ℕ) ≤ n := by omega
    exact_mod_cast this
  have hB0 : (0 : ℝ) < B := by linarith
  have ha0 : (0 : ℝ) < a := by linarith
  have hsn : (0 : ℝ) < √(n : ℝ) := Real.sqrt_pos.2 (by linarith)
  have hsn1 : (1 : ℝ) ≤ √(n : ℝ) := Real.one_le_sqrt.2 hnR
  have hT1 : (1 : ℝ) ≤ B * (k : ℝ) / 2 := by nlinarith
  have hC8 : (0 : ℝ) ≤ absMomentConst 8 := absMomentConst_nonneg 8
  have hA1 : (1 : ℝ) ≤ result1Const vmin vmax := one_le_result1Const vmin vmax
  have hs2 : (1 : ℝ) ≤ √2 := Real.one_le_sqrt.2 (by norm_num)
  have hV0 : (0 : ℝ) ≤ ((∑ mm ∈ Finset.range k, v mm : ℝ≥0) : ℝ) := NNReal.coe_nonneg _
  have hV : ((∑ mm ∈ Finset.range k, v mm : ℝ≥0) : ℝ) ≤ (k : ℝ) * vmax := by
    push_cast
    calc ∑ mm ∈ Finset.range k, (v mm : ℝ) ≤ ∑ _mm ∈ Finset.range k, vmax :=
          Finset.sum_le_sum fun mm _ => hhi mm
      _ = (k : ℝ) * vmax := by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  have h4 : ((∑ mm ∈ Finset.range k, v mm : ℝ≥0) : ℝ) ^ 4 ≤ (k : ℝ) ^ 4 * vmax ^ 4 := by
    have := pow_le_pow_left₀ hV0 hV 4
    calc ((∑ mm ∈ Finset.range k, v mm : ℝ≥0) : ℝ) ^ 4 ≤ ((k : ℝ) * vmax) ^ 4 := this
      _ = (k : ℝ) ^ 4 * vmax ^ 4 := by ring
  
  have hminlow : 1 / √(n : ℝ) ≤ min 1 (a / √(n : ℝ)) := by
    refine le_min ?_ ?_
    · rw [div_le_one hsn]; exact hsn1
    · exact div_le_div_of_nonneg_right (by linarith) hsn.le
  have hmin0 : (0 : ℝ) ≤ min 1 (a / √(n : ℝ)) := le_min zero_le_one (by positivity)
  have hnk : (n : ℝ) ≤ 2 * (k : ℝ) := by
    have : n ≤ 2 * k := by omega
    exact_mod_cast this
  have hsq : √(n : ℝ) ≤ √2 * (k : ℝ) := by
    have hstep : √(n : ℝ) ≤ √2 * √(k : ℝ) := by
      rw [← Real.sqrt_mul (by norm_num)]
      exact Real.sqrt_le_sqrt hnk
    have hkk : √(k : ℝ) ≤ (k : ℝ) := Real.sqrt_le_self_iff.2 (Or.inr hkR)
    nlinarith [Real.sqrt_nonneg (k : ℝ)]
  have hkey : (1 : ℝ) ≤ √2 * (k : ℝ) * min 1 (a / √(n : ℝ)) := by
    have h1 : (1 : ℝ) ≤ √(n : ℝ) * min 1 (a / √(n : ℝ)) := by
      have := mul_le_mul_of_nonneg_left hminlow hsn.le
      rw [mul_one_div, div_self (ne_of_gt hsn)] at this
      linarith
    nlinarith
  refine le_trans (h.measure_badSet_le_tail (fun j => a + hf j) hT1 k n) ?_
  have hT7 : (0 : ℝ) < (B * (k : ℝ) / 2) ^ 7 := by positivity
  have hBk3 : (0 : ℝ) < B ^ 7 * (k : ℝ) ^ 3 := by positivity
  have hBk2 : (0 : ℝ) < B ^ 7 * (k : ℝ) ^ 2 := by positivity
  have hstep1 : 2 * absMomentConst 8 * ((∑ mm ∈ Finset.range k, v mm : ℝ≥0) : ℝ) ^ 4
        / (B * (k : ℝ) / 2) ^ 7
      ≤ 256 * absMomentConst 8 * vmax ^ 4 / (B ^ 7 * (k : ℝ) ^ 3) := by
    rw [div_le_div_iff₀ hT7 hBk3,
      show (B * (k : ℝ) / 2) ^ 7 = B ^ 7 * (k : ℝ) ^ 7 / 128 from by ring]
    nlinarith [mul_le_mul_of_nonneg_left h4
      (show (0 : ℝ) ≤ 2 * absMomentConst 8 * (B ^ 7 * (k : ℝ) ^ 3) by positivity)]
  have hstep2 : 256 * absMomentConst 8 * vmax ^ 4 / (B ^ 7 * (k : ℝ) ^ 3)
      ≤ 256 * √2 * absMomentConst 8 * vmax ^ 4 * min 1 (a / √(n : ℝ))
          / (B ^ 7 * (k : ℝ) ^ 2) := by
    rw [div_le_div_iff₀ hBk3 hBk2]
    nlinarith [mul_le_mul_of_nonneg_left hkey
      (show (0 : ℝ) ≤ 256 * absMomentConst 8 * vmax ^ 4 * (B ^ 7 * (k : ℝ) ^ 2) by positivity)]
  have hstep3 : 256 * √2 * absMomentConst 8 * vmax ^ 4 * min 1 (a / √(n : ℝ))
        / (B ^ 7 * (k : ℝ) ^ 2)
      ≤ result2StepConst vmin vmax * min 1 (a / √(n : ℝ)) / (B ^ 7 * (k : ℝ) ^ 2) := by
    refine div_le_div_of_nonneg_right ?_ hBk2.le
    rw [result2StepConst]
    have hfac : (0 : ℝ) ≤ √2 * absMomentConst 8 * vmax ^ 4 * min 1 (a / √(n : ℝ)) :=
      mul_nonneg (mul_nonneg (mul_nonneg (Real.sqrt_nonneg 2) hC8) (by positivity)) hmin0
    calc 256 * √2 * absMomentConst 8 * vmax ^ 4 * min 1 (a / √(n : ℝ))
        = 256 * (√2 * absMomentConst 8 * vmax ^ 4 * min 1 (a / √(n : ℝ))) := by ring
      _ ≤ (5376 * result1Const vmin vmax)
            * (√2 * absMomentConst 8 * vmax ^ 4 * min 1 (a / √(n : ℝ))) :=
          mul_le_mul_of_nonneg_right (by linarith) hfac
      _ = 5376 * √2 * result1Const vmin vmax * absMomentConst 8 * vmax ^ 4
            * min 1 (a / √(n : ℝ)) := by ring
  linarith

noncomputable def result2Threshold (vmin vmax : ℝ) : ℝ :=
  max 1000 (result1Threshold vmin vmax)

noncomputable def result2ThresholdOf (R : ℝ) : ℝ := max 1000 R

lemma le_result2ThresholdOf (R : ℝ) : (1000 : ℝ) ≤ result2ThresholdOf R := le_max_left _ _

lemma le_result2ThresholdOf_right (R : ℝ) : R ≤ result2ThresholdOf R := le_max_right _ _

def breakSet (G : ℕ → Ω → ℝ) (B : ℝ) (k : ℕ) : Set Ω :=
  {ω | walk G k ω ≤ -(B * k)} ∪ {ω | B * k - 10 * Real.log k ≤ walk G k ω}

omit [IsProbabilityMeasure μ] in
lemma measurableSet_breakSet (h : IsGaussianWalk G v μ) (B : ℝ) (k : ℕ) :
    MeasurableSet (breakSet G B k) :=
  MeasurableSet.union (measurableSet_le (h.measurable_walk k) measurable_const)
    (measurableSet_le measurable_const (h.measurable_walk k))

omit [MeasurableSpace Ω] [IsProbabilityMeasure μ] in

lemma mem_bandEvent_of_forall_notMem_breakSet {a B : ℝ} {hf g : ℕ → ℝ} {n : ℕ}
    (hhf : ∀ j, 1 ≤ j → j ≤ n → -(10 * Real.log j) ≤ hf j) (hg : ∀ j, g j ≤ -(B * j))
    {ω : Ω} (hω : ω ∈ upperEvent G a hf n)
    (hbreak : ∀ k, 1 ≤ k → k ≤ n → ω ∉ breakSet G B k) :
    ω ∈ bandEvent G a B hf g n := by
  intro j hj1 hjn
  have hb := hbreak j hj1 hjn
  rw [breakSet, Set.mem_union] at hb
  push Not at hb
  obtain ⟨hlow, hhigh⟩ := hb
  simp only [Set.mem_setOf_eq] at hlow hhigh
  refine ⟨le_trans (hg j) (by linarith), ?_⟩
  rw [show min a (B * (j : ℝ)) + hf j = min (a + hf j) (B * (j : ℝ) + hf j) from
    (min_add_add_right a (B * (j : ℝ)) (hf j)).symm]
  refine le_min (hω j hj1 hjn) ?_
  linarith [hhf j hj1 hjn]

omit [MeasurableSpace Ω] [IsProbabilityMeasure μ] in

lemma inter_breakSet_subset_badSet {a B : ℝ} {hf : ℕ → ℝ} (hB : 20 ≤ B) {k n : ℕ}
    (hk : 1 ≤ k) :
    upperEvent G a hf n ∩ breakSet G B k
      ⊆ badSet G (fun j => a + hf j) (B * (k : ℝ) / 2) k n := by
  rintro ω ⟨hup, hbr⟩
  have hkR : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hlogk : Real.log (k : ℝ) ≤ (k : ℝ) := by
    have := Real.log_le_sub_one_of_pos (by linarith : (0 : ℝ) < (k : ℝ))
    linarith
  have hk0 : (0 : ℝ) ≤ (k : ℝ) := by linarith
  have hBk : (0 : ℝ) ≤ B * (k : ℝ) := mul_nonneg (by linarith) hk0
  have hgap : 20 * (k : ℝ) ≤ B * (k : ℝ) := mul_le_mul_of_nonneg_right hB hk0
  refine ⟨?_, fun j hkj hjn => hup j (by omega) hjn⟩
  change B * (k : ℝ) / 2 ≤ |walk G k ω|
  rcases hbr with hlow | hhigh
  · simp only [Set.mem_setOf_eq] at hlow
    have := neg_abs_le (walk G k ω)
    linarith
  · simp only [Set.mem_setOf_eq] at hhigh
    have := le_abs_self (walk G k ω)
    linarith

noncomputable def result2Slope (vmin vmax : ℝ) : ℝ :=
  max 20 ((4 * result2StepConst vmin vmax / result1LowerConst vmin vmax) ^ ((1 : ℝ) / 7))

lemma le_result2Slope (vmin vmax : ℝ) : (20 : ℝ) ≤ result2Slope vmin vmax := le_max_left _ _

lemma rpow_one_seventh_pow_seven {x : ℝ} (hx : 0 ≤ x) : (x ^ ((1 : ℝ) / 7)) ^ (7 : ℕ) = x := by
  rw [← Real.rpow_natCast (x ^ ((1 : ℝ) / 7)) 7, ← Real.rpow_mul hx]
  norm_num

lemma four_result2StepConst_le {vmin vmax : ℝ} (hvmin : 0 < vmin) (hvmax : 0 < vmax) :
    4 * result2StepConst vmin vmax
      ≤ result1LowerConst vmin vmax * result2Slope vmin vmax ^ 7 := by
  have hα : (0 : ℝ) < result1LowerConst vmin vmax := result1LowerConst_pos hvmin hvmax
  have hS : (0 : ℝ) ≤ result2StepConst vmin vmax := result2StepConst_nonneg vmin vmax
  have hr0 : (0 : ℝ) ≤ 4 * result2StepConst vmin vmax / result1LowerConst vmin vmax := by
    positivity
  have hroot : (4 * result2StepConst vmin vmax / result1LowerConst vmin vmax) ^ ((1 : ℝ) / 7)
      ≤ result2Slope vmin vmax := le_max_right _ _
  have hpow : 4 * result2StepConst vmin vmax / result1LowerConst vmin vmax
      ≤ result2Slope vmin vmax ^ 7 := by
    rw [← rpow_one_seventh_pow_seven hr0]
    exact pow_le_pow_left₀ (Real.rpow_nonneg hr0 _) hroot 7
  rw [div_le_iff₀ hα] at hpow
  linarith

theorem IsGaussianWalk.le_measure_bandEvent_of_result1Lower (h : IsGaussianWalk G v μ)
    {vmin vmax : ℝ} (hv : VarBracket v vmin vmax) {R : ℝ}
    (hR : Result1LowerOn G μ vmin R (result1LowerConst vmin vmax)) :
      ∀ a : ℝ, result2ThresholdOf R ≤ a → ∀ n : ℕ, 1 ≤ n →
        4 * Real.log n ^ 20 ≤ (n : ℝ) → 4 * Real.log n ^ 8 ≤ (n : ℝ) * vmin →
        ∀ hf g : ℕ → ℝ, (∀ j, 1 ≤ j → j ≤ n → |hf j| ≤ 10 * Real.log j) →
          (∀ j, g j ≤ -(result2Slope vmin vmax * j)) →
            result1LowerConst vmin vmax / 2 * min 1 (a / √(n : ℝ))
              ≤ (μ (bandEvent G a (result2Slope vmin vmax) hf g n)).toReal := by
  obtain ⟨hvmin, hlo, hhi⟩ := hv
  have hvmax : (0 : ℝ) < vmax := lt_of_lt_of_le hvmin ((hlo 0).trans (hhi 0))
  have hα0 : (0 : ℝ) < result1LowerConst vmin vmax := result1LowerConst_pos hvmin hvmax
  intro a ha n hn hbig hbig2 hf g hhf hg
  set B : ℝ := result2Slope vmin vmax with hBdef
  have hB : (20 : ℝ) ≤ B := le_result2Slope vmin vmax
  have hB0 : (0 : ℝ) < B := by linarith
  have ha1000 : (1000 : ℝ) ≤ a := le_trans (le_result2ThresholdOf R) ha
  have hnR : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hsn : (0 : ℝ) < √(n : ℝ) := Real.sqrt_pos.2 (by linarith)
  have hmin0 : (0 : ℝ) ≤ min 1 (a / √(n : ℝ)) :=
    le_min zero_le_one (by positivity)
  have hlog20 : (0 : ℝ) ≤ Real.log n ^ 20 := by positivity
  have hlog8 : (0 : ℝ) ≤ Real.log n ^ 8 := by positivity
  have hhfup : ∀ j, 1 ≤ j → j ≤ n → hf j ≤ 10 * Real.log j :=
    fun j hj1 hjn => le_trans (le_abs_self _) (hhf j hj1 hjn)
  have hhflow : ∀ j, 1 ≤ j → j ≤ n → -(10 * Real.log j) ≤ hf j :=
    fun j hj1 hjn => by linarith [neg_abs_le (hf j), hhf j hj1 hjn]
  
  have hmain : result1LowerConst vmin vmax * min 1 (a / √(n : ℝ))
      ≤ (μ (upperEvent G a hf n)).toReal :=
    hR a (le_trans (le_result2ThresholdOf_right R) ha) n hn (by linarith) (by linarith) hf
      hhflow
  
  have hSm : MeasurableSet (⋃ k ∈ (Finset.Icc 1 n : Finset ℕ), breakSet G B k) :=
    Finset.measurableSet_biUnion _ fun k _ => measurableSet_breakSet h B k
  have hsplit : μ (upperEvent G a hf n)
      ≤ μ (bandEvent G a B hf g n)
        + ∑ k ∈ Finset.Icc 1 n, μ (badSet G (fun j => a + hf j) (B * (k : ℝ) / 2) k n) := by
    have hdiff : upperEvent G a hf n \ (⋃ k ∈ (Finset.Icc 1 n : Finset ℕ), breakSet G B k)
        ⊆ bandEvent G a B hf g n := by
      rintro ω ⟨hω, hout⟩
      refine mem_bandEvent_of_forall_notMem_breakSet hhflow hg hω fun k hk1 hkn hmem => hout ?_
      exact Set.mem_biUnion (Finset.mem_Icc.2 ⟨hk1, hkn⟩) hmem
    have hinter : upperEvent G a hf n ∩ (⋃ k ∈ (Finset.Icc 1 n : Finset ℕ), breakSet G B k)
        = ⋃ k ∈ (Finset.Icc 1 n : Finset ℕ), (upperEvent G a hf n ∩ breakSet G B k) := by
      rw [Set.inter_iUnion₂]
    calc μ (upperEvent G a hf n)
        = μ (upperEvent G a hf n ∩ (⋃ k ∈ (Finset.Icc 1 n : Finset ℕ), breakSet G B k))
            + μ (upperEvent G a hf n \ (⋃ k ∈ (Finset.Icc 1 n : Finset ℕ), breakSet G B k)) :=
          (measure_inter_add_sdiff _ hSm).symm
      _ ≤ (∑ k ∈ Finset.Icc 1 n, μ (badSet G (fun j => a + hf j) (B * (k : ℝ) / 2) k n))
            + μ (bandEvent G a B hf g n) := by
          refine add_le_add ?_ (measure_mono hdiff)
          rw [hinter]
          refine le_trans (measure_biUnion_finset_le _ _) (Finset.sum_le_sum fun k hk => ?_)
          exact measure_mono
            (inter_breakSet_subset_badSet hB (Finset.mem_Icc.1 hk).1)
      _ = _ := add_comm _ _
  
  have hreal : (μ (upperEvent G a hf n)).toReal
      ≤ (μ (bandEvent G a B hf g n)).toReal
        + ∑ k ∈ Finset.Icc 1 n,
            (μ (badSet G (fun j => a + hf j) (B * (k : ℝ) / 2) k n)).toReal := by
    have hsne : (∑ k ∈ Finset.Icc 1 n,
        μ (badSet G (fun j => a + hf j) (B * (k : ℝ) / 2) k n)) ≠ ⊤ :=
      ENNReal.sum_ne_top.2 fun k _ => measure_ne_top _ _
    have hmono := ENNReal.toReal_mono
      (ENNReal.add_ne_top.2 ⟨measure_ne_top _ _, hsne⟩) hsplit
    rwa [ENNReal.toReal_add (measure_ne_top _ _) hsne,
      ENNReal.toReal_sum (fun k _ => measure_ne_top _ _)] at hmono
  
  have hbad : ∑ k ∈ Finset.Icc 1 n,
        (μ (badSet G (fun j => a + hf j) (B * (k : ℝ) / 2) k n)).toReal
      ≤ 2 * (result2StepConst vmin vmax * min 1 (a / √(n : ℝ)) / B ^ 7) := by
    have hterm : ∀ k ∈ Finset.Icc 1 n,
        (μ (badSet G (fun j => a + hf j) (B * (k : ℝ) / 2) k n)).toReal
          ≤ (result2StepConst vmin vmax * min 1 (a / √(n : ℝ)) / B ^ 7)
              * ((1 : ℝ) / (k : ℝ) ^ 2) := by
      intro k hk
      obtain ⟨hk1, hkn⟩ := Finset.mem_Icc.1 hk
      have hkR : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk1
      have := h.measure_badSet_le_uniform ⟨hvmin, hlo, hhi⟩ ha1000 hB hk1 hkn hbig hbig2 hhfup
      calc (μ (badSet G (fun j => a + hf j) (B * (k : ℝ) / 2) k n)).toReal
          ≤ result2StepConst vmin vmax * min 1 (a / √(n : ℝ)) / (B ^ 7 * (k : ℝ) ^ 2) := this
        _ = (result2StepConst vmin vmax * min 1 (a / √(n : ℝ)) / B ^ 7)
              * ((1 : ℝ) / (k : ℝ) ^ 2) := by
            field_simp
    refine le_trans (Finset.sum_le_sum hterm) ?_
    rw [← Finset.mul_sum]
    have hfac : (0 : ℝ) ≤ result2StepConst vmin vmax * min 1 (a / √(n : ℝ)) / B ^ 7 :=
      div_nonneg (mul_nonneg (result2StepConst_nonneg vmin vmax) hmin0) (by positivity)
    calc (result2StepConst vmin vmax * min 1 (a / √(n : ℝ)) / B ^ 7)
          * ∑ k ∈ Finset.Icc 1 n, (1 : ℝ) / (k : ℝ) ^ 2
        ≤ (result2StepConst vmin vmax * min 1 (a / √(n : ℝ)) / B ^ 7) * 2 :=
          mul_le_mul_of_nonneg_left (sum_inv_sq_Icc_le_two n) hfac
      _ = _ := by ring
  
  have hhalf : 2 * (result2StepConst vmin vmax * min 1 (a / √(n : ℝ)) / B ^ 7)
      ≤ result1LowerConst vmin vmax / 2 * min 1 (a / √(n : ℝ)) := by
    have hkey : 4 * result2StepConst vmin vmax ≤ result1LowerConst vmin vmax * B ^ 7 :=
      four_result2StepConst_le hvmin hvmax
    have hB7 : (0 : ℝ) < B ^ 7 := by positivity
    rw [show 2 * (result2StepConst vmin vmax * min 1 (a / √(n : ℝ)) / B ^ 7)
        = 2 * result2StepConst vmin vmax * min 1 (a / √(n : ℝ)) / B ^ 7 from by ring,
      div_le_iff₀ hB7]
    linarith [mul_le_mul_of_nonneg_right hkey hmin0]
  linarith

end RMF
end HarperUnit50

/- Source: RMF.EulerProduct.RademacherTwoPointTiltLaw -/
section HarperUnit51
open MeasureTheory

namespace RMF

variable {a₁ a₂ : ℂ}

lemma exp_two_localLogAdd_pair_eq {z : ℂ} (hz : ‖z‖ = 1) (h₁ : ‖a₁‖ < 1) (h₂ : ‖a₂‖ < 1) :
    Real.exp (2 * localLogAdd a₁ z + 2 * localLogAdd a₂ z)
      = ‖1 + z * a₁‖ ^ 2 * ‖1 + z * a₂‖ ^ 2 := by
  rw [Real.exp_add, exp_two_localLogAdd_eq hz h₁, exp_two_localLogAdd_eq hz h₂]

lemma exp_two_localLogAdd_pair_ae_eq (h₁ : ‖a₁‖ < 1) (h₂ : ‖a₂‖ < 1) :
    (fun z => Real.exp (2 * localLogAdd a₁ z + 2 * localLogAdd a₂ z))
      =ᵐ[rademacherLaw] fun z => ‖1 + z * a₁‖ ^ 2 * ‖1 + z * a₂‖ ^ 2 := by
  filter_upwards [norm_eq_one_rademacherLaw] with z hz
  exact exp_two_localLogAdd_pair_eq hz h₁ h₂

lemma integrable_exp_two_localLogAdd_pair (h₁ : ‖a₁‖ < 1) (h₂ : ‖a₂‖ < 1) :
    Integrable (fun z => Real.exp (2 * localLogAdd a₁ z + 2 * localLogAdd a₂ z))
      rademacherLaw := by
  refine (memLp_top_of_bound ?_ ((1 + ‖a₁‖) ^ 2 * (1 + ‖a₂‖) ^ 2) ?_).integrable le_top
  · exact ((((measurable_localLogAdd a₁).const_mul 2).add
      ((measurable_localLogAdd a₂).const_mul 2))).exp.aestronglyMeasurable
  · filter_upwards [norm_eq_one_rademacherLaw] with z hz
    rw [Real.norm_eq_abs, abs_of_nonneg (Real.exp_nonneg _), Real.exp_add]
    exact mul_le_mul (exp_two_localLogAdd_le hz h₁) (exp_two_localLogAdd_le hz h₂)
      (Real.exp_nonneg _) (by positivity)

lemma integral_exp_two_localLogAdd_pair_rademacherLaw (h₁ : ‖a₁‖ < 1) (h₂ : ‖a₂‖ < 1) :
    (∫ z, Real.exp (2 * localLogAdd a₁ z + 2 * localLogAdd a₂ z) ∂rademacherLaw)
      = (1 + ‖a₁‖ ^ 2) * (1 + ‖a₂‖ ^ 2) + 4 * a₁.re * a₂.re := by
  rw [integral_congr_ae (exp_two_localLogAdd_pair_ae_eq h₁ h₂), integral_rademacherLaw_eq,
    norm_one_add_mul_sq_eq (z := 1) (w := a₁) (by simp),
    norm_one_add_mul_sq_eq (z := 1) (w := a₂) (by simp),
    norm_one_add_mul_sq_eq (z := -1) (w := a₁) (by simp),
    norm_one_add_mul_sq_eq (z := -1) (w := a₂) (by simp)]
  simp only [one_mul, smul_eq_mul, neg_one_mul, Complex.neg_re]
  ring

lemma zero_lt_pair_norm (h₁ : ‖a₁‖ < 1) (h₂ : ‖a₂‖ < 1) :
    (0 : ℝ) < (1 + ‖a₁‖ ^ 2) * (1 + ‖a₂‖ ^ 2) + 4 * a₁.re * a₂.re := by
  rw [← integral_exp_two_localLogAdd_pair_rademacherLaw h₁ h₂,
    integral_congr_ae (exp_two_localLogAdd_pair_ae_eq h₁ h₂), integral_rademacherLaw_eq,
    smul_eq_mul]
  have hp : ∀ z : ℂ, ‖z‖ = 1 → (0 : ℝ) < ‖1 + z * a₁‖ ^ 2 * ‖1 + z * a₂‖ ^ 2 := by
    intro z hz
    exact mul_pos (pow_pos (norm_one_add_mul_pos hz h₁) 2)
      (pow_pos (norm_one_add_mul_pos hz h₂) 2)
  have hpos1 := hp 1 (by simp)
  have hpos2 := hp (-1) (by simp)
  linarith

lemma isProbabilityMeasure_tilted_localLogAdd_pair (h₁ : ‖a₁‖ < 1) (h₂ : ‖a₂‖ < 1) :
    IsProbabilityMeasure
      (rademacherLaw.tilted fun z => 2 * localLogAdd a₁ z + 2 * localLogAdd a₂ z) :=
  isProbabilityMeasure_tilted (integrable_exp_two_localLogAdd_pair h₁ h₂)

theorem integral_tilted_localLogAdd_pair_rademacherLaw (h₁ : ‖a₁‖ < 1) (h₂ : ‖a₂‖ < 1)
    (g : ℂ → ℝ) :
    (∫ z, g z ∂(rademacherLaw.tilted fun z => 2 * localLogAdd a₁ z + 2 * localLogAdd a₂ z))
      = (g 1 * ((1 + 2 * a₁.re + ‖a₁‖ ^ 2) * (1 + 2 * a₂.re + ‖a₂‖ ^ 2))
          + g (-1) * ((1 - 2 * a₁.re + ‖a₁‖ ^ 2) * (1 - 2 * a₂.re + ‖a₂‖ ^ 2)))
        / (2 * ((1 + ‖a₁‖ ^ 2) * (1 + ‖a₂‖ ^ 2) + 4 * a₁.re * a₂.re)) := by
  have hZ := zero_lt_pair_norm h₁ h₂
  rw [integral_tilted, integral_exp_two_localLogAdd_pair_rademacherLaw h₁ h₂,
    integral_rademacherLaw_eq,
    exp_two_localLogAdd_pair_eq (z := 1) (by simp) h₁ h₂,
    exp_two_localLogAdd_pair_eq (z := -1) (by simp) h₁ h₂,
    norm_one_add_mul_sq_eq (z := 1) (w := a₁) (by simp),
    norm_one_add_mul_sq_eq (z := 1) (w := a₂) (by simp),
    norm_one_add_mul_sq_eq (z := -1) (w := a₁) (by simp),
    norm_one_add_mul_sq_eq (z := -1) (w := a₂) (by simp)]
  simp only [one_mul, smul_eq_mul, neg_one_mul, Complex.neg_re]
  field_simp
  ring

private lemma pair_split_atoms {g₁ gₘ N Z : ℝ} (hZ : Z ≠ 0) :
    (g₁ * (Z + 2 * N) + gₘ * (Z - 2 * N)) / (2 * Z)
      = 2⁻¹ * (g₁ + gₘ) + N / Z * (g₁ - gₘ) := by
  field_simp
  ring

noncomputable def pairTiltMultiplier (a₁ a₂ : ℂ) : ℝ :=
  (a₁.re * (1 + ‖a₂‖ ^ 2) + a₂.re * (1 + ‖a₁‖ ^ 2))
    / ((1 + ‖a₁‖ ^ 2) * (1 + ‖a₂‖ ^ 2) + 4 * a₁.re * a₂.re)

theorem integral_tilted_pair_eq_add_rademacherLaw (h₁ : ‖a₁‖ < 1) (h₂ : ‖a₂‖ < 1) (g : ℂ → ℝ) :
    (∫ z, g z ∂(rademacherLaw.tilted fun z => 2 * localLogAdd a₁ z + 2 * localLogAdd a₂ z))
      = (∫ z, g z ∂rademacherLaw) + pairTiltMultiplier a₁ a₂ * (g 1 - g (-1)) := by
  have hZ := zero_lt_pair_norm h₁ h₂
  rw [integral_tilted_localLogAdd_pair_rademacherLaw h₁ h₂, integral_rademacherLaw_eq,
    pairTiltMultiplier, smul_eq_mul,
    show (1 + 2 * a₁.re + ‖a₁‖ ^ 2) * (1 + 2 * a₂.re + ‖a₂‖ ^ 2)
        = ((1 + ‖a₁‖ ^ 2) * (1 + ‖a₂‖ ^ 2) + 4 * a₁.re * a₂.re)
          + 2 * (a₁.re * (1 + ‖a₂‖ ^ 2) + a₂.re * (1 + ‖a₁‖ ^ 2)) from by ring,
    show (1 - 2 * a₁.re + ‖a₁‖ ^ 2) * (1 - 2 * a₂.re + ‖a₂‖ ^ 2)
        = ((1 + ‖a₁‖ ^ 2) * (1 + ‖a₂‖ ^ 2) + 4 * a₁.re * a₂.re)
          - 2 * (a₁.re * (1 + ‖a₂‖ ^ 2) + a₂.re * (1 + ‖a₁‖ ^ 2)) from by ring]
  exact pair_split_atoms (ne_of_gt hZ)

private lemma pair_multiplier_sub (N Z r : ℝ) (hZ : Z ≠ 0) : N / Z - r = (N - r * Z) / Z := by
  field_simp

private lemma pair_multiplier_numer_bound {u v r t : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v)
    (hr : |r| ≤ u) (ht : |t| ≤ v) (hA : u + v ≤ 1 / 2) :
    |(-(r * u ^ 2) - t * v ^ 2 - (r + t) * (u ^ 2 * v ^ 2 + 4 * (r * t)))|
      ≤ 9 / 4 * (u + v) ^ 3 := by
  have hA0 : (0 : ℝ) ≤ u + v := by linarith
  have h1 : |r * u ^ 2| ≤ u ^ 3 := by
    rw [abs_mul, abs_of_nonneg (sq_nonneg u)]
    calc |r| * u ^ 2 ≤ u * u ^ 2 := mul_le_mul_of_nonneg_right hr (sq_nonneg u)
      _ = u ^ 3 := by ring
  have h2 : |t * v ^ 2| ≤ v ^ 3 := by
    rw [abs_mul, abs_of_nonneg (sq_nonneg v)]
    calc |t| * v ^ 2 ≤ v * v ^ 2 := mul_le_mul_of_nonneg_right ht (sq_nonneg v)
      _ = v ^ 3 := by ring
  have h3 : |r + t| ≤ u + v := (abs_add_le r t).trans (add_le_add hr ht)
  have h4 : |u ^ 2 * v ^ 2 + 4 * (r * t)| ≤ u ^ 2 * v ^ 2 + 4 * (u * v) := by
    have hrt : |4 * (r * t)| ≤ 4 * (u * v) := by
      rw [abs_mul, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 4)]
      exact mul_le_mul_of_nonneg_left (mul_le_mul hr ht (abs_nonneg t) hu) (by norm_num)
    refine (abs_add_le _ _).trans ?_
    rw [abs_of_nonneg (by positivity : (0 : ℝ) ≤ u ^ 2 * v ^ 2)]
    linarith
  have h5 : |(r + t) * (u ^ 2 * v ^ 2 + 4 * (r * t))|
      ≤ (u + v) * (u ^ 2 * v ^ 2 + 4 * (u * v)) := by
    rw [abs_mul]
    exact mul_le_mul h3 h4 (abs_nonneg _) hA0
  rw [show -(r * u ^ 2) - t * v ^ 2 - (r + t) * (u ^ 2 * v ^ 2 + 4 * (r * t))
      = -(r * u ^ 2) + -(t * v ^ 2) + -((r + t) * (u ^ 2 * v ^ 2 + 4 * (r * t))) from by ring]
  refine (le_trans (abs_add_le _ _) (add_le_add (abs_add_le _ _) le_rfl)).trans ?_
  simp only [abs_neg]
  have hc1 : u ^ 3 + v ^ 3 ≤ (u + v) ^ 3 := by
    nlinarith [mul_nonneg (mul_nonneg hu hv) hA0]
  have hc2 : 4 * (u * v) ≤ (u + v) ^ 2 := by nlinarith [sq_nonneg (u - v)]
  have hc3 : u ^ 2 * v ^ 2 ≤ (u + v) ^ 4 / 16 := by
    nlinarith [hc2, mul_nonneg hu hv, sq_nonneg (u + v)]
  have hc4 : (u + v) * (u ^ 2 * v ^ 2 + 4 * (u * v))
      ≤ (u + v) * ((u + v) ^ 4 / 16 + (u + v) ^ 2) :=
    mul_le_mul_of_nonneg_left (by linarith) hA0
  have hsq : (u + v) ^ 2 ≤ 4 := by nlinarith [hA0, hA]
  have hc5 : (u + v) * ((u + v) ^ 4 / 16 + (u + v) ^ 2) ≤ 5 / 4 * (u + v) ^ 3 := by
    nlinarith [mul_nonneg (pow_nonneg hA0 3) (by linarith : (0 : ℝ) ≤ 4 - (u + v) ^ 2)]
  linarith

lemma abs_pairTiltMultiplier_sub_le (h₁ : ‖a₁‖ < 1) (h₂ : ‖a₂‖ < 1)
    (hA : ‖a₁‖ + ‖a₂‖ ≤ 1 / 2) :
    |pairTiltMultiplier a₁ a₂ - (a₁.re + a₂.re)| ≤ 3 * (‖a₁‖ + ‖a₂‖) ^ 3 := by
  have hZ := zero_lt_pair_norm h₁ h₂
  have hu : (0 : ℝ) ≤ ‖a₁‖ := norm_nonneg a₁
  have hv : (0 : ℝ) ≤ ‖a₂‖ := norm_nonneg a₂
  have hr : |a₁.re| ≤ ‖a₁‖ := Complex.abs_re_le_norm a₁
  have ht : |a₂.re| ≤ ‖a₂‖ := Complex.abs_re_le_norm a₂
  
  have hZlb : (3 : ℝ) / 4 ≤ (1 + ‖a₁‖ ^ 2) * (1 + ‖a₂‖ ^ 2) + 4 * a₁.re * a₂.re := by
    have hprod : |4 * a₁.re * a₂.re| ≤ 4 * (‖a₁‖ * ‖a₂‖) := by
      rw [abs_mul, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 4)]
      linarith [mul_le_mul hr ht (abs_nonneg _) hu]
    have h4 : 4 * (‖a₁‖ * ‖a₂‖) ≤ (‖a₁‖ + ‖a₂‖) ^ 2 := by nlinarith [sq_nonneg (‖a₁‖ - ‖a₂‖)]
    have hsq : (‖a₁‖ + ‖a₂‖) ^ 2 ≤ 1 / 4 := by nlinarith [hA, hu, hv]
    have hone : (1 : ℝ) ≤ (1 + ‖a₁‖ ^ 2) * (1 + ‖a₂‖ ^ 2) := by
      nlinarith [sq_nonneg ‖a₁‖, sq_nonneg ‖a₂‖]
    have habs := abs_le.1 hprod
    linarith [habs.1]
  have hsplit : pairTiltMultiplier a₁ a₂ - (a₁.re + a₂.re)
      = (-(a₁.re * ‖a₁‖ ^ 2) - a₂.re * ‖a₂‖ ^ 2
            - (a₁.re + a₂.re) * (‖a₁‖ ^ 2 * ‖a₂‖ ^ 2 + 4 * (a₁.re * a₂.re)))
        / ((1 + ‖a₁‖ ^ 2) * (1 + ‖a₂‖ ^ 2) + 4 * a₁.re * a₂.re) := by
    rw [pairTiltMultiplier, pair_multiplier_sub _ _ _ hZ.ne']
    congr 1
    ring
  rw [hsplit, abs_div, abs_of_pos hZ, div_le_iff₀ hZ]
  have hnum := pair_multiplier_numer_bound hu hv hr ht hA
  have hZmul : 3 * (‖a₁‖ + ‖a₂‖) ^ 3 * ((3 : ℝ) / 4)
      ≤ 3 * (‖a₁‖ + ‖a₂‖) ^ 3 * ((1 + ‖a₁‖ ^ 2) * (1 + ‖a₂‖ ^ 2) + 4 * a₁.re * a₂.re) :=
    mul_le_mul_of_nonneg_left hZlb (by positivity)
  linarith

lemma abs_pairTiltMultiplier_le (h₁ : ‖a₁‖ < 1) (h₂ : ‖a₂‖ < 1) (hA : ‖a₁‖ + ‖a₂‖ ≤ 1 / 2) :
    |pairTiltMultiplier a₁ a₂| ≤ 2 * (‖a₁‖ + ‖a₂‖) := by
  have hA0 : (0 : ℝ) ≤ ‖a₁‖ + ‖a₂‖ := by positivity
  have hsub := abs_pairTiltMultiplier_sub_le h₁ h₂ hA
  have hre : |a₁.re + a₂.re| ≤ ‖a₁‖ + ‖a₂‖ :=
    (abs_add_le _ _).trans (add_le_add (Complex.abs_re_le_norm a₁) (Complex.abs_re_le_norm a₂))
  have hcube : 3 * (‖a₁‖ + ‖a₂‖) ^ 3 ≤ ‖a₁‖ + ‖a₂‖ := by
    nlinarith [mul_nonneg hA0 (by nlinarith [hA0, hA] : (0 : ℝ) ≤ 1 - 3 * (‖a₁‖ + ‖a₂‖) ^ 2)]
  linarith [abs_sub_abs_le_abs_sub (pairTiltMultiplier a₁ a₂) (a₁.re + a₂.re)]

end RMF
end HarperUnit51

/- Source: RMF.EulerProduct.RademacherTiltedPrimes -/
section HarperUnit52
open Finset MeasureTheory ProbabilityTheory

namespace RMF

variable {Ω : Type*} [MeasurableSpace Ω]

noncomputable def localTiltAdd (s : ℂ) (p : Nat.Primes) (z : ℂ) : ℝ :=
  2 * localLogAdd (((p : ℕ) : ℂ) ^ (-s)) z

lemma measurable_localTiltAdd (s : ℂ) (p : Nat.Primes) : Measurable (localTiltAdd s p) :=
  (measurable_localLogAdd _).const_mul 2

lemma integrable_exp_localTiltAdd {X : ℕ → Ω → ℂ} {μ : Measure Ω}
    (hX : IsRademacherPrimeValues X μ) (p : Nat.Primes) {s : ℂ} (hs : 0 < s.re) :
    Integrable (fun ω => Real.exp (localTiltAdd s p (X (p : ℕ) ω))) μ := by
  have hprob := hX.isProbabilityMeasure
  have hw : ‖((p : ℕ) : ℂ) ^ (-s)‖ < 1 := norm_prime_cpow_neg_lt_one p.2 hs
  have hae : ∀ᵐ ω ∂μ, ‖X (p : ℕ) ω‖ = 1 := by
    refine ((hX.hasLaw (p : ℕ) p.2).ae_iff ?_).2 norm_eq_one_rademacherLaw
    exact measurableSet_setOf.1 (measurableSet_eq_fun measurable_norm measurable_const)
  refine (memLp_top_of_bound
    (((measurable_localTiltAdd s p).comp (hX.measurable (p : ℕ) p.2)).exp.aestronglyMeasurable)
    ((1 + ‖((p : ℕ) : ℂ) ^ (-s)‖) ^ 2) ?_).integrable le_top
  filter_upwards [hae] with ω hω
  rw [Real.norm_eq_abs, abs_of_nonneg (Real.exp_nonneg _)]
  exact exp_two_localLogAdd_le hω hw

lemma tiltExponent_ae_eq_sum_rademacher {X : ℕ → Ω → ℂ} {μ : Measure Ω}
    (hX : IsRademacherPrimeValues X μ) (y : ℕ) {s : ℂ} (hs : 0 < s.re) :
    tiltExponent (fun ω => squarefreeExtension fun p => X p ω) y s
      =ᵐ[μ] fun ω => ∑ p ∈ Nat.primesBelow y, 2 * localLogAdd ((p : ℂ) ^ (-s)) (X p ω) := by
  filter_upwards [logNormEuler_ae_eq_sum_rademacher hX y hs] with ω hω
  rw [tiltExponent, hω, Finset.mul_sum]

lemma tiltedMeasure_eq_tilted_finsetSum_rademacher {X : ℕ → Ω → ℂ} {μ : Measure Ω}
    (hX : IsRademacherPrimeValues X μ) (y : ℕ) {s : ℂ} (hs : 0 < s.re) :
    tiltedMeasure (fun ω => squarefreeExtension fun p => X p ω) y s μ
      = μ.tilted fun ω => ∑ p ∈ primesBelowSub y, localTiltAdd s p (X (p : ℕ) ω) := by
  rw [tiltedMeasure, tilted_congr (tiltExponent_ae_eq_sum_rademacher hX y hs)]
  congr 1
  funext ω
  exact (sum_primesBelowSub y fun p => 2 * localLogAdd ((p : ℂ) ^ (-s)) (X p ω)).symm

theorem iIndepFun_tiltedMeasure_rademacher {X : ℕ → Ω → ℂ} {μ : Measure Ω}
    (hX : IsRademacherPrimeValues X μ) (y : ℕ) {s : ℂ} (hs : 0 < s.re) :
    iIndepFun (fun p : Nat.Primes => X (p : ℕ))
      (tiltedMeasure (fun ω => squarefreeExtension fun p => X p ω) y s μ) := by
  rw [tiltedMeasure_eq_tilted_finsetSum_rademacher hX y hs]
  exact iIndepFun_tilted_finsetSum (𝓧 := fun _ : Nat.Primes => ℂ)
    (X := fun p : Nat.Primes => X (p : ℕ)) (g := localTiltAdd s)
    hX.iIndep (fun p => hX.measurable (p : ℕ) p.2) (measurable_localTiltAdd s)
    (fun p _ => integrable_exp_localTiltAdd hX p hs)

lemma integrable_exp_tiltExponent_rademacher {X : ℕ → Ω → ℂ} {μ : Measure Ω}
    (hX : IsRademacherPrimeValues X μ) (y : ℕ) {s : ℂ} (hs : 0 < s.re) :
    Integrable (fun ω =>
      Real.exp (tiltExponent (fun ω => squarefreeExtension fun p => X p ω) y s ω)) μ := by
  have hprob := hX.isProbabilityMeasure
  have hrmf : IsRademacherRMF (fun ω => squarefreeExtension fun p => X p ω) μ := hX.isRademacherRMF
  have hnorm : ∀ᵐ ω ∂μ, ∀ p ∈ Nat.primesBelow y, ‖X p ω‖ = 1 := by
    refine (Filter.eventually_all_finset _).2 fun p hp => ?_
    refine ((hX.hasLaw p (Nat.prime_of_mem_primesBelow hp)).ae_iff ?_).2 norm_eq_one_rademacherLaw
    exact measurableSet_setOf.1 (measurableSet_eq_fun measurable_norm measurable_const)
  have hm : AEStronglyMeasurable (fun ω =>
      Real.exp (tiltExponent (fun ω => squarefreeExtension fun p => X p ω) y s ω)) μ :=
    ((hrmf.aemeasurable_logNormEuler y hs).const_mul 2).exp.aestronglyMeasurable
  refine (memLp_top_of_bound hm
    (∏ p ∈ Nat.primesBelow y, (1 + ‖((p : ℕ) : ℂ) ^ (-s)‖) ^ 2) ?_).integrable le_top
  filter_upwards [tiltExponent_ae_eq_sum_rademacher hX y hs, hnorm] with ω hω hn
  rw [Real.norm_eq_abs, abs_of_nonneg (Real.exp_nonneg _), hω, Real.exp_sum]
  refine Finset.prod_le_prod₀ (fun p _ => (Real.exp_pos _).le) fun p hp => ?_
  exact exp_two_localLogAdd_le (hn p hp) (norm_prime_cpow_neg_lt_one
    (Nat.prime_of_mem_primesBelow hp) hs)

theorem isProbabilityMeasure_tiltedMeasure_rademacher {X : ℕ → Ω → ℂ} {μ : Measure Ω}
    (hX : IsRademacherPrimeValues X μ) (y : ℕ) {s : ℂ} (hs : 0 < s.re) :
    IsProbabilityMeasure
      (tiltedMeasure (fun ω => squarefreeExtension fun p => X p ω) y s μ) := by
  have hprob := hX.isProbabilityMeasure
  exact isProbabilityMeasure_tilted (integrable_exp_tiltExponent_rademacher hX y hs)

theorem iIndepFun_localLogAdd_tiltedMeasure_rademacher {X : ℕ → Ω → ℂ} {μ : Measure Ω}
    (hX : IsRademacherPrimeValues X μ) (y : ℕ) {s : ℂ} (hs : 0 < s.re) (w : Nat.Primes → ℂ) :
    iIndepFun (fun (p : Nat.Primes) (ω : Ω) => localLogAdd (w p) (X (p : ℕ) ω))
      (tiltedMeasure (fun ω => squarefreeExtension fun p => X p ω) y s μ) :=
  (iIndepFun_tiltedMeasure_rademacher hX y hs).comp (fun p => localLogAdd (w p))
    (fun p => measurable_localLogAdd (w p))

theorem map_tiltedMeasure_rademacher {X : ℕ → Ω → ℂ} {μ : Measure Ω}
    (hX : IsRademacherPrimeValues X μ) (y : ℕ) {s : ℂ} (hs : 0 < s.re) {p : Nat.Primes}
    (hp : p ∈ primesBelowSub y) :
    (tiltedMeasure (fun ω => squarefreeExtension fun p => X p ω) y s μ).map (X (p : ℕ))
      = rademacherLaw.tilted (localTiltAdd s p) := by
  rw [tiltedMeasure_eq_tilted_finsetSum_rademacher hX y hs,
    map_tilted_finsetSum_of_mem (𝓧 := fun _ : Nat.Primes => ℂ)
      (X := fun q : Nat.Primes => X (q : ℕ)) (g := localTiltAdd s)
      hX.iIndep (fun q => hX.measurable (q : ℕ) q.2) (measurable_localTiltAdd s)
      (fun q _ => integrable_exp_localTiltAdd hX q hs) hp,
    (hX.hasLaw (p : ℕ) p.2).map_eq]

end RMF
end HarperUnit52

/- Source: RMF.EulerProduct.TiltedMoments -/
section HarperUnit53
open MeasureTheory ProbabilityTheory

namespace RMF

variable {Ω : Type*} [MeasurableSpace Ω] {X : ℕ → Ω → ℂ} {μ : Measure Ω}

theorem integral_comp_tiltedMeasure (hX : IsSteinhausPrimeValues X μ) (y : ℕ) {s : ℂ}
    (hs : 0 < s.re) {p : Nat.Primes} (hp : p ∈ primesBelowSub y) {g : ℂ → ℝ} (hg : Measurable g) :
    ∫ ω, g (X (p : ℕ) ω) ∂(tiltedMeasure (fun ω => compMultExtension fun p => X p ω) y s μ)
      = ∫ z, g z ∂(steinhausLaw.tilted fun z => 2 * localLog (((p : ℕ) : ℂ) ^ (-s)) z) := by
  rw [← integral_map (hX.measurable (p : ℕ) p.2).aemeasurable hg.aestronglyMeasurable,
    hX.map_tiltedMeasure y hs hp]
  rfl

theorem abs_integral_localLog_tiltedMeasure_sub_re_le (hX : IsSteinhausPrimeValues X μ) (y : ℕ)
    {s : ℂ} (hs : 0 < s.re) {p : Nat.Primes} (hp : p ∈ primesBelowSub y) {w : ℂ} (hw : ‖w‖ < 1) :
    |(∫ ω, localLog w (X (p : ℕ) ω)
          ∂(tiltedMeasure (fun ω => compMultExtension fun p => X p ω) y s μ))
        - (w * (starRingEnd ℂ) (((p : ℕ) : ℂ) ^ (-s))).re|
      ≤ ‖w * (starRingEnd ℂ) (((p : ℕ) : ℂ) ^ (-s))‖ ^ 2
          * (1 - ‖w * (starRingEnd ℂ) (((p : ℕ) : ℂ) ^ (-s))‖)⁻¹ / 2 := by
  rw [integral_comp_tiltedMeasure hX y hs hp (measurable_localLog w)]
  exact abs_integral_localLog_tilted_sub_re_le (norm_prime_cpow_neg_lt_one p.2 hs) hw

theorem abs_integral_localLog_sq_tiltedMeasure_sub_le (hX : IsSteinhausPrimeValues X μ) (y : ℕ)
    {s : ℂ} (hs : 0 < s.re) {p : Nat.Primes} (hp : p ∈ primesBelowSub y) {w : ℂ}
    (hw : ‖w‖ ≤ 1 / 5) :
    |(∫ ω, localLog w (X (p : ℕ) ω) ^ 2
          ∂(tiltedMeasure (fun ω => compMultExtension fun p => X p ω) y s μ)) - ‖w‖ ^ 2 / 2|
      ≤ 20 * ‖w‖ ^ 3 + ‖w‖ ^ 2 * ‖((p : ℕ) : ℂ) ^ (-s)‖ ^ 2 / 2 := by
  rw [integral_comp_tiltedMeasure hX y hs hp ((measurable_localLog w).pow_const 2)]
  exact abs_integral_localLog_sq_tilted_sub_le (norm_prime_cpow_neg_lt_one p.2 hs) hw

theorem integral_abs_localLog_cube_tiltedMeasure_le (hX : IsSteinhausPrimeValues X μ) (y : ℕ)
    {s : ℂ} (hs : 0 < s.re) {p : Nat.Primes} (hp : p ∈ primesBelowSub y) {w : ℂ}
    (hw : ‖w‖ ≤ 1 / 5) :
    (∫ ω, |localLog w (X (p : ℕ) ω)| ^ 3
        ∂(tiltedMeasure (fun ω => compMultExtension fun p => X p ω) y s μ))
      ≤ (11 / 5 : ℝ) ^ 3 * ‖w‖ ^ 3 := by
  have hg : Measurable fun z : ℂ => |localLog w z| ^ 3 := by
    simp only [← Real.norm_eq_abs]
    exact (measurable_localLog w).norm.pow_const 3
  rw [integral_comp_tiltedMeasure hX y hs hp hg]
  exact integral_abs_localLog_cube_tilted_le (norm_prime_cpow_neg_lt_one p.2 hs) hw

theorem integrable_comp_tiltedMeasure (hX : IsSteinhausPrimeValues X μ) (y : ℕ) {s : ℂ}
    (hs : 0 < s.re) {p : Nat.Primes} (hp : p ∈ primesBelowSub y) {g : ℂ → ℝ}
    (hg : Integrable g (steinhausLaw.tilted fun z => 2 * localLog (((p : ℕ) : ℂ) ^ (-s)) z)) :
    Integrable (fun ω => g (X (p : ℕ) ω))
      (tiltedMeasure (fun ω => compMultExtension fun p => X p ω) y s μ) := by
  refine Integrable.comp_aemeasurable ?_ (hX.measurable (p : ℕ) p.2).aemeasurable
  rw [hX.map_tiltedMeasure y hs hp]
  exact hg

theorem integrable_localLog_tiltedMeasure (hX : IsSteinhausPrimeValues X μ) (y : ℕ) {s : ℂ}
    (hs : 0 < s.re) {p : Nat.Primes} (hp : p ∈ primesBelowSub y) {w : ℂ} (hw : ‖w‖ ≤ 1 / 5) :
    Integrable (fun ω => localLog w (X (p : ℕ) ω))
      (tiltedMeasure (fun ω => compMultExtension fun p => X p ω) y s μ) :=
  integrable_comp_tiltedMeasure hX y hs hp
    (integrable_localLog_tilted (norm_prime_cpow_neg_lt_one p.2 hs) hw)

theorem integrable_localLog_mul_self_tiltedMeasure (hX : IsSteinhausPrimeValues X μ) (y : ℕ)
    {s : ℂ} (hs : 0 < s.re) {p : Nat.Primes} (hp : p ∈ primesBelowSub y) {w : ℂ}
    (hw : ‖w‖ ≤ 1 / 5) :
    Integrable (fun ω => localLog w (X (p : ℕ) ω) * localLog w (X (p : ℕ) ω))
      (tiltedMeasure (fun ω => compMultExtension fun p => X p ω) y s μ) :=
  integrable_comp_tiltedMeasure hX y hs hp (g := fun z => localLog w z * localLog w z)
    (integrable_localLog_mul_self_tilted (norm_prime_cpow_neg_lt_one p.2 hs) hw)

theorem integrable_abs_cube_localLog_tiltedMeasure (hX : IsSteinhausPrimeValues X μ) (y : ℕ)
    {s : ℂ} (hs : 0 < s.re) {p : Nat.Primes} (hp : p ∈ primesBelowSub y) {w : ℂ}
    (hw : ‖w‖ ≤ 1 / 5) :
    Integrable (fun ω => |localLog w (X (p : ℕ) ω)| ^ 3)
      (tiltedMeasure (fun ω => compMultExtension fun p => X p ω) y s μ) :=
  integrable_comp_tiltedMeasure hX y hs hp (g := fun z => |localLog w z| ^ 3)
    (integrable_abs_pow_localLog_tilted (norm_prime_cpow_neg_lt_one p.2 hs) hw 3)

theorem abs_integral_sum_localLog_tiltedMeasure_sub_le (hX : IsSteinhausPrimeValues X μ) (y : ℕ)
    {s : ℂ} (hs : 0 < s.re) {B : Finset Nat.Primes} (hB : B ⊆ primesBelowSub y)
    {w : Nat.Primes → ℂ} (hw : ∀ p ∈ B, ‖w p‖ ≤ 1 / 5) :
    |(∫ ω, ∑ p ∈ B, localLog (w p) (X (p : ℕ) ω)
          ∂(tiltedMeasure (fun ω => compMultExtension fun p => X p ω) y s μ))
        - ∑ p ∈ B, (w p * (starRingEnd ℂ) (((p : ℕ) : ℂ) ^ (-s))).re|
      ≤ ∑ p ∈ B, ‖w p * (starRingEnd ℂ) (((p : ℕ) : ℂ) ^ (-s))‖ ^ 2
          * (1 - ‖w p * (starRingEnd ℂ) (((p : ℕ) : ℂ) ^ (-s))‖)⁻¹ / 2 := by
  rw [integral_finsetSum B fun p hp =>
      integrable_localLog_tiltedMeasure hX y hs (hB hp) (hw p hp),
    ← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun p hp => ?_)
  exact abs_integral_localLog_tiltedMeasure_sub_re_le hX y hs (hB hp)
    (lt_of_le_of_lt (hw p hp) (by norm_num))

theorem abs_integral_localLog_tiltedMeasure_le (hX : IsSteinhausPrimeValues X μ) (y : ℕ)
    {s : ℂ} (hs : 0 < s.re) {p : Nat.Primes} (hp : p ∈ primesBelowSub y) {w : ℂ}
    (hw : ‖w‖ ≤ 1 / 5) (ha : ‖((p : ℕ) : ℂ) ^ (-s)‖ ≤ 1 / 5) :
    |∫ ω, localLog w (X (p : ℕ) ω)
        ∂(tiltedMeasure (fun ω => compMultExtension fun p => X p ω) y s μ)|
      ≤ 49 / 48 * (‖w‖ * ‖((p : ℕ) : ℂ) ^ (-s)‖) := by
  set a : ℂ := ((p : ℕ) : ℂ) ^ (-s) with hadef
  have hwa : ‖w * (starRingEnd ℂ) a‖ = ‖w‖ * ‖a‖ := by
    rw [norm_mul, Complex.norm_conj]
  have hw0 : (0 : ℝ) ≤ ‖w‖ := norm_nonneg _
  have ha0 : (0 : ℝ) ≤ ‖a‖ := norm_nonneg _
  have hsmall : ‖w * (starRingEnd ℂ) a‖ ≤ 1 / 25 := by
    rw [hwa]; nlinarith
  have hkey := abs_integral_localLog_tiltedMeasure_sub_re_le hX y hs hp
    (lt_of_le_of_lt hw (by norm_num))
  have hre : |(w * (starRingEnd ℂ) a).re| ≤ ‖w‖ * ‖a‖ := by
    rw [← hwa]; exact Complex.abs_re_le_norm _
  have hden : (1 - ‖w * (starRingEnd ℂ) a‖)⁻¹ ≤ 25 / 24 := by
    rw [inv_le_comm₀ (by linarith) (by norm_num)]
    linarith
  have herr : ‖w * (starRingEnd ℂ) a‖ ^ 2 * (1 - ‖w * (starRingEnd ℂ) a‖)⁻¹ / 2
      ≤ 25 / 48 * (‖w‖ * ‖a‖) ^ 2 := by
    rw [hwa] at hden ⊢
    nlinarith [sq_nonneg (‖w‖ * ‖a‖), mul_nonneg hw0 ha0]
  have habs := abs_sub_abs_le_abs_sub
    (∫ ω, localLog w (X (p : ℕ) ω)
      ∂(tiltedMeasure (fun ω => compMultExtension fun p => X p ω) y s μ))
    ((w * (starRingEnd ℂ) a).re)
  nlinarith [hkey, hre, herr, mul_nonneg hw0 ha0]

theorem abs_sum_integral_localLog_sq_tiltedMeasure_sub_le (hX : IsSteinhausPrimeValues X μ) (y : ℕ)
    {s : ℂ} (hs : 0 < s.re) {B : Finset Nat.Primes} (hB : B ⊆ primesBelowSub y)
    {w : Nat.Primes → ℂ} (hw : ∀ p ∈ B, ‖w p‖ ≤ 1 / 5) :
    |(∑ p ∈ B, ∫ ω, localLog (w p) (X (p : ℕ) ω) ^ 2
          ∂(tiltedMeasure (fun ω => compMultExtension fun p => X p ω) y s μ))
        - ∑ p ∈ B, ‖w p‖ ^ 2 / 2|
      ≤ ∑ p ∈ B, (20 * ‖w p‖ ^ 3 + ‖w p‖ ^ 2 * ‖((p : ℕ) : ℂ) ^ (-s)‖ ^ 2 / 2) := by
  rw [← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun p hp => ?_)
  exact abs_integral_localLog_sq_tiltedMeasure_sub_le hX y hs (hB hp) (hw p hp)

theorem abs_blockVar_sub_le (hX : IsSteinhausPrimeValues X μ) (y : ℕ) {s : ℂ} (hs : 0 < s.re)
    {B : Finset Nat.Primes} (hB : B ⊆ primesBelowSub y) {w : Nat.Primes → ℂ}
    (hw : ∀ p ∈ B, ‖w p‖ ≤ 1 / 5) (ha : ∀ p ∈ B, ‖((p : ℕ) : ℂ) ^ (-s)‖ ≤ 1 / 5) :
    |(∑ p ∈ B, ((∫ ω, localLog (w p) (X (p : ℕ) ω) ^ 2
              ∂(tiltedMeasure (fun ω => compMultExtension fun p => X p ω) y s μ))
            - (∫ ω, localLog (w p) (X (p : ℕ) ω)
              ∂(tiltedMeasure (fun ω => compMultExtension fun p => X p ω) y s μ)) ^ 2))
        - ∑ p ∈ B, ‖w p‖ ^ 2 / 2|
      ≤ ∑ p ∈ B, (20 * ‖w p‖ ^ 3
          + 5 / 2 * (‖w p‖ ^ 2 * ‖((p : ℕ) : ℂ) ^ (-s)‖ ^ 2)) := by
  
  have h₂ := abs_sum_integral_localLog_sq_tiltedMeasure_sub_le hX y hs hB hw
  have hmean : ∀ p ∈ B, (∫ ω, localLog (w p) (X (p : ℕ) ω)
      ∂(tiltedMeasure (fun ω => compMultExtension fun p => X p ω) y s μ)) ^ 2
      ≤ 2 * (‖w p‖ ^ 2 * ‖((p : ℕ) : ℂ) ^ (-s)‖ ^ 2) := by
    intro p hp
    have hb := abs_integral_localLog_tiltedMeasure_le hX y hs (hB hp) (hw p hp) (ha p hp)
    have h0 : (0 : ℝ) ≤ |∫ ω, localLog (w p) (X (p : ℕ) ω)
        ∂(tiltedMeasure (fun ω => compMultExtension fun p => X p ω) y s μ)| := abs_nonneg _
    have hprod : (0 : ℝ) ≤ ‖w p‖ * ‖((p : ℕ) : ℂ) ^ (-s)‖ := by positivity
    rw [← sq_abs]
    nlinarith
  have hmeanSum := Finset.sum_le_sum hmean
  have hmeanNonneg : (0 : ℝ) ≤ ∑ p ∈ B, (∫ ω, localLog (w p) (X (p : ℕ) ω)
      ∂(tiltedMeasure (fun ω => compMultExtension fun p => X p ω) y s μ)) ^ 2 :=
    Finset.sum_nonneg fun p _ => sq_nonneg _
  
  rw [show (∑ p ∈ B, ((∫ ω, localLog (w p) (X (p : ℕ) ω) ^ 2
            ∂(tiltedMeasure (fun ω => compMultExtension fun p => X p ω) y s μ))
          - (∫ ω, localLog (w p) (X (p : ℕ) ω)
            ∂(tiltedMeasure (fun ω => compMultExtension fun p => X p ω) y s μ)) ^ 2))
        - ∑ p ∈ B, ‖w p‖ ^ 2 / 2
      = ((∑ p ∈ B, ∫ ω, localLog (w p) (X (p : ℕ) ω) ^ 2
            ∂(tiltedMeasure (fun ω => compMultExtension fun p => X p ω) y s μ))
          - ∑ p ∈ B, ‖w p‖ ^ 2 / 2)
        - ∑ p ∈ B, (∫ ω, localLog (w p) (X (p : ℕ) ω)
            ∂(tiltedMeasure (fun ω => compMultExtension fun p => X p ω) y s μ)) ^ 2 by
    rw [Finset.sum_sub_distrib]; ring]
  refine le_trans (abs_sub _ _) ?_
  rw [show (∑ p ∈ B, (20 * ‖w p‖ ^ 3
        + 5 / 2 * (‖w p‖ ^ 2 * ‖((p : ℕ) : ℂ) ^ (-s)‖ ^ 2)))
      = (∑ p ∈ B, (20 * ‖w p‖ ^ 3 + ‖w p‖ ^ 2 * ‖((p : ℕ) : ℂ) ^ (-s)‖ ^ 2 / 2))
        + ∑ p ∈ B, 2 * (‖w p‖ ^ 2 * ‖((p : ℕ) : ℂ) ^ (-s)‖ ^ 2) by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun p _ => by ring]
  refine add_le_add h₂ ?_
  rw [abs_of_nonneg hmeanNonneg]
  exact hmeanSum

end RMF
end HarperUnit53

/- Source: RMF.EulerProduct.TwoPointTilt -/
section HarperUnit54
open MeasureTheory ProbabilityTheory Real

namespace RMF

variable {Ω : Type*} [MeasurableSpace Ω] {f : Ω → ArithmeticFunction ℂ} {μ : Measure Ω}

noncomputable def tiltExponent₂ (f : Ω → ArithmeticFunction ℂ) (y : ℕ) (s₁ s₂ : ℂ) (ω : Ω) : ℝ :=
  tiltExponent f y s₁ ω + tiltExponent f y s₂ ω

noncomputable def tiltedMeasure₂ (f : Ω → ArithmeticFunction ℂ) (y : ℕ) (s₁ s₂ : ℂ)
    (μ : Measure Ω) : Measure Ω :=
  μ.tilted (tiltExponent₂ f y s₁ s₂)

lemma IsSteinhausRMF.ae_exp_tiltExponent_le (hf : IsSteinhausRMF f μ) (y : ℕ) {s : ℂ}
    (hs : 0 < s.re) :
    ∀ᵐ ω ∂μ, Real.exp (tiltExponent f y s ω)
      ≤ (∏ p ∈ Nat.primesBelow y, (1 - ‖(p : ℂ) ^ (-s)‖)⁻¹) ^ 2 := by
  filter_upwards [hf.exp_tiltExponent_ae_eq y hs, hf.ae_norm_randomEulerProduct_le y hs]
    with ω h1 h2
  rw [h1]
  exact pow_le_pow_left₀ (norm_nonneg _) h2 2

theorem IsSteinhausRMF.integrable_exp_tiltExponent_tilted (hf : IsSteinhausRMF f μ) (y : ℕ)
    {s₁ s₂ : ℂ} (hs₁ : 0 < s₁.re) (hs₂ : 0 < s₂.re) :
    Integrable (fun ω => Real.exp (tiltExponent f y s₂ ω)) (tiltedMeasure f y s₁ μ) := by
  have hP := hf.isProbabilityMeasure_tiltedMeasure y hs₁
  have hac : tiltedMeasure f y s₁ μ ≪ μ := tiltedMeasure_absolutelyContinuous f y s₁ μ
  refine Integrable.mono'
    (integrable_const ((∏ p ∈ Nat.primesBelow y, (1 - ‖(p : ℂ) ^ (-s₂)‖)⁻¹) ^ 2))
    (((hf.integrable_exp_tiltExponent y hs₂).aestronglyMeasurable).mono_ac hac) ?_
  filter_upwards [Filter.Eventually.filter_mono hac.ae_le
    (hf.ae_exp_tiltExponent_le y hs₂)] with ω hω
  rw [Real.norm_eq_abs, abs_of_nonneg (Real.exp_nonneg _)]
  exact hω

theorem IsSteinhausRMF.tiltedMeasure₂_eq (hf : IsSteinhausRMF f μ) (y : ℕ) {s₁ s₂ : ℂ}
    (hs₁ : 0 < s₁.re) :
    tiltedMeasure₂ f y s₁ s₂ μ = (tiltedMeasure f y s₁ μ).tilted (tiltExponent f y s₂) := by
  rw [tiltedMeasure₂, tiltedMeasure,
    tilted_tilted (hf.integrable_exp_tiltExponent y hs₁)]
  rfl

theorem IsSteinhausRMF.isProbabilityMeasure_tiltedMeasure₂ (hf : IsSteinhausRMF f μ) (y : ℕ)
    {s₁ s₂ : ℂ} (hs₁ : 0 < s₁.re) (hs₂ : 0 < s₂.re) :
    IsProbabilityMeasure (tiltedMeasure₂ f y s₁ s₂ μ) := by
  have hP := hf.isProbabilityMeasure_tiltedMeasure y hs₁
  rw [hf.tiltedMeasure₂_eq y hs₁]
  exact isProbabilityMeasure_tilted (hf.integrable_exp_tiltExponent_tilted y hs₁ hs₂)

noncomputable def localTilt₂ (s₁ s₂ : ℂ) (p : Nat.Primes) (z : ℂ) : ℝ :=
  localTilt s₁ p z + localTilt s₂ p z

lemma localTilt₂_apply (s₁ s₂ : ℂ) (p : Nat.Primes) (z : ℂ) :
    localTilt₂ s₁ s₂ p z = localTilt s₁ p z + localTilt s₂ p z := rfl

lemma measurable_localTilt₂ (s₁ s₂ : ℂ) (p : Nat.Primes) :
    Measurable (localTilt₂ s₁ s₂ p) :=
  (measurable_localTilt s₁ p).add (measurable_localTilt s₂ p)

lemma tiltExponent₂_ae_eq_sum {X : ℕ → Ω → ℂ} (hX : IsSteinhausPrimeValues X μ) (y : ℕ)
    {s₁ s₂ : ℂ} (hs₁ : 0 < s₁.re) (hs₂ : 0 < s₂.re) :
    tiltExponent₂ (fun ω => compMultExtension fun p => X p ω) y s₁ s₂
      =ᵐ[μ] fun ω => ∑ p ∈ primesBelowSub y, localTilt₂ s₁ s₂ p (X (p : ℕ) ω) := by
  filter_upwards [tiltExponent_ae_eq_sum hX y hs₁, tiltExponent_ae_eq_sum hX y hs₂]
    with ω h1 h2
  rw [tiltExponent₂, h1, h2,
    ← sum_primesBelowSub y (fun p => 2 * localLog ((p : ℂ) ^ (-s₁)) (X p ω)),
    ← sum_primesBelowSub y (fun p => 2 * localLog ((p : ℂ) ^ (-s₂)) (X p ω)),
    ← Finset.sum_add_distrib]
  rfl

lemma tiltedMeasure₂_eq_tilted_finsetSum {X : ℕ → Ω → ℂ} (hX : IsSteinhausPrimeValues X μ)
    (y : ℕ) {s₁ s₂ : ℂ} (hs₁ : 0 < s₁.re) (hs₂ : 0 < s₂.re) :
    tiltedMeasure₂ (fun ω => compMultExtension fun p => X p ω) y s₁ s₂ μ
      = μ.tilted fun ω => ∑ p ∈ primesBelowSub y, localTilt₂ s₁ s₂ p (X (p : ℕ) ω) :=
  tilted_congr (tiltExponent₂_ae_eq_sum hX y hs₁ hs₂)

lemma integrable_exp_localTilt₂ {X : ℕ → Ω → ℂ} (hX : IsSteinhausPrimeValues X μ)
    (p : Nat.Primes) {s₁ s₂ : ℂ} (hs₁ : 0 < s₁.re) (hs₂ : 0 < s₂.re) :
    Integrable (fun ω => Real.exp (localTilt₂ s₁ s₂ p (X (p : ℕ) ω))) μ := by
  have hprob := hX.isProbabilityMeasure
  have hw₁ : ‖((p : ℕ) : ℂ) ^ (-s₁)‖ < 1 := norm_prime_cpow_neg_lt_one p.2 hs₁
  have hw₂ : ‖((p : ℕ) : ℂ) ^ (-s₂)‖ < 1 := norm_prime_cpow_neg_lt_one p.2 hs₂
  have hae : ∀ᵐ ω ∂μ, ‖X (p : ℕ) ω‖ = 1 := by
    refine ((hX.hasLaw (p : ℕ) p.2).ae_iff ?_).2 norm_eq_one_steinhausLaw
    exact measurableSet_setOf.1 (measurableSet_eq_fun measurable_norm measurable_const)
  refine (memLp_top_of_bound
    (((measurable_localTilt₂ s₁ s₂ p).comp (hX.measurable (p : ℕ) p.2)).exp.aestronglyMeasurable)
    ((((1 - ‖((p : ℕ) : ℂ) ^ (-s₁)‖)⁻¹) ^ 2) * (((1 - ‖((p : ℕ) : ℂ) ^ (-s₂)‖)⁻¹) ^ 2))
    ?_).integrable le_top
  filter_upwards [hae] with ω hω
  rw [Real.norm_eq_abs, abs_of_nonneg (Real.exp_nonneg _), Function.comp_apply,
    localTilt₂_apply, Real.exp_add]
  exact mul_le_mul (exp_two_localLog_le hω hw₁) (exp_two_localLog_le hω hw₂)
    (Real.exp_nonneg _) (by positivity)

theorem IsSteinhausPrimeValues.iIndepFun_tiltedMeasure₂ {X : ℕ → Ω → ℂ}
    (hX : IsSteinhausPrimeValues X μ) (y : ℕ) {s₁ s₂ : ℂ} (hs₁ : 0 < s₁.re)
    (hs₂ : 0 < s₂.re) :
    iIndepFun (fun p : Nat.Primes => X (p : ℕ))
      (tiltedMeasure₂ (fun ω => compMultExtension fun p => X p ω) y s₁ s₂ μ) := by
  rw [tiltedMeasure₂_eq_tilted_finsetSum hX y hs₁ hs₂]
  exact iIndepFun_tilted_finsetSum (𝓧 := fun _ : Nat.Primes => ℂ)
    (X := fun p : Nat.Primes => X (p : ℕ)) (g := localTilt₂ s₁ s₂)
    hX.iIndep (fun p => hX.measurable (p : ℕ) p.2) (measurable_localTilt₂ s₁ s₂)
    (fun p _ => integrable_exp_localTilt₂ hX p hs₁ hs₂)

theorem IsSteinhausPrimeValues.map_tiltedMeasure₂ {X : ℕ → Ω → ℂ}
    (hX : IsSteinhausPrimeValues X μ) (y : ℕ) {s₁ s₂ : ℂ} (hs₁ : 0 < s₁.re) (hs₂ : 0 < s₂.re)
    {p : Nat.Primes} (hp : p ∈ primesBelowSub y) :
    (tiltedMeasure₂ (fun ω => compMultExtension fun p => X p ω) y s₁ s₂ μ).map (X (p : ℕ))
      = steinhausLaw.tilted (localTilt₂ s₁ s₂ p) := by
  rw [tiltedMeasure₂_eq_tilted_finsetSum hX y hs₁ hs₂,
    map_tilted_finsetSum_of_mem (𝓧 := fun _ : Nat.Primes => ℂ)
      (X := fun q : Nat.Primes => X (q : ℕ)) (g := localTilt₂ s₁ s₂)
      hX.iIndep (fun q => hX.measurable (q : ℕ) q.2) (measurable_localTilt₂ s₁ s₂)
      (fun q _ => integrable_exp_localTilt₂ hX q hs₁ hs₂) hp,
    (hX.hasLaw (p : ℕ) p.2).map_eq]

lemma IsSteinhausRMF.exp_tiltExponent₂_ae_eq (hf : IsSteinhausRMF f μ) (y : ℕ) {s₁ s₂ : ℂ}
    (hs₁ : 0 < s₁.re) (hs₂ : 0 < s₂.re) :
    (fun ω => Real.exp (tiltExponent₂ f y s₁ s₂ ω))
      =ᵐ[μ] fun ω => ‖randomEulerProduct f y s₁ ω‖ ^ 2 * ‖randomEulerProduct f y s₂ ω‖ ^ 2 := by
  filter_upwards [hf.exp_tiltExponent_ae_eq y hs₁, hf.exp_tiltExponent_ae_eq y hs₂]
    with ω h1 h2
  rw [tiltExponent₂, Real.exp_add, h1, h2]

theorem IsSteinhausRMF.integral_tiltedMeasure₂ {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (hf : IsSteinhausRMF f μ) (y : ℕ) {s₁ s₂ : ℂ} (hs₁ : 0 < s₁.re)
    (hs₂ : 0 < s₂.re) (g : Ω → E) :
    (∫ ω, g ω ∂(tiltedMeasure₂ f y s₁ s₂ μ))
      = (∫ ω, ‖randomEulerProduct f y s₁ ω‖ ^ 2
              * ‖randomEulerProduct f y s₂ ω‖ ^ 2 ∂μ)⁻¹
          • ∫ ω, (‖randomEulerProduct f y s₁ ω‖ ^ 2
              * ‖randomEulerProduct f y s₂ ω‖ ^ 2) • g ω ∂μ := by
  have hZ : (∫ ω, Real.exp (tiltExponent₂ f y s₁ s₂ ω) ∂μ)
      = ∫ ω, ‖randomEulerProduct f y s₁ ω‖ ^ 2
          * ‖randomEulerProduct f y s₂ ω‖ ^ 2 ∂μ :=
    integral_congr_ae (hf.exp_tiltExponent₂_ae_eq y hs₁ hs₂)
  rw [tiltedMeasure₂, integral_tilted, hZ, ← integral_smul]
  refine integral_congr_ae ?_
  filter_upwards [hf.exp_tiltExponent₂_ae_eq y hs₁ hs₂] with ω hω
  rw [hω, div_eq_inv_mul, mul_smul]

theorem IsSteinhausRMF.integral_tiltedMeasure₂_real (hf : IsSteinhausRMF f μ) (y : ℕ)
    {s₁ s₂ : ℂ} (hs₁ : 0 < s₁.re) (hs₂ : 0 < s₂.re) (g : Ω → ℝ) :
    (∫ ω, g ω ∂(tiltedMeasure₂ f y s₁ s₂ μ))
      = (∫ ω, ‖randomEulerProduct f y s₁ ω‖ ^ 2
              * ‖randomEulerProduct f y s₂ ω‖ ^ 2 * g ω ∂μ)
          / ∫ ω, ‖randomEulerProduct f y s₁ ω‖ ^ 2
              * ‖randomEulerProduct f y s₂ ω‖ ^ 2 ∂μ := by
  rw [hf.integral_tiltedMeasure₂ y hs₁ hs₂ g, smul_eq_mul, inv_mul_eq_div]
  simp only [smul_eq_mul]

end RMF
end HarperUnit54
