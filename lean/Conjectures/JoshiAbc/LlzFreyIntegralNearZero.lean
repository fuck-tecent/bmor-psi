import Mathlib

theorem Conjectures.JoshiAbc.LlzFreyIntegralNearZero : (∀ a b : ℝ, 1 ≤ a → 1 ≤ b →
  let f : ℝ → ℝ := fun t => (Real.sqrt (t * (t+a) * (t+a+b)))⁻¹
  MeasureTheory.IntegrableOn f (Set.Ioo 0 1) ∧
    (∫ t in Set.Ioo (0 : ℝ) 1, f t) ≤ 2 / Real.sqrt (a+b)) := by
  intro a b ha hb
  dsimp only
  have hab : 0 < a + b := by linarith
  have ha0 : 0 < a := by linarith
  have haab : 0 < a * (a+b) := mul_pos ha0 hab
  have hne : Real.sqrt (a*(a+b)) ≠ 0 := (Real.sqrt_pos.2 haab).ne'
  have hle : ∀ t ∈ Set.Ioo (0:ℝ) 1,
      (Real.sqrt (t * (t+a) * (t+a+b)))⁻¹
        ≤ (Real.sqrt (a * (a+b)))⁻¹ * t ^ (-(1/2):ℝ) := by
    intro t ht
    have ht0 : 0 < t := ht.1
    have hXpos : 0 < t * (t+a) * (t+a+b) := by
      have h1 : 0 < t + a := by linarith
      have h2 : 0 < t + a + b := by linarith
      exact mul_pos (mul_pos ht0 h1) h2
    have hYpos : 0 < t * (a*(a+b)) := mul_pos ht0 haab
    have hsub : a * (a+b) ≤ (t+a) * (t+a+b) := by
      have h1 : a ≤ t + a := by linarith
      have h2 : a + b ≤ t + a + b := by linarith
      exact mul_le_mul h1 h2 (by linarith) (by linarith)
    have hprod : t * (a*(a+b)) ≤ t * (t+a) * (t+a+b) := by
      calc t * (a*(a+b)) = t * (a * (a+b)) := by ring
        _ ≤ t * ((t+a) * (t+a+b)) := mul_le_mul_of_nonneg_left hsub ht0.le
        _ = t * (t+a) * (t+a+b) := by ring
    have hsqrt_le : Real.sqrt (t * (a*(a+b))) ≤ Real.sqrt (t * (t+a) * (t+a+b)) :=
      Real.sqrt_le_sqrt hprod
    have hinv : (Real.sqrt (t * (t+a) * (t+a+b)))⁻¹
        ≤ (Real.sqrt (t * (a*(a+b))))⁻¹ := by
      rw [inv_le_inv₀ (Real.sqrt_pos.2 hXpos) (Real.sqrt_pos.2 hYpos)]
      exact hsqrt_le
    have hspl : (Real.sqrt (t * (a*(a+b))))⁻¹
        = (Real.sqrt (a*(a+b)))⁻¹ * t ^ (-(1/2):ℝ) := by
      rw [Real.sqrt_mul ht0.le (a*(a+b)), mul_inv, Real.sqrt_eq_rpow,
        ← Real.rpow_neg ht0.le (1/2), mul_comm]
    exact hinv.trans_eq hspl
  have hval2 : (∫ t in (0:ℝ)..1, t ^ (-(1/2):ℝ)) = 2 := by
    rw [integral_rpow (Or.inl (by norm_num : (-1:ℝ) < -(1/2)))]
    rw [show (-(1/2):ℝ) + 1 = 1/2 by norm_num]
    rw [Real.zero_rpow (by norm_num : (1/2:ℝ) ≠ 0), Real.one_rpow]
    norm_num
  have hintg : MeasureTheory.IntegrableOn
      (fun t : ℝ => (Real.sqrt (a*(a+b)))⁻¹ * t ^ (-(1/2):ℝ)) (Set.Ioo (0:ℝ) 1) := by
    have h : MeasureTheory.IntegrableOn (fun t : ℝ => t ^ (-(1/2):ℝ)) (Set.Ioo (0:ℝ) 1) :=
      (intervalIntegral.integrableOn_Ioo_rpow_iff zero_lt_one).2 (by norm_num)
    exact h.const_mul _
  have hbound : (∫ t in Set.Ioo (0:ℝ) 1, (Real.sqrt (t * (t+a) * (t+a+b)))⁻¹)
      ≤ (Real.sqrt (a*(a+b)))⁻¹ * 2 := by
    have hintf : MeasureTheory.IntegrableOn
        (fun t : ℝ => (Real.sqrt (t * (t+a) * (t+a+b)))⁻¹) (Set.Ioo (0:ℝ) 1) := by
      refine MeasureTheory.Integrable.mono' hintg
        (Measurable.aestronglyMeasurable (by measurability)) ?_
      filter_upwards [MeasureTheory.ae_restrict_mem measurableSet_Ioo] with t ht
      rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
      exact hle t ht
    have hcongr : (∫ t in Set.Ioo (0:ℝ) 1,
          (Real.sqrt (a*(a+b)))⁻¹ * t ^ (-(1/2):ℝ))
        = (Real.sqrt (a*(a+b)))⁻¹ * (∫ t in (0:ℝ)..1, t ^ (-(1/2):ℝ)) := by
      rw [MeasureTheory.integral_const_mul]
      congr 1
      rw [← MeasureTheory.integral_Ioc_eq_integral_Ioo, intervalIntegral.integral_of_le zero_le_one]
    have hmono : (∫ t in Set.Ioo (0:ℝ) 1, (Real.sqrt (t * (t+a) * (t+a+b)))⁻¹)
        ≤ ∫ t in Set.Ioo (0:ℝ) 1, (Real.sqrt (a*(a+b)))⁻¹ * t ^ (-(1/2):ℝ) := by
      apply MeasureTheory.integral_mono_ae hintf hintg
      filter_upwards [MeasureTheory.ae_restrict_mem measurableSet_Ioo] with t ht
      exact hle t ht
    calc (∫ t in Set.Ioo (0:ℝ) 1, (Real.sqrt (t * (t+a) * (t+a+b)))⁻¹)
        ≤ ∫ t in Set.Ioo (0:ℝ) 1, (Real.sqrt (a*(a+b)))⁻¹ * t ^ (-(1/2):ℝ) := hmono
      _ = (Real.sqrt (a*(a+b)))⁻¹ * (∫ t in (0:ℝ)..1, t ^ (-(1/2):ℝ)) := hcongr
      _ = (Real.sqrt (a*(a+b)))⁻¹ * 2 := by rw [hval2]
  have hfinal : (Real.sqrt (a*(a+b)))⁻¹ * 2 ≤ 2 / Real.sqrt (a+b) := by
    have h1 : Real.sqrt (a+b) ≤ Real.sqrt (a*(a+b)) := by
      apply Real.sqrt_le_sqrt
      nlinarith [ha, hab]
    have h2 : (Real.sqrt (a*(a+b)))⁻¹ ≤ (Real.sqrt (a+b))⁻¹ := by
      rw [inv_le_inv₀ (Real.sqrt_pos.2 haab) (Real.sqrt_pos.2 hab)]
      exact h1
    have h3 : (Real.sqrt (a+b))⁻¹ * 2 = 2 / Real.sqrt (a+b) := by
      rw [div_eq_mul_inv, mul_comm]
    calc (Real.sqrt (a*(a+b)))⁻¹ * 2 ≤ (Real.sqrt (a+b))⁻¹ * 2 :=
          mul_le_mul_of_nonneg_right h2 (by norm_num)
      _ = 2 / Real.sqrt (a+b) := h3
  have hint_main : MeasureTheory.IntegrableOn
      (fun t : ℝ => (Real.sqrt (t * (t+a) * (t+a+b)))⁻¹) (Set.Ioo (0:ℝ) 1) := by
    refine MeasureTheory.Integrable.mono' hintg
      (Measurable.aestronglyMeasurable (by measurability)) ?_
    filter_upwards [MeasureTheory.ae_restrict_mem measurableSet_Ioo] with t ht
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    exact hle t ht
  exact ⟨hint_main, hbound.trans hfinal⟩
