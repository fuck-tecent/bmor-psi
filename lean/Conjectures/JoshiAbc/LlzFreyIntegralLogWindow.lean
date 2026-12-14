import Mathlib

theorem Conjectures.JoshiAbc.LlzFreyIntegralLogWindow : (∀ a b : ℝ, 1 ≤ a → 1 ≤ b →
  let f : ℝ → ℝ := fun t => (Real.sqrt (t * (t+a) * (t+a+b)))⁻¹
  MeasureTheory.IntegrableOn f (Set.Ioc 1 (a+b)) ∧
    (∫ t in Set.Ioc (1 : ℝ) (a+b), f t) ≤ Real.log (a+b) / Real.sqrt (a+b)) := by
  intro a b ha hb
  dsimp only
  have hab : 0 < a + b := by linarith
  have hab1 : (1:ℝ) < a + b := by linarith
  have hC : 0 ≤ (Real.sqrt (a+b))⁻¹ := by positivity
  have hle : ∀ t ∈ Set.Ioc (1:ℝ) (a+b),
      (Real.sqrt (t * (t+a) * (t+a+b)))⁻¹ ≤ (Real.sqrt (a+b))⁻¹ * t⁻¹ := by
    intro t ht
    have ht1 : (1:ℝ) < t := ht.1
    have ht0 : 0 < t := by linarith
    have hXpos : 0 < t * (t+a) * (t+a+b) := by
      have h1 : 0 < t + a := by linarith
      have h2 : 0 < t + a + b := by linarith
      exact mul_pos (mul_pos ht0 h1) h2
    have hYpos : 0 < t * (t * (a+b)) := by positivity
    have hsub : t * (a+b) ≤ (t+a) * (t+a+b) := by
      have h1 : t ≤ t + a := by linarith
      have h2 : a + b ≤ t + a + b := by linarith
      exact mul_le_mul h1 h2 (by linarith) (by linarith)
    have hprod : t * (t * (a+b)) ≤ t * (t+a) * (t+a+b) := by
      calc t * (t * (a+b)) = t * (t * (a+b)) := by ring
        _ ≤ t * ((t+a) * (t+a+b)) := mul_le_mul_of_nonneg_left hsub ht0.le
        _ = t * (t+a) * (t+a+b) := by ring
    have hsqrt_le : Real.sqrt (t * (t * (a+b))) ≤ Real.sqrt (t * (t+a) * (t+a+b)) :=
      Real.sqrt_le_sqrt hprod
    have hinv : (Real.sqrt (t * (t+a) * (t+a+b)))⁻¹
        ≤ (Real.sqrt (t * (t * (a+b))))⁻¹ := by
      rw [inv_le_inv₀ (Real.sqrt_pos.2 hXpos) (Real.sqrt_pos.2 hYpos)]
      exact hsqrt_le
    have hsq : Real.sqrt (t * (t * (a+b))) = t * Real.sqrt (a+b) := by
      rw [show t * (t * (a+b)) = t^2 * (a+b) by ring, Real.sqrt_mul (by positivity),
        Real.sqrt_sq ht0.le]
    have hspl : (Real.sqrt (t * (t * (a+b))))⁻¹ = t⁻¹ * (Real.sqrt (a+b))⁻¹ := by
      rw [hsq, mul_inv]
    refine hinv.trans_eq ?_
    rw [hspl, mul_comm]
  have hbase : IntervalIntegrable (fun t : ℝ => t⁻¹) MeasureTheory.volume 1 (a+b) := by
    rw [intervalIntegrable_inv_iff]
    right
    simp only [Set.uIcc_of_le (le_of_lt hab1)]
    intro h
    linarith [h.1]
  have hintg : MeasureTheory.IntegrableOn
      (fun t : ℝ => (Real.sqrt (a+b))⁻¹ * t⁻¹) (Set.Ioc (1:ℝ) (a+b)) :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le (le_of_lt hab1)).1 (hbase.const_mul _)
  have hval : (∫ t in (1:ℝ)..(a+b), t⁻¹) = Real.log (a+b) := by
    rw [integral_inv_of_pos zero_lt_one hab]
    norm_num
  have hintf : MeasureTheory.IntegrableOn
      (fun t : ℝ => (Real.sqrt (t * (t+a) * (t+a+b)))⁻¹) (Set.Ioc (1:ℝ) (a+b)) := by
    refine MeasureTheory.Integrable.mono' hintg
      (Measurable.aestronglyMeasurable (by measurability)) ?_
    filter_upwards [MeasureTheory.ae_restrict_mem measurableSet_Ioc] with t ht
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    exact hle t ht
  constructor
  · exact hintf
  · have hmono : (∫ t in Set.Ioc (1:ℝ) (a+b), (Real.sqrt (t * (t+a) * (t+a+b)))⁻¹)
        ≤ ∫ t in Set.Ioc (1:ℝ) (a+b), (Real.sqrt (a+b))⁻¹ * t⁻¹ := by
      apply MeasureTheory.integral_mono_ae hintf hintg
      filter_upwards [MeasureTheory.ae_restrict_mem measurableSet_Ioc] with t ht
      exact hle t ht
    have hcongr : (∫ t in Set.Ioc (1:ℝ) (a+b), (Real.sqrt (a+b))⁻¹ * t⁻¹)
        = (Real.sqrt (a+b))⁻¹ * (∫ t in (1:ℝ)..(a+b), t⁻¹) := by
      rw [MeasureTheory.integral_const_mul]
      congr 1
      exact (intervalIntegral.integral_of_le (le_of_lt hab1)).symm
    have hfinal : (Real.sqrt (a+b))⁻¹ * Real.log (a+b) = Real.log (a+b) / Real.sqrt (a+b) := by
      rw [div_eq_mul_inv, mul_comm]
    calc (∫ t in Set.Ioc (1:ℝ) (a+b), (Real.sqrt (t * (t+a) * (t+a+b)))⁻¹)
        ≤ ∫ t in Set.Ioc (1:ℝ) (a+b), (Real.sqrt (a+b))⁻¹ * t⁻¹ := hmono
      _ = (Real.sqrt (a+b))⁻¹ * (∫ t in (1:ℝ)..(a+b), t⁻¹) := hcongr
      _ = (Real.sqrt (a+b))⁻¹ * Real.log (a+b) := by rw [hval]
      _ = Real.log (a+b) / Real.sqrt (a+b) := hfinal
