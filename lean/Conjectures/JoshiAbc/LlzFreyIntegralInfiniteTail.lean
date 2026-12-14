import Mathlib

theorem Conjectures.JoshiAbc.LlzFreyIntegralInfiniteTail : (∀ a b : ℝ, 1 ≤ a → 1 ≤ b →
  let f : ℝ → ℝ := fun t => (Real.sqrt (t * (t+a) * (t+a+b)))⁻¹
  MeasureTheory.IntegrableOn f (Set.Ioi (a+b)) ∧
    (∫ t in Set.Ioi (a+b), f t) ≤ 2 / Real.sqrt (a+b)) := by
  intro a b ha hb
  have hab : 0 < a + b := by linarith
  have hle : ∀ t ∈ Set.Ioi (a+b), (Real.sqrt (t * (t+a) * (t+a+b)))⁻¹ ≤ t ^ (-(3:ℝ)/2) := by
    intro t ht
    have ht' : a + b < t := ht
    have ht0 : 0 < t := by linarith
    have hXpos : 0 < t * (t+a) * (t+a+b) := by
      have h1 : 0 < t + a := by linarith
      have h2 : 0 < t + a + b := by linarith
      exact mul_pos (mul_pos ht0 h1) h2
    have hcube : t ^ 3 ≤ t * (t+a) * (t+a+b) := by
      have h1 : t * t ≤ t * (t + a) := mul_le_mul_of_nonneg_left (by linarith) ht0.le
      have h2 : t * (t + a) ≤ t * (t + a + b) :=
        mul_le_mul_of_nonneg_left (by linarith) ht0.le
      calc t ^ 3 = t * t * t := by ring
        _ ≤ t * (t + a) * t := mul_le_mul_of_nonneg_right h1 ht0.le
        _ ≤ t * (t + a) * (t + a + b) := mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    have h3pos : 0 < t ^ 3 := by positivity
    have hsqrt : Real.sqrt (t ^ 3) ≤ Real.sqrt (t * (t+a) * (t+a+b)) :=
      Real.sqrt_le_sqrt hcube
    have hinv : (Real.sqrt (t * (t+a) * (t+a+b)))⁻¹ ≤ (Real.sqrt (t ^ 3))⁻¹ := by
      rw [inv_le_inv₀ (Real.sqrt_pos.2 hXpos) (Real.sqrt_pos.2 h3pos)]
      exact hsqrt
    have hright : (Real.sqrt (t ^ 3))⁻¹ = t ^ (-(3:ℝ)/2) := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_neg (by positivity)]
      rw [← Real.rpow_natCast (x := t) (n := 3), ← Real.rpow_mul ht0.le]
      norm_num
    exact hinv.trans_eq hright
  have hint : MeasureTheory.IntegrableOn (fun t : ℝ => t ^ (-(3:ℝ)/2)) (Set.Ioi (a+b)) :=
    integrableOn_Ioi_rpow_of_lt (by norm_num) hab
  have hfint : MeasureTheory.IntegrableOn (fun t : ℝ => (Real.sqrt (t * (t+a) * (t+a+b)))⁻¹)
      (Set.Ioi (a+b)) := by
    refine MeasureTheory.Integrable.mono' hint ?_ ?_
    · apply Measurable.aestronglyMeasurable
      measurability
    · filter_upwards [MeasureTheory.ae_restrict_mem measurableSet_Ioi] with t ht
      rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
      exact hle t ht
  constructor
  · exact hfint
  · have hmono : (∫ t in Set.Ioi (a+b), (Real.sqrt (t * (t+a) * (t+a+b)))⁻¹)
        ≤ ∫ t in Set.Ioi (a+b), t ^ (-(3:ℝ)/2) := by
      apply MeasureTheory.integral_mono_ae hfint hint
      filter_upwards [MeasureTheory.ae_restrict_mem measurableSet_Ioi] with t ht
      exact hle t ht
    have hval : (∫ t in Set.Ioi (a+b), t ^ (-(3:ℝ)/2)) = 2 / Real.sqrt (a+b) := by
      rw [integral_Ioi_rpow_of_lt (by norm_num : (-(3:ℝ)/2) < -1) hab]
      rw [show (-(3:ℝ)/2 + 1) = -(1/2) by norm_num]
      rw [Real.rpow_neg hab.le (1/2), Real.sqrt_eq_rpow]
      ring_nf
    exact hmono.trans_eq hval
