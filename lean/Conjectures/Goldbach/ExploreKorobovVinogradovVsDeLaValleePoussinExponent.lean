import Mathlib

theorem Conjectures.Goldbach.ExploreKorobovVinogradovVsDeLaValleePoussinExponent : (letI := Classical.propDecidable;
∀ (L c : ℝ), 1 < L → 0 < c → (Real.log L) ^ 2 < L ∧ L ^ ((1 : ℝ) / 2) < L ^ ((3 : ℝ) / 5) * (Real.log L) ^ (-(1 : ℝ) / 5) ∧ Real.exp (-c * (L ^ ((3 : ℝ) / 5) * (Real.log L) ^ (-(1 : ℝ) / 5))) < Real.exp (-c * L ^ ((1 : ℝ) / 2))) := by
  intro L c hL hc
  have hL0 : (0:ℝ) < L := by linarith
  have hl : 0 < Real.log L := Real.log_pos hL
  have h1 : (Real.log L) ^ 2 < L := by
    have hx := Real.add_one_le_exp (Real.log L / 2 - 1)
    have he : Real.exp (Real.log L / 2 - 1) = Real.exp (Real.log L / 2) / Real.exp 1 :=
      Real.exp_sub _ _
    have hEE : Real.exp (Real.log L / 2) * Real.exp (Real.log L / 2) = L := by
      rw [← Real.exp_add, add_halves, Real.exp_log hL0]
    have he1 : (2.7:ℝ) < Real.exp 1 := by
      have := Real.exp_one_gt_d9
      linarith
    have hepos : 0 < Real.exp 1 := Real.exp_pos 1
    rw [he] at hx
    have hae : Real.log L / 2 * Real.exp 1 ≤ Real.exp (Real.log L / 2) := by
      rw [← le_div_iff₀ hepos]
      linarith
    have ha0 : 0 ≤ Real.log L / 2 * Real.exp 1 := by positivity
    have hsq := mul_self_le_mul_self ha0 hae
    rw [hEE] at hsq
    have he2 : (4:ℝ) < Real.exp 1 * Real.exp 1 := by nlinarith
    have hl2 : 0 < Real.log L ^ 2 := by positivity
    have hm := mul_lt_mul_of_pos_left he2 hl2
    nlinarith
  have h2 : L ^ ((1 : ℝ) / 2) < L ^ ((3 : ℝ) / 5) * (Real.log L) ^ (-(1 : ℝ) / 5) := by
    have hA : 0 < L ^ ((1 : ℝ) / 2) := Real.rpow_pos_of_pos hL0 _
    have hC : 0 < Real.log L ^ ((1 : ℝ) / 5) := Real.rpow_pos_of_pos hl _
    have hsplit : L ^ ((3 : ℝ) / 5) = L ^ ((1 : ℝ) / 2) * L ^ ((1 : ℝ) / 10) := by
      rw [← Real.rpow_add hL0]
      norm_num
    have hneg : Real.log L ^ (-(1 : ℝ) / 5) = (Real.log L ^ ((1 : ℝ) / 5))⁻¹ := by
      rw [← Real.rpow_neg hl.le]
      norm_num
    have hpow : (Real.log L ^ 2) ^ ((1 : ℝ) / 10) = Real.log L ^ ((1 : ℝ) / 5) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hl.le]
      norm_num
    have hCB : Real.log L ^ ((1 : ℝ) / 5) < L ^ ((1 : ℝ) / 10) := by
      rw [← hpow]
      exact Real.rpow_lt_rpow (by positivity) h1 (by norm_num)
    rw [hsplit, hneg, mul_assoc, ← div_eq_mul_inv]
    exact lt_mul_of_one_lt_right hA ((one_lt_div hC).mpr hCB)
  refine ⟨h1, h2, ?_⟩
  apply Real.exp_lt_exp.mpr
  have := mul_lt_mul_of_pos_left h2 hc
  linarith
