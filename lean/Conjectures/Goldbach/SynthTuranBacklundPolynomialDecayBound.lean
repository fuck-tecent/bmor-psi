import Mathlib


theorem Conjectures.Goldbach.SynthTuranBacklundPolynomialDecayBound : (letI := Classical.propDecidable;
∀ (n : ℕ) (α m C_B T : ℝ), 1 ≤ n → 0 < α → 0 ≤ m → m ≤ α * (n : ℝ) → 0 < C_B → 1 < T → (n : ℝ) ≤ C_B * Real.log T → ((1 : ℝ) / (2 * Real.exp 1 * (α + 1))) ^ n ≤ ((n : ℝ) / (2 * Real.exp 1 * (m + (n : ℝ)))) ^ n ∧ T ^ (-(C_B * Real.log (2 * Real.exp 1 * (α + 1)))) ≤ ((1 : ℝ) / (2 * Real.exp 1 * (α + 1))) ^ n) := by
  intro n α m C_B T hn hα hm hmα hC hT hnT
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have he : 0 < Real.exp 1 := Real.exp_pos 1
  have hc : 0 < 2 * Real.exp 1 * (α + 1) := by positivity
  have hmn : 0 < 2 * Real.exp 1 * (m + (n : ℝ)) := mul_pos (by positivity) (by linarith)
  constructor
  · have hle : 1 / (2 * Real.exp 1 * (α + 1)) ≤ (n : ℝ) / (2 * Real.exp 1 * (m + (n : ℝ))) := by
      rw [div_le_div_iff₀ hc hmn]
      have h1 := mul_le_mul_of_nonneg_left hmα (by positivity : (0 : ℝ) ≤ 2 * Real.exp 1)
      nlinarith
    first
      | exact pow_le_pow_left₀ (by positivity) hle n
      | exact pow_le_pow_left (by positivity) hle n
  · have he2 : 2 ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
    have h2 : 2 * 1 ≤ Real.exp 1 * (α + 1) := mul_le_mul he2 (by linarith) (by norm_num) (by linarith)
    have hc1 : 1 ≤ 2 * Real.exp 1 * (α + 1) := by linarith
    have hlc : 0 ≤ Real.log (2 * Real.exp 1 * (α + 1)) := Real.log_nonneg hc1
    have hT0 : 0 < T := by linarith
    rw [Real.rpow_def_of_pos hT0]
    have e1 : (1 / (2 * Real.exp 1 * (α + 1))) ^ n =
        Real.exp (-((n : ℝ) * Real.log (2 * Real.exp 1 * (α + 1)))) := by
      rw [one_div, inv_pow, ← Real.exp_log (pow_pos hc n), Real.log_pow, ← Real.exp_neg]
    rw [e1]
    apply Real.exp_le_exp.mpr
    have h3 := mul_le_mul_of_nonneg_right hnT hlc
    nlinarith
