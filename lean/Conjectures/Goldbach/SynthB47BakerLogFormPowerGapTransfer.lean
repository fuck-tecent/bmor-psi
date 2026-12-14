import Mathlib

theorem Conjectures.Goldbach.SynthB47BakerLogFormPowerGapTransfer : (letI := Classical.propDecidable;
∀ (a b p q : ℕ) (C_B : ℝ),
  2 ≤ a → 2 ≤ b → 1 ≤ p → 1 ≤ q → 1 ≤ C_B →
  (((q : ℝ) + 2) ^ (-C_B) ≤ |(q : ℝ) * Real.log (a : ℝ) - (p : ℝ) * Real.log (b : ℝ)|) →
  ((1 : ℝ) / ((q : ℝ) * ((q : ℝ) + 2) ^ C_B * Real.log (b : ℝ)) ≤ |Real.log (a : ℝ) / Real.log (b : ℝ) - (p : ℝ) / (q : ℝ)|) ∧
  (min (((a : ℝ) ^ q)) (((b : ℝ) ^ p)) / ((q : ℝ) + 2) ^ C_B ≤ |((a : ℝ) ^ q) - ((b : ℝ) ^ p)|)) := by
  intro a b p q C ha hb hp hq hC hB
  have ha' : (2 : ℝ) ≤ a := by exact_mod_cast ha
  have hb' : (2 : ℝ) ≤ b := by exact_mod_cast hb
  have hq' : (1 : ℝ) ≤ q := by exact_mod_cast hq
  have hqpos : (0 : ℝ) < q := by linarith
  have hlb : 0 < Real.log (b : ℝ) := Real.log_pos (by linarith)
  have hQ : 0 < ((q : ℝ) + 2) ^ C := Real.rpow_pos_of_pos (by linarith) _
  have hneg : ((q : ℝ) + 2) ^ (-C) = (((q : ℝ) + 2) ^ C)⁻¹ := Real.rpow_neg (by linarith) _
  have h1 : 1 ≤ |(q : ℝ) * Real.log (a : ℝ) - (p : ℝ) * Real.log (b : ℝ)| * ((q : ℝ) + 2) ^ C := by
    have := mul_le_mul_of_nonneg_right hB hQ.le
    rw [hneg, inv_mul_cancel₀ hQ.ne'] at this
    exact this
  constructor
  · have e : Real.log (a : ℝ) / Real.log (b : ℝ) - (p : ℝ) / (q : ℝ)
        = ((q : ℝ) * Real.log (a : ℝ) - (p : ℝ) * Real.log (b : ℝ)) / ((q : ℝ) * Real.log (b : ℝ)) := by
      field_simp
    rw [e, abs_div, abs_of_pos (mul_pos hqpos hlb),
      div_le_div_iff₀ (mul_pos (mul_pos hqpos hQ) hlb) (mul_pos hqpos hlb)]
    nlinarith [mul_le_mul_of_nonneg_right h1 (le_of_lt (mul_pos hqpos hlb))]
  · have hmv : ∀ x y : ℝ, 0 < x → x ≤ y → x * (Real.log y - Real.log x) ≤ y - x := by
      intro x y hx hxy
      have h2 := Real.log_le_sub_one_of_pos (div_pos (by linarith) hx : 0 < y / x)
      rw [Real.log_div (by linarith) hx.ne'] at h2
      have h3 : x * (y / x) = y := by field_simp
      nlinarith [mul_le_mul_of_nonneg_left h2 hx.le]
    have hx : 0 < (a : ℝ) ^ q := by positivity
    have hy : 0 < (b : ℝ) ^ p := by positivity
    have hlog : |Real.log ((a : ℝ) ^ q) - Real.log ((b : ℝ) ^ p)|
        = |(q : ℝ) * Real.log (a : ℝ) - (p : ℝ) * Real.log (b : ℝ)| := by
      rw [Real.log_pow, Real.log_pow]
    have hB' : ((q : ℝ) + 2) ^ (-C) ≤ |Real.log ((a : ℝ) ^ q) - Real.log ((b : ℝ) ^ p)| := by
      rw [hlog]; exact hB
    have key : min ((a : ℝ) ^ q) ((b : ℝ) ^ p)
        * |Real.log ((a : ℝ) ^ q) - Real.log ((b : ℝ) ^ p)| ≤ |(a : ℝ) ^ q - (b : ℝ) ^ p| := by
      rcases le_total ((a : ℝ) ^ q) ((b : ℝ) ^ p) with h | h
      · rw [min_eq_left h, abs_sub_comm (Real.log ((a : ℝ) ^ q)),
          abs_of_nonneg (sub_nonneg.mpr (Real.log_le_log hx h)), abs_sub_comm ((a : ℝ) ^ q),
          abs_of_nonneg (sub_nonneg.mpr h)]
        exact hmv _ _ hx h
      · rw [min_eq_right h, abs_of_nonneg (sub_nonneg.mpr (Real.log_le_log hy h)),
          abs_of_nonneg (sub_nonneg.mpr h)]
        exact hmv _ _ hy h
    have hmin : 0 ≤ min ((a : ℝ) ^ q) ((b : ℝ) ^ p) := le_min hx.le hy.le
    rw [div_eq_mul_inv, ← hneg]
    exact le_trans (mul_le_mul_of_nonneg_left hB' hmin) key
