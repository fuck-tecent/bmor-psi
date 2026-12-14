import Mathlib

theorem Conjectures.Goldbach.SynthB52KelleyMekaVsBehrend3apExponentWindow : (letI := Classical.propDecidable;
∀ (c_KM c_B L : ℝ),
  0 < c_KM → 0 < c_B → 0 < L →
  (c_KM / c_B) ^ ((12 : ℝ) / 5) < L →
  (c_KM * L ^ ((1 : ℝ) / 12) < c_B * L ^ ((1 : ℝ) / 2)) ∧
  (Real.exp (-(c_B * L ^ ((1 : ℝ) / 2))) < Real.exp (-(c_KM * L ^ ((1 : ℝ) / 12))))) := by
  intro a b L ha hb hL h
  have hr0 : 0 < a / b := div_pos ha hb
  have h1 : a / b < L ^ ((5 : ℝ) / 12) := by
    have h0 := Real.rpow_lt_rpow (by positivity) h (by norm_num : (0 : ℝ) < 5 / 12)
    rwa [← Real.rpow_mul hr0.le, show (12 : ℝ) / 5 * (5 / 12) = 1 by norm_num, Real.rpow_one] at h0
  have hsplit : L ^ ((1 : ℝ) / 2) = L ^ ((1 : ℝ) / 12) * L ^ ((5 : ℝ) / 12) := by
    rw [← Real.rpow_add hL]
    norm_num
  have hL12 : 0 < L ^ ((1 : ℝ) / 12) := Real.rpow_pos_of_pos hL _
  have h2 : a < b * L ^ ((5 : ℝ) / 12) := by
    rw [div_lt_iff₀ hb] at h1
    linarith [mul_comm (L ^ ((5 : ℝ) / 12)) b]
  have key : a * L ^ ((1 : ℝ) / 12) < b * L ^ ((1 : ℝ) / 2) := by
    rw [hsplit]
    calc a * L ^ ((1 : ℝ) / 12) < b * L ^ ((5 : ℝ) / 12) * L ^ ((1 : ℝ) / 12) :=
          mul_lt_mul_of_pos_right h2 hL12
      _ = b * (L ^ ((1 : ℝ) / 12) * L ^ ((5 : ℝ) / 12)) := by ring
  exact ⟨key, Real.exp_lt_exp.mpr (by linarith)⟩
