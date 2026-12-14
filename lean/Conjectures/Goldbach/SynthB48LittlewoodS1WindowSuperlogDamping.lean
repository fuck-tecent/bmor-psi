import Mathlib

theorem Conjectures.Goldbach.SynthB48LittlewoodS1WindowSuperlogDamping : (letI := Classical.propDecidable;
∀ (S1 : ℝ → ℝ) (C_L T H : ℝ),
  0 < C_L → Real.exp (Real.exp 1) ≤ T → 0 < H → H ≤ T →
  (∀ x : ℝ, Real.exp (Real.exp 1) ≤ x → |S1 x| ≤ C_L * Real.log x / (Real.log (Real.log x)) ^ 2) →
  (|(S1 (T + H) - S1 T) / H| ≤ 2 * C_L * Real.log (2 * T) / (H * (Real.log (Real.log T)) ^ 2)) ∧
  ((2 * C_L * Real.log (2 * T) / (Real.log (Real.log T)) ^ 2 < H) → |(S1 (T + H) - S1 T) / H| < 1)) := by
  intro S1 C_L T H hC hT hH hHT hbd
  have he1 : (1 : ℝ) < Real.exp 1 := by linarith [Real.exp_one_gt_two]
  have hT1 : (1 : ℝ) < T := by
    have h2 : Real.exp 1 < Real.exp (Real.exp 1) := Real.exp_lt_exp.mpr he1
    linarith
  have hT0 : (0 : ℝ) < T := by linarith
  have hE : (0 : ℝ) < Real.exp (Real.exp 1) := Real.exp_pos _
  have hlogT : (0 : ℝ) < Real.log T := Real.log_pos hT1
  have hlogT1 : (1 : ℝ) < Real.log T := by
    have h2 : Real.log (Real.exp (Real.exp 1)) ≤ Real.log T := Real.log_le_log hE hT
    rw [Real.log_exp] at h2
    linarith [he1, h2]
  have hloglogT : (0 : ℝ) < Real.log (Real.log T) := Real.log_pos hlogT1
  have hTplus : (0 : ℝ) < T + H := by linarith
  have hlogTH : Real.log (T + H) ≤ Real.log (2 * T) :=
    Real.log_le_log hTplus (by linarith)
  have hlog2T : (0 : ℝ) < Real.log (2 * T) := Real.log_pos (by linarith)
  have hlogTHle : Real.log T ≤ Real.log (T + H) := Real.log_le_log hT0 (by linarith)
  have hloglogTHle : Real.log (Real.log T) ≤ Real.log (Real.log (T + H)) :=
    Real.log_le_log hlogT hlogTHle
  have hd1 : (0 : ℝ) < (Real.log (Real.log T)) ^ 2 := pow_pos hloglogT 2
  have hden : (Real.log (Real.log T)) ^ 2 ≤ (Real.log (Real.log (T + H))) ^ 2 :=
    pow_le_pow_left₀ hloglogT.le hloglogTHle 2
  have hb1 : |S1 (T + H)| ≤ C_L * Real.log (2 * T) / (Real.log (Real.log T)) ^ 2 := by
    have h := hbd (T + H) (by linarith)
    have hnum : C_L * Real.log (T + H) ≤ C_L * Real.log (2 * T) := by nlinarith [hC, hlogTH]
    refine h.trans ?_
    have hlogTH1 : (1 : ℝ) < Real.log (T + H) := by
      have h2 : Real.log (Real.exp (Real.exp 1)) ≤ Real.log (T + H) := Real.log_le_log hE (by linarith)
      rw [Real.log_exp] at h2
      linarith [he1, h2]
    have hd2 : (0 : ℝ) < (Real.log (Real.log (T + H))) ^ 2 := pow_pos (Real.log_pos hlogTH1) 2
    rw [div_le_div_iff₀ hd2 hd1]
    exact mul_le_mul hnum hden (by positivity) (by positivity)
  have hb2 : |S1 T| ≤ C_L * Real.log (2 * T) / (Real.log (Real.log T)) ^ 2 := by
    have h := hbd T hT
    have hnum : C_L * Real.log T ≤ C_L * Real.log (2 * T) := by nlinarith [hC, hlogTHle, hHT, hT0]
    refine h.trans ?_
    rw [div_le_div_iff₀ hd1 hd1]
    nlinarith [hnum, hd1]
  have htri : |S1 (T + H) - S1 T| ≤ 2 * (C_L * Real.log (2 * T) / (Real.log (Real.log T)) ^ 2) := by
    have h := abs_add_le (S1 (T + H)) (-(S1 T))
    rw [abs_neg] at h
    have heq : S1 (T + H) + -(S1 T) = S1 (T + H) - S1 T := by ring
    rw [heq] at h
    linarith [hb1, hb2]
  have hpart : |(S1 (T + H) - S1 T) / H|
      ≤ 2 * C_L * Real.log (2 * T) / (H * (Real.log (Real.log T)) ^ 2) := by
    have heq : 2 * C_L * Real.log (2 * T) / (H * (Real.log (Real.log T)) ^ 2) * H
        = 2 * (C_L * Real.log (2 * T) / (Real.log (Real.log T)) ^ 2) := by
      field_simp <;> ring
    rw [abs_div, abs_of_pos hH, div_le_iff₀ hH, heq]
    linarith [htri]
  constructor
  · exact hpart
  · intro hbig
    have hnum_lt : 2 * C_L * Real.log (2 * T) / (Real.log (Real.log T)) ^ 2 < H := hbig
    have hmul : 2 * C_L * Real.log (2 * T) < H * (Real.log (Real.log T)) ^ 2 := by
      rw [div_lt_iff₀ hd1] at hnum_lt
      linarith [hnum_lt]
    have hRH : 2 * C_L * Real.log (2 * T) / (H * (Real.log (Real.log T)) ^ 2) < 1 := by
      rw [div_lt_one (by positivity)]
      linarith [hmul]
    exact lt_of_le_of_lt hpart hRH
