import Mathlib

theorem Conjectures.Goldbach.SynthB48SzemerediTrotterRichLinesAndElekes : (letI := Classical.propDecidable;
∀ (C_ST P L k A s m : ℝ),
  0 < C_ST → 0 < P → 0 < L → 2 * C_ST ≤ k → 1 ≤ A → 0 < s → 0 < m →
  ((k * L ≤ C_ST * (P ^ ((2 : ℝ) / 3) * L ^ ((2 : ℝ) / 3) + P + L)) →
    L ≤ 4 * C_ST * P / k + (4 * C_ST) ^ 3 * P ^ 2 / k ^ 3) ∧
  ((A ^ 3 ≤ 3 * C_ST * (s * m) ^ ((2 : ℝ) / 3) * (A ^ 2) ^ ((2 : ℝ) / 3)) →
    (3 * C_ST) ^ (-(3 : ℝ) / 4) * A ^ ((5 : ℝ) / 4) ≤ max s m)) := by
  intro C P L k A s m hC hP hL hk hA hs hm
  have hkpos : 0 < k := by linarith
  have hApos : 0 < A := by linarith
  constructor
  · intro hinc
    have habsorb := mul_le_mul_of_nonneg_right hk hL.le
    by_cases hsmall : k * L ≤ 4 * C * P
    · have hfirst : L ≤ 4 * C * P / k := (le_div_iff₀ hkpos).mpr (by linarith)
      exact le_add_of_le_of_nonneg hfirst (by positivity)
    · have hlarge : k * L ≤ (4*C) * P ^ ((2:ℝ)/3) * L ^ ((2:ℝ)/3) := by
        nlinarith only [hinc, habsorb, hsmall]
      have cube := pow_le_pow_left₀ (mul_nonneg hkpos.le hL.le) hlarge 3
      have power (x : ℝ) (hx : 0 ≤ x) : (x ^ ((2:ℝ)/3)) ^ (3:ℕ) = x^2 := by
        rw [← Real.rpow_mul_natCast hx]
        norm_num
      rw [mul_pow, mul_pow, mul_pow, power P hP.le, power L hL.le] at cube
      have hcancel : (L*k^3)*L^2 ≤ ((4*C)^3*P^2)*L^2 := by linarith only [cube]
      have hsecond : L ≤ (4*C)^3*P^2/k^3 :=
        (le_div_iff₀ (pow_pos hkpos 3)).mpr ((mul_le_mul_iff_left₀ (sq_pos_of_pos hL)).mp hcancel)
      exact le_add_of_nonneg_of_le (by positivity) hsecond
  · intro hinc
    have hmax : 0 < max s m := lt_of_lt_of_le hs (le_max_left _ _)
    have hlog := Real.log_le_log (pow_pos hApos 3) hinc
    rw [Real.log_pow, Real.log_mul (by positivity) (by positivity),
      Real.log_mul (by positivity) (by positivity), Real.log_rpow (by positivity),
      Real.log_rpow (by positivity), Real.log_pow, Real.log_mul hs.ne' hm.ne'] at hlog
    have hsmax := Real.log_le_log hs (le_max_left s m)
    have hmmax := Real.log_le_log hm (le_max_right s m)
    apply (Real.log_le_log_iff (by positivity) hmax).mp
    rw [Real.log_mul (by positivity) (by positivity), Real.log_rpow (by positivity),
      Real.log_rpow hApos]
    linarith
