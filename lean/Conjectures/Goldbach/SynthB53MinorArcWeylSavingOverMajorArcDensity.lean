import Mathlib

theorem Conjectures.Goldbach.SynthB53MinorArcWeylSavingOverMajorArcDensity : (letI := Classical.propDecidable;
∀ (k s : ℕ) (P : ℝ), 2 ≤ k → k * (k + 1) + 1 ≤ s → 1 < P →
  let delta : ℝ := 1 / (2 * (k : ℝ) * ((k : ℝ) + 1))
  (0 < delta) ∧
  (P ^ ((s : ℝ) - (k : ℝ) - delta) / P ^ ((s : ℝ) - (k : ℝ)) = P ^ (-delta)) ∧
  (P ^ (-delta) < 1) ∧
  ((2 : ℝ) ^ (2 * k * (k + 1)) ≤ P → P ^ (-delta) ≤ 1 / 2)) := by
  intro k s P hk _ hP d
  have hK : (0 : ℝ) < k := Nat.cast_pos.mpr (by omega)
  have hDen : 0 < 2 * (k : ℝ) * ((k : ℝ) + 1) := by positivity
  have hd : 0 < d := one_div_pos.mpr hDen
  have hP₀ : 0 < P := zero_lt_one.trans hP
  refine ⟨hd, ?_, ?_, ?_⟩
  · rw [←Real.rpow_sub hP₀]
    congr 1
    ring
  · simpa only [Real.rpow_zero] using
      Real.rpow_lt_rpow_of_exponent_lt hP (neg_lt_zero.mpr hd)
  · intro h
    have hExp : ((2*k*(k+1) : ℕ) : ℝ)*d = 1 := by
      unfold d
      push_cast
      field_simp [hDen.ne']
    have hTwo : ((2 : ℝ) ^ (2*k*(k+1)))^d = 2 := by
      rw [←Real.rpow_natCast, ←Real.rpow_mul (by norm_num : (0:ℝ) ≤ 2), hExp, Real.rpow_one]
    have hPow : (2 : ℝ) ≤ P^d :=
      hTwo ▸ Real.rpow_le_rpow (by positivity) h hd.le
    rw [Real.rpow_neg hP₀.le,one_div]
    exact inv_anti₀ (by norm_num) hPow
