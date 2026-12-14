import Mathlib

theorem Conjectures.Goldbach.BealRpow : (by
  classical
  exact
    ∀ R C : ℕ, ((C : ℝ) ≤ (R : ℝ)^(1+1/12 : ℝ) ↔ C^12 ≤ R^13)) := by
  intro R C
  have hR : 0 ≤ (R : ℝ) := Nat.cast_nonneg R
  have hC : 0 ≤ (C : ℝ) := Nat.cast_nonneg C
  have hexp : (1 + 1 / 12 : ℝ) * (↑(12 : ℕ) : ℝ) = (↑(13 : ℕ) : ℝ) := by
    norm_num
  rw [← pow_le_pow_iff_left₀ hC (Real.rpow_nonneg hR (1 + 1 / 12))
        (by decide : (12 : ℕ) ≠ 0),
      ← Real.rpow_mul_natCast hR, hexp, Real.rpow_natCast,
      ← Nat.cast_pow, ← Nat.cast_pow, Nat.cast_le]
