import Mathlib

theorem Conjectures.Goldbach.AlpieceGaussianWeightBound : (by
  classical
  exact
    ∀ (u : ℝ), |u| * Real.exp (-u ^ 2) ≤ 1) := by
  intro u
  rw [Real.exp_neg, ← div_eq_mul_inv, div_le_iff₀ (Real.exp_pos _), one_mul]
  apply le_trans _ (Real.add_one_le_exp (u ^ 2))
  rw [abs_le]
  constructor <;> nlinarith [sq_nonneg (u - 1), sq_nonneg (u + 1)]
