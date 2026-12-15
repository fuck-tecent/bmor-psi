import Mathlib

theorem Conjectures.Goldbach.AlpieceExponentialDominatesPower : (by
  classical
  exact
    ∀ (t : ℝ) (K : ℕ) (hK : (K : ℝ) ^ 2 ≤ t), t ^ K ≤ Real.exp t) := by
  intro t K hK
  have ht : 0 ≤ t := (sq_nonneg _).trans hK
  have h : √t ≤ Real.exp (√t / 2) := by
    have hn := Real.add_one_le_exp (√t / 4)
    have hp : 0 ≤ √t / 4 + 1 := by positivity
    rw [show √t / 2 = √t / 4 + √t / 4 by ring, Real.exp_add]
    nlinarith [mul_self_le_mul_self hp hn, sq_nonneg (√t / 4 - 1)]
  calc
    _ ≤ (Real.exp (√t))^K := by
      refine pow_le_pow_left₀ ht ?_ _
      have hu := mul_self_le_mul_self (Real.sqrt_nonneg t) h
      rwa [Real.mul_self_sqrt ht, ← Real.exp_add, add_halves] at hu
    _ ≤ _ := by
      rw [← Real.exp_nat_mul, Real.exp_le_exp]
      nlinarith [mul_le_mul_of_nonneg_right (Real.le_sqrt_of_sq_le hK) (Real.sqrt_nonneg t), Real.sq_sqrt ht]
