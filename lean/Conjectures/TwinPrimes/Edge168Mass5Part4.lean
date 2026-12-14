import Mathlib

theorem Conjectures.TwinPrimes.Edge168Mass5Part4 : (by
  classical
  exact
    ∀ x1 x2 x3 x4 x5 b : ℝ, x1+x2+x3+x4+x5 = 1 → 3*(-x1+x2)+2*(-x2+x3)+1*(-x3+x4)+4*(b-x2-x3-x4)+3*(b-x5) = 7*b-3) := by
  intro x1 x2 x3 x4 x5 b h
  linear_combination -3 * h
