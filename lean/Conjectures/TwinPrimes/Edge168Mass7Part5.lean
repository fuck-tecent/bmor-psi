import Mathlib

theorem Conjectures.TwinPrimes.Edge168Mass7Part5 : (by
  classical
  exact
    ∀ x1 x2 x3 x4 x5 x6 x7 b : ℝ, x1+x2+x3+x4+x5+x6+x7 = 1 → 4*(-x1+x2)+7*(-x2+x3)+10*(-x3+x4)+5*(-x4+x5)+4*(-x6+x7)+1*(b-x2-x3-x4-x5)+8*(b-x4-x5-x7) = 9*b-4) := by
  intro x1 x2 x3 x4 x5 x6 x7 b h; linear_combination -4 * h
