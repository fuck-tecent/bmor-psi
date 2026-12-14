import Mathlib

theorem Conjectures.TwinPrimes.Edge168Mass7Part0 : (by
  classical
  exact
    ∀ x1 x2 x3 x4 x5 x6 x7 b : ℝ, x1+x2+x3+x4+x5+x6+x7 = 1 → 3*(-x1+x2)+6*(-x2+x3)+9*(-x3+x4)+12*(-x4+x5)+8*(-x5+x6)+4*(-x6+x7)+7*(b-x5-x6-x7) = 7*b-3) := by
  intros
  linarith
