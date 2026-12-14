import Mathlib

theorem Conjectures.TwinPrimes.Edge168Mass7Part15 : (by
  classical
  exact
    ∀ x1 x2 x3 x4 x5 x6 x7 b : ℝ, x1+x2+x3+x4+x5+x6+x7 = 1 → 4*(-x1+x2)+8*(-x2+x3)+7*(-x3+x4)+6*(-x4+x5)+5*(-x5+x6)+5*(b-x3-x4-x5-x6)+4*(b-x6-x7) = 9*b-4) := by
  intros
  linarith
