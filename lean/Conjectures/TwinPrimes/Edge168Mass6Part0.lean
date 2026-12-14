import Mathlib

theorem Conjectures.TwinPrimes.Edge168Mass6Part0 : (by
  classical
  exact
    ∀ x1 x2 x3 x4 x5 x6 b : ℝ, x1+x2+x3+x4+x5+x6 = 1 → 3*(-x1+x2)+6*(-x2+x3)+5*(-x3+x4)+4*(-x4+x5)+4*(b-x3-x4-x5)+3*(b-x5-x6) = 7*b-3) := by
  intros
  linarith
