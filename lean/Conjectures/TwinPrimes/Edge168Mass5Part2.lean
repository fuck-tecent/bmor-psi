import Mathlib

theorem Conjectures.TwinPrimes.Edge168Mass5Part2 : (by
  classical
  exact
    ∀ x1 x2 x3 x4 x5 b : ℝ, x1+x2+x3+x4+x5 = 1 → 2*(-x1+x2)+1*(-x3+x4)+3*(b-x3-x4)+4*(b-x2-x5)+2*(b-x1-x2-x4) = 9*b-4) := by
  intros
  linarith
