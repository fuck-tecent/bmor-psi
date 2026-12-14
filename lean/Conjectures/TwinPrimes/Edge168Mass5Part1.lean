import Mathlib

theorem Conjectures.TwinPrimes.Edge168Mass5Part1 : (by
  classical
  exact
    ∀ x1 x2 x3 x4 x5 b : ℝ, x1+x2+x3+x4+x5 = 1 → 2*(-x1+x2)+4*(-x2+x3)+3*(-x4+x5)+1*(b-x1-x2-x3)+6*(b-x3-x5) = 7*b-3) := by
  intro x1 x2 x3 x4 x5 b h
  linarith
