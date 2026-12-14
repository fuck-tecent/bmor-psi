import Mathlib

theorem Conjectures.TwinPrimes.Edge168Mass9Part0 : (by
  classical
  exact
    ∀ x1 x2 x3 x4 x5 x6 x7 x8 x9 b : ℝ, x1+x2+x3+x4+x5+x6+x7+x8+x9 = 1 → 4*(-x1+x2)+8*(-x2+x3)+12*(-x3+x4)+16*(-x4+x5)+20*(-x5+x6)+15*(-x6+x7)+10*(-x7+x8)+5*(-x8+x9)+9*(b-x6-x7-x8-x9) = 9*b-4) := by
  intro x1 x2 x3 x4 x5 x6 x7 x8 x9 b h
  linarith
