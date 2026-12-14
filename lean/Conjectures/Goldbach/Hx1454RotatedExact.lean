import Mathlib

-- Statement from Zhou, Zou, Yang, Miao and Yang, Hexagon 2612.01454v1, rotated_exact.
-- Independent proof by elimination.
theorem Conjectures.Goldbach.Hx1454RotatedExact : (by
  classical
  exact
    ∀ s t l f s' t' l' f' x y z z' q j k j' k' : ℤ, (s * x - t * z = q * j) → (l * z - f * y = q * k) → (s' * x - t' * z' = q * j') → (l' * z' - f' * y = q * k') → t * s' * z - s * t' * z' = q * (s * j' - s' * j) ∧ l * f' * z - f * l' * z' = q * (f' * k - f * k')) := by
  intro s t l f s' t' l' f' x y z z' q j k j' k' h₁ h₂ h₃ h₄
  constructor
  · linear_combination s * h₃ - s' * h₁
  · linear_combination f' * h₂ - f * h₄
