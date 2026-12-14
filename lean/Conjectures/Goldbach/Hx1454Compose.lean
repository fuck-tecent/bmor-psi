import Mathlib
theorem Conjectures.Goldbach.Hx1454Compose : (by
  classical
  exact
    ∀ s x t z q j l f y k : ℤ, (s * x - t * z = q * j) → (l * z - f * y = q * k) → s * l * x - t * f * y = q * (l * j + t * k)) := by
  intro s x t z q j l f y k h1 h2
  linear_combination l * h1 + t * h2
