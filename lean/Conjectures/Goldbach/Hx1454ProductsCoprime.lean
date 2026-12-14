import Mathlib

-- Zhou, Zou, Yang, Miao and Yang, Hexagon 2612.01454v1.
-- Statement from goldbach-19-8 a1e203b0, PathArithmetic. Independent proof.

theorem Conjectures.Goldbach.Hx1454ProductsCoprime : (by
  classical
  exact
    ∀ U V x y q J : ℤ, (IsCoprime U V) → (IsCoprime x q) → (IsCoprime y q) → (U * x - V * y = q * J) → IsCoprime U q ∧ IsCoprime V q) := by
  intro U V x y q J h hx hy e
  obtain ⟨a, b, h⟩ := h
  obtain ⟨c, d, hx⟩ := hx
  obtain ⟨r, s, hy⟩ := hy
  constructor
  · refine ⟨r * (a * y + b * x), s - b * r * J, ?_⟩
    linear_combination r * y * h + hy + b * r * e
  · refine ⟨c * (a * y + b * x), d + a * c * J, ?_⟩
    linear_combination c * x * h + hx - a * c * e
