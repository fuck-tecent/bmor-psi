import Mathlib

-- Zhou, Zou, Yang, Miao and Yang, Hexagon 2612.01454v1.
-- Statement from goldbach-19-8 a1e203b0, PathArithmetic. Independent proof.

theorem Conjectures.Goldbach.Hx1454PrimitiveLine : (by
  classical
  exact
    ∀ t l A B : ℤ, (IsCoprime t l) → (l * A = t * B) → ∃! m : ℤ, A = t * m ∧ B = l * m) := by
  intro t l A B h e
  obtain ⟨u, v, h⟩ := h
  refine ⟨u * A + v * B, ⟨?_, ?_⟩, ?_⟩
  · linear_combination v * e - A * h
  · linear_combination -u * e - B * h
  · rintro n ⟨ha, hb⟩
    linear_combination -n * h - u * ha - v * hb
