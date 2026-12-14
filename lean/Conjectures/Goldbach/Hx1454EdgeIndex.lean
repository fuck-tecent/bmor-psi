import Mathlib

-- Statement from Zhou, Zou, Yang, Miao and Yang, Hexagon 2612.01454v1.
-- https://github.com/czynb666/goldbach-19-8/blob/a1e203b0e313cec3c4027392e8e6724ce1237891/lean/Goldbach19/PathArithmetic.lean
-- Independent proof.
theorem Conjectures.Goldbach.Hx1454EdgeIndex : (by
  classical
  exact
    ∀ s t x z q j x' z' q' : ℤ, (IsCoprime s t) → (s * x - t * z = q * j) → (s * x' - t * z' = q' * j) → t ∣ q * x' - q' * x) := by
  intro s t x z q j x' z' q' h h₁ h₂
  obtain ⟨u, v, huv⟩ := h
  have he : s * (q * x' - q' * x) = t * (q * z' - q' * z) := by
    linear_combination q * h₂ - q' * h₁
  refine ⟨u * (q * z' - q' * z) + v * (q * x' - q' * x), ?_⟩
  linear_combination u * he - (q * x' - q' * x) * huv
