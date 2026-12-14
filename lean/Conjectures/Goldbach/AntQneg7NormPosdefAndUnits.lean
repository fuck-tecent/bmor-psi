import Mathlib

theorem Conjectures.Goldbach.AntQneg7NormPosdefAndUnits : (by
  classical
  exact (∀ x y : ℤ,
      4 * QuadraticAlgebra.norm (⟨x, y⟩ : QuadraticAlgebra ℤ (-2) 1) =
        (2 * x + y) ^ 2 + 7 * y ^ 2) ∧
    (∀ z : QuadraticAlgebra ℤ (-2) 1,
      IsUnit z ↔ (z = ⟨1, 0⟩ ∨ z = ⟨-1, 0⟩))) := by
  have hN : ∀ x y : ℤ, 4 * QuadraticAlgebra.norm (⟨x, y⟩ : QuadraticAlgebra ℤ (-2) 1) =
        (2 * x + y) ^ 2 + 7 * y ^ 2 := by
    intro x y; rw [QuadraticAlgebra.norm_def]; ring
  refine ⟨hN, ?_⟩
  intro z
  obtain ⟨x, y⟩ := z
  rw [QuadraticAlgebra.isUnit_iff_norm_isUnit, Int.isUnit_iff]
  have h := hN x y
  constructor
  · intro hu
    have hy : y = 0 := by
      by_contra hy
      have h0 : 0 < y ^ 2 := by positivity
      have : 1 ≤ y ^ 2 := h0
      rcases hu with hu | hu <;> nlinarith [sq_nonneg (2 * x + y)]
    subst hy
    rcases hu with hu | hu
    · have hx : x ^ 2 = 1 := by nlinarith
      have hx' : (x - 1) * (x + 1) = 0 := by nlinarith
      rcases mul_eq_zero.mp hx' with h' | h'
      · left; have : x = 1 := by linarith
        subst this; rfl
      · right; have : x = -1 := by linarith
        subst this; rfl
    · nlinarith [sq_nonneg (2 * x)]
  · rintro (h1 | h1)
    · left; rw [h1, QuadraticAlgebra.norm_def]; norm_num
    · left; rw [h1, QuadraticAlgebra.norm_def]; norm_num
