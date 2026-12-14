import Mathlib.RingTheory.Coprime.Basic
import Mathlib.Data.Int.Basic

-- Problem from Zhou, Zou, Yang, Miao and Yang, Hexagon 2612.01454v1.
-- Independent proof using Mathlib.
theorem Conjectures.Goldbach.Hx1454PositivePrimitiveUnique : (by
  classical
  exact
    ∀ U V U' V' : ℤ, (IsCoprime U V) → (IsCoprime U' V') → (0 < U) → (0 < U') → (U * V' = U' * V) → U = U' ∧ V = V') := by
  intro U V U' V' h h' hu hu' he
  have h₁ : U ∣ U' := h.dvd_of_dvd_mul_right ⟨V', he.symm⟩
  have h₂ : U' ∣ U := h'.dvd_of_dvd_mul_right ⟨V, he⟩
  have e : U = U' := le_antisymm (Int.le_of_dvd hu' h₁) (Int.le_of_dvd hu h₂)
  subst U'
  exact ⟨rfl, mul_left_cancel₀ hu.ne' he.symm⟩
