import Mathlib

theorem Conjectures.Goldbach.EisensteinNormExplicit : (by
    classical
    exact ∀ a b : ℤ,
      QuadraticAlgebra.norm (⟨a, b⟩ : QuadraticAlgebra ℤ (-1) 1) = a ^ 2 + a * b + b ^ 2) := by
  intro a b
  simp [QuadraticAlgebra.norm]
  ring
