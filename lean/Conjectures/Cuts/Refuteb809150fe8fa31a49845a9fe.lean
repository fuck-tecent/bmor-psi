import Mathlib

theorem Conjectures.Cuts.Refuteb809150fe8fa31a49845a9fe : ¬ (by
  classical
  exact QuadraticAlgebra.norm (⟨1, 1⟩ : QuadraticAlgebra ℤ 3 1) = -1 ∧
    0 < 2 * (⟨4, 1⟩ : QuadraticAlgebra ℤ 3 1).re + (⟨4, 1⟩ : QuadraticAlgebra ℤ 3 1).im ∧
    QuadraticAlgebra.norm (⟨4, 1⟩ : QuadraticAlgebra ℤ 3 1) = 1 ∧
    (∀ z : QuadraticAlgebra ℤ 3 1, Even (QuadraticAlgebra.norm z) ↔ (Even z.re ∧ Even z.im))) := by
  intro h
  have hnorm := h.2.2.1
  rw [QuadraticAlgebra.norm_def] at hnorm
  change (4 : ℤ) * 4 + 1 * 4 * 1 - 3 * 1 * 1 = 1 at hnorm
  norm_num at hnorm
