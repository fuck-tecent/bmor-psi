import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

theorem Conjectures.Goldbach.R20MatrixDetNotAdditive : (by
    classical
    exact ¬ ∀ (X Y : Matrix (Fin 2) (Fin 2) ℤ), (X + Y).det = X.det + Y.det) := by
  intro h
  have h1 := h 1 1
  rw [Matrix.det_fin_two, Matrix.det_fin_two] at h1
  simp at h1
