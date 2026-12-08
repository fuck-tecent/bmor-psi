import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

theorem Conjectures.Goldbach.R20MatrixDetSumN3 : (by
    classical
    exact ∀ (X Y : Matrix (Fin 3) (Fin 3) ℤ), X + Y = 0 → Y.det = -X.det) := by
  intro X Y h
  have hY : Y = (-1 : ℤ) • X := by
    rw [eq_neg_of_add_eq_zero_right h, neg_one_smul]
  rw [hY, Matrix.det_smul]
  simp
