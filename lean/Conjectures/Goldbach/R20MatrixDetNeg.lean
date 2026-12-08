import Mathlib

theorem Conjectures.Goldbach.R20MatrixDetNeg : (by
    classical
    exact ∀ (n : ℕ) (X : Matrix (Fin n) (Fin n) ℤ), (-X).det = (-1) ^ n * X.det) := by
  intro n X
  rw [show -X = (-1 : ℤ) • X by simp]
  rw [Matrix.det_smul]
  simp
