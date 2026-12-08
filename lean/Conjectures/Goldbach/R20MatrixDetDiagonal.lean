import Mathlib

theorem Conjectures.Goldbach.R20MatrixDetDiagonal : (by
    classical
    exact ∀ (n : ℕ) (d : Fin n → ℤ), (Matrix.diagonal d).det = ∏ i : Fin n, d i) := by
  intro n d
  exact Matrix.det_diagonal
