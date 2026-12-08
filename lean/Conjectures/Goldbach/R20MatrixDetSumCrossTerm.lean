import Mathlib

theorem Conjectures.Goldbach.R20MatrixDetSumCrossTerm : (by
    classical
    exact ∀ (X Y : Matrix (Fin 2) (Fin 2) ℤ),
      (X + Y).det = X.det + Y.det +
        (X 0 0 * Y 1 1 + X 1 1 * Y 0 0 - X 0 1 * Y 1 0 - X 1 0 * Y 0 1)) := by
  intro X Y
  rw [Matrix.det_fin_two, Matrix.det_fin_two, Matrix.det_fin_two]
  simp only [Matrix.add_apply]
  ring

