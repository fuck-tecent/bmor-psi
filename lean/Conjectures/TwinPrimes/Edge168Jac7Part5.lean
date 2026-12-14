import Mathlib

theorem Conjectures.TwinPrimes.Edge168Jac7Part5 : (by
  classical
  exact
    |Matrix.det (!![-1, 1, 0, 0, 0, 0, 0; 0, -1, 1, 0, 0, 0, 0; 0, 0, -1, 1, 0, 0, 0; 0, 0, 0, -1, 1, 0, 0; 0, 0, 0, 0, 0, -1, 1; 0, -1, -1, -1, -1, 0, 0; 1, 1, 1, 1, 1, 1, 1] : Matrix (Fin 7) (Fin 7) ℤ)| = 8) := by
  norm_num [norm_det]
