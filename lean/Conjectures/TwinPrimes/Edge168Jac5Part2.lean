import Mathlib

theorem Conjectures.TwinPrimes.Edge168Jac5Part2 : (by
  classical
  exact
    |Matrix.det (!![-1, 1, 0, 0, 0; 0, 0, -1, 1, 0; 0, 0, -1, -1, 0; 0, -1, 0, 0, -1; 1, 1, 1, 1, 1] : Matrix (Fin 5) (Fin 5) ℤ)| = 2) := by
  decide +kernel
