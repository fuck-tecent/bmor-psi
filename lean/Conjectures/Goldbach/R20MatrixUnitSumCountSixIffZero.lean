import Mathlib

theorem Conjectures.Goldbach.R20MatrixUnitSumCountSixIffZero : (by
    classical
    exact ∀ A : Matrix (Fin 2) (Fin 2) (ZMod 2),
      ((Finset.univ : Finset (Matrix (Fin 2) (Fin 2) (ZMod 2))).filter
        (fun X => IsUnit X.det ∧ IsUnit (A - X).det)).card = 6 ↔ A = 0) := by
  decide
