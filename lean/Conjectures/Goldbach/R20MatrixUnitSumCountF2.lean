import Mathlib

theorem Conjectures.Goldbach.R20MatrixUnitSumCountF2 : (by
    classical
    exact ((Finset.univ : Finset (Matrix (Fin 2) (Fin 2) (ZMod 2))).filter
      (fun A => ((Finset.univ : Finset (Matrix (Fin 2) (Fin 2) (ZMod 2))).filter
        (fun X => IsUnit X.det ∧ IsUnit (A - X).det)).card = 6)).card = 1 ∧
    ((Finset.univ : Finset (Matrix (Fin 2) (Fin 2) (ZMod 2))).filter
      (fun A => ((Finset.univ : Finset (Matrix (Fin 2) (Fin 2) (ZMod 2))).filter
        (fun X => IsUnit X.det ∧ IsUnit (A - X).det)).card = 2)).card = 15) := by
  set_option maxRecDepth 100000 in
    decide
