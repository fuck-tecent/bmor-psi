import Mathlib

theorem Conjectures.Goldbach.R20MatrixUnitSumCountF3 : (by
    classical
    exact ((Finset.univ : Finset (Matrix (Fin 2) (Fin 2) (ZMod 3))).filter
      (fun A => ((Finset.univ : Finset (Matrix (Fin 2) (Fin 2) (ZMod 3))).filter
        (fun X => IsUnit X.det ∧ IsUnit (A - X).det)).card = 48)).card = 1 ∧
    ((Finset.univ : Finset (Matrix (Fin 2) (Fin 2) (ZMod 3))).filter
      (fun A => ((Finset.univ : Finset (Matrix (Fin 2) (Fin 2) (ZMod 3))).filter
        (fun X => IsUnit X.det ∧ IsUnit (A - X).det)).card = 30)).card = 32 ∧
    ((Finset.univ : Finset (Matrix (Fin 2) (Fin 2) (ZMod 3))).filter
      (fun A => ((Finset.univ : Finset (Matrix (Fin 2) (Fin 2) (ZMod 3))).filter
        (fun X => IsUnit X.det ∧ IsUnit (A - X).det)).card = 27)).card = 48) := by
  set_option maxRecDepth 100000 in
    decide
