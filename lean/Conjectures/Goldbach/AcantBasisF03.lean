import Mathlib

theorem Conjectures.Goldbach.AcantBasisF03 : (by
  classical
  exact ((Fintype.piFinset (fun _ : Fin 3 => ({-1, 0, 2} : Finset (ℤ)))).image (fun f : Fin 3 → ℤ => ∑ j, f j)) = ({-3, -2, -1, 0, 1, 2, 3, 4, 6} : Finset (ℤ))) := by
  decide
