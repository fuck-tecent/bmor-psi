import Mathlib

theorem Conjectures.Goldbach.AcantBasisF02 : (by
  classical
  exact ((Fintype.piFinset (fun _ : Fin 2 => ({0, 2, 5} : Finset (ℤ)))).image (fun f : Fin 2 → ℤ => ∑ j, f j)) = ({0, 2, 4, 5, 7, 10} : Finset (ℤ))) := by
  decide
