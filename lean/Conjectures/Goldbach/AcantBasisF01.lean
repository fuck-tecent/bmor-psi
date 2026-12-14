import Mathlib.Data.Fintype.Pi
import Mathlib.Algebra.BigOperators.Fin

theorem Conjectures.Goldbach.AcantBasisF01 : (by
  classical
  exact ((Fintype.piFinset (fun _ : Fin 2 => ({0, 1, 3} : Finset (ℤ)))).image (fun f : Fin 2 → ℤ => ∑ j, f j)) = ({0, 1, 2, 3, 4, 6} : Finset (ℤ))) := by
  decide
