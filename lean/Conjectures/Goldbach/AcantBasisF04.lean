import Mathlib

theorem Conjectures.Goldbach.AcantBasisF04 : (by
  classical
  exact ((Fintype.piFinset (fun _ : Fin 2 => ({0, 1, 2, 4} : Finset (ℤ)))).image (fun f : Fin 2 → ℤ => ∑ j, f j)) = ({0, 1, 2, 3, 4, 5, 6, 8} : Finset (ℤ))) := by
  decide
