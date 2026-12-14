import Mathlib

theorem Conjectures.Goldbach.AcantEnergyS07 : (by
  classical
  exact ((Fintype.piFinset (fun _ : Fin 4 => ((∅ : Finset ℤ)))).filter (fun f : Fin 4 → ℤ => f 0+f 1=f 2+f 3)).card = 0) := by
  decide
