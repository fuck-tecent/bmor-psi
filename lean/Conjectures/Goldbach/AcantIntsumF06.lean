import Mathlib

theorem Conjectures.Goldbach.AcantIntsumF06 : (by
  classical
  exact (((({-3, 1, 4, 6} : Finset (ℤ))) ×ˢ (({-2, -1} : Finset (ℤ)))).image (fun x : ℤ × ℤ => x.1 + x.2)) = ({-5, -4, -1, 0, 2, 3, 4, 5} : Finset (ℤ))) := by
  decide
