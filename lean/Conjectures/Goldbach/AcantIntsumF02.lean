import Mathlib

theorem Conjectures.Goldbach.AcantIntsumF02 : (by
  classical
  exact (((({0, 2, 5} : Finset (ℤ))) ×ˢ (({-1, 2} : Finset (ℤ)))).image (fun x : ℤ × ℤ => x.1 + x.2)) = ({-1, 1, 2, 4, 7} : Finset (ℤ))) := by
  decide
