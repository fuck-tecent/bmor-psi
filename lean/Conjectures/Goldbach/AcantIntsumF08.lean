import Mathlib



theorem Conjectures.Goldbach.AcantIntsumF08 : (by
  classical
  exact (((({-5, 0, 5} : Finset (ℤ))) ×ˢ (({-2, 0, 2} : Finset (ℤ)))).image (fun x : ℤ × ℤ => x.1 + x.2)) = ({-7, -5, -3, -2, 0, 2, 3, 5, 7} : Finset (ℤ))) := by
  decide
