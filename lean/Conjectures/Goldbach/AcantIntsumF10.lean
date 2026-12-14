import Mathlib



theorem Conjectures.Goldbach.AcantIntsumF10 : (by
  classical
  exact (((({-7, -2, 1, 8} : Finset (ℤ))) ×ˢ (({3, 6} : Finset (ℤ)))).image (fun x : ℤ × ℤ => x.1 + x.2)) = ({-4, -1, 1, 4, 7, 11, 14} : Finset (ℤ))) := by
  decide
