import Mathlib



theorem Conjectures.Goldbach.AcantIntsumF07 : (by
  classical
  exact (((({2, 5, 9} : Finset (ℤ))) ×ˢ (({0, 1, 4, 8} : Finset (ℤ)))).image (fun x : ℤ × ℤ => x.1 + x.2)) = ({2, 3, 5, 6, 9, 10, 13, 17} : Finset (ℤ))) := by
  decide
