import Mathlib

theorem Conjectures.Goldbach.AcantRestrictedF10 : (by
  classical
  exact ((((({0, 1, 2, 5, 9} : Finset (ℤ))) ×ˢ (({1, 2, 4} : Finset (ℤ)))).filter (fun x : ℤ × ℤ => x.1 ≠ x.2)).image (fun x => x.1+x.2)) = ({1, 2, 3, 4, 5, 6, 7, 9, 10, 11, 13} : Finset (ℤ))) := by
  convert (by decide : ((((({0, 1, 2, 5, 9} : Finset (ℤ))) ×ˢ (({1, 2, 4} : Finset (ℤ)))).filter (fun x : ℤ × ℤ => x.1 ≠ x.2)).image (fun x => x.1+x.2)) = ({1, 2, 3, 4, 5, 6, 7, 9, 10, 11, 13} : Finset (ℤ)))
