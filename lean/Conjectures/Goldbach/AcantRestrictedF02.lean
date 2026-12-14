import Mathlib

theorem Conjectures.Goldbach.AcantRestrictedF02 : (by
  classical
  exact ((((({-2, 0, 2} : Finset (ℤ))) ×ˢ (({0, 2, 5} : Finset (ℤ)))).filter (fun x : ℤ × ℤ => x.1 ≠ x.2)).image (fun x => x.1+x.2)) = ({-2, 0, 2, 3, 5, 7} : Finset (ℤ))) := by
  convert (by decide : ((((({-2, 0, 2} : Finset (ℤ))) ×ˢ (({0, 2, 5} : Finset (ℤ)))).filter (fun x : ℤ × ℤ => x.1 ≠ x.2)).image (fun x => x.1+x.2)) = ({-2, 0, 2, 3, 5, 7} : Finset (ℤ)))
