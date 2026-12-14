import Mathlib

theorem Conjectures.Goldbach.AcantRestrictedF06 : (by
  classical
  exact ((((({1, 4, 6} : Finset (ℤ))) ×ˢ (({0, 1, 4} : Finset (ℤ)))).filter (fun x : ℤ × ℤ => x.1 ≠ x.2)).image (fun x => x.1+x.2)) = ({1, 4, 5, 6, 7, 10} : Finset (ℤ))) := by
  convert (by decide : ((((({1, 4, 6} : Finset (ℤ))) ×ˢ (({0, 1, 4} : Finset (ℤ)))).filter (fun x : ℤ × ℤ => x.1 ≠ x.2)).image (fun x => x.1+x.2)) = ({1, 4, 5, 6, 7, 10} : Finset (ℤ)))
