import Mathlib

theorem Conjectures.Goldbach.AcantRestrictedF05 : (by
  classical
  exact ((((({0, 2, 5, 7} : Finset (ℤ))) ×ˢ (({2, 5, 9} : Finset (ℤ)))).filter (fun x : ℤ × ℤ => x.1 ≠ x.2)).image (fun x => x.1+x.2)) = ({2, 5, 7, 9, 11, 12, 14, 16} : Finset (ℤ))) := by
  classical
  decide
