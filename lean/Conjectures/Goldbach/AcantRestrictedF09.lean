import Mathlib

theorem Conjectures.Goldbach.AcantRestrictedF09 : (by
  classical
  exact ((((({-5, -1, 2, 8} : Finset (ℤ))) ×ˢ (({-1, 2, 3} : Finset (ℤ)))).filter (fun x : ℤ × ℤ => x.1 ≠ x.2)).image (fun x => x.1+x.2)) = ({-6, -3, -2, 1, 2, 5, 7, 10, 11} : Finset (ℤ))) := by
  classical
  decide
