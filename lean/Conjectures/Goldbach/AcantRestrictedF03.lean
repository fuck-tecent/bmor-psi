import Mathlib

theorem Conjectures.Goldbach.AcantRestrictedF03 : (by
  classical
  exact ((((({1, 2, 4, 8} : Finset (ℤ))) ×ˢ (({0, 2, 4} : Finset (ℤ)))).filter (fun x : ℤ × ℤ => x.1 ≠ x.2)).image (fun x => x.1+x.2)) = ({1, 2, 3, 4, 5, 6, 8, 10, 12} : Finset (ℤ))) := by
  decide
