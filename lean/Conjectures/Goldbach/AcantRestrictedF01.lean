import Mathlib

theorem Conjectures.Goldbach.AcantRestrictedF01 : (by
  classical
  exact ((((({0, 1, 3} : Finset (ℤ))) ×ˢ (({1, 4} : Finset (ℤ)))).filter (fun x : ℤ × ℤ => x.1 ≠ x.2)).image (fun x => x.1+x.2)) = ({1, 4, 5, 7} : Finset (ℤ))) := by
  decide
