import Mathlib

theorem Conjectures.Goldbach.AcantRestrictedF04 : (by
  classical
  exact ((((({-3, -1, 1, 3} : Finset (ℤ))) ×ˢ (({-1, 0, 1} : Finset (ℤ)))).filter (fun x : ℤ × ℤ => x.1 ≠ x.2)).image (fun x => x.1+x.2)) = ({-4, -3, -2, -1, 0, 1, 2, 3, 4} : Finset (ℤ))) := by
  decide
