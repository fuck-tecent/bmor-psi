import Mathlib

theorem Conjectures.Goldbach.AcantIntsumF01 : (
by
  classical
  exact (((({-2, 0, 3} : Finset (ℤ))) ×ˢ (({1, 4} : Finset (ℤ)))).image (fun x : ℤ × ℤ => x.1 + x.2)) = ({-1, 1, 2, 4, 7} : Finset (ℤ))
) := by
  decide
