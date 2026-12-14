import Mathlib.Data.Finset.Prod

theorem Conjectures.Goldbach.AcantRestrictedF08 : (by
  classical
  exact ((((({2, 3, 6, 9} : Finset (ℤ))) ×ˢ (({1, 3, 6} : Finset (ℤ)))).filter (fun x : ℤ × ℤ => x.1 ≠ x.2)).image (fun x => x.1+x.2)) = ({3, 4, 5, 7, 8, 9, 10, 12, 15} : Finset (ℤ))) := by
  decide
