import Mathlib.Data.Finset.Prod
import Mathlib.Data.Int.Basic

theorem Conjectures.Goldbach.AcantRestrictedF07 : (by
  classical
  exact ((((({-4, 0, 4} : Finset (ℤ))) ×ˢ (({-2, 0, 2} : Finset (ℤ)))).filter (fun x : ℤ × ℤ => x.1 ≠ x.2)).image (fun x => x.1+x.2)) = ({-6, -4, -2, 2, 4, 6} : Finset (ℤ))) := by
  decide
