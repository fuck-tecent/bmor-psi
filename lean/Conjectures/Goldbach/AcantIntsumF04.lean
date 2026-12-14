import Mathlib.Data.Finset.Prod
import Mathlib.Data.Int.Basic

theorem Conjectures.Goldbach.AcantIntsumF04 : (by
  classical
  exact (((({-4, -1, 2} : Finset (ℤ))) ×ˢ (({-3, 0, 2} : Finset (ℤ)))).image (fun x : ℤ × ℤ => x.1 + x.2)) = ({-7, -4, -2, -1, 1, 2, 4} : Finset (ℤ))) := by
  decide
