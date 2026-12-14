import Mathlib.Data.Finset.Image
import Mathlib.Data.Finset.Prod

theorem Conjectures.Goldbach.AcantIntsumF05 : (by
  classical
  exact (((({0, 1, 3, 6} : Finset (ℤ))) ×ˢ (({2, 5, 7} : Finset (ℤ)))).image (fun x : ℤ × ℤ => x.1 + x.2)) = ({2, 3, 5, 6, 7, 8, 10, 11, 13} : Finset (ℤ))) := by
  decide
