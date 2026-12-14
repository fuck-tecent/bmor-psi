import Conjectures.Goldbach.RefinedChenCount17693.ChenAssembled
import Conjectures.Goldbach.RefinedChenCount17693.DuetCompare
import Conjectures.Goldbach.RefinedChenCount17693.DuetBoxSplit
import Conjectures.Goldbach.RefinedChenCount17693.DuetHigh
import Conjectures.Goldbach.RefinedChenCount17693.DuetFiner
import Conjectures.Goldbach.RefinedChenCount17693.DuetPrimeMass
import Main

/-!
The full-window ordinary count and the two-prime switch are on
the same scale. Their difference gives a stronger exponent pair
and a stronger coefficient than the stated target requires.
-/

namespace DuetMass
open Filter

theorem count_1754 :
    ∀ᶠ N : ℕ in atTop, Even N →
      (1/1000:ℝ) * WangSieve.H N ≤ ((refined N 500 377).card:ℝ) := by
  have upper := DuetBox.upper LFunction_eq_zero_re
    (fun J => DuetBox.high LFunction_eq_zero_re J 21)
  exact refined_lower ChenMass.ordinary_lower
    (switched_bound_of_upper upper pool_bound belt_bound)

end DuetMass
