import Conjectures.Goldbach.AlpogeAquilaFixedWideSplineFiniteRankVariation.GridDataG
import Conjectures.Goldbach.AlpogeAquilaOddQuadraticSplineCapFourVariation.ValidRange

section

namespace AquilaSpline
namespace FiniteWideG

def dyadicPowCheckG (i : ℕ) : Bool :=
  let m := 18 - i
  decide (Mesh.powerUnit ^ 12 ≤ (dyadicPowTickG i) ^ 12 * 2 ^ (7 * m))

theorem dyadic_pow_check_G : ∀ i : Fin 6, Mesh.powerUnit ^ 12 ≤ (dyadicPowTickG i.val) ^ 12 * 2 ^ (7 * (18 - i.val)) := by
  decide +kernel

theorem dyadic_row_check_G : ∀ i : Fin 6, dyadicRowQ_G i.val ≤ dyadicCostQ_G i.val := by
  decide +kernel

theorem dyadic_tick_sum_G : ∑ i ∈ Finset.range 6, dyadicCostTickG i = dyadicTotalTicksG := by
  decide +kernel

theorem tail_power_G : (1448 : ℕ) ^ 12 ≤ 2 ^ (7 * 18) := by
  decide

set_option maxRecDepth 16384 in
theorem row_check_G : ∀ k : Fin 456, rowQ_G k.val ≤ costQ_G k.val := by
  decide +kernel

set_option maxRecDepth 16384 in
theorem tick_sum_G : ∑ k ∈ Finset.range 456, costTickG k = gridTotalTicksG := by
  decide +kernel

theorem global_margin_G : 2 * globalQ_G < 997413938 / 1000000000 := by
  decide +kernel

end FiniteWideG
end AquilaSpline

end
