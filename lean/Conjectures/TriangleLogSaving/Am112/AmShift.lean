import Conjectures.TriangleLogSaving.Am112.AmScale
import Conjectures.TriangleLogSaving.Am112.AmSquare
import Conjectures.TriangleLogSaving.Am112.AmBadTransfer
namespace PairBudget
open Finset

theorem shift : ShiftGood := by
  obtain ⟨C,hC,hs⟩ := scale_good
  refine ⟨C,hC,?_⟩
  intro N H h₁ h₂
  have hn := h₁.trans h₂
  obtain ⟨y,hr,hy⟩ := hs N hn
  apply (transfer y (y^16) N H hn h₂ hr).trans
  apply (add_le_add_left (mul_le_mul_of_nonneg_left (sieve_total (primesLE_ok y) (y^16) N H)
    (by positivity : 0 ≤ (Real.log (2*(N:ℝ)))^2/(retained y.primesLE (y^16))^2)) _).trans
  apply le_trans _ (mul_le_mul_of_nonneg_right hy (show (0:ℝ) ≤ H by positivity))
  exact le_of_eq (by ring)

end PairBudget
