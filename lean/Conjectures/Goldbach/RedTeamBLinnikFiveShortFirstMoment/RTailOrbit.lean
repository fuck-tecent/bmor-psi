import Conjectures.Goldbach.RedTeamBLinnikFiveShortFirstMoment.RTableHeadBound
import Conjectures.Goldbach.RedTeamBLinnikFiveShortFirstMoment.ROrbitHead
import Conjectures.Goldbach.RedTeamBLinnikFiveShortFirstMoment.ROrbitControl
import Mathlib
import Conjectures.Goldbach.RedTeamBLinnikFiveShortFirstMoment.ROrbitDivisors

/-! Short-shift estimates adapted from BlueLinnikSubpowerTripleVariance.TailOrbit
(Goldbach-Proofs, d602db3e9). -/

/- AliasTailGain -/
section

noncomputable section
namespace GBLin.Alias
open Finset GoldbachLiLiuFourier GoldbachLiLiuCanonicalPrefix GoldbachLiLiuResidueLimits

private theorem prim_le_raw (q j : ℕ) : AliasPack.prim q j ≤ AliasPack.raw q j :=
  sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun _ _ _ => by positivity

theorem tailMoment_first {q : ℕ} (ho : Odd q) :
    tailMoment q 1 ≤ tailWeight q / tailOrder q := by
  have hb := prim_le_raw q 1
  rw [AliasPack.raw_one ho (h := tailOrder q) rfl] at hb
  rw [tailMoment, tailWeight, div_right_comm]
  exact div_le_div_of_nonneg_right hb (sq_nonneg _)

end GBLin.Alias

end

end
