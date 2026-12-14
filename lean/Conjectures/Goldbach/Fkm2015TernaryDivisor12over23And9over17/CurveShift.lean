import Conjectures.Goldbach.Fkm2015TernaryDivisor12over23And9over17.Curve
import Conjectures.Goldbach.Fkm2015TernaryDivisor12over23And9over17.ShiftRelations
import Conjectures.Goldbach.Fkm2015TernaryDivisor12over23And9over17.ShiftEuler
import Conjectures.Goldbach.Fkm2015TernaryDivisor12over23And9over17.SplitTower

/-! The shifted Frobenius descends along the six-coordinate projection. -/
noncomputable section
namespace Dwork.FKM.Curve
open Birch
variable {p : ℕ} [Fact p.Prime] {large : Bool}

theorem desc (A : Curve p large) (hp : 101 < p) (D : Tower A.par)
    (z : ℂ_[p]) (hz : ‖z‖ ≤ (rc p).1) (f : W p) :
    D.P (next z hz) (A.op hp z hz (D.P (point z hz) f)) =
      D.P (next z hz) (A.op hp z hz f) := by
  refine D.descent (point z hz) ((D.P (next z hz)).comp (A.op hp z hz)).toLinearMap
    ?_ ?_ ?_ ?_ ?_ ?_ f
  all_goals
    intro g
    simp only [ContinuousLinearMap.coe_coe, ContinuousLinearMap.comp_apply, op]
  · rw [Shift.T_dxe, map_smul, D.kill_dx, smul_zero]
  · rw [Shift.T_dye, map_smul, D.kill_dy, smul_zero]
  · rw [Shift.T_dz, map_smul, D.kill_dz, smul_zero]
  · rw [Shift.T_R1, A.a_pow, D.kill_R1]
  · rw [Shift.T_R2, A.b_pow, D.kill_R2]
  · rw [Shift.T_R3, A.l_pow, D.kill_R3]

end Dwork.FKM.Curve
