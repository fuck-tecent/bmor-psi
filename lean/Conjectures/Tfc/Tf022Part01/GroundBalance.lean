import Conjectures.Tfc.Tf022Part01.EulerTest
import Conjectures.Tfc.Tf022Part01.EnergyUpper
import Conjectures.Tfc.Tf000.Definitions
namespace HardCap
open TfcTf000 MeasureTheory
theorem ground_moment_eq {a : Parameters} {u : Profile a.N} (h : IsGroundState a u)
    (hp : 1 < a.p) (hq : 1 < a.q) :
    interaction a u = massL2 u + localLq a.q u := by
  have hs := h.isSolution
  apply integral_euler hp hq hs.2.1 _ _ hs.2.2.2
  · simpa only [Real.norm_eq_abs] using hs.1.1.integrable_norm_pow (by norm_num : (2:ℕ) ≠ 0)
  · have hq0 : 0 < a.q := by linarith
    have hh := hs.1.2.integrable_norm_rpow (ENNReal.ofReal_ne_zero_iff.mpr hq0) ENNReal.ofReal_ne_top
    simpa [ENNReal.toReal_ofReal hq0.le,Real.norm_eq_abs] using hh
theorem ground_moment_ratio {a : Parameters} {u : Profile a.N} (h : IsGroundState a u)
    (hp : 1 < a.p) (hq : 1 < a.q) :
    localLq a.q u = ((a.N:ℝ)*(a.p-1)-a.alpha)/((a.N:ℝ)+a.alpha-2*a.N*a.p/a.q)*massL2 u := by
  have hna : 0 < (a.N:ℝ)+a.alpha := add_pos_of_nonneg_of_pos (Nat.cast_nonneg _) h.1.2.1
  have gap := (div_lt_iff₀ hna).mp h.1.2.2.2.2
  apply finite_balance (by linarith) (by linarith) (by simpa only [mul_comm a.q] using gap)
    (ground_moment_eq h hp hq)
  have pp := sub_eq_zero.mp h.2.2.1.2.2
  change (a.N:ℝ)*massL2 u/2+(a.N:ℝ)*localLq a.q u/a.q = _ at pp
  simpa only [mul_add, ← mul_div_assoc] using pp
end HardCap
