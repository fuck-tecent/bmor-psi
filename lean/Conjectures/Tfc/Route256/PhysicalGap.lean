import Conjectures.Tfc.Route256Part02.Continuity
import Conjectures.Tfc.Route256.MomentGap
namespace GroundTilt
open Route256Part02Helpers MeasureTheory
set_option maxRecDepth 10000 in
set_option maxHeartbeats 800000 in
lemma src_physical (t : ISet) (u : ℝ)
    (hz : |vFun t * (u + (vFun t) ^ 4 * u ^ 5)| ≤ 3)
    (hband : |(1 - vFun t) * (u + (vFun t) ^ 4 * u ^ 5)| ≤ 12 / 25) :
    srcFun t (u + (vFun t) ^ 4 * u ^ 5) = 5 * vFun t * u ^ 3 := by
  have hv : 0 ≤ vFun t := by dsimp [vFun]; linarith [t.property.1]
  have hv1 : vFun t ≤ 1 := by dsimp [vFun]; linarith [t.property.2]
  dsimp only [srcFun]
  let z := vFun t * (u + (vFun t) ^ 4 * u ^ 5)
  let b := if vFun t = 1 then (3 : ℝ) else min 3 ((12 / 25) * vFun t / (1 - vFun t))
  have hzband : |z| ≤ b := by
    dsimp only [b]
    split_ifs with h
    · exact hz
    · refine le_min hz ((le_div_iff₀ (sub_pos.mpr (lt_of_le_of_ne hv1 h))).2 ?_)
      have heq : |z| * (1 - vFun t) = vFun t * |(1 - vFun t) * (u + (vFun t) ^ 4 * u ^ 5)| := by
        dsimp only [z]
        rw [abs_mul, abs_mul, abs_of_nonneg hv, abs_of_nonneg (sub_nonneg.mpr hv1)]
        ring
      rw [heq, mul_comm (12 / 25 : ℝ) (vFun t)]
      exact mul_le_mul_of_nonneg_left hband hv
  have hc : max (-b) (min b z) = z := by
    rw [min_eq_right (abs_le.mp hzband).2, max_eq_right (abs_le.mp hzband).1]
  have hfy : (vFun t*u)+(vFun t*u)^5 = z := by dsimp only [z]; ring
  have hw : wFun (max (-b) (min b z)) = vFun t * u := by
    rw [hc, ← hfy, w_g]
  change (if vFun t = 0 then 0 else 5 / (vFun t) ^ 2 *
    ((wFun (max (-b) (min b z))) ^ 3 +
      3 * (wFun (max (-b) (min b z))) ^ 2 / (1 + 5 * (wFun (max (-b) (min b z))) ^ 4) *
        (z - max (-b) (min b z)))) = 5 * vFun t * u ^ 3
  rw [hw, hc, sub_self, mul_zero, add_zero]
  split_ifs with h
  · simp [h]
  · field_simp [h]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 800000 in
lemma v_integral : (∫ t, vFun t ∂mu) = 1/2 := by
  have h01 := cf_U 1 0
  have h00 := mu_univ_eq_one
  change (∫ t, UFun 1 t * UFun 0 t ∂mu) = _ at h01
  simp [UFun,Polynomial.Chebyshev.U_one] at h01
  have hv : Continuous (fun t : ISet => t.val) := continuous_subtype_val
  simp only [vFun,div_eq_mul_inv,integral_mul_const]
  rw [integral_add (integrable_mu_of_continuous continuous_const) (integrable_mu_of_continuous hv),h00]
  simp only [integral_const_mul] at h01
  linarith
set_option maxRecDepth 10000 in
set_option maxHeartbeats 800000 in
theorem physical_gap (c : Fin 5 → ℝ) (h : legalFun c) (hx : 41/100 ≤ c 0) :
    AFun c - 250*Real.pi^2*capConst > Real.pi^2/72 := by
  have hv (t : ISet) : 0 ≤ vFun t := by dsimp [vFun]; linarith [t.property.1]
  have hsrc (t : ISet) : nsFun (field5 c) t = 5*(vFun t*YYFun c t^3) := by
    have eqn : YYFun c t+(vFun t)^4*(YYFun c t)^5 = field5 c t := phiV_inv _ _
    have hh := h.2.2.1 t
    have hv1 : vFun t ≤ 1 := by dsimp [vFun]; linarith [t.property.2]
    have hh1 : |vFun t * field5 c t| ≤ 3 := by rw [abs_of_nonneg (mul_nonneg (hv t) hh.1)]; exact hh.2.1
    have hh2 : |(1-vFun t)*field5 c t| ≤ 12/25 := by
      rw [abs_of_nonneg (mul_nonneg (sub_nonneg.mpr hv1) hh.1)]; exact hh.2.2
    change srcFun t (field5 c t) = _
    rw [←eqn,src_physical _ _ (eqn ▸ hh1) (eqn ▸ hh2)]
    ring
  have hh := congrFun h.2.1 (0 : Fin 5)
  change cfFun (nsFun (field5 c)) 0 / ((0:ℝ)+1)-c 0 = 0 at hh
  simp only [cfFun,hsrc,UFun,Nat.cast_zero,Polynomial.Chebyshev.U_zero,
    Polynomial.eval_one,mul_one,integral_const_mul,zero_add,div_one] at hh
  have hvc : Continuous vFun := by fun_prop
  have hyy := continuous_YY_t c
  apply moment_gap mu vFun (YYFun c) hv (integrable_mu_of_continuous hvc)
    (integrable_mu_of_continuous (hvc.mul (hyy.pow 3)))
    (integrable_mu_of_continuous (hvc.mul (hyy.pow 4))) v_integral
  linarith
end GroundTilt
