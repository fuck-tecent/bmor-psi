import Conjectures.Tfc.Tf044.Ground
import Conjectures.Tfc.Tf044.PolarLog

open MeasureTheory Set Filter TfcTf000 TfcTf000.AlphaZero Real
open scoped ENNReal
namespace TF44
variable {N : ℕ} {v F : ℝ → ℝ}

private theorem weightedLine (hn : 1 ≤ N) {g : ℝ → ℝ} (hg : Measurable g) :
    (Integrable g volume ↔ Integrable (fun x : Space N => ‖x‖^(-(N:ℝ))*g (log ‖x‖)) volume) ∧
    (∫ x : Space N, ‖x‖^(-(N:ℝ))*g (log ‖x‖)) = sphereCoefficient N*(∫ t,g t) := by
  let a := ENNReal.ofReal (sphereCoefficient N)
  have hp := sphereCoefficient_pos hn
  have ha : a ≠ 0 := (ENNReal.ofReal_pos.mpr hp).ne'
  have ht : a ≠ ⊤ := ENNReal.ofReal_ne_top
  have hm : Measurable (fun x : Space N => ‖x‖^(-(N:ℝ))*g (log ‖x‖)) := by fun_prop
  have hl (k : ℝ → ℝ) (hk : Measurable k) :
      (∫⁻ x : Space N, ENNReal.ofReal (‖x‖^(-(N:ℝ))*k (log ‖x‖))) =
      a*(∫⁻ t, ENNReal.ofReal (k t)) := by
    refine Eq.trans ?_ (logWeighted hn _ hk.ennreal_ofReal)
    refine lintegral_congr fun x => ?_
    exact ENNReal.ofReal_mul (Real.rpow_nonneg (norm_nonneg _) _)
  have hi : Integrable g volume ↔ Integrable (fun x : Space N => ‖x‖^(-(N:ℝ))*g (log ‖x‖)) volume := by
    simp only [Integrable,hg.aestronglyMeasurable,hm.aestronglyMeasurable,true_and,
      hasFiniteIntegral_iff_norm,Real.norm_eq_abs,abs_mul,abs_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _)]
    rw [hl _ hg.abs]
    exact ⟨fun h => ENNReal.mul_lt_top ht.lt_top h, fun h => lt_top_iff_ne_top.mpr fun e =>
      h.ne (by rw [e,ENNReal.mul_top ha])⟩
  refine ⟨hi,?_⟩
  by_cases h : Integrable g volume
  · rw [integral_eq_lintegral_pos_part_sub_lintegral_neg_part (hi.mp h),
        integral_eq_lintegral_pos_part_sub_lintegral_neg_part h,hl _ hg]
    simp_rw [← mul_neg]
    rw [hl (fun t => -g t) hg.neg,ENNReal.toReal_mul,ENNReal.toReal_mul,show a.toReal = _ from ENNReal.toReal_ofReal hp.le,
        mul_sub]
  · rw [integral_undef h,integral_undef (mt hi.mpr h),mul_zero]

theorem weight (hn : 1 ≤ N) (hv : Measurable v) (hF : Measurable F) :
    (Integrable (fun t=>F t*v t^2) volume ↔
      Integrable (fun x=>F (Real.log ‖x‖)*(pull N v x)^2) volume) ∧
    (∫ x,F (Real.log ‖x‖)*(pull N v x)^2) = sphereCoefficient N*(∫ t,F t*v t^2) := by
  have e (x : Space N) : F (log ‖x‖)*(pull N v x)^2 =
      ‖x‖^(-(N:ℝ))*(F (log ‖x‖)*v (log ‖x‖)^2) := by
    unfold pull pot
    rw [mul_pow,← Real.rpow_mul_natCast (norm_nonneg x)]
    rw [show -((N:ℝ)/2)*((2:ℕ):ℝ) = -(N:ℝ) by push_cast; ring]
    ring
  simp_rw [e]
  exact weightedLine hn (g:=fun t => F t*v t^2) (by fun_prop)

theorem pullMem (hn : 1 ≤ N) (hv : Measurable v) :
    MemLp v 2 volume ↔ MemLp (pull N v) 2 volume := by
  rw [memLp_two_iff_integrable_sq hv.aestronglyMeasurable,
    memLp_two_iff_integrable_sq (pullMeas hv).aestronglyMeasurable]
  simpa only [one_mul] using (weight hn hv (F:=fun _ => 1) measurable_const).1

theorem pullZero (hn : 1 ≤ N) (hv : Measurable v) (he : pull N v =ᵐ[volume] 0) :
    v =ᵐ[volume] 0 := by
  have hm := (pullMem hn hv).mpr ((MemLp.zero ..).ae_eq he.symm)
  have hi : (∫ x,(pull N v x)^2) = 0 := by
    have h : (fun x => (pull N v x)^2) =ᵐ[volume] (fun _ => (0:ℝ)) := by
      filter_upwards [he] with x hx
      simp [hx]
    rw [integral_congr_ae h,integral_zero]
  have hw := (weight hn hv (F:=fun _ => 1) measurable_const).2
  simp only [one_mul,hi] at hw
  have hz := (mul_eq_zero.mp hw.symm).resolve_left (sphereCoefficient_pos hn).ne'
  have h := (integral_eq_zero_iff_of_nonneg (fun x => sq_nonneg (v x)) hm.integrable_sq).mp hz
  filter_upwards [h] with x hx
  exact sq_eq_zero_iff.mp hx
end TF44
