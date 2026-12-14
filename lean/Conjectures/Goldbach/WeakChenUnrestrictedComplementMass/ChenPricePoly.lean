import Conjectures.Goldbach.WeakChenUnrestrictedComplementMass.ChenPrice

/-!
Adapted from Goldbach-Proofs, Apache-2.0,
Conjectures/Goldbach/PortWangSieveS7ThirdBandSingleMarkUpper/Price.lean,
which adapts WangS4.Ordinary and Selection. We use the same change of
variable with a new logarithm bound on [0, 1/2] and a degree-twelve
primitive to extend the estimate from s ≤ 4.11 to s ≤ 5.
-/

noncomputable section
namespace ChenMass.Price
open Set MeasureTheory

private def logCap (v : ℝ) : ℝ :=
  2*v + 2/3*v^3 + 2/5*v^5 + 2/7*v^7 + 2/9*v^9 + v^11

private def gap (v : ℝ) := logCap v - (Real.log (1+v) - Real.log (1-v))

private theorem logCap_deriv (v : ℝ) :
    HasDerivAt logCap (2 + 2*v^2 + 2*v^4 + 2*v^6 + 2*v^8 + 11*v^10) v := by
  have h := hasDerivAt_id' v
  unfold logCap
  convert ((((((h.const_mul 2).add ((h.pow 3).const_mul (2/3))).add
    ((h.pow 5).const_mul (2/5))).add ((h.pow 7).const_mul (2/7))).add
    ((h.pow 9).const_mul (2/9))).add (h.pow 11)) using 1
  ring

private theorem gap_deriv {v : ℝ} (hv : v ∈ Icc (0:ℝ) (1/2)) :
    HasDerivAt gap (2 + 2*v^2 + 2*v^4 + 2*v^6 + 2*v^8 + 11*v^10 -
      (1/(1+v) - (-1)/(1-v))) v := by
  have hp : 1+v ≠ 0 := by linarith [hv.1]
  have hm : 1-v ≠ 0 := by linarith [hv.2]
  have h := hasDerivAt_id' v
  exact (logCap_deriv v).sub (((h.const_add 1).log hp).sub ((h.const_sub 1).log hm))

private theorem gap_deriv_nonneg {v : ℝ} (hv : v ∈ Icc (0:ℝ) (1/2)) :
    0 ≤ deriv gap v := by
  rw [(gap_deriv hv).deriv]
  have hp : 0 < 1+v := by linarith [hv.1]
  have hm : 0 < 1-v := by linarith [hv.2]
  have h₁ : 0 ≤ 9-11*v^2 := by nlinarith [hv.1,hv.2]
  have he : 2 + 2*v^2 + 2*v^4 + 2*v^6 + 2*v^8 + 11*v^10 -
      (1/(1+v) - (-1)/(1-v)) = v^10 * (9-11*v^2) / ((1+v)*(1-v)) := by
    field_simp
    ring
  rw [he]
  positivity

private theorem logCap_bound {v : ℝ} (hv : 0 ≤ v) (hu : v ≤ 1/2) :
    Real.log (1+v) - Real.log (1-v) ≤ logCap v := by
  have h : MonotoneOn gap (Icc (0:ℝ) (1/2)) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc _ _)
    · exact fun _ hx => (gap_deriv hx).continuousAt.continuousWithinAt
    · exact fun _ hx => (gap_deriv (interior_subset hx)).differentiableAt.differentiableWithinAt
    · exact fun _ hx => gap_deriv_nonneg (interior_subset hx)
  have h0 : gap 0 = 0 := by simp [gap, logCap]
  have hh := h (show 0 ∈ Icc (0:ℝ) (1/2) from ⟨le_rfl,by norm_num⟩) ⟨hv,hu⟩ hv
  rw [h0, gap, sub_nonneg] at hh
  exact hh

private def vCoord (t : ℝ) := (t-2)/t

private theorem coord_range {t : ℝ} (ht : 2 ≤ t) (hu : t ≤ 4) :
    0 ≤ vCoord t ∧ vCoord t ≤ 1/2 := by
  have h : 0 < t := by linarith
  unfold vCoord
  exact ⟨div_nonneg (by linarith) h.le,(div_le_iff₀ h).mpr (by linarith)⟩

private theorem log_bound {t : ℝ} (ht : 2 ≤ t) (hu : t ≤ 4) :
    Real.log (t-1) ≤ logCap (vCoord t) := by
  obtain ⟨h₁,h₂⟩ := coord_range ht hu
  have h := logCap_bound h₁ h₂
  have hp : 0 < 1+vCoord t := by linarith
  have hm : 0 < 1-vCoord t := by linarith
  have h0 : 0 < t := by linarith
  rw [← Real.log_div hp.ne' hm.ne'] at h
  have he : (1+vCoord t)/(1-vCoord t) = t-1 := by
    rw [div_eq_iff hm.ne', vCoord]
    field_simp
    ring
  rwa [he] at h

theorem log_ratio_upper {x y : ℝ} (hx : 0 < x) (hxy : x ≤ y) :
    Real.log (y/x) ≤ (y-x)*(x+y)/(2*x*y) := by
  have hy := hx.trans_le hxy
  have h := Real.self_le_sinh_iff.mpr (Real.log_nonneg ((one_le_div hx).mpr hxy))
  rw [Real.sinh_eq, Real.exp_neg, Real.exp_log (div_pos hy hx)] at h
  exact h.trans_eq (by field_simp; ring)

private def polyD (v : ℝ) : ℝ :=
  2*v + 2*v^2 + 8/3*v^3 + 8/3*v^4 + 46/15*v^5 + 46/15*v^6 +
    352/105*v^7 + 352/105*v^8 + 1126/315*v^9 + 1126/315*v^10 + 12*v^11

private theorem poly_deriv (v : ℝ) : HasDerivAt PricePoly (polyD v) v := by
  have h := hasDerivAt_id' v
  unfold PricePoly polyD
  convert (((((((((((h.pow 2).add ((h.pow 3).const_mul (2/3))).add
    ((h.pow 4).const_mul (2/3))).add ((h.pow 5).const_mul (8/15))).add
    ((h.pow 6).const_mul (23/45))).add ((h.pow 7).const_mul (46/105))).add
    ((h.pow 8).const_mul (44/105))).add ((h.pow 9).const_mul (352/945))).add
    ((h.pow 10).const_mul (563/1575))).add ((h.pow 11).const_mul (1126/3465))).add
    (h.pow 12)) using 1
  ring

private theorem cap_le_polyD {v : ℝ} (hv : 0 ≤ v) (hu : v ≤ 1/2) :
    logCap v ≤ polyD v * (1-v) := by
  have h : 0 ≤ 2339/315 - 12*v := by linarith
  rw [← sub_nonneg, show polyD v * (1-v) - logCap v = v^11*(2339/315-12*v) by
    unfold polyD logCap; ring]
  positivity

private def majorant (t : ℝ) := polyD (vCoord t) * ((1-vCoord t)/t)

private theorem majorant_deriv {t : ℝ} (ht : 0 < t) :
    HasDerivAt (fun x => PricePoly (vCoord x)) (majorant t) t := by
  have h := hasDerivAt_id' t
  have hv : HasDerivAt vCoord ((1-vCoord t)/t) t := by
    unfold vCoord
    convert ((h.sub_const 2).div h ht.ne') using 1
    field_simp
  exact (poly_deriv _).comp t hv

private theorem density_le {t : ℝ} (ht : 2 ≤ t) (hu : t ≤ 4) :
    Real.log (t-1)/t ≤ majorant t := by
  obtain ⟨hv,hv'⟩ := coord_range ht hu
  rw [majorant,← mul_div_assoc]
  exact div_le_div_of_nonneg_right ((log_bound ht hu).trans (cap_le_polyD hv hv')) (by linarith)

theorem integral_upper {s : ℝ} (hl : 3 ≤ s) (hu : s ≤ 5) :
    (∫ t in (2:ℝ)..(s-1), Real.log (t-1)/t) ≤ PricePoly ((s-3)/(s-1)) := by
  have ht : 2 ≤ s-1 := by linarith
  have hmem {t : ℝ} (ht' : t ∈ uIcc 2 (s-1)) : 0 < t ∧ 0 < t-1 := by
    rw [uIcc_of_le ht] at ht'
    constructor <;> linarith only [ht'.1]
  have hf : IntervalIntegrable (fun t : ℝ => Real.log (t-1)/t) volume 2 (s-1) := by
    apply ContinuousOn.intervalIntegrable
    intro t h
    obtain ⟨h₁,h₂⟩ := hmem h
    have hc : ContinuousAt (fun x : ℝ => x-1) t := by fun_prop
    exact ((hc.log h₂.ne').div (continuousAt_id' t) h₁.ne').continuousWithinAt
  have hg : IntervalIntegrable majorant volume 2 (s-1) := by
    apply ContinuousOn.intervalIntegrable
    intro t h
    have ht' := (hmem h).1
    have hd : Continuous polyD := by unfold polyD; fun_prop
    have hv : ContinuousAt vCoord t := by
      exact ((continuousAt_id' t).sub continuousAt_const).div (continuousAt_id' t) ht'.ne'
    exact ((hd.continuousAt.comp hv).mul
      ((continuousAt_const.sub hv).div (continuousAt_id' t) ht'.ne')).continuousWithinAt
  have hi := intervalIntegral.integral_mono_on ht hf hg
    (fun _ h => density_le h.1 (by linarith only [h.2,hu]))
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun _ h => majorant_deriv (hmem h).1) hg] at hi
  rwa [show vCoord (s-1) = (s-3)/(s-1) by unfold vCoord; ring,
    show vCoord 2 = 0 by norm_num [vCoord],show PricePoly 0 = 0 by norm_num [PricePoly],
    sub_zero] at hi

end ChenMass.Price
end
