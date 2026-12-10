import Mathlib

open MeasureTheory Real Set
namespace IwaniecShift

noncomputable def sieveCoordinate (L t : ℝ) := Real.sqrt (L/Real.log t-1)

/-- Exact change of variables from the prime quadrature to a continuous terminal row. -/
theorem log_kernel_substitution {a b L : ℝ} (ha : 1 < a) (hab : a ≤ b)
    (hb : Real.log b < L) (g : ℝ → ℝ)
    (hg : ContinuousOn g (sieveCoordinate L '' Set.Icc a b)) :
    Real.sqrt L * (∫ t in a..b, g (sieveCoordinate L t) /
      (2*t*Real.log t*Real.sqrt (L-Real.log t))) =
    ∫ v in sieveCoordinate L b..sieveCoordinate L a, g v / Real.sqrt (1+v^2) := by
  let V := sieveCoordinate L
  let G (v : ℝ) := g v / Real.sqrt (1+v^2)
  let dV (t : ℝ) := -(L/(2*V t*t*(Real.log t)^2))
  have geom (t : ℝ) (ht : t ∈ Set.uIcc a b) :
      0 < t ∧ 0 < Real.log t ∧ Real.log t < L := by
    rw [uIcc_of_le hab] at ht
    have h1 := ha.trans_le ht.1
    exact ⟨zero_lt_one.trans h1,Real.log_pos h1,
      (Real.log_le_log (zero_lt_one.trans h1) ht.2).trans_lt hb⟩
  have derivV (t : ℝ) (ht : t ∈ Set.uIcc a b) : HasDerivAt V (dV t) t := by
    obtain ⟨ht0,hl,hlt⟩ := geom t ht
    have hu : 0 < L/Real.log t-1 := sub_pos.mpr ((one_lt_div hl).mpr hlt)
    have h := ((((hasDerivAt_const t L).div (Real.hasDerivAt_log ht0.ne') hl.ne').sub_const 1).sqrt hu.ne')
    have hh : 0 < V t := Real.sqrt_pos.mpr hu
    convert h using 1
    · rfl
    change -(L/(2*V t*t*(log t)^2)) = (0*log t - L*(t⁻¹))/(log t)^2/(2*V t)
    ring
  have hD : ContinuousOn dV (Set.uIcc a b) := by
    intro t ht
    obtain ⟨ht0,hl,hlt⟩ := geom t ht
    have hV : 0 < V t := Real.sqrt_pos.mpr (sub_pos.mpr ((one_lt_div hl).mpr hlt))
    apply ContinuousAt.continuousWithinAt
    have hden : ContinuousAt (fun x => 2*V x*x*(Real.log x)^2) t :=
      (((continuousAt_const.mul (derivV t ht).continuousAt).mul continuousAt_id).mul ((Real.continuousAt_log ht0.ne').pow 2))
    exact (continuousAt_const.div hden (by change 2*V t*t*(log t)^2 ≠ 0; positivity)).neg
  have hg' : ContinuousOn G (V '' Set.uIcc a b) := by
    rw [uIcc_of_le hab]
    exact hg.div (by fun_prop) (fun v _ => (Real.sqrt_pos.mpr (by positivity)).ne')
  have hs := intervalIntegral.integral_comp_mul_deriv' derivV hD hg'
  have hmul (t : ℝ) (ht : t ∈ Set.uIcc a b) : G (V t)*dV t =
      -(Real.sqrt L*(g (V t)/(2*t*Real.log t*Real.sqrt (L-Real.log t)))) := by
    obtain ⟨ht0,hl,hlt⟩ := geom t ht
    have hL := hl.trans hlt
    have hV0 : 0 < V t := Real.sqrt_pos.mpr (sub_pos.mpr ((one_lt_div hl).mpr hlt))
    have hv2 : (V t)^2 = L/Real.log t-1 :=
      Real.sq_sqrt (sub_nonneg.mpr ((one_le_div hl).mpr hlt.le))
    have hv : V t = Real.sqrt (L-Real.log t)/Real.sqrt (Real.log t) := by
      change Real.sqrt (L/Real.log t-1) = _
      rw [div_sub_one hl.ne',Real.sqrt_div (sub_nonneg.mpr hlt.le)]
    have hr : Real.sqrt (1+(V t)^2) = Real.sqrt L/Real.sqrt (Real.log t) := by
      rw [hv2,show 1+(L/log t-1) = L/log t by ring,Real.sqrt_div hL.le]
    dsimp only [G,dV]; rw [hr]; conv_lhs => enter [2]; rw [hv]
    field_simp [(Real.sqrt_pos.mpr hl).ne',(Real.sqrt_pos.mpr hL).ne',
      (Real.sqrt_pos.mpr (sub_pos.mpr hlt)).ne',ht0.ne',hl.ne']
    ring_nf
    rw [Real.sq_sqrt hl.le,Real.sq_sqrt hL.le]
    ring
  have he := intervalIntegral.integral_congr (a:=a) (b:=b) (μ:=volume) (fun t ht => hmul t ht)
  change (∫ t in a..b, G (V t)*dV t) = _ at hs
  rw [he,intervalIntegral.integral_neg,intervalIntegral.integral_const_mul] at hs
  change _ = ∫ v in V b..V a, G v
  rw [intervalIntegral.integral_symm (a:=V a) (b:=V b) (f:=G)]
  linarith only [hs]

end IwaniecShift
