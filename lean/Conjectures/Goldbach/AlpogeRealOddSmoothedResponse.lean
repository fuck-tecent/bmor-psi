import Conjectures.Goldbach.AlpogeLiuChenGrhSmoothedPrimitivePrimeSeries
import Conjectures.Goldbach.AlpogeRouteRatiosSqrtAnchoredHadamardZeroIdentity
import Conjectures.Goldbach.GmSmoothedExplicitFormula
import Mathlib
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic

namespace SmoothTransitionShape

open Set Filter
open scoped Topology ContDiff

noncomputable section

private theorem sinh_inequality {x : ℝ} (hx : 0 ≤ x) :
    x * Real.cosh x ≤ (1 + x^2) * Real.sinh x := by
  let f (t : ℝ) := (1 + t^2)*Real.sinh t - t*Real.cosh t
  have hf (t : ℝ) : HasDerivAt f (t*Real.sinh t + t^2*Real.cosh t) t := by
    have hd₁ := ((hasDerivAt_const t (1:ℝ)).add ((hasDerivAt_id t).pow 2)).mul
      (Real.hasDerivAt_sinh t)
    have hd₂ := (hasDerivAt_id t).mul (Real.hasDerivAt_cosh t)
    convert hd₁.sub hd₂ using 1
    · funext u
      change (1+u^2)*Real.sinh u-u*Real.cosh u = _
      simp only [Pi.sub_apply,Pi.mul_apply,Pi.add_apply,Pi.pow_apply,id_eq]
    · simp
      ring
  have hmono : MonotoneOn f (Ici 0) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ici _)
    · exact (continuous_iff_continuousAt.mpr fun t => (hf t).continuousAt).continuousOn
    · exact fun t _ => (hf t).differentiableAt.differentiableWithinAt
    · intro t ht
      rw [(hf t).deriv]
      have ht0 : 0 ≤ t := interior_subset ht
      exact add_nonneg (mul_nonneg ht0 (Real.sinh_nonneg_iff.mpr ht0))
        (mul_nonneg (sq_nonneg _) (Real.cosh_pos _).le)
  have h := hmono (show (0:ℝ) ∈ Ici 0 from mem_Ici.mpr le_rfl) hx hx
  simpa [f,sub_nonneg] using h

private theorem sinh_ratio_compare {t : ℝ} (ht : 0 ≤ t) :
    2*t*(1 + Real.cosh t) ≤ (t^2 + 4)*Real.sinh t := by
  let x := t/2
  have hx : 0 ≤ x := by dsimp [x]; positivity
  have hs := mul_le_mul_of_nonneg_right (sinh_inequality hx)
    (show 0 ≤ 8*Real.cosh x by positivity)
  rw [show t = 2*x by dsimp [x]; ring, Real.cosh_two_mul,Real.sinh_two_mul]
  have hcs := Real.cosh_sq_sub_sinh_sq x
  nlinarith only [hs,mul_le_mul_of_nonneg_left hcs.le (show 0 ≤ 4*x by positivity),
    mul_le_mul_of_nonneg_left hcs.ge (show 0 ≤ 4*x by positivity)]

private def hyperbolicRatio (t : ℝ) : ℝ := (t^2+4)/(2+2*Real.cosh t)

private lemma hyperbolicRatio_nonneg (t : ℝ) : 0 ≤ hyperbolicRatio t := by
  unfold hyperbolicRatio
  positivity

private theorem hyperbolicRatio_antitone : AntitoneOn hyperbolicRatio (Ici 0) := by
  have hn (x : ℝ) : 0 < 2 + 2*Real.cosh x := by positivity
  have hd (x : ℝ) : HasDerivAt hyperbolicRatio
      ((2*x*(2+2*Real.cosh x) - (x^2+4)*(2*Real.sinh x))/(2+2*Real.cosh x)^2) x := by
    have ha := ((hasDerivAt_id x).pow 2).add_const 4
    have hb := ((Real.hasDerivAt_cosh x).const_mul 2).const_add 2
    convert ha.div hb (hn x).ne' using 1
    · funext t; unfold hyperbolicRatio; simp only [Pi.div_apply]; congr 1
    · simp
  apply antitoneOn_of_deriv_nonpos (convex_Ici _)
  · exact (continuous_iff_continuousAt.mpr fun x => (hd x).continuousAt).continuousOn
  · exact fun x _ => (hd x).differentiableAt.differentiableWithinAt
  · intro x hx
    rw [(hd x).deriv]
    apply div_nonpos_of_nonpos_of_nonneg _ (sq_nonneg _)
    have h := sinh_ratio_compare (interior_subset hx)
    linarith only [h]

/-- The derivative of the transition as a function of its log odds. -/
def oddsProfile (r : ℝ) : ℝ :=
  hyperbolicRatio r * (1 + 2 / Real.sqrt (r^2+4))

lemma oddsProfile_antitone : AntitoneOn oddsProfile (Ici 0) := by
  intro r hr t ht hrt
  have hst : Real.sqrt (r^2+4) ≤ Real.sqrt (t^2+4) := Real.sqrt_le_sqrt
    (by simpa [add_comm] using add_le_add_right (pow_le_pow_left₀ hr hrt 2) 4)
  have h2 := div_le_div_of_nonneg_left (show (0:ℝ) ≤ 2 by norm_num)
    (Real.sqrt_pos.2 (show 0 < r^2+4 by positivity)) hst
  unfold oddsProfile
  exact mul_le_mul (hyperbolicRatio_antitone hr ht hrt) (by linarith only [h2])
    (by positivity) (hyperbolicRatio_nonneg _)

lemma oddsProfile_even (r : ℝ) : oddsProfile (-r) = oddsProfile r := by
  simp [oddsProfile,hyperbolicRatio,Real.cosh_neg]


private def logOdds (t : ℝ) : ℝ := t⁻¹-(1-t)⁻¹

private lemma logistic_eq {t : ℝ} (h0 : 0 < t) (h1 : t < 1) :
    Real.smoothTransition t = (1+Real.exp (logOdds t))⁻¹ := by
  have he : Real.exp (logOdds t) = Real.exp (-(1-t)⁻¹)/Real.exp (-t⁻¹) := by
    rw [← Real.exp_sub]
    congr 1
    unfold logOdds
    ring
  simp only [Real.smoothTransition, expNegInvGlue, ite_eq_right h0.not_ge,
    ite_eq_right (show ¬ 1-t ≤ 0 by linarith), he]
  have h : Real.exp (-t⁻¹) + Real.exp (-(1-t)⁻¹) ≠ 0 := by positivity
  field_simp

private lemma logOdds_hasDerivAt {t : ℝ} (h0 : 0 < t) (h1 : t < 1) :
    HasDerivAt logOdds (-(t⁻¹^2 + (1-t)⁻¹^2)) t := by
  have ha := (hasDerivAt_id t).inv h0.ne'
  have hb := ((hasDerivAt_const t (1:ℝ)).sub (hasDerivAt_id t)).inv (show 1-t ≠ 0 by linarith)
  convert ha.sub hb using 1
  · funext u
    rfl
  · change -(t⁻¹^2 + (1-t)⁻¹^2) = -1/t^2 - (-(0-1)/(1-t)^2)
    have ht : 1-t ≠ 0 := by linarith
    field_simp [h0.ne',ht]
    ring

private lemma logistic_hyperbolic (r : ℝ) :
    Real.exp r / (1+Real.exp r)^2 = (2+2*Real.cosh r)⁻¹ := by
  have h₁ : (1+Real.exp r) ≠ 0 := by positivity
  have h₂ : (2+2*Real.cosh r) ≠ 0 := by positivity
  rw [Real.cosh_eq,Real.exp_neg]
  have hz := Real.exp_ne_zero r
  field_simp
  ring

private lemma derivative_eq_profile {t : ℝ} (h0 : 0 < t) (h1 : t < 1) :
    deriv Real.smoothTransition t = oddsProfile (logOdds t) := by
  have hd := ((logOdds_hasDerivAt h0 h1).exp.const_add 1).inv (by positivity)
  have he : (fun s : ℝ => (1+Real.exp (logOdds s))⁻¹) =ᶠ[𝓝 t] Real.smoothTransition := by
    filter_upwards [Ioo_mem_nhds h0 h1] with s hs
    exact (logistic_eq hs.1 hs.2).symm
  have H := (hd.congr_of_eventuallyEq he.symm).deriv
  let u := t⁻¹
  let v := (1-t)⁻¹
  have huv : u*v = u+v := by
    have h : 1-t ≠ 0 := by linarith
    dsimp [u,v]
    field_simp
    ring
  have hu : 1 ≤ u := by
    unfold u
    simpa using (inv_le_inv₀ zero_lt_one h0).mpr h1.le
  have hv : 1 ≤ v := by
    unfold v
    simpa using (inv_le_inv₀ zero_lt_one (show 0 < 1-t by linarith)).mpr
      (show 1-t ≤ 1 by linarith)
  have hsq : (u+v-2)^2 = (logOdds t)^2+4 := by
    change (u+v-2)^2 = (u-v)^2+4
    nlinarith only [huv]
  have hsr : Real.sqrt ((logOdds t)^2+4) = u+v-2 := by
    rw [← hsq,Real.sqrt_sq (by linarith only [hu,hv])]
  have hn : u^2+v^2 = (logOdds t)^2+4+2*Real.sqrt ((logOdds t)^2+4) := by
    rw [hsr]
    change u^2+v^2 = (u-v)^2+4+2*(u+v-2)
    nlinarith only [huv]
  rw [H]
  change -(Real.exp (logOdds t)* -(u^2+v^2))/(1+Real.exp (logOdds t))^2 = _
  rw [show -(Real.exp (logOdds t)* -(u^2+v^2))/(1+Real.exp (logOdds t))^2 =
    (Real.exp (logOdds t)/(1+Real.exp (logOdds t))^2)*(u^2+v^2) by ring,logistic_hyperbolic,hn]
  unfold oddsProfile hyperbolicRatio
  have hp : 0 < Real.sqrt ((logOdds t)^2+4) := by positivity
  have hs := Real.sq_sqrt (show 0 ≤ (logOdds t)^2+4 by positivity)
  generalize (logOdds t)^2+4 = q at *
  set S := Real.sqrt q with hS
  have hs' : S^2 = q := hs
  field_simp [hp.ne']
  linear_combination 2 * hs'

private lemma logOdds_antitone : AntitoneOn logOdds (Ioo 0 1) := by
  intro x hx y hy h
  have hU := (inv_le_inv₀ hy.1 hx.1).mpr h
  have hV := (inv_le_inv₀ (show 0 < 1-x by linarith [hx.2])
    (show 0 < 1-y by linarith [hy.2])).mpr (by linarith : 1-y ≤ 1-x)
  unfold logOdds
  linarith only [hU,hV]

private lemma logOdds_nonneg {x : ℝ} (hx : 0 < x) (h : x ≤ 1/2) : 0 ≤ logOdds x := by
  unfold logOdds
  exact sub_nonneg.mpr ((inv_le_inv₀ (show 0 < 1-x by linarith) hx).mpr (by linarith))

private lemma logOdds_nonpos {x : ℝ} (hx : x < 1) (h : 1/2 ≤ x) : logOdds x ≤ 0 := by
  unfold logOdds
  exact sub_nonpos.mpr ((inv_le_inv₀ (by linarith : 0 < x) (by linarith : 0 < 1-x)).mpr (by linarith))

lemma derivative_nonneg (t : ℝ) : 0 ≤ deriv Real.smoothTransition t :=
  Real.smoothTransition.monotone.deriv_nonneg

lemma derivative_zero : deriv Real.smoothTransition 0 = 0 := by
  have h : IsLocalMin Real.smoothTransition 0 := Filter.Eventually.of_forall fun t => by
    rw [Real.smoothTransition.zero]
    exact Real.smoothTransition.nonneg t
  exact h.deriv_eq_zero

lemma derivative_one : deriv Real.smoothTransition 1 = 0 := by
  have h : IsLocalMax Real.smoothTransition 1 := Filter.Eventually.of_forall fun t => by
    rw [Real.smoothTransition.one]
    exact Real.smoothTransition.le_one t
  exact h.deriv_eq_zero

lemma derivative_half : deriv Real.smoothTransition (1/2) = 2 := by
  rw [derivative_eq_profile (by norm_num) (by norm_num)]
  have hz : logOdds (1/2) = 0 := by norm_num [logOdds]
  rw [hz]
  norm_num [oddsProfile,hyperbolicRatio,Real.sqrt_eq_rpow]

lemma derivative_monotoneOn_left :
    MonotoneOn (deriv Real.smoothTransition) (Icc 0 (1/2)) := by
  intro x hx y hy hxy
  by_cases hx0 : 0 < x
  · have hy0 := hx0.trans_le hxy
    have hx1 : x < 1 := by linarith [hx.2]
    have hy1 : y < 1 := by linarith [hy.2]
    rw [derivative_eq_profile hx0 hx1, derivative_eq_profile hy0 hy1]
    exact oddsProfile_antitone (logOdds_nonneg hy0 hy.2) (logOdds_nonneg hx0 hx.2)
      (logOdds_antitone ⟨hx0,hx1⟩ ⟨hy0,hy1⟩ hxy)
  · have hz : x = 0 := le_antisymm (not_lt.mp hx0) hx.1
    simpa [hz,derivative_zero] using derivative_nonneg y

lemma derivative_antitoneOn_right :
    AntitoneOn (deriv Real.smoothTransition) (Icc (1/2) 1) := by
  intro x hx y hy hxy
  by_cases hy1 : y < 1
  · have hx1 := hxy.trans_lt hy1
    have hx0 : 0 < x := by linarith [hx.1]
    have hy0 : 0 < y := by linarith [hy.1]
    rw [derivative_eq_profile hx0 hx1, derivative_eq_profile hy0 hy1,
      ← oddsProfile_even (logOdds x), ← oddsProfile_even (logOdds y)]
    exact oddsProfile_antitone (neg_nonneg.mpr (logOdds_nonpos hx1 hx.1))
      (neg_nonneg.mpr (logOdds_nonpos hy1 hy.1))
      (neg_le_neg (logOdds_antitone ⟨hx0,hx1⟩ ⟨hy0,hy1⟩ hxy))
  · have hz : y = 1 := le_antisymm hy.2 (not_lt.mp hy1)
    simpa [hz,derivative_one] using derivative_nonneg x



lemma derivative_absolute_integral :
    (∫ t : ℝ in (0:ℝ)..1, |deriv Real.smoothTransition t|) = 1 := by
  have hs : ContDiff ℝ ∞ Real.smoothTransition := Real.smoothTransition.contDiff
  have hd : ContDiff ℝ ∞ (deriv Real.smoothTransition) :=
    contDiff_infty_iff_deriv.mp hs |>.2
  calc
    _ = ∫ t : ℝ in (0:ℝ)..1, deriv Real.smoothTransition t := by
      apply intervalIntegral.integral_congr
      intro t _
      exact abs_of_nonneg (derivative_nonneg t)
    _ = _ := by
      rw [intervalIntegral.integral_deriv_eq_sub
        (fun x _ => (hs.differentiable (by simp)).differentiableAt)
        (hd.continuous.intervalIntegrable _ _)]
      simp

lemma second_derivative_absolute_integral :
    (∫ t : ℝ in (0:ℝ)..1, |deriv (deriv Real.smoothTransition) t|) = 4 := by
  let d := deriv Real.smoothTransition
  have hs0 : ContDiff ℝ ∞ Real.smoothTransition := Real.smoothTransition.contDiff
  have hs : ContDiff ℝ ∞ d := (contDiff_infty_iff_deriv.mp hs0).2
  have ht : ContDiff ℝ ∞ (deriv d) := (contDiff_infty_iff_deriv.mp hs).2
  have hda : ∀ t, DifferentiableAt ℝ d t := fun t =>
    (hs.differentiable (by simp)).differentiableAt
  have hleft : (∫ x : ℝ in (0:ℝ)..(1/2), |deriv d x|) = 2 := by
    calc
      _ = ∫ x : ℝ in (0:ℝ)..(1/2), deriv d x := by
        apply intervalIntegral.integral_congr
        rw [uIcc_of_le (by norm_num : (0:ℝ) ≤ 1/2)]
        intro x hx
        have hv := (derivative_monotoneOn_left.derivWithin_nonneg :
          0 ≤ derivWithin d (Icc 0 (1/2)) x)
        rw [(hda x).hasDerivAt.hasDerivWithinAt.derivWithin
          (uniqueDiffOn_Icc (by norm_num : (0:ℝ)<1/2) x hx)] at hv
        exact abs_of_nonneg hv
      _ = _ := by
        rw [intervalIntegral.integral_deriv_eq_sub
          (fun x _ => hda x) (ht.continuous.intervalIntegrable _ _)]
        change deriv Real.smoothTransition (1/2) - deriv Real.smoothTransition 0 = _
        rw [derivative_half,derivative_zero,sub_zero]
  have hright : (∫ x : ℝ in (1/2:ℝ)..1, |deriv d x|) = 2 := by
    calc
      _ = ∫ x : ℝ in (1/2:ℝ)..1, -deriv d x := by
        apply intervalIntegral.integral_congr
        rw [uIcc_of_le (by norm_num : (1/2:ℝ) ≤ 1)]
        intro x hx
        have hv := (derivative_antitoneOn_right.derivWithin_nonpos :
          derivWithin d (Icc (1/2) 1) x ≤ 0)
        rw [(hda x).hasDerivAt.hasDerivWithinAt.derivWithin
          (uniqueDiffOn_Icc (by norm_num : (1/2:ℝ)<1) x hx)] at hv
        exact abs_of_nonpos hv
      _ = _ := by
        rw [intervalIntegral.integral_neg, intervalIntegral.integral_deriv_eq_sub
          (fun x _ => hda x) (ht.continuous.intervalIntegrable _ _)]
        change -(deriv Real.smoothTransition 1 - deriv Real.smoothTransition (1/2)) = _
        norm_num [derivative_half,derivative_one]
  calc
    _ = (∫ x : ℝ in (0:ℝ)..(1/2), |deriv d x|) +
      (∫ x : ℝ in (1/2:ℝ)..1, |deriv d x|) :=
        (intervalIntegral.integral_add_adjacent_intervals
          (ht.continuous.abs.intervalIntegrable _ _) (ht.continuous.abs.intervalIntegrable _ _)).symm
    _ = _ := by rw [hleft,hright]; norm_num



/-- Combine bounds on a Fourier transform and its first two frequency
moments into a single integrable majorant. -/
theorem smoothed_frequency_majorant {t w : ℝ} (hw : 0 ≤ w)
    (h0 : w ≤ 5/12) (h1 : |t| * w ≤ 9/5) (h2 : |t|^2*w ≤ 55) :
    w ≤ 65/(100+t^2) := by
  let y := |t|
  have hy : 0 ≤ y := abs_nonneg t
  rw [← sq_abs t]
  change w ≤ 65/(100+y^2)
  apply (le_div_iff₀ (by positivity)).mpr
  by_cases hy5 : y ≤ 5
  · have hq := pow_le_pow_left₀ hy hy5 2
    calc
      _ ≤ w*125 := mul_le_mul_of_nonneg_left (by linarith only [hq]) hw
      _ ≤ _ := by linarith only [h0]
  by_cases hy32 : y ≤ 32
  · have hprod := mul_nonneg (show 0 ≤ y-5 by linarith) (show 0 ≤ 32-y by linarith)
    have hb : 100+y^2 ≤ 36*y := by nlinarith only [hprod,hy32]
    calc
      _ ≤ w*(36*y) := mul_le_mul_of_nonneg_left hb hw
      _ ≤ _ := by
        change y*w ≤ 9/5 at h1
        linarith only [h1]
  · have hq := pow_le_pow_left₀ (by norm_num : 0 ≤ (32:ℝ)) (le_of_not_ge hy32) 2
    have hb : 100+y^2 ≤ (13/11)*y^2 := by nlinarith only [hq]
    calc
      _ ≤ w*((13/11)*y^2) := mul_le_mul_of_nonneg_left hb hw
      _ ≤ _ := by
        change y^2*w ≤ 55 at h2
        linarith only [h2]



end
end SmoothTransitionShape

/- Local version of the Hadamard zero moment in
   AlpogeRouteRatiosSqrtAnchoredHadamardZeroIdentity and its imported bridge.
   The source uses the linnik-69-slab proof by JiangZhexin, with the Hadamard
   library by Nicholas Bulka (Apache-2.0). Here nonvanishing is used only for
   the particular primitive character and its inverse. -/
namespace OddResponseMoment

noncomputable section
open Complex Filter Set DirichletCharacter
open GBLinnikMajorAnalyticCompletedZeros GBLinnikMajorAnalyticCompletedZeros.Primitive
open GBLinnikMajorAnalyticHadamardInputs GBLinnikMajorAnalyticHadamardOrder
open GBLinnikMajorAnalyticCompletionOrder
open GBLinnikMajorAnalyticGlobalRow GBLinnikMajorAnalyticCanonicalProduct
open GBLinnikMajorAnalyticActualRow GBLinnikWeilRightDecomp
open Conjectures.Goldbach.AlcSmoothedPrimeSeries
open Hadamard Hadamard.OrderOne
open scoped Topology ComplexConjugate

variable {q : ℕ} [NeZero q] {χ : DirichletCharacter ℂ q}

def Right (χ : DirichletCharacter ℂ q) : Prop :=
  ∀ s : ℂ, 1/2 < s.re → χ.LFunction s ≠ 0

private theorem completed_right (hr : Right χ) {s : ℂ} (hs : 1/2 < s.re) :
    χ.completedLFunction s ≠ 0 := by
  intro hz
  have hs0 : s ≠ 0 := by rintro rfl; norm_num at hs
  apply hr s hs
  rw [χ.LFunction_eq_completed_div_gammaFactor s (Or.inl hs0),hz,zero_div]

theorem zero_on_line (hprim : χ.IsPrimitive) (hr : Right χ) (hri : Right χ⁻¹)
    {s : ℂ} (h : completion χ s = 0) : s.re = 1/2 := by
  have hc : χ.completedLFunction s = 0 :=
    (mul_eq_zero.mp h).resolve_left (factor_nonzero s)
  rcases lt_trichotomy s.re (1/2) with hl | he | hu
  · exfalso
    have hR : 1/2 < (1-s).re := by simp [Complex.sub_re]; linarith
    have hf := hprim.completedLFunction_one_sub (1-s)
    rw [sub_sub_cancel,hc,eq_comm] at hf
    have hQ : (q:ℂ)^(1-s-1/2) ≠ 0 :=
      cpow_ne_zero_iff.mpr (Or.inl (by exact_mod_cast (NeZero.ne q)))
    exact completed_right hri hR
      ((mul_eq_zero.mp hf).resolve_left (mul_ne_zero hQ (rootNumber_ne_zero hprim)))
  · exact he
  · exact (completed_right hr hu hc).elim

theorem completion_zero_iff_critical (hprim : χ.IsPrimitive)
    (hr : Right χ) (hri : Right χ⁻¹) (s : ℂ) :
    completion χ s = 0 ↔ 0 < s.re ∧ s.re < 1 ∧ χ.LFunction s = 0 := by
  constructor
  · intro hz
    have hre := zero_on_line hprim hr hri hz
    have hzC : χ.completedLFunction s = 0 := (mul_eq_zero.mp hz).resolve_left (factor_nonzero s)
    have hs0 : s ≠ 0 := by rintro rfl; norm_num at hre
    refine ⟨by linarith,by linarith,?_⟩
    rw [χ.LFunction_eq_completed_div_gammaFactor s (Or.inl hs0),hzC,zero_div]
  · rintro ⟨hs,_,hzL⟩
    have hs0 : s ≠ 0 := by rintro rfl; norm_num at hs
    rw [χ.LFunction_eq_completed_div_gammaFactor s (Or.inl hs0),div_eq_zero_iff] at hzL
    exact mul_eq_zero.mpr (Or.inr (hzL.resolve_right (Primitive.gamma_nonzero χ hs)))

private theorem canonical_local (hχ : χ ≠ 1) (hp : χ.IsPrimitive)
    (hzero : completion χ 0 ≠ 0) :
    canonicalLogDeriv (completion χ) (fun s : zeros χ => s.val) (mult χ) := by
  have hf := completion_differentiable χ hχ
  have hA : AnalyticOnNhd ℂ (completion χ) univ := hf.differentiableOn.analyticOnNhd isOpen_univ
  have hCo : {z : ℂ | completion χ z = 0}ᶜ ∈ codiscrete ℂ :=
    hA.preimage_zero_mem_codiscrete hzero
  have hD := (compl_mem_codiscrete_iff.mp hCo).2
  have hC := (HereditarilyLindelofSpace.isLindelof {z : ℂ | completion χ z = 0}).countable_of_isDiscrete hD
  letI : Countable (zeros χ) := hC.to_subtype
  have hpos (z : zeros χ) : 0 < mult χ z := by
    have hA' (s : ℂ) := hf.analyticAt s
    have hOrd : analyticOrderAt (completion χ) z.val ≠ 0 :=
      (hA' _).analyticOrderAt_ne_zero.mpr z.property
    have hFin : analyticOrderAt (completion χ) z.val ≠ ⊤ := by
      intro he
      have hh := (AnalyticOnNhd.analyticOrderAt_eq_top_iff_eq_zero z.val hA').mp he
      exact hzero (congrFun hh 0)
    unfold mult analyticOrderNatAt
    exact Nat.pos_of_ne_zero (fun he => (ENat.toNat_eq_zero.mp he).elim hOrd hFin)
  let Z : ZeroSetMultiplicity (completion χ) :=
    { Zero := zeros χ
      z := Subtype.val
      isZero := fun z => z.property
      mult := mult χ
      mult_pos := hpos }
  letI : Countable Z.Zero := inferInstanceAs (Countable (zeros χ))
  have hfin := completion_hasFiniteOrder χ hχ hp
  have ho := completion_order_le_one χ hχ hp
  have hZ (s : ℂ) : completion χ s = 0 ↔ ∃ z : Z.Zero, s = Z.z z := by
    constructor
    · intro h
      exact ⟨⟨s,h⟩,rfl⟩
    · rintro ⟨z,rfl⟩
      exact Z.isZero z
  have hinj : Function.Injective Z.z := fun x y h => Subtype.ext h
  have hNZ (z : Z.Zero) : Z.z z ≠ 0 := fun he => hzero (he ▸ Z.isZero z)
  have hmult (z : Z.Zero) : analyticOrderNatAt (completion χ) (Z.z z) = Z.mult z := rfl
  have hS := Hadamard.General.summable_mult_div_norm_pow_of_order_le
    hf hfin (by norm_num : (0:ℝ) ≤ 1) ho Z hZ hinj hNZ hmult
  have hS' : Summable (fun z : zeros χ => (mult χ z:ℝ)/‖z.val‖^2) := by
    norm_num at hS
    exact hS
  obtain ⟨g,hg,hEq⟩ := Hadamard.General.hadamard_factorization_general
    _ hf hfin (by norm_num : (0:ℝ) ≤ 1) ho Z hZ hinj hNZ hmult
  have hg₁ : g.natDegree ≤ 1 := by norm_num at hg; exact hg
  obtain ⟨A,B,hgAB⟩ := Polynomial.exists_eq_X_add_C_of_natDegree_le_one hg₁
  refine canonical_from_product _ (fun s : zeros χ => s.val) (mult χ)
    (fun s hs z he => hs (he.symm ▸ z.property)) hNZ hS' A B ?_
  intro s
  have he := hEq s
  norm_num only [Nat.floor_one] at he
  change completion χ s = Complex.exp (g.eval s) *
    (∏' j : (Σ i : zeros χ, Fin (mult χ i)), weierstrass_E 1 (s/j.1.val)) at he
  rw [hgAB] at he
  simpa using he

private theorem row_at_real (hχ : χ ≠ 1) (hp : χ.IsPrimitive)
    (hr : Right χ) (hri : Right χ⁻¹) :
    HasSum (fun z : zeros χ => (mult χ z:ℝ) * (10/(100+z.val.im^2)))
      (logDeriv (completion χ) (21/2)).re := by
  have hZ (s : zeros χ) : s.val.re = 1/2 := zero_on_line hp hr hri s.property
  have h0 : completion χ 0 ≠ 0 := by
    intro he
    have := zero_on_line hp hr hri he
    norm_num at this
  have hFE (s : ℂ) : completion χ (1-s) = χ.rootNumber*conj (completion χ (conj s)) := by
    rw [completion_fe χ hp, completion_conj_inv χ hχ]
  have hR (t : ℝ) : completion χ (point (21/2) t) ≠ 0 :=
    mul_ne_zero (factor_nonzero _) (completed_right hr (by norm_num [point,Complex.mul_re]))
  have h := (global_row _ (completion_differentiable χ hχ) (fun s : zeros χ => s.val)
    (mult χ) hZ (rootNumber_ne_zero hp) hFE (canonical_local hχ hp h0) (21/2) hR 0).div_const 2
  convert h using 1
  · funext z
    norm_num [lorentz]
    ring
  · norm_num [point]

/-- The weighted zero count uses only nonvanishing for the character and its inverse. -/
theorem weighted_zero_count (hχ : χ ≠ 1) (hp : χ.IsPrimitive)
    (hr : Right χ) (hri : Right χ⁻¹) :
    let f : zeros χ → ℝ := fun z => (mult χ z:ℝ) * (10/(100+z.val.im^2))
    Summable f ∧ (∑' z, f z) ≤ Real.log q/2+2 := by
  classical
  intro f
  have hsum := row_at_real hχ hp hr hri
  refine ⟨hsum.summable,?_⟩
  change (∑' z : zeros χ, (mult χ z:ℝ) * (10/(100+z.val.im^2))) ≤ _
  rw [hsum.tsum_eq]
  let s : ℂ := (21/2)
  let a : ℝ := if χ.Even then 0 else 1
  have ha0 : 0 ≤ a := by dsimp [a]; split_ifs <;> norm_num
  have ha1 : a ≤ 1 := by dsimp [a]; split_ifs <;> norm_num
  have harg : (s+(a:ℂ))/2 = (((21/2+a)/2:ℝ):ℂ) := by push_cast; simp [s]
  have hdec : logDeriv (completion χ) s = Complex.log (q:ℂ)/2 +
      (-Complex.log (Real.pi:ℂ)+Complex.digamma ((s+(a:ℂ))/2))/2 + logDeriv χ.LFunction s := by
    have hz : 0 < s.re := by norm_num [s]
    rw [log_deriv_normalized_nonzero χ hχ hz (completed_right hr (by norm_num [s])),
      logDeriv_gammaFactor_eq_digamma (GBLinnikWeilRightDecomp.gamma_nonzero χ hz)]
    congr 2
    dsimp [a]
    split_ifs <;> simp
  have hL := re_logDeriv_LFunction_le_U (t := 0) χ (by norm_num : (1:ℝ) < 21/2)
  norm_num only [Complex.ofReal_div,Complex.ofReal_ofNat,Complex.ofReal_zero,zero_mul,add_zero] at hL
  have he : (2:ℝ) ≤ Real.exp 1 := by
    have h := Real.add_one_le_exp (1:ℝ)
    norm_num at h ⊢
    exact h
  have hL' : (logDeriv χ.LFunction s).re ≤ (11/10:ℝ) := by
    change (deriv χ.LFunction s / χ.LFunction s).re ≤ _
    apply hL.trans
    have ht : 2*((21/2:ℝ)-1)/(Real.exp 1*(21/2)) ≤ 2*((21/2:ℝ)-1)/(2*(21/2)) := by
      apply div_le_div_of_nonneg_left (by norm_num) (by norm_num)
      nlinarith only [he]
    linarith only [ht]
  have hG := digamma_shift_bound (t := 0) (by norm_num : (1:ℝ) < 21/2) ha0 ha1
  norm_num only [zero_div,Complex.ofReal_zero,zero_mul,add_zero,abs_zero,Real.log_one] at hG
  have hG' : (Complex.digamma ((s+(a:ℂ))/2)).re - Real.log Real.pi ≤ (6/5:ℝ) := by
    rw [harg,Complex.digamma_def,logDeriv_apply]
    apply hG.trans
    have hz : 0 < ((21/2:ℝ)+1)/(2*Real.pi) := by positivity
    have hl := Real.log_le_sub_one_of_pos hz
    have hq : ((21/2:ℝ)+1)/(2*Real.pi) ≤ ((21/2:ℝ)+1)/6 := by
      apply div_le_div_of_nonneg_left (by norm_num) (by norm_num)
      linarith [Real.pi_gt_three]
    linarith only [hl,hq]
  change (logDeriv (completion χ) s).re ≤ _
  rw [hdec]
  have hqpos : (0:ℝ) < q := by exact_mod_cast (Nat.pos_of_ne_zero (NeZero.ne q))
  have hreal (x : ℝ) (hx : 0 < x) : (Complex.log (x:ℂ)).re = Real.log x := by
    simp [Complex.log_re,abs_of_pos hx]
  simp only [Complex.add_re,Complex.div_ofNat_re,Complex.neg_re]
  rw [← Complex.ofReal_natCast,hreal _ hqpos,hreal _ Real.pi_pos]
  linarith only [hL',hG']


end
end OddResponseMoment

namespace OddResponseWindow
open Set Filter MeasureTheory Complex
open scoped Topology ContDiff
open SmoothTransitionShape

noncomputable section

def left (u : ℝ) := 16*(u-(3/8:ℝ))
def right (u : ℝ) := 16*((5/8:ℝ)-u)
def window (u : ℝ) := Real.smoothTransition (left u) * Real.smoothTransition (right u)

theorem window_nonneg (u : ℝ) : 0 ≤ window u :=
  mul_nonneg (Real.smoothTransition.nonneg _) (Real.smoothTransition.nonneg _)

theorem window_le_one (u : ℝ) : window u ≤ 1 := by
  unfold window
  simpa using mul_le_mul (Real.smoothTransition.le_one (left u))
    (Real.smoothTransition.le_one (right u)) (Real.smoothTransition.nonneg _) zero_le_one

theorem window_eq_zero_left {u : ℝ} (hu : u ≤ (3/8:ℝ)) : window u = 0 := by
  unfold window left
  rw [Real.smoothTransition.zero_of_nonpos (by linarith),zero_mul]

theorem window_eq_zero_right {u : ℝ} (hu : (5/8:ℝ) ≤ u) : window u = 0 := by
  have h : right u ≤ 0 := by unfold right; linarith
  simp [window,Real.smoothTransition.zero_of_nonpos h]

private lemma window_eq_add (u : ℝ) : window u = Real.smoothTransition (left u)+Real.smoothTransition (right u)-1 := by
  by_cases hu : u ≤ (1/2:ℝ)
  · have hr : 1 ≤ right u := by unfold right; linarith
    simp [window,Real.smoothTransition.one_of_one_le hr]
  · have hl : 1 ≤ left u := by unfold left; linarith
    simp [window,Real.smoothTransition.one_of_one_le hl]

theorem window_smooth : ContDiff ℝ ∞ window :=
  (Real.smoothTransition.contDiff.comp (by unfold left; fun_prop)).mul
    (Real.smoothTransition.contDiff.comp (by unfold right; fun_prop))

private lemma affine_left (u : ℝ) : HasDerivAt left 16 u := by
  convert ((hasDerivAt_id u).sub_const (3/8:ℝ)).const_mul 16 using 1 <;> first | rfl | norm_num

private lemma affine_right (u : ℝ) : HasDerivAt right (-16) u := by
  convert ((hasDerivAt_const u (5/8:ℝ)).sub (hasDerivAt_id u)).const_mul 16 using 1 <;> first | rfl | norm_num

private lemma window_deriv (u : ℝ) :
    deriv window u = 16*(deriv Real.smoothTransition (left u) - deriv Real.smoothTransition (right u)) := by
  have hs : ContDiff ℝ ∞ Real.smoothTransition := Real.smoothTransition.contDiff
  have hf : Differentiable ℝ Real.smoothTransition := hs.differentiable (by simp)
  have h₁ : HasDerivAt (fun x => Real.smoothTransition (left x)) (deriv Real.smoothTransition (left u)*16) u :=
    (hf (left u)).hasDerivAt.comp u (affine_left u)
  have h₂ : HasDerivAt (fun x => Real.smoothTransition (right x)) (deriv Real.smoothTransition (right u)*(-16)) u :=
    (hf (right u)).hasDerivAt.comp u (affine_right u)
  rw [show window = fun u => Real.smoothTransition (left u)+Real.smoothTransition (right u)-1 from funext window_eq_add]
  exact ((h₁.add h₂).sub_const 1).deriv.trans (by ring)

private lemma window_second (u : ℝ) :
    deriv (deriv window) u = 256*(deriv (deriv Real.smoothTransition) (left u) + deriv (deriv Real.smoothTransition) (right u)) := by
  have hs : ContDiff ℝ ∞ Real.smoothTransition := Real.smoothTransition.contDiff
  have hd : Differentiable ℝ (deriv Real.smoothTransition) :=
    (contDiff_infty_iff_deriv.mp hs).2.differentiable (by simp)
  have h₁ : HasDerivAt (fun x => deriv Real.smoothTransition (left x)) (deriv (deriv Real.smoothTransition) (left u)*16) u :=
    (hd (left u)).hasDerivAt.comp u (affine_left u)
  have h₂ : HasDerivAt (fun x => deriv Real.smoothTransition (right x)) (deriv (deriv Real.smoothTransition) (right u)*(-16)) u :=
    (hd (right u)).hasDerivAt.comp u (affine_right u)
  rw [show deriv window = fun u => 16*(deriv Real.smoothTransition (left u) - deriv Real.smoothTransition (right u)) from funext window_deriv]
  exact ((h₁.sub h₂).const_mul 16).deriv.trans (by ring)

private lemma derivative_zero_compl {x : ℝ} (hx : x ∉ Icc (0:ℝ) 1) : deriv Real.smoothTransition x = 0 := by
  rcases not_and_or.mp (show ¬ (0 ≤ x ∧ x ≤ 1) from hx) with h | h
  · have he : Real.smoothTransition =ᶠ[𝓝 x] (fun _ => (0:ℝ)) := by
      filter_upwards [Iio_mem_nhds (not_le.mp h)] with y hy
      exact Real.smoothTransition.zero_of_nonpos hy.le
    simp [he.deriv_eq]
  · have he : Real.smoothTransition =ᶠ[𝓝 x] (fun _ => (1:ℝ)) := by
      filter_upwards [Ioi_mem_nhds (not_le.mp h)] with y hy
      exact Real.smoothTransition.one_of_one_le hy.le
    simp [he.deriv_eq]

private lemma second_zero_compl {x : ℝ} (hx : x ∉ Icc (0:ℝ) 1) :
    deriv (deriv Real.smoothTransition) x = 0 := by
  have he : deriv Real.smoothTransition =ᶠ[𝓝 x] (fun _ => (0:ℝ)) := by
    filter_upwards [isClosed_Icc.isOpen_compl.mem_nhds hx] with y hy
    exact derivative_zero_compl hy
  simp [he.deriv_eq]

private lemma integrable_left {f : ℝ → ℝ} (hf : Continuous f)
    (hz : ∀ x, x ∉ Icc (0:ℝ) 1 → f x=0) :
    Integrable (fun x => |f (left x)|) := by
  apply (hf.comp (by unfold left; fun_prop)).abs.integrable_of_hasCompactSupport
  refine (isCompact_Icc (a := (3/8:ℝ)) (b := 7/16)).of_isClosed_subset isClosed_closure
    (closure_minimal ?_ isClosed_Icc)
  intro x hx
  have hh : left x ∈ Icc (0:ℝ) 1 := by
    by_contra! hn
    exact (Function.mem_support.mp hx) (by simp [hz _ hn])
  exact ⟨by unfold left at hh; linarith [hh.1],by unfold left at hh; linarith [hh.2]⟩

private lemma integrable_right {f : ℝ → ℝ} (hf : Continuous f)
    (hz : ∀ x, x ∉ Icc (0:ℝ) 1 → f x=0) :
    Integrable (fun x => |f (right x)|) := by
  apply (hf.comp (by unfold right; fun_prop)).abs.integrable_of_hasCompactSupport
  refine (isCompact_Icc (a := (9/16:ℝ)) (b := (5/8:ℝ))).of_isClosed_subset isClosed_closure
    (closure_minimal ?_ isClosed_Icc)
  intro x hx
  have hh : right x ∈ Icc (0:ℝ) 1 := by
    by_contra! hn
    exact (Function.mem_support.mp hx) (by simp [hz _ hn])
  exact ⟨by unfold right at hh; linarith [hh.2],by unfold right at hh; linarith [hh.1]⟩

private lemma left_integral {f : ℝ → ℝ} (hz : ∀ x, x ∉ Icc (0:ℝ) 1 → f x=0) :
    (∫ x : ℝ, |f (left x)|) = (1/16)*(∫ x : ℝ in (0:ℝ)..1, |f x|) := by
  have hEq : (∫ x in Icc (3/8:ℝ) (7/16), |f (left x)|) = (∫ x, |f (left x)|) := by
    apply setIntegral_eq_integral_of_forall_compl_eq_zero
    intro x hx
    have hn : left x ∉ Icc (0:ℝ) 1 := fun h => hx
      ⟨by unfold left at h; linarith [h.1],by unfold left at h; linarith [h.2]⟩
    simp [hz _ hn]
  rw [← hEq,integral_Icc_eq_integral_Ioc,← intervalIntegral.integral_of_le (by norm_num : (3/8:ℝ) ≤ 7/16)]
  change (∫ x : ℝ in (3/8:ℝ)..(7/16), (fun x => |f (16*x)|) (x-(3/8:ℝ))) = _
  rw [intervalIntegral.integral_comp_sub_right (fun x : ℝ => |f (16*x)|) (3/8:ℝ),
    intervalIntegral.integral_comp_mul_left (fun x : ℝ => |f x|) (by norm_num : (16:ℝ) ≠ 0)]
  norm_num

private lemma right_integral {f : ℝ → ℝ} (hz : ∀ x, x ∉ Icc (0:ℝ) 1 → f x=0) :
    (∫ x : ℝ, |f (right x)|) = (1/16)*(∫ x : ℝ in (0:ℝ)..1, |f x|) := by
  have hEq : (∫ x in Icc (9/16) (5/8:ℝ), |f (right x)|) = (∫ x, |f (right x)|) := by
    apply setIntegral_eq_integral_of_forall_compl_eq_zero
    intro x hx
    have hn : right x ∉ Icc (0:ℝ) 1 := fun h => hx
      ⟨by unfold right at h; linarith [h.2],by unfold right at h; linarith [h.1]⟩
    simp [hz _ hn]
  rw [← hEq,integral_Icc_eq_integral_Ioc,← intervalIntegral.integral_of_le (by norm_num : (9/16:ℝ) ≤ (5/8:ℝ))]
  change (∫ x : ℝ in (9/16:ℝ)..(5/8:ℝ), (fun x => |f (16*x)|) ((5/8:ℝ)-x)) = _
  rw [intervalIntegral.integral_comp_sub_left (fun x : ℝ => |f (16*x)|) (5/8:ℝ),
    intervalIntegral.integral_comp_mul_left (fun x : ℝ => |f x|) (by norm_num : (16:ℝ) ≠ 0)]
  norm_num

private theorem window_support : tsupport window ⊆ Icc (3/8:ℝ) (5/8:ℝ) := by
  apply closure_minimal _ isClosed_Icc
  intro u hu
  constructor
  · exact le_of_not_gt fun h => (Function.mem_support.mp hu) (window_eq_zero_left h.le)
  · exact le_of_not_gt fun h => (Function.mem_support.mp hu) (window_eq_zero_right h.le)

private lemma first_support : tsupport (deriv window) ⊆ Icc (3/8:ℝ) (5/8:ℝ) :=
  tsupport_deriv_subset.trans window_support

private lemma second_support : tsupport (deriv (deriv window)) ⊆ Icc (3/8:ℝ) (5/8:ℝ) :=
  tsupport_deriv_subset.trans first_support

private def P₁ (u : ℝ) := Real.sqrt u * |deriv window u|
private def P₂ (u : ℝ) := u * Real.sqrt u * |deriv (deriv window) u|

private lemma P₁_cont : Continuous P₁ := by
  unfold P₁
  exact Real.continuous_sqrt.mul ((contDiff_infty_iff_deriv.mp window_smooth).2.continuous.abs)

private lemma P₂_cont : Continuous P₂ := by
  unfold P₂
  exact (continuous_id.mul Real.continuous_sqrt).mul
    ((contDiff_infty_iff_deriv.mp (contDiff_infty_iff_deriv.mp window_smooth).2).2.continuous.abs)

private lemma P₁_zero (u : ℝ) (hu : u ∉ Icc (3/8:ℝ) (5/8:ℝ)) : P₁ u = 0 := by
  have hz : u ∉ tsupport (deriv window) := fun h => hu (first_support h)
  have h : deriv window u = 0 := by
    by_contra! hn
    exact hz (subset_closure (Function.mem_support.mpr hn))
  simp [P₁,h]

private lemma P₂_zero (u : ℝ) (hu : u ∉ Icc (3/8:ℝ) (5/8:ℝ)) : P₂ u = 0 := by
  have hz : u ∉ tsupport (deriv (deriv window)) := fun h => hu (second_support h)
  have h : deriv (deriv window) u = 0 := by
    by_contra! hn
    exact hz (subset_closure (Function.mem_support.mpr hn))
  simp [P₂,h]

private lemma P₁_int : Integrable P₁ := by
  apply P₁_cont.integrable_of_hasCompactSupport
  exact (isCompact_Icc (a:=(3/8:ℝ)) (b:=(5/8:ℝ))).of_isClosed_subset isClosed_closure
    (closure_minimal (fun u hu => by_contra fun h => (Function.mem_support.mp hu) (P₁_zero _ h))
      isClosed_Icc)

private lemma P₂_int : Integrable P₂ := by
  apply P₂_cont.integrable_of_hasCompactSupport
  exact (isCompact_Icc (a:=(3/8:ℝ)) (b:=(5/8:ℝ))).of_isClosed_subset isClosed_closure
    (closure_minimal (fun u hu => by_contra fun h => (Function.mem_support.mp hu) (P₂_zero _ h))
      isClosed_Icc)

private lemma P₁_integral : (∫ u : ℝ, P₁ u) ≤ 8/5 := by
  let d := deriv Real.smoothTransition
  have hs : ContDiff ℝ ∞ Real.smoothTransition := Real.smoothTransition.contDiff
  have hd : Continuous d := (contDiff_infty_iff_deriv.mp hs).2.continuous
  have hz : ∀ u, u ∉ Icc (0:ℝ) 1 → d u = 0 := fun _ h => derivative_zero_compl h
  have hL := integrable_left hd hz
  have hR := integrable_right hd hz
  calc
    _ ≤ ∫ u : ℝ, (64/5:ℝ)*(|d (left u)|+|d (right u)|) := by
      apply integral_mono P₁_int ((hL.add hR).const_mul _)
      intro u
      change P₁ u ≤ (64/5:ℝ)*(|d (left u)|+|d (right u)|)
      by_cases hu : u ∈ Icc (3/8:ℝ) (5/8:ℝ)
      · have huR := (mem_Icc.mp hu).2
        have hS : Real.sqrt u ≤ 4/5 := Real.sqrt_le_iff.mpr ⟨by norm_num, huR.trans (by norm_num)⟩
        unfold P₁
        rw [window_deriv,abs_mul,abs_of_nonneg (by norm_num : (0:ℝ) ≤ 16)]
        calc
          _ ≤ (4/5:ℝ) * (16*(|d (left u)|+|d (right u)|)) := by
            exact mul_le_mul hS (mul_le_mul_of_nonneg_left (abs_sub _ _) (by norm_num))
              (by positivity) (by norm_num)
          _ = _ := by ring
      · rw [P₁_zero _ hu]
        positivity
    _ = _ := by
      rw [integral_const_mul,integral_add hL hR,left_integral hz,right_integral hz]
      change (64/5:ℝ)*((1/16)*(∫ t : ℝ in (0:ℝ)..1, |deriv Real.smoothTransition t|)
        +(1/16)*(∫ t : ℝ in (0:ℝ)..1, |deriv Real.smoothTransition t|)) = _
      rw [derivative_absolute_integral]
      norm_num

private lemma P₂_integral : (∫ u : ℝ, P₂ u) ≤ 51 := by
  let d := deriv (deriv Real.smoothTransition)
  have hs : ContDiff ℝ ∞ Real.smoothTransition := Real.smoothTransition.contDiff
  have hd : Continuous d :=
    (contDiff_infty_iff_deriv.mp (contDiff_infty_iff_deriv.mp hs).2).2.continuous
  have hz : ∀ u, u ∉ Icc (0:ℝ) 1 → d u = 0 := fun _ h => second_zero_compl h
  have hL := integrable_left hd hz
  have hR := integrable_right hd hz
  calc
    _ ≤ ∫ u : ℝ, 256*((7/24:ℝ)*|d (left u)|+(1/2:ℝ)*|d (right u)|) := by
      apply integral_mono P₂_int (((hL.const_mul _).add (hR.const_mul _)).const_mul _)
      intro u
      change P₂ u ≤ 256*((7/24:ℝ)*|d (left u)|+(1/2:ℝ)*|d (right u)|)
      by_cases hu : u ∈ Icc (3/8:ℝ) (5/8:ℝ)
      · have hu0 := (show 0 ≤ (3/8:ℝ) by norm_num).trans (mem_Icc.mp hu).1
        have huR := (mem_Icc.mp hu).2
        have hLterm : u*Real.sqrt u*|d (left u)| ≤ (7/24:ℝ)*|d (left u)| := by
          by_cases hl : left u ∈ Icc (0:ℝ) 1
          · have hU : u ≤ 7/16 := by have h := (mem_Icc.mp hl).2; unfold left at h; linarith
            have hS : Real.sqrt u ≤ 2/3 := Real.sqrt_le_iff.mpr
              ⟨by norm_num, hU.trans (by norm_num)⟩
            apply mul_le_mul_of_nonneg_right _ (abs_nonneg _)
            calc
              _ ≤ (7/16:ℝ)*(2/3) := mul_le_mul hU hS (Real.sqrt_nonneg _) (by norm_num)
              _ = _ := by norm_num
          · simp [hz _ hl]
        have hRterm : u*Real.sqrt u*|d (right u)| ≤ (1/2:ℝ)*|d (right u)| := by
          have hS : Real.sqrt u ≤ 4/5 := Real.sqrt_le_iff.mpr
            ⟨by norm_num,huR.trans (by norm_num)⟩
          apply mul_le_mul_of_nonneg_right _ (abs_nonneg _)
          calc
            _ ≤ (5/8:ℝ)*(4/5) := mul_le_mul huR hS (Real.sqrt_nonneg _) (by norm_num)
            _ = _ := by norm_num
        unfold P₂
        rw [window_second,abs_mul,abs_of_nonneg (by norm_num : (0:ℝ) ≤ 256)]
        calc
          _ ≤ u*Real.sqrt u*(256*(|d (left u)|+|d (right u)|)) := by
            exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (abs_add_le _ _) (by norm_num))
              (mul_nonneg hu0 (Real.sqrt_nonneg _))
          _ = 256*(u*Real.sqrt u*|d (left u)| + u*Real.sqrt u*|d (right u)|) := by ring
          _ ≤ _ := mul_le_mul_of_nonneg_left (add_le_add hLterm hRterm) (by norm_num)
      · rw [P₂_zero _ hu]
        positivity
    _ ≤ _ := by
      rw [integral_const_mul,integral_add (hL.const_mul _) (hR.const_mul _),
        integral_const_mul,integral_const_mul,left_integral hz,right_integral hz]
      change 256*((7/24:ℝ)*((1/16)*(∫ t : ℝ in (0:ℝ)..1, |deriv (deriv Real.smoothTransition) t|))
        +(1/2:ℝ)*((1/16)*(∫ t : ℝ in (0:ℝ)..1, |deriv (deriv Real.smoothTransition) t|))) ≤ _
      rw [second_derivative_absolute_integral]
      norm_num



def g (t : ℝ) := Real.exp (t/2) * window (Real.exp t)

private theorem g_smooth : ContDiff ℝ ∞ g := by
  unfold g
  exact (Real.contDiff_exp.comp (by fun_prop)).mul (window_smooth.comp Real.contDiff_exp)

private theorem in_log_interval {t : ℝ} (ht : Real.exp t ∈ Icc (3/8:ℝ) (5/8:ℝ)) :
    t ∈ Icc (Real.log (3/8:ℝ)) (Real.log (5/8:ℝ)) := by
  constructor
  · have h := Real.log_le_log (by norm_num : (0:ℝ)<(3/8:ℝ)) ht.1
    rwa [Real.log_exp] at h
  · have h := Real.log_le_log (Real.exp_pos t) ht.2
    rwa [Real.log_exp] at h

private theorem g_support : tsupport g ⊆ Icc (Real.log (3/8:ℝ)) (Real.log (5/8:ℝ)) := by
  apply closure_minimal _ isClosed_Icc
  intro t ht
  apply in_log_interval
  apply window_support
  apply subset_closure
  exact Function.mem_support.mpr (fun he => (Function.mem_support.mp ht) (by simp [g,he]))

private theorem g_compact : HasCompactSupport g :=
  isCompact_Icc.of_isClosed_subset isClosed_closure g_support

private theorem g_deriv (t : ℝ) :
    deriv g t = g t/2 + Real.exp (t/2)*Real.exp t*deriv window (Real.exp t) := by
  have hw : HasDerivAt (fun y => window (Real.exp y))
      (deriv window (Real.exp t)*Real.exp t) t :=
    ((window_smooth.differentiable (by simp)) (Real.exp t)).hasDerivAt.comp t (Real.hasDerivAt_exp t)
  have hE : HasDerivAt (fun y : ℝ => Real.exp (y/2)) (Real.exp (t/2)*(1/2)) t := by
    have h : HasDerivAt (fun y : ℝ => y/2) (1/2) t :=
      (hasDerivAt_id t).div_const 2
    exact h.exp
  exact (hE.mul hw).deriv.trans (by unfold g; ring)

private theorem g_second (t : ℝ) :
    deriv (deriv g) t = g t/4 + 2*(Real.exp (t/2)*Real.exp t*deriv window (Real.exp t)) +
      Real.exp (t/2)*(Real.exp t)^2*deriv (deriv window) (Real.exp t) := by
  have hw : HasDerivAt (fun y => deriv window (Real.exp y))
      (deriv (deriv window) (Real.exp t)*Real.exp t) t :=
    (((contDiff_infty_iff_deriv.mp window_smooth).2.differentiable (by simp))
      (Real.exp t)).hasDerivAt.comp t (Real.hasDerivAt_exp t)
  have hE : HasDerivAt (fun y : ℝ => Real.exp (y/2)) (Real.exp (t/2)*(1/2)) t := by
    have h : HasDerivAt (fun y : ℝ => y/2) (1/2) t :=
      (hasDerivAt_id t).div_const 2
    exact h.exp
  have h : HasDerivAt g (deriv g t) t := (g_smooth.differentiable (by simp) t).hasDerivAt
  rw [show deriv g = fun y => g y/2+Real.exp (y/2)*Real.exp y*deriv window (Real.exp y)
    from funext g_deriv]
  have hh := (h.div_const 2).add ((hE.mul (Real.hasDerivAt_exp t)).mul hw)
  exact hh.deriv.trans (by rw [g_deriv]; simp only [Pi.mul_apply]; ring)

private theorem log_width : Real.log (5/8:ℝ)-Real.log (3/8:ℝ) ≤ 13/25 := by
  rw [← Real.log_div (by norm_num : (5/8:ℝ) ≠ 0) (by norm_num : (3/8:ℝ) ≠ 0)]
  apply (Real.log_le_iff_le_exp (by positivity)).mpr
  have h := Real.sum_le_exp_of_nonneg (x := (13/25:ℝ)) (by norm_num) 4
  norm_num [Finset.sum_range_succ] at h ⊢
  linarith only [h]

private theorem integral_g : (∫ t : ℝ, |g t|) ≤ 5/12 := by
  have hls : Real.log (3/8:ℝ) ≤ Real.log (5/8:ℝ) := Real.log_le_log (by norm_num) (by norm_num)
  have hEq : (∫ t in Icc (Real.log (3/8:ℝ)) (Real.log (5/8:ℝ)), |g t|) = (∫ t, |g t|) := by
    apply setIntegral_eq_integral_of_forall_compl_eq_zero
    intro t ht
    have he : g t = 0 := by
      by_contra! h
      exact ht (g_support (subset_closure (Function.mem_support.mpr h)))
    simp [he]
  rw [← hEq,integral_Icc_eq_integral_Ioc,← intervalIntegral.integral_of_le hls]
  calc
    _ ≤ ∫ t : ℝ in Real.log (3/8:ℝ)..Real.log (5/8:ℝ), (4/5:ℝ) := by
      apply intervalIntegral.integral_mono_on hls (g_smooth.continuous.abs.intervalIntegrable _ _)
        (continuous_const.intervalIntegrable _ _)
      intro t ht
      have hR : Real.exp t ≤ (5/8:ℝ) := by
        have h := Real.exp_le_exp.mpr ht.2
        simpa [Real.exp_log (show 0 < (5/8:ℝ) by norm_num)] using h
      have hS : Real.sqrt (Real.exp t) ≤ 4/5 := Real.sqrt_le_iff.mpr
        ⟨by norm_num,hR.trans (by norm_num)⟩
      have hGn : 0 ≤ g t := mul_nonneg (Real.exp_nonneg _) (window_nonneg _)
      rw [abs_of_nonneg hGn]
      unfold g
      rw [Real.exp_half]
      simpa using mul_le_mul hS (window_le_one (Real.exp t)) (window_nonneg _) (by norm_num : (0:ℝ) ≤ 4/5)
    _ ≤ _ := by
      rw [intervalIntegral.integral_const]
      simp only [smul_eq_mul]
      have h := log_width
      linarith only [h]

private theorem exp_pull_integral {f : ℝ → ℝ}
    (hf : ∀ u, u ∉ Icc (3/8:ℝ) (5/8:ℝ) → f u = 0) :
    (∫ t : ℝ, Real.exp t * f (Real.exp t)) = ∫ u : ℝ, f u := by
  have h := integral_image_eq_integral_abs_deriv_smul
    (f := Real.exp) (s := univ) MeasurableSet.univ
    (fun _ _ => (Real.hasDerivAt_exp _).hasDerivWithinAt) Real.exp_injective.injOn f
  rw [Set.image_univ,Real.range_exp] at h
  simp only [Measure.restrict_univ, abs_of_pos (Real.exp_pos _),smul_eq_mul] at h
  rw [← h]
  apply setIntegral_eq_integral_of_forall_compl_eq_zero
  intro t ht
  exact hf t (fun h => ht (lt_of_lt_of_le (by norm_num : 0<(3/8:ℝ)) h.1))

private theorem exp_pull_integrable {f : ℝ → ℝ}
    (hf : Continuous f) (hz : ∀ u, u ∉ Icc (3/8:ℝ) (5/8:ℝ) → f u = 0) :
    Integrable (fun t => Real.exp t * f (Real.exp t)) := by
  have hC := Real.continuous_exp.mul (hf.comp Real.continuous_exp)
  apply hC.integrable_of_hasCompactSupport
  apply (isCompact_Icc (a := Real.log (3/8:ℝ)) (b := Real.log (5/8:ℝ))).of_isClosed_subset isClosed_closure
  apply closure_minimal _ isClosed_Icc
  intro t ht
  apply in_log_interval
  by_contra! h
  exact (Function.mem_support.mp ht) (by simp [hz _ h])

private theorem g_first_integral : (∫ t : ℝ, |deriv g t|) ≤ 11/6 := by
  have hg : Integrable g := g_smooth.continuous.integrable_of_hasCompactSupport g_compact
  have gd : Integrable (fun t => |deriv g t|) := ((contDiff_infty_iff_deriv.mp g_smooth).2.continuous.integrable_of_hasCompactSupport
    g_compact.deriv).abs
  have hp := exp_pull_integrable P₁_cont P₁_zero
  calc
    _ ≤ ∫ t : ℝ, (1/2:ℝ)*|g t| + Real.exp t * P₁ (Real.exp t) := by
      apply integral_mono gd ((hg.abs.const_mul _).add hp)
      intro t
      have hh : |Real.exp (t/2)*Real.exp t*deriv window (Real.exp t)| =
          Real.exp t * P₁ (Real.exp t) := by
        rw [abs_mul,abs_mul,abs_of_pos (Real.exp_pos t),Real.exp_half,abs_of_nonneg (Real.sqrt_nonneg (Real.exp t))]
        unfold P₁
        ring
      change |deriv g t| ≤ (1/2:ℝ)*|g t|+Real.exp t*P₁ (Real.exp t)
      rw [g_deriv]
      calc
        _ ≤ |g t/2|+|Real.exp (t/2)*Real.exp t*deriv window (Real.exp t)| := abs_add_le _ _
        _ = _ := by rw [hh,abs_div,abs_of_pos (by norm_num : (0:ℝ)<2)]; ring
    _ ≤ _ := by
      rw [integral_add (hg.abs.const_mul _) hp,integral_const_mul,exp_pull_integral P₁_zero]
      linarith only [integral_g,P₁_integral]

private theorem g_second_integral : (∫ t : ℝ, |deriv (deriv g) t|) ≤ 55 := by
  have hg : Integrable g := g_smooth.continuous.integrable_of_hasCompactSupport g_compact
  have gd₂ := (contDiff_infty_iff_deriv.mp (contDiff_infty_iff_deriv.mp g_smooth).2).2
  have hInt : Integrable (fun t => |deriv (deriv g) t|) :=
    (gd₂.continuous.integrable_of_hasCompactSupport g_compact.deriv.deriv).abs
  have hp₁ := exp_pull_integrable P₁_cont P₁_zero
  have hp₂ := exp_pull_integrable P₂_cont P₂_zero
  calc
    _ ≤ ∫ t : ℝ, ((1/4:ℝ)*|g t| + 2*(Real.exp t*P₁ (Real.exp t))) +
        Real.exp t*P₂ (Real.exp t) := by
      apply integral_mono hInt (((hg.abs.const_mul _).add (hp₁.const_mul _)).add hp₂)
      intro t
      have hh₁ : |2*(Real.exp (t/2)*Real.exp t*deriv window (Real.exp t))| =
          2*(Real.exp t*P₁ (Real.exp t)) := by
        simp only [abs_mul,abs_of_pos (show 0 < (2:ℝ) by norm_num),abs_of_pos (Real.exp_pos t),
          abs_of_nonneg (Real.sqrt_nonneg (Real.exp t)),Real.exp_half]
        unfold P₁
        ring
      have hh₂ : |Real.exp (t/2)*(Real.exp t)^2*deriv (deriv window) (Real.exp t)| =
          Real.exp t*P₂ (Real.exp t) := by
        simp only [abs_mul,abs_pow,abs_of_pos (Real.exp_pos t),
          abs_of_nonneg (Real.sqrt_nonneg (Real.exp t)),Real.exp_half]
        unfold P₂
        ring
      change |deriv (deriv g) t| ≤
        (1/4:ℝ)*|g t|+2*(Real.exp t*P₁ (Real.exp t))+Real.exp t*P₂ (Real.exp t)
      rw [g_second]
      refine (abs_add_le _ _).trans ?_
      rw [hh₂]
      apply add_le_add_left
      refine (abs_add_le _ _).trans_eq ?_
      rw [hh₁,abs_div,abs_of_pos (by norm_num : (0:ℝ)<4)]
      ring
    _ ≤ _ := by
      have h₁ : Integrable (fun t : ℝ => (1/4:ℝ)*|g t|) := hg.abs.const_mul _
      have h₂ : Integrable (fun t : ℝ => 2*(Real.exp t * P₁ (Real.exp t))) := hp₁.const_mul _
      have h₁₂ : Integrable (fun t : ℝ => (1/4:ℝ)*|g t|+2*(Real.exp t*P₁ (Real.exp t))) :=
        h₁.add h₂
      rw [integral_add h₁₂ hp₂, integral_add h₁ h₂,
        integral_const_mul,integral_const_mul,exp_pull_integral P₁_zero,exp_pull_integral P₂_zero]
      linarith only [integral_g,P₁_integral,P₂_integral]



private theorem frequency_majorant {t w : ℝ} (hw : 0 ≤ w)
    (h0 : w ≤ 5/12) (h1 : |t| * w ≤ 11/6) (h2 : |t|^2*w ≤ 55) :
    w ≤ 65/(100+t^2) := by
  let y := |t|
  have hy : 0 ≤ y := abs_nonneg t
  rw [← sq_abs t]
  change w ≤ 65/(100+y^2)
  apply (le_div_iff₀ (by positivity)).mpr
  by_cases hy5 : y ≤ 5
  · have hq := pow_le_pow_left₀ hy hy5 2
    calc
      _ ≤ w*125 := mul_le_mul_of_nonneg_left (by linarith only [hq]) hw
      _ ≤ _ := by linarith only [h0]
  by_cases hy32 : y ≤ 32
  · have hprod := mul_nonneg (show 0 ≤ y-5 by linarith) (show 0 ≤ 32-y by linarith)
    have hb : 100+y^2 ≤ (281/8)*y := by nlinarith only [hprod,hy32]
    calc
      _ ≤ w*((281/8)*y) := mul_le_mul_of_nonneg_left hb hw
      _ ≤ _ := by
        change y*w ≤ 11/6 at h1
        linarith only [h1]
  · have hq := pow_le_pow_left₀ (by norm_num : 0 ≤ (32:ℝ)) (le_of_not_ge hy32) 2
    have hb : 100+y^2 ≤ (13/11)*y^2 := by nlinarith only [hq]
    calc
      _ ≤ w*((13/11)*y^2) := mul_le_mul_of_nonneg_left hb hw
      _ ≤ _ := by
        change y^2*w ≤ 55 at h2
        linarith only [h2]

open GoldbachR581

private lemma imaginary_norm (f : ℝ → ℝ) (t : ℝ) :
    ‖laplaceTransform f ((t:ℂ)*I)‖ ≤ ∫ x : ℝ, |f x| := by
  unfold laplaceTransform
  refine (norm_integral_le_integral_norm _).trans (le_of_eq ?_)
  apply integral_congr_ae
  filter_upwards with x
  simp [norm_mul,Complex.norm_exp,Complex.mul_re,Real.norm_eq_abs]

private theorem g_frequency (t : ℝ) :
    ‖laplaceTransform g ((t:ℂ)*I)‖ ≤ 65/(100+t^2) := by
  apply frequency_majorant (norm_nonneg _)
  · exact (imaginary_norm g _).trans integral_g
  · have h := imaginary_norm (deriv g) t
    rw [laplaceTransform_deriv g_smooth g_compact, norm_mul,norm_neg,norm_mul,Complex.norm_I,
      mul_one,Complex.norm_real,Real.norm_eq_abs] at h
    exact h.trans g_first_integral
  · have h := imaginary_norm (iteratedDeriv 2 g) t
    rw [laplaceTransform_iteratedDeriv g_smooth g_compact, norm_mul,norm_pow,norm_neg,norm_mul,
      Complex.norm_I,mul_one,Complex.norm_real,Real.norm_eq_abs] at h
    simp only [iteratedDeriv_succ,iteratedDeriv_zero] at h
    exact h.trans g_second_integral

def logWindow (N t : ℝ) := window (Real.exp t / N)

theorem logWindow_smooth (N : ℝ) : ContDiff ℝ ∞ (logWindow N) := by
  unfold logWindow
  exact window_smooth.comp (by fun_prop)

theorem logWindow_support {N : ℝ} (hN : 0 < N) :
    tsupport (logWindow N) ⊆ Icc (Real.log ((3/8:ℝ)*N)) (Real.log ((5/8:ℝ)*N)) := by
  apply closure_minimal _ isClosed_Icc
  intro t ht
  have he : Real.exp t / N ∈ Icc (3/8:ℝ) (5/8:ℝ) :=
    window_support (subset_closure (Function.mem_support.mpr (Function.mem_support.mp ht)))
  have h₁ := Real.log_le_log (show 0 < (3/8:ℝ)*N by positivity) ((le_div_iff₀ hN).mp he.1)
  have h₂ := Real.log_le_log (Real.exp_pos t) ((div_le_iff₀ hN).mp he.2)
  rw [Real.log_exp] at h₁ h₂
  exact ⟨h₁,h₂⟩

theorem logWindow_cubic {N : ℝ} (hN : 0 < N) :
    HasLaplaceCubicDecay (logWindow N) (Real.log ((3/8:ℝ)*N)) (Real.log ((5/8:ℝ)*N)) := by
  let C : ℝ := (∫ x : ℝ, ‖logWindow N x‖)+(∫ x : ℝ, ‖iteratedDeriv 3 (logWindow N) x‖)
  have hC : 0 ≤ C := add_nonneg (integral_nonneg fun _ => norm_nonneg _)
    (integral_nonneg fun _ => norm_nonneg _)
  refine ⟨C,hC,fun z => ?_⟩
  have h := laplaceTransform_contour_bound (logWindow_smooth N) (logWindow_support hN) 3 z
  apply (le_div_iff₀ (by positivity)).mpr
  simpa [C,mul_comm] using h

theorem logWindow_absIntegral {N : ℝ} (hN : 0 < N) : (∫ x : ℝ, ‖logWindow N x‖) ≤ 1 := by
  let a := Real.log ((3/8:ℝ)*N)
  let b := Real.log ((5/8:ℝ)*N)
  have hab : a ≤ b := by
    dsimp [a,b]
    exact Real.log_le_log (by positivity) (mul_le_mul_of_nonneg_right (by norm_num) hN.le)
  have heq : (∫ x in Icc a b, ‖logWindow N x‖) = (∫ x, ‖logWindow N x‖) := by
    apply setIntegral_eq_integral_of_forall_compl_eq_zero
    intro x hx
    have h0 : logWindow N x = 0 :=
      by_contra fun h => hx (logWindow_support hN (subset_closure (Function.mem_support.mpr h)))
    simp [h0]
  rw [← heq,integral_Icc_eq_integral_Ioc,← intervalIntegral.integral_of_le hab]
  calc
    _ ≤ ∫ x : ℝ in a..b, (1:ℝ) := by
      apply intervalIntegral.integral_mono_on hab ((logWindow_smooth N).continuous.norm.intervalIntegrable _ _)
        (continuous_const.intervalIntegrable _ _)
      intro x _
      change ‖window (Real.exp x/N)‖ ≤ 1
      rw [Real.norm_eq_abs,abs_of_nonneg (window_nonneg _)]
      exact window_le_one _
    _ ≤ _ := by
      rw [intervalIntegral.integral_const]
      simp only [smul_eq_mul,mul_one]
      dsimp [a,b]
      rw [Real.log_mul (by norm_num : (5/8:ℝ) ≠0) hN.ne',Real.log_mul (by norm_num : (3/8:ℝ) ≠0) hN.ne']
      linarith only [log_width]

theorem logWindow_transform_bound {N : ℝ} (hN : 0 < N) (z : ℂ) :
    ‖laplaceTransform (logWindow N) z‖ ≤
      Real.exp (max (z.re*Real.log ((3/8:ℝ)*N)) (z.re*Real.log ((5/8:ℝ)*N))) := by
  have h := laplaceTransform_contour_bound (logWindow_smooth N) (logWindow_support hN) 0 z
  simp only [pow_zero,iteratedDeriv_zero] at h
  have h' := mul_le_mul_of_nonneg_right (logWindow_absIntegral hN)
    (Real.exp_nonneg (max (z.re*Real.log ((3/8:ℝ)*N)) (z.re*Real.log ((5/8:ℝ)*N))))
  nlinarith only [h,h']

theorem logWindow_critical {N : ℝ} (hN : 0 < N) (t : ℝ) :
    ‖laplaceTransform (logWindow N) ((1/2:ℂ)+(t:ℂ)*I)‖ ≤
      Real.sqrt N * (65/(100+t^2)) := by
  let s : ℂ := (1/2:ℂ)+(t:ℂ)*I
  have hs : s.re = 1/2 := by simp [s,Complex.mul_re]
  have hshift : laplaceTransform (logWindow N) s =
      Complex.exp (s*Real.log N) * laplaceTransform g ((t:ℂ)*I) := by
    unfold laplaceTransform
    let f : ℝ → ℂ := fun x => (logWindow N x : ℂ)*Complex.exp (s*x)
    change (∫ x : ℝ, f x) = _
    rw [← integral_add_right_eq_self f (Real.log N)]
    rw [← integral_const_mul]
    apply integral_congr_ae
    filter_upwards with x
    unfold f logWindow g
    rw [Real.exp_add,Real.exp_log hN,mul_div_cancel_right₀ _ hN.ne',Complex.ofReal_mul,Complex.ofReal_exp]
    push_cast
    rw [show s*((x:ℂ)+(Real.log N:ℂ)) =
      s*(Real.log N:ℂ)+(x:ℂ)/2+((t:ℂ)*I)*(x:ℂ) by dsimp [s]; ring]
    rw [Complex.exp_add,Complex.exp_add]
    ring
  rw [hshift,norm_mul,Complex.norm_exp,Complex.mul_re,Complex.ofReal_im,mul_zero,sub_zero,
    Complex.ofReal_re,hs,mul_comm (1/2:ℝ),show Real.log N*(1/2)=Real.log N/2 by ring,
    Real.exp_half,Real.exp_log hN]
  exact mul_le_mul_of_nonneg_left (g_frequency t) (Real.sqrt_nonneg _)



end
end OddResponseWindow

namespace OddResponseFinal

open Complex Set Filter MeasureTheory Finset DirichletCharacter
open GoldbachR581 OddResponseWindow OddResponseMoment
open GBLinnikMajorAnalyticCompletedZeros.Primitive GBLinnikMajorAnalyticHadamardInputs
open scoped Topology Classical

noncomputable section

variable {q : ℕ} [NeZero q] {χ : DirichletCharacter ℂ q}

/- The explicit formula's meromorphic order agrees with the natural analytic
   order at points of the critical strip. This is the local bridge used in
   Conjectures.Goldbach.GmSmoothedExplicitFormula. -/
private theorem order_eq_nat {z : ℂ} (hz : z.re < 1) :
    dirichletOrder χ z = (analyticOrderNatAt χ.LFunction z : ℤ) := by
  have ha : AnalyticAt ℂ χ.LFunction z := analyticAt_dirichletL_of_regular_parameter (.inl (by
    intro he
    norm_num [he] at hz))
  have hm := meromorphicOrderAt_dirichletL_ne_top χ z
  rw [ha.meromorphicOrderAt_eq] at hm
  have hn : analyticOrderAt χ.LFunction z ≠ ⊤ := by
    intro ht
    simp [ht] at hm
  apply WithTop.coe_injective
  rw [dirichletOrder_spec, ha.meromorphicOrderAt_eq, ← Nat.cast_analyticOrderNatAt hn]
  simp

private theorem compare_critical_terms (W : ℂ → ℂ) (z : ℂ) :
    GoldbachR581.Triangular.criticalWeighted χ W z = dirichletCriticalZeroTerm χ W z := by
  by_cases hz : z.re ∈ Ioo (0 : ℝ) 1
  · rcases eq_or_ne (χ.LFunction z) 0 with hzero | hzero
    · rw [GoldbachR581.Triangular.criticalWeighted, ite_eq_left ⟨hz.1, hz.2, hzero⟩,
        dirichletCriticalZeroTerm, ite_eq_left hz, order_eq_nat hz.2, Int.cast_natCast]
    · have ha : AnalyticAt ℂ χ.LFunction z := analyticAt_dirichletL_of_regular_parameter (.inl (by
        intro he
        have h := hz.2
        norm_num [he] at h))
      have horder := (ha.analyticOrderAt_eq_zero).2 hzero
      simp [GoldbachR581.Triangular.criticalWeighted, hzero, dirichletCriticalZeroTerm, hz,
        order_eq_nat hz.2, analyticOrderNatAt, horder]
  · rw [GoldbachR581.Triangular.criticalWeighted, ite_eq_right (fun h => hz ⟨h.1, h.2.1⟩),
      dirichletCriticalZeroTerm, ite_eq_right hz]

private theorem reduce_zero_sum (hχ : χ ≠ 1) (hp : χ.IsPrimitive)
    (hR : Right χ) (hRi : Right χ⁻¹) (W : ℂ → ℂ) :
    (∑' z : ℂ, dirichletCriticalZeroTerm χ W z) = ∑' z : zeros χ, (mult χ z:ℂ)*W z.val := by
  simp_rw [← compare_critical_terms]
  have hinj : Function.Injective (Subtype.val : zeros χ → ℂ) := Subtype.val_injective
  have hSupp : (GoldbachR581.Triangular.criticalWeighted χ W).support ⊆
      Set.range (Subtype.val : zeros χ → ℂ) := by
    intro z hz
    by_cases h : completion χ z = 0
    · exact ⟨⟨z,h⟩,rfl⟩
    · exfalso
      apply Function.mem_support.mp hz
      unfold GoldbachR581.Triangular.criticalWeighted
      rw [ite_eq_right (fun he => h ((completion_zero_iff_critical hp hR hRi z).mpr he))]
  rw [← hinj.tsum_eq hSupp]
  refine tsum_congr fun z => ?_
  have hc := (completion_zero_iff_critical hp hR hRi z.val).mp z.property
  have hm : mult χ z = analyticOrderNatAt χ.LFunction z.val := completion_orderNatAt χ hχ hc.1
  simp [GoldbachR581.Triangular.criticalWeighted, hc, hm]

private theorem critical_part_bound {N : ℝ} (hN : 0 < N)
    (hχ : χ ≠ 1) (hp : χ.IsPrimitive) (hR : Right χ) (hRi : Right χ⁻¹) :
    ‖∑' z : ℂ, dirichletCriticalZeroTerm χ (laplaceTransform (OddResponseWindow.logWindow N)) z‖ ≤
      Real.sqrt N * ((13/2:ℝ)*(Real.log q/2+2)) := by
  rw [reduce_zero_sum hχ hp hR hRi]
  obtain ⟨hSum,hBound⟩ := weighted_zero_count hχ hp hR hRi
  let F : zeros χ → ℂ := fun z => (mult χ z:ℂ)*laplaceTransform (OddResponseWindow.logWindow N) z.val
  let A : zeros χ → ℝ := fun z => (mult χ z:ℝ) * (10/(100+z.val.im^2))
  have hS : Summable (fun z : zeros χ => (Real.sqrt N*(13/2))*A z) := hSum.mul_left _
  have hb : ∀ z : zeros χ, ‖F z‖ ≤ (Real.sqrt N*(13/2))*A z := by
    intro z
    have hz : z.val = (1/2:ℂ)+(z.val.im:ℂ)*I := by
      apply Complex.ext
      · simp [Complex.mul_re,zero_on_line hp hR hRi z.property]
      · simp
    have ht := logWindow_critical hN z.val.im
    rw [← hz] at ht
    simp only [F,norm_mul,Complex.norm_natCast]
    exact (mul_le_mul_of_nonneg_left ht (by positivity)).trans_eq (by unfold A; ring)
  have hF : Summable (fun z : zeros χ => ‖F z‖) :=
    Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hb hS
  calc
    _ ≤ ∑' z : zeros χ, ‖F z‖ := norm_tsum_le_tsum_norm hF
    _ ≤ ∑' z : zeros χ, (Real.sqrt N*(13/2))*A z := hF.tsum_le_tsum hb hS
    _ = (Real.sqrt N*(13/2)) * ∑' z : zeros χ, A z := tsum_mul_left
    _ ≤ _ := (mul_le_mul_of_nonneg_left hBound (by positivity)).trans_eq (by ring)

private theorem trivial_part_bound {N : ℝ} (hN : 16 ≤ N) (hq : q ≠ 1)
    (hodd : χ.Odd) :
    ‖∑' k : ℕ, laplaceTransform (OddResponseWindow.logWindow N) (dirichletTrivialZero χ k)‖ ≤ 1 := by
  let F : ℕ → ℂ := fun k => laplaceTransform (OddResponseWindow.logWindow N) (dirichletTrivialZero χ k)
  let a := Real.log ((3/8:ℝ)*N)
  let b := Real.log ((5/8:ℝ)*N)
  have hNp : 0 < N := by linarith
  have ha₂ : Real.log 2 ≤ a := Real.log_le_log (by norm_num) (by linarith : (2:ℝ) ≤ (3/8)*N)
  have hab : a ≤ b := Real.log_le_log (by positivity) (by linarith)
  have hb (k : ℕ) : ‖F k‖ ≤ (1/2:ℝ)*(1/4)^k := by
    have hz : (dirichletTrivialZero χ k).re = -(2*(k:ℝ)+1) := by
      simp [dirichletTrivialZero,hq,hodd.not_even,Complex.mul_re]
    have h := logWindow_transform_bound hNp (dirichletTrivialZero χ k)
    change ‖F k‖ ≤ Real.exp (max ((dirichletTrivialZero χ k).re*a) ((dirichletTrivialZero χ k).re*b)) at h
    have hneg : -(2*(k:ℝ)+1) ≤ 0 := neg_nonpos.mpr (by positivity)
    rw [hz,max_eq_left (mul_le_mul_of_nonpos_left hab hneg)] at h
    refine h.trans ((Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_left ha₂ hneg)).trans_eq ?_)
    rw [show -(2*(k:ℝ)+1)*Real.log 2 = ((2*k+1:ℕ):ℝ)*(-Real.log 2) by push_cast; ring]
    rw [Real.exp_nat_mul,Real.exp_neg,Real.exp_log (by norm_num),pow_add,pow_mul]
    norm_num
    ring
  have hS := (summable_geometric_of_lt_one (by norm_num : (0:ℝ) ≤ 1/4) (by norm_num)).mul_left (1/2:ℝ)
  have hF : Summable (fun k : ℕ => ‖F k‖) :=
    Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hb hS
  calc
    _ ≤ ∑' k : ℕ, ‖F k‖ := norm_tsum_le_tsum_norm hF
    _ ≤ ∑' k : ℕ, (1/2:ℝ)*(1/4)^k := hF.tsum_le_tsum hb hS
    _ ≤ _ := by rw [tsum_mul_left,tsum_geometric_of_lt_one (by norm_num) (by norm_num)]; norm_num

private theorem raw_mangoldt_eq (N : ℕ) (hN : 0 < N) :
    mangoldtSum χ (OddResponseWindow.logWindow N) =
      ∑ n ∈ Finset.Icc 1 N, (ArithmeticFunction.vonMangoldt n : ℂ)*χ (n:ZMod q)*
        (window ((n:ℝ)/N):ℂ) := by
  have hNp : (0:ℝ) < N := by exact_mod_cast hN
  unfold mangoldtSum
  rw [tsum_eq_sum (s := Finset.Icc 1 N)]
  · apply sum_congr rfl
    intro n hn
    have hn1 := (Finset.mem_Icc.mp hn).1
    have hnp : (0:ℝ) < n := by exact_mod_cast (show 0 < n by omega)
    rw [OddResponseWindow.logWindow,Real.exp_log hnp]
    ring
  · intro n hn
    rcases n with _ | n
    · simp
    · have hgt : N < n+1 := by rw [Finset.mem_Icc] at hn; omega
      have hn1 : 1 ≤ ((n+1:ℕ):ℝ)/(N:ℝ) := by
        apply (le_div_iff₀ hNp).mpr
        have hh : (N:ℝ) ≤ (n+1:ℕ) := by exact_mod_cast hgt.le
        simpa using hh
      have hnp : (0:ℝ) < (n+1:ℕ) := by positivity
      rw [OddResponseWindow.logWindow,Real.exp_log hnp,window_eq_zero_right ((by norm_num : (5/8:ℝ) ≤ 1).trans hn1)]
      simp

/-- Smoothed primitive Mangoldt response, with no central-zero assumption. -/
theorem response (N : ℕ) (hN : 625001627654 ≤ N) (hq : 3 ≤ q) (hqd : q ∣ N)
    (hp : χ.IsPrimitive) (hodd : χ.Odd) (hR : Right χ) (hRi : Right χ⁻¹) :
    -(4*Real.log N) ≤
      (((1/Real.sqrt (N:ℝ):ℝ):ℂ) * ∑ n ∈ Finset.Icc 1 N,
        (ArithmeticFunction.vonMangoldt n : ℂ)*χ (n:ZMod q)*(window ((n:ℝ)/N):ℂ)).re := by
  have hNnat : 0 < N := by omega
  have hNp : (0:ℝ) < N := by exact_mod_cast hNnat
  have hN16 : (16:ℝ) ≤ N := by exact_mod_cast (show 16 ≤ N by omega)
  have hχ : χ ≠ 1 := by
    intro he
    rw [he,isPrimitive_def,conductor_one] at hp
    omega
  have ha : 0 < Real.log ((3/8:ℝ)*(N:ℝ)) := Real.log_pos (by linarith)
  have hab : Real.log ((3/8:ℝ)*(N:ℝ)) ≤ Real.log ((5/8:ℝ)*(N:ℝ)) :=
    Real.log_le_log (by positivity) (by linarith)
  have hform := mangoldtSum_eq_full_zero_sums_of_cubic hp (logWindow_smooth (N:ℝ)).continuous
    (logWindow_support hNp) hab (logWindow_cubic hNp) ha
  rw [ite_eq_right (by omega : q ≠ 1),zero_sub] at hform
  have htriv := trivial_part_bound hN16 (by omega : q ≠ 1) hodd
  have hcrit := critical_part_bound hNp hχ hp hR hRi
  have hqpos : (0:ℝ) < q := by exact_mod_cast (show 0 < q by omega)
  have hlogq : Real.log q ≤ Real.log N :=
    Real.log_le_log hqpos (by exact_mod_cast Nat.le_of_dvd hNnat hqd)
  have h20 : 20 ≤ Real.log (N:ℝ) := by
    apply (Real.le_log_iff_exp_le hNp).mpr
    rw [show (20:ℝ) = ((20:ℕ):ℝ)*1 by norm_num,Real.exp_nat_mul]
    have hh : Real.exp 1 ≤ 3 := by linarith [Real.exp_one_lt_d9]
    have h := pow_le_pow_left₀ (Real.exp_nonneg _) hh 20
    have hNat : (3:ℕ)^20 ≤ N := (by norm_num : (3:ℕ)^20 ≤ 625001627654).trans hN
    exact h.trans (by exact_mod_cast hNat)
  have hs : 1 ≤ Real.sqrt (N:ℝ) := by
    simpa using Real.sqrt_le_sqrt (show (1:ℝ) ≤ N by linarith)
  have hinner : 1 + (13/2:ℝ)*(Real.log q/2+2) ≤ 4*Real.log (N:ℝ) := by
    linarith only [hlogq,h20]
  have hsbound : ‖mangoldtSum χ (OddResponseWindow.logWindow N)‖ ≤ Real.sqrt (N:ℝ)*(4*Real.log N) := by
    rw [hform]
    calc
      _ ≤ 1+Real.sqrt (N:ℝ)*((13/2:ℝ)*(Real.log q/2+2)) := by
        exact (norm_sub_le _ _).trans (add_le_add (by simpa using htriv) hcrit)
      _ ≤ Real.sqrt (N:ℝ)*(1+(13/2:ℝ)*(Real.log q/2+2)) := by
        calc
          _ ≤ Real.sqrt (N:ℝ)+Real.sqrt (N:ℝ)*((13/2:ℝ)*(Real.log q/2+2)) := by
            gcongr
          _ = _ := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hinner (Real.sqrt_nonneg _)
  rw [← raw_mangoldt_eq N hNnat]
  let S := mangoldtSum χ (OddResponseWindow.logWindow N)
  have hsP := Real.sqrt_pos.mpr hNp
  have hnorm : ‖((1 / Real.sqrt (N:ℝ) : ℝ) : ℂ) * S‖ ≤ 4*Real.log (N:ℝ) := by
    rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (by positivity)]
    have hh := mul_le_mul_of_nonneg_left hsbound (show 0 ≤ 1/Real.sqrt (N:ℝ) by positivity)
    exact hh.trans_eq (by field_simp [hsP.ne'])
  exact (neg_le_neg hnorm).trans ((abs_le.mp (Complex.abs_re_le_norm _)).1)


def LocalGRH (N : ℕ) : Prop :=
  ∀ (d : ℕ) (_ : NeZero d), d ∣ N → ∀ ψ : DirichletCharacter ℂ d, ψ.IsPrimitive →
    ∀ z : ℂ, 0 < z.re → z.re < 1 → ψ.LFunction z = 0 → z.re = 1/2

private lemma right_of_localGRH {N d : ℕ} [NeZero d] (hd : 3 ≤ d)
    (hDiv : d ∣ N) (hG : LocalGRH N) (ψ : DirichletCharacter ℂ d) (hp : ψ.IsPrimitive) :
    Right ψ := by
  intro z hz
  by_cases h : 1 ≤ z.re
  · have hne : ψ ≠ 1 := by
      intro he
      rw [he,isPrimitive_def,conductor_one] at hp
      omega
    exact ψ.LFunction_ne_zero_of_one_le_re (Or.inl hne) h
  · intro he
    have hZ := hG d inferInstance hDiv ψ hp z (by linarith) (lt_of_not_ge h) he
    linarith

set_option maxHeartbeats 1800000 in
/-- The response bound with the hypotheses of the research-desk statement. -/
theorem frozenCandidate : ∀ N : ℕ, 625001627654 ≤ N → Even N → LocalGRH N →
    ∀ inst : NeZero N, letI : NeZero N := inst
    let primitivePrime : DirichletCharacter ℂ N → ℂ := fun χ =>
      (1/Real.sqrt (N : ℝ)) * ∑ n ∈ Finset.Icc 1 N,
        (ArithmeticFunction.vonMangoldt n : ℂ) *
          χ.primitiveCharacter (n : ZMod χ.conductor) * (window ((n : ℝ)/N) : ℂ)
    let realValued : DirichletCharacter ℂ N → Prop := fun χ =>
      ∀ u : ZMod N, (χ u).im = 0
    ∀ χ : DirichletCharacter ℂ N, realValued χ → χ (-1 : ZMod N) = -1 →
      64 < χ.conductor → χ.LFunction (1/2 : ℂ) = 0 →
      -(4 * Real.log N) ≤ (primitivePrime χ).re := by
  intro N hN _ hG inst
  letI : NeZero N := inst
  dsimp only
  intro χ _ hodd hd _
  let d := χ.conductor
  let ξ := χ.primitiveCharacter
  have hd3 : 3 ≤ d := by dsimp [d]; omega
  have hDiv : d ∣ N := χ.conductor_dvd_level
  have hp : ξ.IsPrimitive := χ.primitiveCharacter_isPrimitive
  letI : NeZero d := ⟨by omega⟩
  have hcop : IsCoprime (-1 : ℤ) (N : ℤ) := ⟨-1,0,by ring⟩
  have hξ : ξ.Odd := by
    change ξ (-1 : ZMod d) = -1
    have he := χ.primitiveCharacter_apply_of_isCoprime hcop
    simp only [Int.cast_neg,Int.cast_one] at he
    exact he.trans hodd
  simpa only [Complex.ofReal_div,Complex.ofReal_one] using
    response N hN hd3 hDiv hp hξ (right_of_localGRH hd3 hDiv hG ξ hp)
      (right_of_localGRH hd3 hDiv hG ξ⁻¹ hp.inv)



end
end OddResponseFinal

open scoped BigOperators
set_option maxHeartbeats 1800000 in
theorem Conjectures.Goldbach.AlpogeRealOddSmoothedResponse : (by
  classical
  exact
    let localGRH : ℕ → Prop := fun N =>
      ∀ (d : ℕ) (_ : NeZero d), d ∣ N → ∀ χ : DirichletCharacter ℂ d, χ.IsPrimitive →
        ∀ z : ℂ, 0 < z.re → z.re < 1 → χ.LFunction z = 0 → z.re = 1/2
    let window : ℝ → ℝ := fun u =>
      Real.smoothTransition (16*(u-3/8)) * Real.smoothTransition (16*(5/8-u))
    ∀ N : ℕ, 625001627654 ≤ N → Even N → localGRH N →
      ∀ inst : NeZero N,
        letI : NeZero N := inst
        let primitivePrime : DirichletCharacter ℂ N → ℂ := fun χ =>
          (1/Real.sqrt (N : ℝ)) * ∑ n ∈ Finset.Icc 1 N,
            (ArithmeticFunction.vonMangoldt n : ℂ) *
              χ.primitiveCharacter (n : ZMod χ.conductor) * (window ((n : ℝ)/N) : ℂ)
        let realValued : DirichletCharacter ℂ N → Prop := fun χ =>
          ∀ u : ZMod N, (χ u).im = 0
        ∀ χ : DirichletCharacter ℂ N,
          realValued χ → χ (-1 : ZMod N) = -1 → 64 < χ.conductor →
          χ.LFunction (1/2 : ℂ) = 0 →
          -(4*Real.log N) ≤ (primitivePrime χ).re) := by
  exact OddResponseFinal.frozenCandidate
