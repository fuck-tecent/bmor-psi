import Mathlib.Analysis.Fourier.Convolution
import Mathlib.Analysis.Fourier.Inversion
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

open MeasureTheory
open scoped Interval
namespace FrozenPeakWeight

noncomputable def w (x : ℝ) : ℝ :=
  if (1/3 : ℝ) < x ∧ x < 2/3 then
    Real.exp (-1 / ((x-1/3)*(2/3-x))) else 0

theorem w_eq_glue (x : ℝ) : w x = expNegInvGlue ((x-1/3)*(2/3-x)) := by
  by_cases h : (1/3 : ℝ) < x ∧ x < 2/3
  · have hp := mul_pos (sub_pos.mpr h.1) (sub_pos.mpr h.2)
    rw [w, if_pos h, expNegInvGlue, if_neg hp.not_ge]; ring
  · have hp : (x-1/3)*(2/3-x) ≤ 0 := by
      rcases not_and_or.mp h with hl | hr
      · exact mul_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith)
      · exact mul_nonpos_of_nonneg_of_nonpos (by linarith) (by linarith)
    rw [w, if_neg h, expNegInvGlue.zero_of_nonpos hp]

theorem contDiff_w {n : ℕ∞} : ContDiff ℝ n w := by
  have h : ContDiff ℝ n (fun x : ℝ => (x-1/3)*(2/3-x)) :=
    (contDiff_id.sub contDiff_const).mul (contDiff_const.sub contDiff_id)
  simpa only [Function.comp_def, ← w_eq_glue] using expNegInvGlue.contDiff.comp h

theorem w_nonneg (x : ℝ) : 0 ≤ w x := by
  rw [w_eq_glue]
  exact expNegInvGlue.nonneg _

theorem w_zero_of_outside {x : ℝ} (hx : x ≤ 1/3 ∨ 2/3 ≤ x) : w x = 0 := by
  unfold w
  split_ifs with h
  · rcases hx with h' | h' <;> linarith [h.1,h.2]
  · rfl

theorem w_lower_on_broad_core {x : ℝ} (hx : x ∈ Set.Icc (7/20 : ℝ) (13/20)) :
    Real.exp (-3600) ≤ w x := by
  have hx' : (1/3 : ℝ) < x ∧ x < 2/3 := ⟨by linarith [hx.1],by linarith [hx.2]⟩
  rw [w, if_pos hx']
  apply Real.exp_le_exp.mpr
  have h₁ : (1/60 : ℝ) ≤ x-1/3 := by linarith [hx.1]
  have h₂ : (1/60 : ℝ) ≤ 2/3-x := by linarith [hx.2]
  have h := mul_le_mul h₁ h₂ (by norm_num) (by linarith)
  apply (le_div_iff₀ (mul_pos (sub_pos.mpr hx'.1) (sub_pos.mpr hx'.2))).mpr
  linarith

theorem convolution_weight_lower (t : ℝ) (ht : t ∈ Set.Icc (9/10 : ℝ) (11/10)) :
    Real.exp (-7200) / 10 ≤ ∫ u in (0:ℝ)..1, w u * w (t-u) := by
  let f := fun u => w u * w (t-u)
  have hw : Continuous w := (contDiff_w (n:=0)).continuous
  have hf : Continuous f := hw.mul (hw.comp (continuous_const.sub continuous_id))
  have hlow (u : ℝ) (hu : u ∈ Set.Icc (9/20 : ℝ) (11/20)) :
      Real.exp (-7200) ≤ f u := by
    have ha : u ∈ Set.Icc (7/20 : ℝ) (13/20) := ⟨by linarith [hu.1], by linarith [hu.2]⟩
    have hb : t-u ∈ Set.Icc (7/20 : ℝ) (13/20) :=
      ⟨by linarith [ht.1,hu.2], by linarith [ht.2,hu.1]⟩
    rw [show (-7200 : ℝ) = -3600 + -3600 by norm_num, Real.exp_add]
    exact mul_le_mul (w_lower_on_broad_core ha) (w_lower_on_broad_core hb)
      (Real.exp_nonneg _) (w_nonneg _)
  have h0 (u : ℝ) : 0 ≤ f u := mul_nonneg (w_nonneg _) (w_nonneg _)
  have hg : (∫ _ in (9/20:ℝ)..(11/20), Real.exp (-7200)) ≤ ∫ u in (9/20:ℝ)..(11/20), f u :=
    intervalIntegral.integral_mono_on (by norm_num) (continuous_const.intervalIntegrable _ _)
      (hf.intervalIntegrable _ _) hlow
  have hsub : (∫ u in (9/20:ℝ)..(11/20), f u) ≤ ∫ u in (0:ℝ)..1, f u := by
    rw [intervalIntegral.integral_of_le (by norm_num : (9/20:ℝ) ≤ 11/20),
      intervalIntegral.integral_of_le (by norm_num : (0:ℝ) ≤ 1)]
    exact setIntegral_mono_set (hf.integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self)
      (Filter.Eventually.of_forall h0) (Filter.Eventually.of_forall (Set.Ioc_subset_Ioc (by norm_num) (by norm_num)))
  apply le_trans _ (hg.trans hsub)
  rw [intervalIntegral.integral_const]
  simp only [smul_eq_mul]
  ring_nf
  exact le_rfl

end FrozenPeakWeight

namespace FrozenPeakWeight
open Real MeasureTheory
open scoped FourierTransform Convolution SchwartzMap ContDiff

noncomputable def wc (x : ℝ) : ℂ := (w x : ℂ)

theorem wc_support : HasCompactSupport wc := by
  apply HasCompactSupport.intro (isCompact_Icc (a := (1/3:ℝ)) (b := (2/3:ℝ)))
  intro x hx
  have hn : ¬(1/3 ≤ x ∧ x ≤ 2/3) := hx
  have ht : x ≤ 1/3 ∨ 2/3 ≤ x := by
    rcases not_and_or.mp hn with h|h
    · exact Or.inl (le_of_lt (lt_of_not_ge h))
    · exact Or.inr (le_of_lt (lt_of_not_ge h))
  simp [wc, w_zero_of_outside ht]

theorem wc_smooth : ContDiff ℝ ∞ wc :=
  Complex.ofRealCLM.contDiff.comp contDiff_w

noncomputable def Wfun (v : ℝ) : ℂ := 𝓕⁻ wc v

set_option maxHeartbeats 1200000 in
theorem fourier_square_eq_convolution (t : ℝ) :
    𝓕 (fun v => Wfun v ^ 2) t =
      (wc ⋆[ContinuousLinearMap.mul ℂ ℂ] wc) t := by
  let g := wc ⋆[ContinuousLinearMap.mul ℂ ℂ] wc
  let S : 𝓢(ℝ, ℂ) := wc_support.toSchwartzMap wc_smooth
  have hS : (S : ℝ → ℂ) = wc := rfl
  have hw : Integrable wc := hS ▸ S.integrable
  have hg : Integrable g := hw.integrable_convolution (ContinuousLinearMap.mul ℂ ℂ) hw
  have hgc : Continuous g :=
    wc_support.continuous_convolution_right (ContinuousLinearMap.mul ℂ ℂ)
      hw.locallyIntegrable wc_smooth.continuous
  have hSq : (𝓕 g) = fun v => (𝓕 wc v)^2 := by
    funext v
    change 𝓕 (wc ⋆[ContinuousLinearMap.mul ℂ ℂ] wc) v = _
    rw [Real.fourier_mul_convolution_eq hw hw, pow_two]
  have hI : Integrable (𝓕 g) := by
    rw [hSq, ← hS, ← SchwartzMap.fourier_coe]
    have hSI : Integrable (𝓕 S : 𝓢(ℝ, ℂ)) := (𝓕 S).integrable
    simp only [pow_two]
    exact hSI.mul_of_top_left ((𝓕 S).memLp_top volume)
  have he : 𝓕⁻ g = fun v => Wfun v^2 := by
    funext v
    simp only [Wfun, Real.fourierInv_eq_fourier_neg]
    exact congrFun hSq (-v)
  rw [← he]
  exact hg.fourier_fourierInv_eq hI hgc.continuousAt

theorem fourier_square_real_lower (t : ℝ) (ht : t ∈ Set.Icc (9/10 : ℝ) (11/10)) :
    Real.exp (-7200) / 10 ≤ (𝓕 (fun v => Wfun v ^ 2) t).re := by
  rw [fourier_square_eq_convolution]
  change _ ≤ (∫ x, (w x : ℂ) * (w (t-x) : ℂ)).re
  simp_rw [← Complex.ofReal_mul]
  let r := fun x : ℝ => w x * w (t-x)
  have hEq : (Set.Ioc (0:ℝ) 1).indicator (fun u => (r u : ℂ)) = fun u => (r u : ℂ) := by
    funext u
    by_cases hu : u ∈ Set.Ioc (0:ℝ) 1
    · exact Set.indicator_of_mem hu _
    · rw [Set.indicator_of_notMem hu]
      have hz : w u = 0 := by
        rcases not_and_or.mp (show ¬ (0 < u ∧ u ≤ 1) from hu) with h | h
        · exact w_zero_of_outside (Or.inl (by linarith [le_of_not_gt h]))
        · exact w_zero_of_outside (Or.inr (by linarith [lt_of_not_ge h]))
      simp [r, hz]
  change _ ≤ (∫ u, (r u : ℂ)).re
  rw [← hEq, integral_indicator measurableSet_Ioc, ← intervalIntegral.integral_of_le (by norm_num : (0:ℝ) ≤ 1),
    intervalIntegral.integral_ofReal, Complex.ofReal_re]
  exact convolution_weight_lower t ht

theorem Wfun_eq_interval_transform (v : ℝ) :
    Wfun v = ∫ u in (0:ℝ)..1, (w u : ℂ) *
      Complex.exp ((((2*Real.pi*(u*v) : ℝ)) : ℂ) * Complex.I) := by
  rw [Wfun, Real.fourierInv_eq_fourier_neg, Real.fourier_real_eq_integral_exp_smul]
  let F : ℝ → ℂ := fun u => (w u : ℂ) *
      Complex.exp ((((2*Real.pi*(u*v) : ℝ)) : ℂ) * Complex.I)
  have hFn : (fun u : ℝ => Complex.exp (((-2*Real.pi*u*(-v) : ℝ) : ℂ) * Complex.I) • wc u) = F := by
    funext u
    rw [smul_eq_mul, mul_comm, wc]
    unfold F
    congr 3 <;> ring
  rw [hFn, intervalIntegral.integral_of_le (by norm_num : (0:ℝ) ≤ 1), ← integral_indicator measurableSet_Ioc]
  apply integral_congr_ae
  apply Filter.Eventually.of_forall
  intro u
  by_cases hu : u ∈ Set.Ioc (0:ℝ) 1
  · simp [hu]
  · rw [Set.indicator_of_notMem hu]
    have hz : w u = 0 := by
      rcases not_and_or.mp (show ¬ (0 < u ∧ u ≤ 1) from hu) with h | h
      · exact w_zero_of_outside (Or.inl (by linarith [le_of_not_gt h]))
      · exact w_zero_of_outside (Or.inr (by linarith [lt_of_not_ge h]))
    simp [F, hz]

end FrozenPeakWeight
