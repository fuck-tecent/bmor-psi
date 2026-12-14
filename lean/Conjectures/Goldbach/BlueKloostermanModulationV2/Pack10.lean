import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Support
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Complex.Liouville
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Conjectures.Goldbach.BlueKloostermanModulationV2.Pack01
import Conjectures.Goldbach.BlueKloostermanModulationV2.Pack06
import Conjectures.Goldbach.BlueKloostermanModulationV2.Pack07
import Conjectures.Goldbach.BlueKloostermanModulationV2.Pack09

/-
Machine-merged proof bundle for task L-goldbach-blue-kloosterman-modulation-v2 (file 10 of 64).
Contains source files adapted from the repository github.com/Galuisss/erdos-287-lean at commit 5c8d4de04cfcc78f4fe458a526186930c3f3a6ef,
licensed under the Apache License, Version 2.0. Modified: merged into one file, comments removed,
unused declarations removed, proofs repaired for toolchain v4.36.0, module-system markers removed.
The licence text is the file LICENSE at the root of this repository.
Third-party copyright notices of the segments in this file:
  Copyright (c) 2026 The Erdős 287 contributors. All rights reserved.
-/

-- Source: Erdos287/BesselOrder/TestFunction.lean (github.com/Galuisss/erdos-287-lean) ; modified
section
namespace Erdos287.BesselOrder

noncomputable section

open MeasureTheory Set
open scoped Topology ContDiff

def spectralCutoff : ℝ → ℝ := KernelIntegrals.averagedCutoff 16

def logDensity (t : ℝ) : ℝ := -deriv spectralCutoff t

lemma spectralCutoff_contDiff : ContDiff ℝ ∞ spectralCutoff :=
  KernelIntegrals.averagedCutoff_contDiff 16

lemma deriv_spectralCutoff_contDiff : ContDiff ℝ ∞ (deriv spectralCutoff) :=
  contDiff_infty_iff_deriv.mp spectralCutoff_contDiff |>.2

lemma logDensity_contDiff : ContDiff ℝ ∞ logDensity :=
  deriv_spectralCutoff_contDiff.neg

lemma logDensity_nonneg (t : ℝ) : 0 ≤ logDensity t :=
  neg_nonneg.mpr ((KernelIntegrals.averagedCutoff_antitone 16).deriv_nonpos)

lemma logDensity_eq_zero_left {t : ℝ} (ht : t ≤ 0) : logDensity t = 0 := by
  have hm : IsLocalMax spectralCutoff t := by
    apply Filter.Eventually.of_forall
    intro y
    change spectralCutoff y ≤ spectralCutoff t
    rw [show spectralCutoff t = 1 from KernelIntegrals.averagedCutoff_eq_one ht]
    exact (KernelIntegrals.averagedCutoff_bounds 16 y).2
  simp [logDensity, hm.deriv_eq_zero]

lemma logDensity_eq_zero_right {t : ℝ} (ht : 1 ≤ t) : logDensity t = 0 := by
  have hm : IsLocalMin spectralCutoff t := by
    apply Filter.Eventually.of_forall
    intro y
    change spectralCutoff t ≤ spectralCutoff y
    rw [show spectralCutoff t = 0 from KernelIntegrals.averagedCutoff_eq_zero ht]
    exact (KernelIntegrals.averagedCutoff_bounds 16 y).1
  simp [logDensity, hm.deriv_eq_zero]

lemma support_logDensity : Function.support logDensity ⊆ Ioc 0 1 := by
  intro t ht
  constructor
  · by_contra h
    exact ht (logDensity_eq_zero_left (by linarith))
  · by_contra h
    exact ht (logDensity_eq_zero_right (by linarith))

lemma logDensity_hasCompactSupport : HasCompactSupport logDensity :=
  HasCompactSupport.of_support_subset_isCompact isCompact_Icc
    (support_logDensity.trans Ioc_subset_Icc_self)

lemma logDensity_integrable : Integrable logDensity :=
  logDensity_contDiff.continuous.integrable_of_hasCompactSupport logDensity_hasCompactSupport

theorem integral_logDensity : (∫ t : ℝ, logDensity t) = 1 := by
  rw [← intervalIntegral.integral_eq_integral_of_support_subset support_logDensity]
  change (∫ t in (0 : ℝ)..1, -deriv spectralCutoff t) = 1
  rw [intervalIntegral.integral_neg]
  rw [intervalIntegral.integral_deriv_eq_sub
    (fun _ _ ↦ spectralCutoff_contDiff.differentiable (by simp) _)
    (deriv_spectralCutoff_contDiff.continuous.intervalIntegrable _ _)]
  rw [show spectralCutoff 1 = 0 from KernelIntegrals.averagedCutoff_eq_zero (by norm_num),
    show spectralCutoff 0 = 1 from KernelIntegrals.averagedCutoff_eq_one (by norm_num)]
  norm_num

def logArgument (Y t : ℝ) : ℝ := Real.exp t / (1000 * Y)

def phi (Y x : ℝ) : ℝ :=
  if 0 < x then logDensity (Real.log x + Real.log (1000 * Y)) else 0

lemma logArgument_pos {Y : ℝ} (hY : 0 < Y) (t : ℝ) : 0 < logArgument Y t := by
  unfold logArgument
  positivity

lemma logArgument_support_bounds {Y t : ℝ} (hY : 1 ≤ Y)
    (ht : t ∈ Function.support logDensity) :
    0 < logArgument Y t ∧ logArgument Y t ≤ 1 / 100 ∧ Y * logArgument Y t ≤ 2 := by
  have ht' := support_logDensity ht
  have hexp : Real.exp t ≤ 3 := (Real.exp_le_exp.mpr ht'.2).trans Real.exp_one_lt_three.le
  have hYp : 0 < Y := by linarith
  refine ⟨logArgument_pos hYp t, ?_, ?_⟩
  · apply (div_le_iff₀ (by positivity : 0 < 1000 * Y)).mpr
    nlinarith
  · unfold logArgument
    have heq : Y * (Real.exp t / (1000 * Y)) = Real.exp t / 1000 := by field_simp
    rw [heq]
    linarith

end
end Erdos287.BesselOrder
end

-- Source: Erdos287/BesselOrder/LogAverage.lean (github.com/Galuisss/erdos-287-lean) ; modified
section
namespace Erdos287.BesselOrder

noncomputable section

open MeasureTheory Set
open scoped Topology

def logAverage (Y : ℝ) (f : ℝ → ℝ) : ℝ :=
  ∫ t : ℝ, logDensity t * f (logArgument Y t)

theorem logAverage_eq_integral {Y : ℝ} (hY : 0 < Y) (f : ℝ → ℝ) :
    logAverage Y f = ∫ x in Ioi (0 : ℝ), phi Y x / x * f x := by
  have hC : 0 < 1000 * Y := by positivity
  symm
  calc
    _ = ∫ x in Ioi (0 : ℝ), x⁻¹ •
        (logDensity (Real.log x + Real.log (1000 * Y)) * f (Real.exp (Real.log x))) := by
      apply setIntegral_congr_fun measurableSet_Ioi
      intro x hx
      have hxp : 0 < x := hx
      simp [phi, hxp, Real.exp_log hxp, smul_eq_mul, div_eq_mul_inv]
      ring
    _ = ∫ t : ℝ, logDensity (t + Real.log (1000 * Y)) * f (Real.exp t) := by
      convert! integral_comp_log_Ioi_zero
        (fun t ↦ logDensity (t + Real.log (1000 * Y)) * f (Real.exp t)) using 1
    _ = logAverage Y f := by
      have he := integral_add_right_eq_self
        (fun t : ℝ ↦ logDensity t * f (logArgument Y t)) (Real.log (1000 * Y)) (μ := volume)
      convert! he using 1
      congr 1
      funext t
      simp [logArgument, Real.exp_add, Real.exp_log hC, ne_of_gt hC]

lemma logAverage_integrable {Y : ℝ} {f : ℝ → ℝ}
    (hf : Continuous (fun t ↦ f (logArgument Y t))) :
    Integrable (fun t : ℝ ↦ logDensity t * f (logArgument Y t)) :=
  (logDensity_contDiff.continuous.mul hf).integrable_of_hasCompactSupport
    logDensity_hasCompactSupport.mul_right

theorem integrable_phi_mul {Y : ℝ} (hY : 0 < Y) {f : ℝ → ℝ}
    (hf : Continuous (fun t ↦ f (logArgument Y t))) :
    IntegrableOn (fun x ↦ phi Y x / x * f x) (Ioi 0) := by
  have hC : 0 < 1000 * Y := by positivity
  have hi : Integrable (fun t : ℝ ↦
      logDensity (t + Real.log (1000 * Y)) * f (Real.exp t)) := by
    have ht := (logAverage_integrable hf).comp_add_right (Real.log (1000 * Y))
    convert! ht using 1
    funext t
    simp [logArgument, Real.exp_add, Real.exp_log hC, ne_of_gt hC]
  have hl := (integrableOn_comp_log_Ioi_zero
    (fun t ↦ logDensity (t + Real.log (1000 * Y)) * f (Real.exp t))).mpr hi
  apply hl.congr
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
  have hxp : 0 < x := hx
  simp [phi, hxp, Real.exp_log hxp, smul_eq_mul, div_eq_mul_inv]
  ring

lemma logAverage_ge {Y C : ℝ} {f : ℝ → ℝ}
    (hf : Continuous (fun t ↦ f (logArgument Y t)))
    (hlo : ∀ t ∈ Function.support logDensity, C ≤ f (logArgument Y t)) :
    C ≤ logAverage Y f := by
  calc
    C = ∫ t : ℝ, logDensity t * C := by rw [integral_mul_const, integral_logDensity]; ring
    _ ≤ logAverage Y f := by
      apply integral_mono (logDensity_integrable.mul_const C) (logAverage_integrable hf)
      intro t
      by_cases ht : logDensity t = 0
      · simp [ht]
      · exact mul_le_mul_of_nonneg_left (hlo t ht) (logDensity_nonneg t)

def besselDifference (r x : ℝ) : ℝ :=
  (Complex.besselJ (-2 * r : ℝ) x - Complex.besselJ (2 * r : ℝ) x).re

lemma continuous_besselDifference_logArgument {Y : ℝ} (hY : 0 < Y) (r : ℝ) :
    Continuous (fun t ↦ besselDifference r (logArgument Y t)) := by
  have hcurve : Continuous (fun t : ℝ ↦ (logArgument Y t : ℂ)) := by
    unfold logArgument
    fun_prop
  have hJ (z : ℂ) : Continuous (fun t : ℝ ↦ Complex.besselJ z (logArgument Y t)) := by
    apply continuous_iff_continuousAt.mpr
    intro t
    change ContinuousAt ((Complex.besselJ z) ∘ (fun t : ℝ ↦ (logArgument Y t : ℂ))) t
    exact ContinuousAt.comp (f := fun t : ℝ ↦ (logArgument Y t : ℂ)) (x := t)
      (Complex.analyticAt_besselJ z (Complex.ofReal_mem_slitPlane.mpr
        (logArgument_pos hY t))).continuousAt hcurve.continuousAt
  exact Complex.continuous_re.comp ((hJ (-2 * r : ℝ)).sub (hJ (2 * r : ℝ)))

theorem integrable_phi_besselDifference {Y : ℝ} (hY : 0 < Y) (r : ℝ) :
    IntegrableOn (fun x ↦ phi Y x / x * besselDifference r x) (Ioi 0) :=
  integrable_phi_mul hY (continuous_besselDifference_logArgument hY r)

theorem logAverage_besselDifference_lower {Y r : ℝ} (hY : 1 ≤ Y)
    (hr : 0 ≤ r) (hr' : r ≤ 7 / 64) :
    r * Y ^ (2 * r) / 4 ≤ logAverage Y (besselDifference r) := by
  apply logAverage_ge (continuous_besselDifference_logArgument (by linarith) r)
  intro t ht
  have hb := logArgument_support_bounds hY ht
  exact nAtive_besselJ_order_difference_lower_scale hb.1 hb.2.1 hr hr'
    (by linarith) hb.2.2

end
end Erdos287.BesselOrder
end

-- Source: Erdos287/BesselOrder/TestSupport.lean (github.com/Galuisss/erdos-287-lean) ; modified
section
namespace Erdos287.BesselOrder

noncomputable section

open MeasureTheory Set
open scoped Topology ContDiff

theorem logDensity_derivative_bound (j : ℕ) (hj : j ≤ 16) (t : ℝ) :
    |iteratedDeriv j logDensity t| ≤ (68 : ℝ) ^ (j + 1) := by
  change |iteratedDeriv j (fun t ↦ -deriv spectralCutoff t) t| ≤ _
  rw [iteratedDeriv_fun_neg, abs_neg, ← iteratedDeriv_succ']
  simpa only [spectralCutoff, Nat.cast_ofNat, show (4 : ℝ) * 16 + 4 = 68 by norm_num] using
    KernelIntegrals.averagedCutoff_derivative_bound 16 (j + 1) (by omega) t

lemma phi_support {Y : ℝ} (hY : 0 < Y) :
    Function.support (phi Y) ⊆ Icc (1 / (1000 * Y)) (3 / (1000 * Y)) := by
  intro x hx
  have hxp : 0 < x := by
    by_contra h
    exact hx (by simp [phi, h])
  have hD : logDensity (Real.log x + Real.log (1000 * Y)) ≠ 0 := by
    simpa [phi, hxp] using hx
  have ht := support_logDensity hD
  have hC : 0 < 1000 * Y := by positivity
  have hexp : Real.exp (Real.log x + Real.log (1000 * Y)) = x * (1000 * Y) := by
    rw [Real.exp_add, Real.exp_log hxp, Real.exp_log hC]
  have hlo := Real.exp_le_exp.mpr ht.1.le
  have hhi := (Real.exp_le_exp.mpr ht.2).trans Real.exp_one_lt_three.le
  rw [hexp, Real.exp_zero] at hlo
  rw [hexp] at hhi
  constructor
  · exact (div_le_iff₀ hC).mpr hlo
  · exact (le_div_iff₀ hC).mpr hhi

lemma phi_support_small {Y x : ℝ} (hY : 1 ≤ Y) (hx : x ∈ Function.support (phi Y)) :
    0 < x ∧ x ≤ 1 / 100 ∧ 1 / 1000 ≤ Y * x ∧ Y * x ≤ 3 / 1000 := by
  have hYp : 0 < Y := by linarith
  have hC : 0 < 1000 * Y := by positivity
  have hb := phi_support hYp hx
  have hlo := (div_le_iff₀ hC).mp hb.1
  have hhi := (le_div_iff₀ hC).mp hb.2
  refine ⟨lt_of_lt_of_le (by positivity) hb.1, ?_, ?_, ?_⟩ <;> nlinarith

theorem phi_source_support {Y x : ℝ} (hY : 1 ≤ Y) (hx : x ∈ Function.support (phi Y)) :
    Real.exp (-10) ≤ Y * x ∧ Y * x ≤ Real.exp 10 ∧ x ≤ 1 / 100 := by
  have hb := phi_support_small hY hx
  have he : (1000 : ℝ) ≤ Real.exp 10 := by
    calc
      1000 ≤ (2 : ℝ) ^ 10 := by norm_num
      _ ≤ (Real.exp 1) ^ 10 := pow_le_pow_left₀ (by norm_num) Real.exp_one_gt_two.le _
      _ = Real.exp 10 := by rw [← Real.exp_nat_mul]; norm_num
  have hn : Real.exp (-10) ≤ 1 / 1000 := by
    rw [Real.exp_neg, ← one_div]
    exact one_div_le_one_div_of_le (by norm_num) he
  refine ⟨hn.trans hb.2.2.1, ?_, hb.2.1⟩
  linarith [hb.2.2.2]

end
end Erdos287.BesselOrder
end

-- Source: Erdos287/BesselOrder/ExceptionalTransform.lean (github.com/Galuisss/erdos-287-lean) ; modified
section
namespace Erdos287.BesselOrder

noncomputable section

open MeasureTheory Set
open scoped Topology

def sameSignTransform (g : ℝ → ℝ) (t : ℂ) : ℂ :=
  (Real.pi : ℂ) / Complex.sinh ((Real.pi : ℂ) * t) *
    ∫ x in Ioi (0 : ℝ),
      (Complex.besselJ (2 * Complex.I * t) x - Complex.besselJ (-2 * Complex.I * t) x) /
        (2 * Complex.I) * (g x / x : ℂ)

def exceptionalTransform (Y r : ℝ) : ℝ :=
  -(Real.pi / (2 * Real.sin (Real.pi * r))) * logAverage Y (besselDifference r)

lemma sin_exceptional_pos {r : ℝ} (hr : 0 < r) (hr' : r ≤ 7 / 64) :
    0 < Real.sin (Real.pi * r) :=
  Real.sin_pos_of_pos_of_lt_pi (by positivity) (by nlinarith [Real.pi_pos])

lemma besselDifference_eq_ofReal {x r : ℝ} (hx : 0 < x)
    (hr : 0 ≤ r) (hr' : r ≤ 7 / 64) :
    Complex.besselJ (-2 * r : ℝ) x - Complex.besselJ (2 * r : ℝ) x =
      (besselDifference r x : ℂ) := by
  rw [besselJ_eq_ofReal hx.le (by linarith : -(1 / 4 : ℝ) ≤ -2 * r),
    besselJ_eq_ofReal hx.le (by linarith : -(1 / 4 : ℝ) ≤ 2 * r)]
  unfold besselDifference
  rw [besselJ_eq_ofReal hx.le (by linarith : -(1 / 4 : ℝ) ≤ -2 * r),
    besselJ_eq_ofReal hx.le (by linarith : -(1 / 4 : ℝ) ≤ 2 * r)]
  simp

theorem sameSignTransform_exceptional {Y r : ℝ} (hY : 0 < Y)
    (hr : 0 < r) (hr' : r ≤ 7 / 64) :
    sameSignTransform (phi Y) ((r : ℂ) * Complex.I) = (exceptionalTransform Y r : ℂ) := by
  have hord₁ : 2 * Complex.I * ((r : ℂ) * Complex.I) = ((-2 * r : ℝ) : ℂ) := by
    push_cast
    ring_nf
    simp [Complex.I_sq]
  have hord₂ : -2 * Complex.I * ((r : ℂ) * Complex.I) = ((2 * r : ℝ) : ℂ) := by
    push_cast
    ring_nf
    simp [Complex.I_sq]
  have hsinh : Complex.sinh ((Real.pi : ℂ) * ((r : ℂ) * Complex.I)) =
      (Real.sin (Real.pi * r) : ℂ) * Complex.I := by
    rw [← mul_assoc, Complex.sinh_mul_I, ← Complex.ofReal_mul, ← Complex.ofReal_sin]
  have hsin : (Real.sin (Real.pi * r) : ℂ) ≠ 0 := by
    exact_mod_cast (sin_exceptional_pos hr hr').ne'
  rw [sameSignTransform, hord₁, hord₂, hsinh]
  have hint : (∫ x in Ioi (0 : ℝ),
      (Complex.besselJ (-2 * r : ℝ) x - Complex.besselJ (2 * r : ℝ) x) /
        (2 * Complex.I) * (phi Y x / x : ℂ)) =
      ((∫ x in Ioi (0 : ℝ), phi Y x / x * besselDifference r x : ℝ) : ℂ) /
        (2 * Complex.I) := by
    calc
      _ = ∫ x in Ioi (0 : ℝ),
          ((phi Y x / x * besselDifference r x : ℝ) : ℂ) / (2 * Complex.I) := by
        apply setIntegral_congr_fun measurableSet_Ioi
        intro x hx
        dsimp only
        rw [besselDifference_eq_ofReal (show 0 < x from hx) hr.le hr']
        push_cast
        ring
      _ = _ := by
        simp_rw [div_eq_mul_inv]
        rw [integral_mul_const]
        congr 1
        convert! integral_complex_ofReal (μ := volume.restrict (Ioi (0 : ℝ)))
          (f := fun x ↦ phi Y x * x⁻¹ * besselDifference r x) using 1
  rw [hint, exceptionalTransform, logAverage_eq_integral hY]
  push_cast
  field_simp [hsin, Complex.I_ne_zero]
  ring_nf
  simp [Complex.I_sq]

theorem neg_exceptionalTransform_lower {Y r : ℝ} (hY : 1 ≤ Y)
    (hr : 0 < r) (hr' : r ≤ 7 / 64) :
    Y ^ (2 * r) / 16 ≤ -exceptionalTransform Y r := by
  have hs := sin_exceptional_pos hr hr'
  have hcoef : 0 < Real.pi / (2 * Real.sin (Real.pi * r)) := by positivity
  have hc : (1 / 2 : ℝ) ≤ Real.pi / (2 * Real.sin (Real.pi * r)) * r := by
    rw [div_mul_eq_mul_div]
    apply (le_div_iff₀ (by positivity : 0 < 2 * Real.sin (Real.pi * r))).mpr
    nlinarith [Real.sin_le (show 0 ≤ Real.pi * r by positivity)]
  have hlow := logAverage_besselDifference_lower hY hr.le hr'
  have hm := mul_le_mul_of_nonneg_left hlow hcoef.le
  have hp : 0 < Y ^ (2 * r) := Real.rpow_pos_of_pos (by linarith) _
  have hmc := mul_le_mul_of_nonneg_right hc hp.le
  unfold exceptionalTransform
  nlinarith

theorem exceptionalTransform_neg {Y r : ℝ} (hY : 1 ≤ Y)
    (hr : 0 < r) (hr' : r ≤ 7 / 64) : exceptionalTransform Y r < 0 := by
  have h := neg_exceptionalTransform_lower hY hr hr'
  have hp : 0 < Y ^ (2 * r) := Real.rpow_pos_of_pos (by linarith) _
  linarith

def sameSignSpectralWeight (g : ℝ → ℝ) (t : ℂ) : ℂ :=
  sameSignTransform g t / Complex.cosh ((Real.pi : ℂ) * t)

lemma cos_exceptional_pos {r : ℝ} (hr : 0 ≤ r) (hr' : r ≤ 7 / 64) :
    0 < Real.cos (Real.pi * r) := by
  apply Real.cos_pos_of_mem_Ioo
  constructor <;> nlinarith [Real.pi_pos]

theorem sameSignSpectralWeight_exceptional_lower {Y r : ℝ} (hY : 1 ≤ Y)
    (hr : 0 < r) (hr' : r ≤ 7 / 64) :
    (sameSignSpectralWeight (phi Y) ((r : ℂ) * Complex.I)).re < 0 ∧
      Y ^ (2 * r) / 16 ≤ ‖sameSignSpectralWeight (phi Y) ((r : ℂ) * Complex.I)‖ := by
  have hc := cos_exceptional_pos hr.le hr'
  have ht := exceptionalTransform_neg hY hr hr'
  have hcosh : Complex.cosh ((Real.pi : ℂ) * ((r : ℂ) * Complex.I)) =
      (Real.cos (Real.pi * r) : ℂ) := by
    rw [← mul_assoc, Complex.cosh_mul_I, ← Complex.ofReal_mul, ← Complex.ofReal_cos]
  rw [sameSignSpectralWeight, sameSignTransform_exceptional (by linarith) hr hr', hcosh,
    ← Complex.ofReal_div]
  constructor
  · change exceptionalTransform Y r / Real.cos (Real.pi * r) < 0
    exact div_neg_of_neg_of_pos ht hc
  · rw [Complex.norm_real, Real.norm_eq_abs, abs_of_neg (div_neg_of_neg_of_pos ht hc)]
    have hlo := neg_exceptionalTransform_lower hY hr hr'
    have hle : -exceptionalTransform Y r ≤ -exceptionalTransform Y r / Real.cos (Real.pi * r) := by
      apply (le_div_iff₀ hc).mpr
      have hh := mul_le_mul_of_nonneg_left (Real.cos_le_one (Real.pi * r)) (by linarith : 0 ≤ -exceptionalTransform Y r)
      simpa using hh
    rw [← neg_div]
    exact hlo.trans hle

end
end Erdos287.BesselOrder
end

-- Source: Erdos287/BesselOrder.lean (github.com/Galuisss/erdos-287-lean) ; modified
section

end

-- Source: Erdos287/BesselTransform/Basic.lean (github.com/Galuisss/erdos-287-lean) ; modified
section
namespace Erdos287.BesselTransform

noncomputable section

open MeasureTheory Set
open scoped Topology ContDiff BigOperators

structure LogTest (Y : ℝ) where
  profile : ℝ → ℂ
  smooth : ContDiff ℝ ∞ profile
  compact : HasCompactSupport profile
  window : ∀ u ∈ Function.support profile,
    Real.exp (-10) ≤ Y * Real.exp u ∧ Y * Real.exp u ≤ Real.exp 10 ∧ Real.exp u ≤ 1 / 100

def LogTest.physical {Y : ℝ} (g : LogTest Y) (x : ℝ) : ℂ :=
  if 0 < x then g.profile (Real.log x) else 0

def sameSignTransform (g : ℝ → ℂ) (t : ℂ) : ℂ :=
  if t = 0 then
    ∫ x in Ioi (0 : ℝ), 2 * deriv (fun z : ℂ ↦ Complex.besselJ z x) 0 * (g x / (x : ℂ))
  else
    (Real.pi : ℂ) / Complex.sinh ((Real.pi : ℂ) * t) *
      ∫ x in Ioi (0 : ℝ),
        (Complex.besselJ (2 * Complex.I * t) x - Complex.besselJ (-2 * Complex.I * t) x) /
          (2 * Complex.I) * (g x / (x : ℂ))

lemma sameSignTransform_ofReal (g : ℝ → ℝ) {t : ℂ} (ht : t ≠ 0) :
    sameSignTransform (fun x ↦ (g x : ℂ)) t = BesselOrder.sameSignTransform g t := by
  rw [sameSignTransform, ite_eq_right ht]
  rfl

def derivativeBudget {Y : ℝ} (g : LogTest Y) : ℝ :=
  ∑ j ∈ Finset.range 7, ∫ u : ℝ, ‖iteratedDeriv j g.profile u‖

lemma LogTest.iteratedDeriv_compact {Y : ℝ} (g : LogTest Y) (j : ℕ) :
    HasCompactSupport (iteratedDeriv j g.profile) := by
  induction j with
  | zero => exact g.compact
  | succ j ih =>
    rw [iteratedDeriv_succ]
    exact ih.deriv

lemma LogTest.iteratedDeriv_integrable {Y : ℝ} (g : LogTest Y) (j : ℕ) :
    Integrable (iteratedDeriv j g.profile) :=
  (ContDiff.continuous_iteratedDeriv j g.smooth (by simp)).integrable_of_hasCompactSupport
    (g.iteratedDeriv_compact j)

lemma LogTest.integrable {Y : ℝ} (g : LogTest Y) : Integrable g.profile :=
  g.smooth.continuous.integrable_of_hasCompactSupport g.compact

lemma derivativeBudget_nonneg {Y : ℝ} (g : LogTest Y) : 0 ≤ derivativeBudget g := by
  apply Finset.sum_nonneg
  intro j _
  exact integral_nonneg fun _ ↦ norm_nonneg _

lemma integral_norm_le_derivativeBudget {Y : ℝ} (g : LogTest Y) :
    (∫ u : ℝ, ‖g.profile u‖) ≤ derivativeBudget g := by
  have h := Finset.single_le_sum
    (s := Finset.range 7) (f := fun j : ℕ ↦ ∫ u : ℝ, ‖iteratedDeriv j g.profile u‖)
    (fun j _ ↦ integral_nonneg fun _ ↦ norm_nonneg _) (by norm_num : 0 ∈ Finset.range 7)
  simpa [derivativeBudget] using h

end
end Erdos287.BesselTransform
end

-- Source: Erdos287/BesselTransform/KBasic.lean (github.com/Galuisss/erdos-287-lean) ; modified
section
namespace Erdos287.BesselTransform

noncomputable section

open MeasureTheory Set
open scoped Topology

def kIntegrand (ν : ℂ) (x v : ℝ) : ℂ :=
  (Real.exp (-x * Real.cosh v) : ℂ) * Complex.cosh (ν * (v : ℂ))

def K (ν : ℂ) (x : ℝ) : ℂ := ∫ v in Ici (0 : ℝ), kIntegrand ν x v

lemma norm_cosh_le_real_cosh (z : ℂ) : ‖Complex.cosh z‖ ≤ Real.cosh z.re := by
  rw [Complex.cosh, Real.cosh_eq, norm_div]
  norm_num only [show ‖(2 : ℂ)‖ = (2 : ℝ) by norm_num]
  apply div_le_div_of_nonneg_right _ (by norm_num)
  have h := norm_add_le (Complex.exp z) (Complex.exp (-z))
  simpa only [Complex.norm_exp, Complex.neg_re] using h

lemma continuous_kIntegrand (ν : ℂ) (x : ℝ) : Continuous (kIntegrand ν x) := by
  unfold kIntegrand
  fun_prop

lemma norm_kIntegrand_le (ν : ℂ) (x v : ℝ) :
    ‖kIntegrand ν x v‖ ≤ SpectralKernel.integrand ν.re x v := by
  rw [kIntegrand, norm_mul, Complex.norm_of_nonneg (Real.exp_pos _).le]
  have h := norm_cosh_le_real_cosh (ν * (v : ℂ))
  simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero] at h
  exact mul_le_mul_of_nonneg_left h (Real.exp_pos _).le

theorem integrable_kIntegrand (ν : ℂ) {x : ℝ} (hx : 0 < x) :
    IntegrableOn (kIntegrand ν x) (Ici 0) := by
  apply (SpectralKernel.integrable_integrand ν.re hx).mono'
    (continuous_kIntegrand ν x).aestronglyMeasurable
  exact Filter.Eventually.of_forall (norm_kIntegrand_le ν x)

lemma norm_K_le_realK (ν : ℂ) {x : ℝ} (hx : 0 < x) :
    ‖K ν x‖ ≤ SpectralKernel.K ν.re x := by
  calc
    _ ≤ ∫ v in Ici (0 : ℝ), ‖kIntegrand ν x v‖ := norm_integral_le_integral_norm _
    _ ≤ ∫ v in Ici (0 : ℝ), SpectralKernel.integrand ν.re x v :=
      integral_mono (integrable_kIntegrand ν hx).norm (SpectralKernel.integrable_integrand ν.re hx)
        (norm_kIntegrand_le ν x)
    _ = _ := rfl

theorem K_ofReal (r x : ℝ) : K (r : ℂ) x = (SpectralKernel.K r x : ℂ) := by
  rw [K, SpectralKernel.K, ← integral_complex_ofReal]
  apply setIntegral_congr_fun measurableSet_Ici
  intro v _
  unfold kIntegrand SpectralKernel.integrand
  push_cast
  rfl

theorem K_imag (y x : ℝ) :
    K ((y : ℂ) * Complex.I) x =
      ((∫ v in Ici (0 : ℝ), Real.exp (-x * Real.cosh v) * Real.cos (y * v) : ℝ) : ℂ) := by
  rw [K, ← integral_complex_ofReal]
  apply setIntegral_congr_fun measurableSet_Ici
  intro v _
  unfold kIntegrand
  have he : (y : ℂ) * Complex.I * (v : ℂ) = ((y * v : ℝ) : ℂ) * Complex.I := by push_cast; ring
  rw [he, Complex.cosh_mul_I, ← Complex.ofReal_cos]
  push_cast
  rfl

def oppositeSignTransform (g : ℝ → ℂ) (t : ℂ) : ℂ :=
  (4 / Real.pi : ℂ) * Complex.cosh ((Real.pi : ℂ) * t) *
    ∫ x in Ioi (0 : ℝ), K (2 * Complex.I * t) x * (g x / (x : ℂ))

def oppositeSignKernel (t : ℂ) (x : ℝ) : ℂ :=
  (4 / Real.pi : ℂ) * Complex.cosh ((Real.pi : ℂ) * t) * K (2 * Complex.I * t) x

lemma oppositeSignTransform_eq_logIntegral {Y : ℝ} (g : LogTest Y) (t : ℂ) :
    oppositeSignTransform g.physical t =
      ∫ u : ℝ, oppositeSignKernel t (Real.exp u) * g.profile u := by
  rw [oppositeSignTransform, ← integral_const_mul]
  calc
    _ = ∫ x in Ioi (0 : ℝ), x⁻¹ •
        (oppositeSignKernel t (Real.exp (Real.log x)) * g.profile (Real.log x)) := by
      apply setIntegral_congr_fun measurableSet_Ioi
      intro x hx
      have hxp : 0 < x := hx
      simp only [LogTest.physical, ite_eq_left hxp, Real.exp_log hxp, oppositeSignKernel,
        Algebra.smul_def]
      push_cast
      ring_nf; rfl
    _ = _ := by
      convert! integral_comp_log_Ioi_zero
        (fun u ↦ oppositeSignKernel t (Real.exp u) * g.profile u) using 1

end
end Erdos287.BesselTransform
end

-- Source: Erdos287/BesselConnection/Schlafli.lean (github.com/Galuisss/erdos-287-lean) ; modified
section
namespace Erdos287.BesselConnection

noncomputable section

open MeasureTheory Set Filter
open scoped Topology ComplexConjugate

open BesselTransform

def wholeIntegrand (ν : ℂ) (x v : ℝ) : ℂ :=
  (Real.exp (-x * Real.cosh v) : ℂ) * Complex.exp (ν * (v : ℂ))

lemma wholeIntegrand_pair (ν : ℂ) (x v : ℝ) :
    wholeIntegrand ν x v + wholeIntegrand ν x (-v) = 2 * kIntegrand ν x v := by
  simp only [wholeIntegrand, kIntegrand, Real.cosh_neg, Complex.ofReal_neg,
    mul_neg, Complex.cosh]
  ring

lemma norm_wholeIntegrand_le (ν : ℂ) (x v : ℝ) :
    ‖wholeIntegrand ν x v‖ ≤ 2 * SpectralKernel.integrand ν.re x v := by
  simp only [wholeIntegrand, norm_mul, Complex.norm_of_nonneg (Real.exp_pos _).le,
    Complex.norm_exp, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero,
    sub_zero, SpectralKernel.integrand]
  have h : Real.exp (ν.re * v) ≤ 2 * Real.cosh (ν.re * v) := by
    rw [Real.cosh_eq]
    linarith [Real.exp_pos (-(ν.re * v))]
  nlinarith [mul_le_mul_of_nonneg_left h (Real.exp_pos (-x * Real.cosh v)).le]

lemma integrable_real_whole_majorant (r : ℝ) {x : ℝ} (hx : 0 < x) :
    Integrable (SpectralKernel.integrand r x) := by
  apply Integrable.mono' ((integrable_exp_neg_mul_sq (show 0 < x / 8 by positivity)).const_mul
    (Real.exp (2 * r ^ 2 / x))) (SpectralKernel.continuous_integrand r x).aestronglyMeasurable
  filter_upwards with t
  rw [Real.norm_eq_abs, abs_of_nonneg (SpectralKernel.integrand_nonneg r x t)]
  rcases le_total 0 t with ht | ht
  · exact SpectralKernel.integrand_le_gaussian r hx ht
  · have h := SpectralKernel.integrand_le_gaussian r hx (neg_nonneg.mpr ht)
    have he : SpectralKernel.integrand r x (-t) = SpectralKernel.integrand r x t := by
      simp only [SpectralKernel.integrand, Real.cosh_neg, mul_neg]
    rw [he, neg_sq] at h
    exact h

theorem integrable_wholeIntegrand (ν : ℂ) {x : ℝ} (hx : 0 < x) :
    Integrable (wholeIntegrand ν x) := by
  apply ((integrable_real_whole_majorant ν.re hx).const_mul 2).mono'
    (by unfold wholeIntegrand; fun_prop)
  exact Eventually.of_forall (norm_wholeIntegrand_le ν x)

theorem integral_wholeIntegrand (ν : ℂ) {x : ℝ} (hx : 0 < x) :
    (∫ v : ℝ, wholeIntegrand ν x v) = 2 * K ν x := by
  have hF := integrable_wholeIntegrand ν hx
  have hn : (∫ v in Ioi (0 : ℝ), wholeIntegrand ν x (-v)) =
      ∫ v in Iic (0 : ℝ), wholeIntegrand ν x v := by
    simpa only [neg_zero] using integral_comp_neg_Ioi 0 (wholeIntegrand ν x)
  calc
    _ = (∫ v in Iic (0 : ℝ), wholeIntegrand ν x v) +
        ∫ v in Ioi (0 : ℝ), wholeIntegrand ν x v :=
      (intervalIntegral.integral_Iic_add_Ioi hF.integrableOn hF.integrableOn).symm
    _ = ∫ v in Ioi (0 : ℝ), wholeIntegrand ν x v + wholeIntegrand ν x (-v) := by
      rw [integral_add hF.integrableOn hF.comp_neg.integrableOn, hn, add_comm]
    _ = ∫ v in Ioi (0 : ℝ), 2 * kIntegrand ν x v := by
      apply setIntegral_congr_fun measurableSet_Ioi
      intro v _
      exact wholeIntegrand_pair ν x v
    _ = _ := by
      rw [integral_const_mul, ← integral_Ici_eq_integral_Ioi]
      rfl

def schlafliIntegrand (ν : ℂ) (x t : ℝ) : ℂ :=
  (Real.exp (-(x / 2) * (t + t⁻¹)) : ℂ) * (t : ℂ) ^ (ν - 1)

lemma exp_smul_schlafliIntegrand (ν : ℂ) (x v : ℝ) :
    Real.exp v • schlafliIntegrand ν x (Real.exp v) = wholeIntegrand ν x v := by
  have he : (Real.exp v : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (Real.exp_ne_zero v)
  have hpow : (Real.exp v : ℂ) ^ (ν - 1) =
      Complex.exp ((v : ℂ) * (ν - 1)) := by
    rw [Complex.cpow_def_of_ne_zero he, ← Complex.ofReal_log (Real.exp_pos v).le,
      Real.log_exp]
  have hcosh : -(x / 2) * (Real.exp v + (Real.exp v)⁻¹) = -x * Real.cosh v := by
    rw [Real.cosh_eq, Real.exp_neg]
    ring
  simp only [schlafliIntegrand, hcosh, hpow, wholeIntegrand, Algebra.smul_def]
  have hexp : (Real.exp v : ℂ) * Complex.exp ((v : ℂ) * (ν - 1)) =
      Complex.exp (ν * (v : ℂ)) := by
    rw [Complex.ofReal_exp, ← Complex.exp_add]
    congr 1
    ring
  linear_combination (Real.exp (-x * Real.cosh v) : ℂ) * hexp

theorem integral_schlafliIntegrand (ν : ℂ) {x : ℝ} (hx : 0 < x) :
    (∫ t in Ioi (0 : ℝ), schlafliIntegrand ν x t) = 2 * K ν x := by
  rw [← integral_comp_exp]
  simpa only [exp_smul_schlafliIntegrand] using integral_wholeIntegrand ν hx

def scaledIntegrand (ν : ℂ) (x u : ℝ) : ℂ :=
  (Real.exp (-u - (x / 2) ^ 2 / u) : ℂ) * (u : ℂ) ^ (ν - 1)

lemma scaledIntegrand_mul {ν : ℂ} {x : ℝ} (hx : 0 < x) {t : ℝ} (ht : 0 < t) :
    scaledIntegrand ν x (x / 2 * t) =
      ((x / 2 : ℝ) : ℂ) ^ (ν - 1) * schlafliIntegrand ν x t := by
  have ha : (x / 2 : ℝ) ≠ 0 := by positivity
  have he : -(x / 2 * t) - (x / 2) ^ 2 / (x / 2 * t) =
      -(x / 2) * (t + t⁻¹) := by field_simp; ring
  simp only [scaledIntegrand, he, Complex.ofReal_mul,
    Complex.mul_cpow_ofReal_nonneg (show 0 ≤ x / 2 by positivity) ht.le,
    schlafliIntegrand]
  ring

theorem integral_scaledIntegrand (ν : ℂ) {x : ℝ} (hx : 0 < x) :
    (∫ u in Ioi (0 : ℝ), scaledIntegrand ν x u) =
      2 * ((x / 2 : ℝ) : ℂ) ^ ν * K ν x := by
  have ha : 0 < x / 2 := by positivity
  have hscale := integral_comp_mul_left_Ioi' (scaledIntegrand ν x) 0 ha
  simp only [mul_zero] at hscale
  rw [← hscale]
  calc
    _ = (x / 2) • ∫ t in Ioi (0 : ℝ),
        ((x / 2 : ℝ) : ℂ) ^ (ν - 1) * schlafliIntegrand ν x t := by
      congr 1
      exact setIntegral_congr_fun measurableSet_Ioi (fun t ht => scaledIntegrand_mul hx ht)
    _ = _ := by
      rw [integral_const_mul, integral_schlafliIntegrand ν hx, Algebra.smul_def,
        Complex.cpow_sub _ _ (Complex.ofReal_ne_zero.mpr ha.ne'), Complex.cpow_one]
      have hc : ((x / 2 : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ha.ne'
      change ((x / 2 : ℝ) : ℂ) * _ = _
      field_simp

end
end Erdos287.BesselConnection
end

-- Source: Erdos287/BesselTransform/KDeriv.lean (github.com/Galuisss/erdos-287-lean) ; modified
section
namespace Erdos287.BesselTransform

noncomputable section

open MeasureTheory Set Filter
open scoped Topology

def kCosine0 (y x v : ℝ) : ℝ := Real.exp (-x * Real.cosh v) * Real.cos (y * v)
def kCosine1 (y x v : ℝ) : ℝ := -Real.cosh v * kCosine0 y x v
def kCosine2 (y x v : ℝ) : ℝ := Real.cosh v ^ 2 * kCosine0 y x v

def kCosine (y x : ℝ) : ℝ := ∫ v in Ici (0 : ℝ), kCosine0 y x v
def kCosineDeriv (y x : ℝ) : ℝ := ∫ v in Ici (0 : ℝ), kCosine1 y x v
def kCosineDeriv2 (y x : ℝ) : ℝ := ∫ v in Ici (0 : ℝ), kCosine2 y x v

lemma K_imag_eq_kCosine (y x : ℝ) : K ((y : ℂ) * Complex.I) x = (kCosine y x : ℂ) :=
  K_imag y x

lemma continuous_kCosine0 (y x : ℝ) : Continuous (kCosine0 y x) := by unfold kCosine0; fun_prop
lemma continuous_kCosine1 (y x : ℝ) : Continuous (kCosine1 y x) := by unfold kCosine1 kCosine0; fun_prop
lemma continuous_kCosine2 (y x : ℝ) : Continuous (kCosine2 y x) := by unfold kCosine2 kCosine0; fun_prop

lemma abs_kCosine0_le {a x : ℝ} (hax : a ≤ x) (y v : ℝ) :
    |kCosine0 y x v| ≤ Real.exp (-a * Real.cosh v) := by
  rw [kCosine0, abs_mul, abs_of_pos (Real.exp_pos _)]
  calc
    _ ≤ Real.exp (-x * Real.cosh v) * 1 :=
      mul_le_mul_of_nonneg_left (Real.abs_cos_le_one _) (Real.exp_pos _).le
    _ ≤ _ := by rw [mul_one]; apply Real.exp_le_exp.mpr; nlinarith [Real.cosh_pos v]

lemma abs_kCosine1_le {a x : ℝ} (hax : a ≤ x) (y v : ℝ) :
    |kCosine1 y x v| ≤ SpectralKernel.integrand 1 a v := by
  rw [kCosine1, abs_mul, abs_neg, abs_of_pos (Real.cosh_pos _)]
  have h := mul_le_mul_of_nonneg_left (abs_kCosine0_le hax y v) (Real.cosh_pos v).le
  simpa only [SpectralKernel.integrand, one_mul, mul_one, mul_comm] using h

lemma abs_kCosine2_le {a x : ℝ} (hax : a ≤ x) (y v : ℝ) :
    |kCosine2 y x v| ≤ SpectralKernel.integrand 2 a v := by
  rw [kCosine2, abs_mul, abs_pow, abs_of_pos (Real.cosh_pos _)]
  have hcosh : Real.cosh v ^ 2 ≤ Real.cosh (2 * v) := by
    rw [Real.cosh_two_mul]
    nlinarith [sq_nonneg (Real.sinh v)]
  calc
    _ ≤ Real.cosh v ^ 2 * Real.exp (-a * Real.cosh v) :=
      mul_le_mul_of_nonneg_left (abs_kCosine0_le hax y v) (sq_nonneg _)
    _ ≤ _ := by
      have h := mul_le_mul_of_nonneg_right hcosh (Real.exp_pos (-a * Real.cosh v)).le
      simpa only [SpectralKernel.integrand, mul_comm] using h

lemma integrable_kCosine0 (y : ℝ) {x : ℝ} (hx : 0 < x) : IntegrableOn (kCosine0 y x) (Ici 0) := by
  apply (SpectralKernel.integrable_integrand 0 hx).mono' (continuous_kCosine0 y x).aestronglyMeasurable
  apply Eventually.of_forall
  intro v
  simpa only [Real.norm_eq_abs, SpectralKernel.integrand, zero_mul, Real.cosh_zero, mul_one] using
    abs_kCosine0_le (le_refl x) y v

lemma integrable_kCosine1 (y : ℝ) {x : ℝ} (hx : 0 < x) : IntegrableOn (kCosine1 y x) (Ici 0) := by
  apply (SpectralKernel.integrable_integrand 1 hx).mono' (continuous_kCosine1 y x).aestronglyMeasurable
  exact Eventually.of_forall (fun v ↦ by simpa only [Real.norm_eq_abs] using abs_kCosine1_le (le_refl x) y v)

lemma integrable_kCosine2 (y : ℝ) {x : ℝ} (hx : 0 < x) : IntegrableOn (kCosine2 y x) (Ici 0) := by
  apply (SpectralKernel.integrable_integrand 2 hx).mono' (continuous_kCosine2 y x).aestronglyMeasurable
  exact Eventually.of_forall (fun v ↦ by simpa only [Real.norm_eq_abs] using abs_kCosine2_le (le_refl x) y v)

lemma hasDerivAt_kCosine0 (y x v : ℝ) :
    HasDerivAt (fun x : ℝ ↦ kCosine0 y x v) (kCosine1 y x v) x := by
  have hd := (((hasDerivAt_id x).mul_const (Real.cosh v)).neg.exp).mul_const (Real.cos (y * v))
  change HasDerivAt (fun x : ℝ ↦ Real.exp (-x * Real.cosh v) * Real.cos (y * v)) _ x
  convert! hd using 1
  · funext s
    simp only [Pi.neg_apply, id_eq, neg_mul]
  · simp only [kCosine1, kCosine0, Pi.neg_apply, id_eq, one_mul, neg_mul]
    ring

lemma hasDerivAt_kCosine1 (y x v : ℝ) :
    HasDerivAt (fun x : ℝ ↦ kCosine1 y x v) (kCosine2 y x v) x := by
  have hd := (hasDerivAt_kCosine0 y x v).const_mul (-Real.cosh v)
  change HasDerivAt (fun x : ℝ ↦ -Real.cosh v * kCosine0 y x v) _ x
  convert! hd using 1
  dsimp [kCosine2, kCosine1]
  ring

theorem hasDerivAt_kCosine (y : ℝ) {x : ℝ} (hx : 0 < x) :
    HasDerivAt (kCosine y) (kCosineDeriv y x) x := by
  have hn : Icc (x / 2) (2 * x) ∈ 𝓝 x := Icc_mem_nhds (by linarith) (by linarith)
  have h := hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (μ := volume.restrict (Ici (0 : ℝ))) (F := fun x v : ℝ ↦ kCosine0 y x v)
    (F' := fun x v : ℝ ↦ kCosine1 y x v)
    (bound := SpectralKernel.integrand 1 (x / 2)) hn
    (Eventually.of_forall (fun s ↦ (continuous_kCosine0 y s).aestronglyMeasurable))
    (integrable_kCosine0 y hx) (continuous_kCosine1 y x).aestronglyMeasurable
    (Eventually.of_forall (fun v s hs ↦ by
      simpa only [Real.norm_eq_abs] using abs_kCosine1_le hs.1 y v))
    (SpectralKernel.integrable_integrand 1 (by positivity))
    (Eventually.of_forall (fun v s _ ↦ hasDerivAt_kCosine0 y s v))
  exact h.2

theorem hasDerivAt_kCosineDeriv (y : ℝ) {x : ℝ} (hx : 0 < x) :
    HasDerivAt (kCosineDeriv y) (kCosineDeriv2 y x) x := by
  have hn : Icc (x / 2) (2 * x) ∈ 𝓝 x := Icc_mem_nhds (by linarith) (by linarith)
  have h := hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (μ := volume.restrict (Ici (0 : ℝ))) (F := fun x v : ℝ ↦ kCosine1 y x v)
    (F' := fun x v : ℝ ↦ kCosine2 y x v)
    (bound := SpectralKernel.integrand 2 (x / 2)) hn
    (Eventually.of_forall (fun s ↦ (continuous_kCosine1 y s).aestronglyMeasurable))
    (integrable_kCosine1 y hx) (continuous_kCosine2 y x).aestronglyMeasurable
    (Eventually.of_forall (fun v s hs ↦ by
      simpa only [Real.norm_eq_abs] using abs_kCosine2_le hs.1 y v))
    (SpectralKernel.integrable_integrand 2 (by positivity))
    (Eventually.of_forall (fun v s _ ↦ hasDerivAt_kCosine1 y s v))
  exact h.2

end
end Erdos287.BesselTransform
end

-- Source: Erdos287/BesselConnection/Continuation.lean (github.com/Galuisss/erdos-287-lean) ; modified
section
namespace Erdos287.BesselConnection

noncomputable section

open Set Filter
open scoped Topology

def orderStrip : Set ℂ := {ν | -(1 / 2 : ℝ) < ν.re ∧ ν.re < 1 / 2}

lemma isOpen_orderStrip : IsOpen orderStrip := by
  rw [orderStrip, Set.ofPred_and]
  exact (isOpen_lt continuous_const Complex.continuous_re).inter
    (isOpen_lt Complex.continuous_re continuous_const)

lemma convex_orderStrip : Convex ℝ orderStrip :=
  (convex_halfSpace_gt Complex.reLm.isLinear (-(1 / 2 : ℝ))).inter
    (convex_halfSpace_lt Complex.reLm.isLinear (1 / 2 : ℝ))

lemma orderStrip_subset_orderDomain : orderStrip ⊆ BesselSeries.orderDomain := fun _ h => h.1

@[simp] lemma neg_mem_orderStrip {ν : ℂ} : -ν ∈ orderStrip ↔ ν ∈ orderStrip := by
  simp only [orderStrip, mem_ofPred_eq, Complex.neg_re]
  constructor <;> rintro ⟨h1, h2⟩ <;> constructor <;> linarith

theorem eq_one_on_orderStrip {W : ℂ → ℂ} (hW : AnalyticOnNhd ℂ W orderStrip)
    (hpos : ∀ ν ∈ orderStrip, 0 < ν.re → W ν = 1) :
    ∀ ν ∈ orderStrip, W ν = 1 := by
  have hbase : (1 / 4 : ℂ) ∈ orderStrip := by norm_num [orderStrip]
  have hpositive : (1 / 4 : ℂ) ∈ {ν : ℂ | 0 < ν.re} := by norm_num
  have hn : orderStrip ∩ {ν : ℂ | 0 < ν.re} ∈ 𝓝 (1 / 4 : ℂ) :=
    (isOpen_orderStrip.inter (isOpen_lt continuous_const Complex.continuous_re)).mem_nhds
      ⟨hbase, hpositive⟩
  have he : W =ᶠ[𝓝 (1 / 4 : ℂ)] fun _ => (1 : ℂ) := by
    filter_upwards [hn] with ν hν
    exact hpos ν hν.1 hν.2
  exact hW.eqOn_of_preconnected_of_eventuallyEq analyticOnNhd_const
    convex_orderStrip.isPreconnected hbase he

end
end Erdos287.BesselConnection
end

-- Source: Erdos287/BesselConnection/ProbeLog.lean (github.com/Galuisss/erdos-287-lean) ; modified
section
namespace Erdos287.SpectralProbe

noncomputable section

open MeasureTheory Set Filter
open scoped Topology

def logRaw (v : ℝ) : ℝ := raw (Real.exp v)
def logProbe (v : ℝ) : ℝ := probeR (Real.exp v)
def logPhase (k v : ℝ) : ℂ := Complex.exp (((k * v : ℝ) : ℂ) * Complex.I)
def probeFourier (k : ℝ) : ℂ :=
  ∫ v in Icc (0 : ℝ) (Real.log 2), (logProbe v : ℂ) * logPhase k v

def hardFourier (k : ℝ) : ℂ := ∫ v in Icc (0 : ℝ) (Real.log 2), logPhase k v

lemma continuous_logRaw : Continuous logRaw := raw_contDiff.continuous.comp Real.continuous_exp
lemma continuous_logProbe : Continuous logProbe :=
  (raw_contDiff.continuous.div_const mass).comp Real.continuous_exp
lemma continuous_logPhase (k : ℝ) : Continuous (logPhase k) := by unfold logPhase; fun_prop

lemma logRaw_support {v : ℝ} (hv : logRaw v ≠ 0) : 0 ≤ v ∧ v ≤ Real.log 2 := by
  have h := raw_support hv
  exact ⟨by simpa using Real.log_le_log (by norm_num : (0 : ℝ) < 1) h.1,
    by simpa using Real.log_le_log (Real.exp_pos v) h.2⟩

lemma logRaw_bounds (v : ℝ) : 0 ≤ logRaw v ∧ logRaw v ≤ 1 := raw_bounds _
lemma logProbe_nonneg (v : ℝ) : 0 ≤ logProbe v := probeR_nonneg _
lemma log_two_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)

lemma norm_logPhase (k v : ℝ) : ‖logPhase k v‖ = 1 := by
  simp [logPhase, Complex.norm_exp]

lemma integral_logRaw : (∫ v in Icc (0 : ℝ) (Real.log 2), logRaw v) = mass := by
  have hcut : (∫ v : ℝ, logRaw v) = ∫ v in Icc (0 : ℝ) (Real.log 2), logRaw v := by
    rw [← setIntegral_univ]
    apply setIntegral_eq_of_subset_of_forall_sdiff_eq_zero MeasurableSet.univ (subset_univ _)
    intro v hv
    by_contra hz
    exact hv.2 (logRaw_support hz)
  rw [← hcut]
  have he := integral_comp_exp (fun s : ℝ => raw s / s)
  change (∫ v : ℝ, Real.exp v * (raw (Real.exp v) / Real.exp v)) = mass at he
  convert! he using 1
  congr 1
  funext v
  unfold logRaw
  field_simp

lemma integral_logProbe : (∫ v in Icc (0 : ℝ) (Real.log 2), logProbe v) = 1 := by
  change (∫ v in Icc (0 : ℝ) (Real.log 2), logRaw v / mass) = 1
  rw [integral_div, integral_logRaw, div_self mass_pos.ne']

lemma mass_ge_plateau : Real.log (199 / 101) ≤ mass := by
  have hplateau : (∫ s in Icc (101 / 100 : ℝ) (199 / 100), raw s / s) =
      Real.log (199 / 101 : ℝ) := by
    calc
      _ = ∫ s in Icc (101 / 100 : ℝ) (199 / 100), 1 / s :=
        setIntegral_congr_fun measurableSet_Icc (fun s hs => by rw [raw_one hs])
      _ = _ := by
        rw [integral_Icc_eq_integral_Ioc,
          ← intervalIntegral.integral_of_le (by norm_num : (101 / 100 : ℝ) ≤ 199 / 100),
          integral_one_div_of_pos (by norm_num) (by norm_num)]
        congr 1
        norm_num
  rw [← hplateau]
  apply setIntegral_mono_set mass_integrable _
    (Eventually.of_forall (fun s (hs : s ∈ Icc (101 / 100 : ℝ) (199 / 100)) => (show (0 : ℝ) < 101 / 100 by norm_num).trans_le hs.1))
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
  exact div_nonneg (raw_bounds s).1 hs.le

lemma probe_edge_mass_le : Real.log 2 - mass ≤ 1 / 60 := by
  have he : Real.log 2 - Real.log (199 / 101 : ℝ) = Real.log (202 / 199 : ℝ) := by
    rw [← Real.log_div (by norm_num : (2 : ℝ) ≠ 0) (by norm_num : (199 / 101 : ℝ) ≠ 0)]
    norm_num
  calc
    _ ≤ Real.log 2 - Real.log (199 / 101 : ℝ) := sub_le_sub_left mass_ge_plateau _
    _ = _ := he
    _ ≤ (202 / 199 : ℝ) - 1 := Real.log_le_sub_one_of_pos (by norm_num)
    _ ≤ _ := by norm_num

end
end Erdos287.SpectralProbe
end

-- Source: Erdos287/BesselConnection/ProbeFourierBounds.lean (github.com/Galuisss/erdos-287-lean) ; modified
section
namespace Erdos287.SpectralProbe

noncomputable section

open MeasureTheory Set Filter
open scoped Topology

lemma integrable_logPhase (k : ℝ) : IntegrableOn (logPhase k) (Icc 0 (Real.log 2)) :=
  (continuous_logPhase k).continuousOn.integrableOn_compact isCompact_Icc

lemma integrable_logProbe_phase (k : ℝ) :
    IntegrableOn (fun v => (logProbe v : ℂ) * logPhase k v) (Icc 0 (Real.log 2)) :=
  ((Complex.continuous_ofReal.comp continuous_logProbe).mul
    (continuous_logPhase k)).continuousOn.integrableOn_compact isCompact_Icc

lemma integral_log_interval_one : (∫ _v in Icc (0 : ℝ) (Real.log 2), (1 : ℝ)) = Real.log 2 := by
  rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le log_two_pos.le]
  simp

lemma hardFourier_eq {k : ℝ} (hk : k ≠ 0) :
    hardFourier k = (logPhase k (Real.log 2) - 1) / ((k : ℂ) * Complex.I) := by
  have hc : (k : ℂ) * Complex.I ≠ 0 := mul_ne_zero (Complex.ofReal_ne_zero.mpr hk) Complex.I_ne_zero
  have hd (v : ℝ) : HasDerivAt (fun v => logPhase k v / ((k : ℂ) * Complex.I)) (logPhase k v) v := by
    have harg := (((hasDerivAt_id v).const_mul k).ofReal_comp).mul_const Complex.I
    have h := harg.cexp.div_const ((k : ℂ) * Complex.I)
    convert! h using 1
    simp only [logPhase, id_eq, mul_one]
    field_simp [Complex.ofReal_ne_zero.mpr hk]
  rw [hardFourier, integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le log_two_pos.le]
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun v _ => hd v)
    ((continuous_logPhase k).intervalIntegrable 0 (Real.log 2))]
  simp only [logPhase, mul_zero, Complex.ofReal_zero, zero_mul, Complex.exp_zero]
  ring

lemma norm_hardFourier_le {k : ℝ} (hk : k ≠ 0) : ‖hardFourier k‖ ≤ 2 / |k| := by
  rw [hardFourier_eq hk, norm_div, norm_mul, Complex.norm_real, Real.norm_eq_abs,
    Complex.norm_I, mul_one]
  apply div_le_div_of_nonneg_right _ (abs_nonneg k)
  have h := norm_sub_le (logPhase k (Real.log 2)) 1
  norm_num only [norm_logPhase, norm_one] at h
  exact h

lemma norm_edgeFourier_le (k : ℝ) :
    ‖∫ v in Icc (0 : ℝ) (Real.log 2), ((1 - logRaw v : ℝ) : ℂ) * logPhase k v‖ ≤
      Real.log 2 - mass := by
  have hb : IntegrableOn (fun v => 1 - logRaw v) (Icc 0 (Real.log 2)) :=
    (continuous_const.sub continuous_logRaw).continuousOn.integrableOn_compact isCompact_Icc
  have hr : (∫ v in Icc (0 : ℝ) (Real.log 2), 1 - logRaw v) = Real.log 2 - mass := by
    rw [integral_sub (continuous_const.continuousOn.integrableOn_compact isCompact_Icc)
      (continuous_logRaw.continuousOn.integrableOn_compact isCompact_Icc),
      integral_log_interval_one, integral_logRaw]
  rw [← hr]
  apply norm_integral_le_of_norm_le hb
  apply Eventually.of_forall
  intro v
  rw [norm_mul, norm_logPhase, mul_one, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (sub_nonneg.mpr (logRaw_bounds v).2)]

lemma probeFourier_eq_hard_sub_edge (k : ℝ) :
    probeFourier k = (hardFourier k -
      ∫ v in Icc (0 : ℝ) (Real.log 2), ((1 - logRaw v : ℝ) : ℂ) * logPhase k v) / (mass : ℂ) := by
  have hedge : IntegrableOn
      (fun v => ((1 - logRaw v : ℝ) : ℂ) * logPhase k v) (Icc 0 (Real.log 2)) :=
    ((Complex.continuous_ofReal.comp (continuous_const.sub continuous_logRaw)).mul
      (continuous_logPhase k)).continuousOn.integrableOn_compact isCompact_Icc
  rw [hardFourier, ← integral_sub (integrable_logPhase k) hedge, ← integral_div]
  apply setIntegral_congr_fun measurableSet_Icc
  intro v _
  simp only [logProbe, probeR, logRaw, Complex.ofReal_div, Complex.ofReal_sub,
    Complex.ofReal_one]
  ring

lemma norm_probeFourier_le (k : ℝ) (hk : k ≠ 0) :
    ‖probeFourier k‖ ≤ (2 / |k| + (Real.log 2 - mass)) / mass := by
  rw [probeFourier_eq_hard_sub_edge k, norm_div, Complex.norm_of_nonneg mass_pos.le]
  apply div_le_div_of_nonneg_right _ mass_pos.le
  exact (norm_sub_le _ _).trans (add_le_add (norm_hardFourier_le hk) (norm_edgeFourier_le k))

theorem norm_probeFourier_high_lt {k : ℝ} (hk : (39 / 2 : ℝ) ≤ |k|) :
    ‖probeFourier k‖ < 1 / 5 := by
  have hk0 : k ≠ 0 := by intro h; subst k; norm_num at hk
  apply (norm_probeFourier_le k hk0).trans_lt
  apply (div_lt_iff₀ mass_pos).mpr
  have hfrac : 2 / |k| ≤ (4 / 39 : ℝ) := by
    have h := div_le_div_of_nonneg_left (show (0 : ℝ) ≤ 2 by norm_num)
      (show (0 : ℝ) < 39 / 2 by norm_num) hk
    norm_num at h
    exact h
  nlinarith [probe_edge_mass_le, mass_lower]

theorem probeFourier_re_matched {k : ℝ} (hk : |k| ≤ 1 / 2) :
    (9 / 10 : ℝ) ≤ (probeFourier k).re := by
  have he : (probeFourier k).re =
      ∫ v in Icc (0 : ℝ) (Real.log 2), logProbe v * Real.cos (k * v) := by
    change RCLike.re (∫ v in Icc (0 : ℝ) (Real.log 2), (logProbe v : ℂ) * logPhase k v) = _
    rw [← integral_re (integrable_logProbe_phase k)]
    apply setIntegral_congr_fun measurableSet_Icc
    intro v _
    change ((logProbe v : ℂ) * logPhase k v).re = _
    simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
      logPhase, Complex.exp_ofReal_mul_I_re]
  rw [he]
  have hmass : (∫ v in Icc (0 : ℝ) (Real.log 2), (9 / 10 : ℝ) * logProbe v) = 9 / 10 := by
    rw [integral_const_mul, integral_logProbe, mul_one]
  rw [← hmass]
  apply integral_mono_ae
    ((continuous_const.mul continuous_logProbe).continuousOn.integrableOn_compact isCompact_Icc)
    ((continuous_logProbe.mul (by fun_prop)).continuousOn.integrableOn_compact isCompact_Icc)
  filter_upwards [ae_restrict_mem measurableSet_Icc] with v hv
  have hv' : v ≤ (7 / 10 : ℝ) := hv.2.trans (by linarith [Real.log_two_lt_d9])
  have harg : |k * v| ≤ (7 / 20 : ℝ) := by
    rw [abs_mul, abs_of_nonneg hv.1]
    calc
      _ ≤ (1 / 2 : ℝ) * v := mul_le_mul_of_nonneg_right hk hv.1
      _ ≤ _ := by linarith
  have hsq : (k * v) ^ 2 ≤ (7 / 20 : ℝ) ^ 2 := by
    nlinarith [(abs_le.mp harg).1, (abs_le.mp harg).2]
  have hcos : (9 / 10 : ℝ) ≤ Real.cos (k * v) := by
    nlinarith [Real.one_sub_sq_div_two_le_cos (x := k * v)]
  change (9 / 10 : ℝ) * logProbe v ≤ logProbe v * Real.cos (k * v)
  nlinarith [mul_le_mul_of_nonneg_left hcos (logProbe_nonneg v)]

end
end Erdos287.SpectralProbe
end

-- Source: Erdos287/BesselTransform/GammaNorm.lean (github.com/Galuisss/erdos-287-lean) ; modified
section
namespace Erdos287.BesselTransform

noncomputable section

open BesselOrder MeasureTheory Set
open scoped Topology

lemma norm_Gamma_le_realGamma {s : ℂ} (hs : 0 < s.re) :
    ‖Complex.Gamma s‖ ≤ Real.Gamma s.re := by
  rw [Complex.Gamma_eq_integral hs, Complex.GammaIntegral, Real.Gamma_eq_integral hs]
  calc
    _ ≤ ∫ u in Ioi (0 : ℝ), ‖(Real.exp (-u) : ℂ) * (u : ℂ) ^ (s - 1)‖ :=
      norm_integral_le_integral_norm _
    _ = _ := by
      apply setIntegral_congr_fun measurableSet_Ioi
      intro u hu
      dsimp only
      rw [norm_mul, Complex.norm_of_nonneg (Real.exp_pos _).le,
        Complex.norm_cpow_eq_rpow_re_of_pos hu]
      simp only [Complex.sub_re, Complex.one_re]

theorem norm_Gamma_one_add_imag_sq {y : ℝ} (hy : y ≠ 0) :
    ‖Complex.Gamma (1 + (y : ℂ) * Complex.I)‖ ^ 2 =
      Real.pi * y / Real.sinh (Real.pi * y) := by
  have hz : (y : ℂ) * Complex.I ≠ 0 := mul_ne_zero (by exact_mod_cast hy) Complex.I_ne_zero
  have hs : Real.sinh (Real.pi * y) ≠ 0 := by
    exact mt Real.sinh_eq_zero.mp (mul_ne_zero Real.pi_ne_zero hy)
  have hs' : (Real.sinh (Real.pi * y) : ℂ) ≠ 0 := by exact_mod_cast hs
  have hsin : Complex.sin ((Real.pi : ℂ) * ((y : ℂ) * Complex.I)) =
      (Real.sinh (Real.pi * y) : ℂ) * Complex.I := by
    rw [← mul_assoc, Complex.sin_mul_I, ← Complex.ofReal_mul, ← Complex.ofReal_sinh]
  apply Complex.ofReal_injective
  simp only [Complex.ofReal_pow, Complex.ofReal_div, Complex.ofReal_mul]
  calc
    _ = Complex.Gamma (1 + (y : ℂ) * Complex.I) *
        Complex.Gamma (1 - (y : ℂ) * Complex.I) := by
      rw [← Complex.mul_conj', ← Complex.Gamma_conj]
      congr 2
      simp
      ring
    _ = ((y : ℂ) * Complex.I) * (Complex.Gamma ((y : ℂ) * Complex.I) *
        Complex.Gamma (1 - (y : ℂ) * Complex.I)) := by
      rw [add_comm 1, Complex.Gamma_add_one _ hz]
      ring
    _ = ((y : ℂ) * Complex.I) * ((Real.pi : ℂ) /
        Complex.sin ((Real.pi : ℂ) * ((y : ℂ) * Complex.I))) := by
      rw [Complex.Gamma_mul_Gamma_one_sub]
    _ = _ := by
      rw [hsin]
      field_simp [hs', Complex.I_ne_zero]

lemma sinh_le_mul_exp (v : ℝ) : Real.sinh v ≤ v * Real.exp v := by
  rw [Real.sinh_eq]
  have h := mul_le_mul_of_nonneg_right (Real.add_one_le_exp (-2 * v)) (Real.exp_pos v).le
  have he : Real.exp (-2 * v) * Real.exp v = Real.exp (-v) := by
    rw [← Real.exp_add]
    congr 1
    ring
  rw [he] at h
  nlinarith

theorem exp_neg_le_norm_Gamma_one_add_imag_sq {y : ℝ} (hy : 0 ≤ y) :
    Real.exp (-Real.pi * y) ≤ ‖Complex.Gamma (1 + (y : ℂ) * Complex.I)‖ ^ 2 := by
  by_cases hy0 : y = 0
  · simp [hy0]
  have hyp : 0 < y := lt_of_le_of_ne hy (Ne.symm hy0)
  have hs : 0 < Real.sinh (Real.pi * y) := Real.sinh_pos_iff.mpr (by positivity)
  rw [norm_Gamma_one_add_imag_sq hy0]
  apply (le_div_iff₀ hs).mpr
  have h := mul_le_mul_of_nonneg_right (sinh_le_mul_exp (Real.pi * y))
    (Real.exp_pos (-Real.pi * y)).le
  have he : Real.exp (Real.pi * y) * Real.exp (-Real.pi * y) = 1 := by
    rw [← Real.exp_add]
    simp
  rw [mul_assoc, he, mul_one] at h
  nlinarith

lemma gamma_line_ball_realPart {y : ℝ} {s : ℂ}
    (hs : s ∈ Metric.closedBall (1 + (y : ℂ) * Complex.I) (1 / 4)) :
    (3 / 4 : ℝ) ≤ s.re ∧ s.re ≤ 5 / 4 := by
  have hn : ‖s - (1 + (y : ℂ) * Complex.I)‖ ≤ (1 / 4 : ℝ) := by
    simpa only [Metric.mem_closedBall, dist_eq_norm] using hs
  have hr := (Complex.abs_re_le_norm (s - (1 + (y : ℂ) * Complex.I))).trans hn
  simp only [Complex.sub_re, Complex.add_re, Complex.one_re, Complex.mul_re,
    Complex.ofReal_re, Complex.I_re, mul_zero, Complex.ofReal_im, Complex.I_im,
    zero_mul, sub_self, add_zero] at hr
  constructor <;> linarith [abs_le.mp hr |>.1, abs_le.mp hr |>.2]

theorem norm_deriv_Gamma_one_add_imag_le_eight (y : ℝ) :
    ‖deriv Complex.Gamma (1 + (y : ℂ) * Complex.I)‖ ≤ 8 := by
  have hd : DifferentiableOn ℂ Complex.Gamma
      (Metric.closedBall (1 + (y : ℂ) * Complex.I) (1 / 4)) := by
    intro s hs
    have hr := gamma_line_ball_realPart hs
    exact (Complex.hasDerivAt_Gamma_of_re_pos (by linarith [hr.1])).differentiableAt.differentiableWithinAt
  have hd' : DiffContOnCl ℂ Complex.Gamma (Metric.ball (1 + (y : ℂ) * Complex.I) (1 / 4)) :=
    (hd.mono Metric.closure_ball_subset_closedBall).diffContOnCl
  have h := Complex.norm_deriv_le_of_forall_mem_sphere_norm_le
    (C := 2) (by norm_num : (0 : ℝ) < 1 / 4) hd' (fun s hs ↦ ?_)
  · norm_num at h ⊢
    exact h
  · have hr := gamma_line_ball_realPart (Metric.sphere_subset_closedBall hs)
    exact (norm_Gamma_le_realGamma (by linarith [hr.1])).trans
      (Gamma_le_two (by linarith [hr.1]) (by linarith [hr.2]))

end
end Erdos287.BesselTransform
end

-- Source: Erdos287/BesselTransform/ExceptionalKernel.lean (github.com/Galuisss/erdos-287-lean) ; modified
section
namespace Erdos287.BesselTransform

noncomputable section

open BesselOrder BesselSeries
open scoped Topology

lemma abs_logGamma_one_add {z : ℝ} (hz : -(1 / 4 : ℝ) ≤ z) (hz' : z ≤ 1 / 4) :
    |logGamma (z + 1)| ≤ 3 * |z| := by
  have h := Convex.norm_image_sub_le_of_norm_deriv_le (f := logGamma) (C := 3)
    (s := Set.Icc (1 / 2 : ℝ) 2)
    (fun s hs ↦ differentiableAt_logGamma (by linarith [hs.1]))
    (fun s hs ↦ by simpa only [psi, Real.norm_eq_abs] using abs_psi_le_three hs.1 hs.2)
    (convex_Icc _ _) (by norm_num : (1 : ℝ) ∈ Set.Icc (1 / 2) 2)
    (show z + 1 ∈ Set.Icc (1 / 2) 2 by constructor <;> linarith)
  simpa [logGamma, Real.Gamma_one, Real.norm_eq_abs] using h

lemma inv_Gamma_one_add_le_three {z : ℝ} (hz : -(1 / 4 : ℝ) ≤ z) (hz' : z ≤ 1 / 4) :
    (Real.Gamma (z + 1))⁻¹ ≤ 3 := by
  have hlog := (abs_le.mp (abs_logGamma_one_add hz hz')).1
  have haz : |z| ≤ (1 / 4 : ℝ) := abs_le.mpr ⟨hz, hz'⟩
  have hp : 0 < Real.Gamma (z + 1) := Real.Gamma_pos_of_pos (by linarith)
  have he : Real.exp (-1) ≤ Real.Gamma (z + 1) := by
    rw [← Real.exp_log hp]
    exact Real.exp_le_exp.mpr (by dsimp [logGamma] at hlog; linarith)
  have hi := one_div_le_one_div_of_le (Real.exp_pos (-1)) he
  simp only [Real.exp_neg, one_div, inv_inv] at hi
  exact hi.trans Real.exp_one_lt_three.le

lemma rpow_order_le {x a z : ℝ} (hx : 0 < x) (hx' : x ≤ 1 / 100) (hz : -a ≤ z) :
    (x / 2) ^ z ≤ (2 / x) ^ a := by
  have hp : 0 < x / 2 := by positivity
  have hb : 1 ≤ 2 / x := (le_div_iff₀ hx).mpr (by linarith)
  have he : (x / 2) ^ z = (2 / x) ^ (-z) := by
    rw [Real.rpow_neg (by positivity), ← Real.inv_rpow (by positivity)]
    congr 1
    field_simp
  rw [he]
  exact Real.rpow_le_rpow_of_exponent_le hb (by linarith)

lemma J_le_power {x a z : ℝ} (hx : 0 < x) (hx' : x ≤ 1 / 100)
    (hz : -(1 / 4 : ℝ) ≤ z) (hz' : z ≤ 1 / 4) (hza : -a ≤ z) :
    J x z ≤ 6 * (2 / x) ^ a := by
  have hΓ := inv_Gamma_one_add_le_three hz hz'
  have hR := (abs_le.mp (abs_realR_le hx.le hx' hz)).2
  have hsq := small_argument_sq hx.le hx'
  have hp := rpow_order_le hx hx' hza
  rw [J, div_eq_mul_inv]
  calc
    _ ≤ ((2 / x) ^ a * 3) * 2 := by
      apply mul_le_mul
      · exact mul_le_mul hp hΓ
          (inv_nonneg.mpr (Real.Gamma_pos_of_pos (by linarith)).le) (by positivity)
      · linarith
      · exact (one_add_realR_pos hx.le hx' hz).le
      · positivity
    _ = _ := by ring

lemma abs_remainder_logSlope_le_half {x z : ℝ} (hx : 0 ≤ x) (hx' : x ≤ 1 / 100)
    (hz : -(1 / 4 : ℝ) ≤ z) :
    |deriv (realR x) z / (1 + realR x z)| ≤ 1 / 2 := by
  rw [abs_div, abs_of_pos (one_add_realR_pos hx hx' hz)]
  apply (div_le_iff₀ (one_add_realR_pos hx hx' hz)).mpr
  have hr := (abs_le.mp (abs_realR_le hx hx' hz)).1
  have hd := abs_deriv_realR_le hx hx' hz
  have hsq := small_argument_sq hx hx'
  nlinarith

lemma abs_deriv_logJ_le {x z : ℝ} (hx : 0 < x) (hx' : x ≤ 1 / 100)
    (hz : -(1 / 4 : ℝ) ≤ z) (hz' : z ≤ 1 / 4) :
    |deriv (logJ x) z| ≤ Real.log (2 / x) + 4 := by
  rw [(hasDerivAt_logJ hx hx' hz).deriv]
  have hlog : |Real.log (x / 2)| = Real.log (2 / x) := by
    rw [abs_of_neg (lt_of_le_of_lt (log_argument_le_neg_four hx hx') (by norm_num))]
    rw [Real.log_div hx.ne' (by norm_num), Real.log_div (by norm_num) hx.ne']
    ring
  have hg := abs_psi_one_add_le_three hz hz'
  rw [add_comm 1 z] at hg
  calc
    _ ≤ |Real.log (x / 2)| + |psi (z + 1)| +
        |deriv (realR x) z / (1 + realR x z)| :=
      (abs_add_le _ _).trans (add_le_add (abs_sub _ _) le_rfl)
    _ ≤ _ := by rw [hlog]; linarith [abs_remainder_logSlope_le_half hx.le hx' hz]

lemma hasDerivAt_J {x z : ℝ} (hx : 0 < x) (hx' : x ≤ 1 / 100)
    (hz : -(1 / 4 : ℝ) < z) :
    HasDerivAt (J x) (J x z * deriv (logJ x) z) z := by
  have hd := (hasDerivAt_logJ hx hx' hz.le).differentiableAt.hasDerivAt.exp
  rw [exp_logJ hx hx' hz.le] at hd
  apply hd.congr_of_eventuallyEq
  filter_upwards [eventually_gt_nhds hz] with y hy
  exact (exp_logJ hx hx' hy.le).symm

lemma abs_deriv_J_le {x a z : ℝ} (hx : 0 < x) (hx' : x ≤ 1 / 100)
    (hz : -(1 / 4 : ℝ) < z) (hz' : z ≤ 1 / 4) (hza : -a ≤ z) :
    |deriv (J x) z| ≤ 6 * (2 / x) ^ a * (Real.log (2 / x) + 4) := by
  rw [(hasDerivAt_J hx hx' hz).deriv, abs_mul, abs_of_pos (J_pos hx hx' hz.le)]
  exact mul_le_mul (J_le_power hx hx' hz.le hz' hza)
    (abs_deriv_logJ_le hx hx' hz.le hz') (abs_nonneg _) (by positivity)

theorem abs_J_order_difference_upper {x r : ℝ} (hx : 0 < x) (hx' : x ≤ 1 / 100)
    (hr : 0 ≤ r) (hr' : r ≤ 7 / 64) :
    |J x (-2 * r) - J x (2 * r)| ≤
      24 * r * (2 / x) ^ (2 * r) * (Real.log (2 / x) + 4) := by
  have h := Convex.norm_image_sub_le_of_norm_deriv_le (f := J x)
    (C := 6 * (2 / x) ^ (2 * r) * (Real.log (2 / x) + 4))
    (s := Set.Icc (-2 * r) (2 * r))
    (fun z hz ↦ (hasDerivAt_J hx hx' (by linarith [hz.1])).differentiableAt)
    (fun z hz ↦ by
      simpa only [Real.norm_eq_abs] using abs_deriv_J_le hx hx'
        (by linarith [hz.1]) (by linarith [hz.2]) (by linarith [hz.1]))
    (convex_Icc _ _) (by constructor <;> linarith : -2 * r ∈ Set.Icc (-2 * r) (2 * r))
    (by constructor <;> linarith : 2 * r ∈ Set.Icc (-2 * r) (2 * r))
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (by linarith : 0 ≤ 2 * r - -2 * r)] at h
  rw [abs_sub_comm]
  nlinarith

end
end Erdos287.BesselTransform
end

-- Source: Erdos287/BesselTransform/Kernel.lean (github.com/Galuisss/erdos-287-lean) ; modified
section
namespace Erdos287.BesselTransform

noncomputable section

open BesselOrder MeasureTheory Set
open scoped Topology

def sameSignKernel (t : ℂ) (x : ℝ) : ℂ :=
  if t = 0 then 2 * deriv (fun z : ℂ ↦ Complex.besselJ z x) 0 else
  (Real.pi : ℂ) / Complex.sinh ((Real.pi : ℂ) * t) *
    ((Complex.besselJ (2 * Complex.I * t) x - Complex.besselJ (-2 * Complex.I * t) x) /
      (2 * Complex.I))

theorem sameSignTransform_eq_logIntegral {Y : ℝ} (g : LogTest Y) (t : ℂ) :
    sameSignTransform g.physical t =
      ∫ u : ℝ, sameSignKernel t (Real.exp u) * (g.profile u : ℂ) := by
  by_cases ht0 : t = 0
  · subst t
    simp only [sameSignTransform, sameSignKernel, ite_true]
    calc
      _ = ∫ x in Ioi (0 : ℝ), x⁻¹ •
          (2 * deriv (fun z : ℂ ↦ Complex.besselJ z (Real.exp (Real.log x))) 0 * g.profile (Real.log x)) := by
        apply setIntegral_congr_fun measurableSet_Ioi
        intro x hx
        have hxp : 0 < x := hx
        simp only [LogTest.physical, ite_eq_left hxp, Real.exp_log hxp, Algebra.smul_def]
        push_cast
        ring_nf; rfl
      _ = _ := by
        convert! integral_comp_log_Ioi_zero
          (fun u ↦ 2 * deriv (fun z : ℂ ↦ Complex.besselJ z (Real.exp u)) 0 * g.profile u) using 1
  · rw [sameSignTransform, ite_eq_right ht0, ← integral_const_mul]
    calc
      _ = ∫ x in Ioi (0 : ℝ), x⁻¹ •
          (sameSignKernel t (Real.exp (Real.log x)) * (g.profile (Real.log x) : ℂ)) := by
        apply setIntegral_congr_fun measurableSet_Ioi
        intro x hx
        have hxp : 0 < x := hx
        simp only [LogTest.physical, ite_eq_left hxp, Real.exp_log hxp, sameSignKernel, ite_eq_right ht0,
          Algebra.smul_def]
        push_cast
        ring_nf; rfl
      _ = _ := by
        convert! integral_comp_log_Ioi_zero
          (fun u ↦ sameSignKernel t (Real.exp u) * (g.profile u : ℂ)) using 1

lemma sameSignKernel_exceptional {x r : ℝ} (hx : 0 < x)
    (hr : 0 < r) (hr' : r ≤ 7 / 64) :
    sameSignKernel ((r : ℂ) * Complex.I) x =
      (-(Real.pi / (2 * Real.sin (Real.pi * r))) * (J x (-2 * r) - J x (2 * r)) : ℝ) := by
  have hord₁ : 2 * Complex.I * ((r : ℂ) * Complex.I) = ((-2 * r : ℝ) : ℂ) := by
    push_cast
    ring_nf
    simp [Complex.I_sq]
  have hord₂ : -2 * Complex.I * ((r : ℂ) * Complex.I) = ((2 * r : ℝ) : ℂ) := by
    push_cast
    ring_nf
    simp [Complex.I_sq]
  have hsinh : Complex.sinh ((Real.pi : ℂ) * ((r : ℂ) * Complex.I)) =
      (Real.sin (Real.pi * r) : ℂ) * Complex.I := by
    rw [← mul_assoc, Complex.sinh_mul_I, ← Complex.ofReal_mul, ← Complex.ofReal_sin]
  have hsin : (Real.sin (Real.pi * r) : ℂ) ≠ 0 := by
    exact_mod_cast (sin_exceptional_pos hr hr').ne'
  have ht0 : (r : ℂ) * Complex.I ≠ 0 := mul_ne_zero (by exact_mod_cast hr.ne') Complex.I_ne_zero
  rw [sameSignKernel, ite_eq_right ht0, hord₁, hord₂, hsinh,
    besselJ_eq_ofReal hx.le (by linarith : -(1 / 4 : ℝ) ≤ -2 * r),
    besselJ_eq_ofReal hx.le (by linarith : -(1 / 4 : ℝ) ≤ 2 * r)]
  push_cast
  field_simp [hsin, Complex.I_ne_zero]
  ring_nf
  simp [Complex.I_sq]
  ring

lemma exceptional_coefficient_mul_order_le_one {r : ℝ} (hr : 0 < r) (hr' : r ≤ 7 / 64) :
    Real.pi / (2 * Real.sin (Real.pi * r)) * r ≤ 1 := by
  have hs := sin_exceptional_pos hr hr'
  have hlo : 2 * r ≤ Real.sin (Real.pi * r) := by
    have h := Real.mul_le_sin (show 0 ≤ Real.pi * r by positivity)
      (show Real.pi * r ≤ Real.pi / 2 by nlinarith [Real.pi_pos])
    have he : 2 / Real.pi * (Real.pi * r) = 2 * r := by field_simp
    rwa [he] at h
  rw [div_mul_eq_mul_div]
  apply (div_le_iff₀ (by positivity : 0 < 2 * Real.sin (Real.pi * r))).mpr
  nlinarith [Real.pi_lt_four]

theorem norm_sameSignKernel_exceptional_le {x r : ℝ} (hx : 0 < x) (hx' : x ≤ 1 / 100)
    (hr : 0 < r) (hr' : r ≤ 7 / 64) :
    ‖sameSignKernel ((r : ℂ) * Complex.I) x‖ ≤
      24 * (2 / x) ^ (2 * r) * (Real.log (2 / x) + 4) := by
  have hs := sin_exceptional_pos hr hr'
  have hc : 0 < Real.pi / (2 * Real.sin (Real.pi * r)) := by positivity
  rw [sameSignKernel_exceptional hx hr hr', Complex.norm_real, Real.norm_eq_abs,
    abs_mul, abs_neg, abs_of_pos hc]
  have hd := abs_J_order_difference_upper hx hx' hr.le hr'
  have hL : 0 ≤ Real.log (2 / x) + 4 := by
    have h := log_argument_le_neg_four hx hx'
    rw [Real.log_div hx.ne' (by norm_num)] at h
    rw [Real.log_div (by norm_num) hx.ne']
    linarith
  calc
    _ ≤ (Real.pi / (2 * Real.sin (Real.pi * r))) *
        (24 * r * (2 / x) ^ (2 * r) * (Real.log (2 / x) + 4)) :=
      mul_le_mul_of_nonneg_left hd hc.le
    _ = 24 * (Real.pi / (2 * Real.sin (Real.pi * r)) * r) *
        (2 / x) ^ (2 * r) * (Real.log (2 / x) + 4) := by ring
    _ ≤ _ := by
      have h := exceptional_coefficient_mul_order_le_one hr hr'
      gcongr
      nlinarith

theorem sameSignTransform_norm_le {Y : ℝ} (g : LogTest Y) (t : ℂ) {C : ℝ}
    (hC : 0 ≤ C) (hK : ∀ u ∈ Function.support g.profile,
      ‖sameSignKernel t (Real.exp u)‖ ≤ C) :
    ‖sameSignTransform g.physical t‖ ≤ C * derivativeBudget g := by
  rw [sameSignTransform_eq_logIntegral]
  calc
    _ ≤ ∫ u : ℝ, C * ‖g.profile u‖ := by
      apply norm_integral_le_of_norm_le (g.integrable.norm.const_mul C)
      apply Filter.Eventually.of_forall
      intro u
      by_cases hu : g.profile u = 0
      · simp [hu]
      · rw [norm_mul]
        exact mul_le_mul_of_nonneg_right (hK u hu) (norm_nonneg _)
    _ = C * ∫ u : ℝ, ‖g.profile u‖ := integral_const_mul _ _
    _ ≤ C * derivativeBudget g := mul_le_mul_of_nonneg_left (integral_norm_le_derivativeBudget g) hC

end
end Erdos287.BesselTransform
end

-- Source: Erdos287/BesselTransform/Holomorphic.lean (github.com/Galuisss/erdos-287-lean) ; modified
section
namespace Erdos287.BesselTransform

noncomputable section

open BesselOrder BesselSeries MeasureTheory Set
open scoped Topology

lemma norm_besselJ_nat_small {x : ℝ} (hx : 0 < x) (hx' : x ≤ 1 / 100) (n : ℕ) :
    ‖Complex.besselJ (n : ℂ) x‖ ≤ 2 * (1 / 100 : ℝ) ^ n / (n.factorial : ℝ) := by
  have hz : -(1 / 4 : ℝ) ≤ (n : ℂ).re := by
    simp only [Complex.natCast_re]
    have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    linarith
  have hR : ‖1 + R x (n : ℂ)‖ ≤ 2 := by
    have h := (norm_add_le (1 : ℂ) (R x n)).trans (add_le_add le_rfl (norm_R_le hx.le hx' hz))
    norm_num only [norm_one] at h
    have hs := small_argument_sq hx.le hx'
    linarith
  have hpow : (x / 2) ^ n ≤ (1 / 100 : ℝ) ^ n :=
    pow_le_pow_left₀ (by positivity) (by linarith) n
  rw [besselJ_eq hz, Complex.cpow_natCast, Complex.Gamma_nat_eq_factorial,
    norm_mul, norm_div, norm_pow, norm_div]
  norm_num only [show ‖(2 : ℂ)‖ = (2 : ℝ) by norm_num, Complex.norm_real,
    Real.norm_eq_abs, abs_of_pos hx, Complex.norm_natCast]
  calc
    _ ≤ ((1 / 100 : ℝ) ^ n / (n.factorial : ℝ)) * 2 := by
      apply mul_le_mul
      · exact div_le_div_of_nonneg_right hpow (by positivity)
      · exact hR
      · positivity
      · positivity
    _ = _ := by ring

def holomorphicTransform (g : ℝ → ℂ) (n : ℕ) : ℂ :=
  ∫ x in Ioi (0 : ℝ), Complex.besselJ (n : ℂ) x * (g x / (x : ℂ))

lemma holomorphicTransform_eq_logIntegral {Y : ℝ} (g : LogTest Y) (n : ℕ) :
    holomorphicTransform g.physical n =
      ∫ u : ℝ, Complex.besselJ (n : ℂ) (Real.exp u) * g.profile u := by
  unfold holomorphicTransform
  calc
    _ = ∫ x in Ioi (0 : ℝ), x⁻¹ •
        (Complex.besselJ (n : ℂ) (Real.exp (Real.log x)) * g.profile (Real.log x)) := by
      apply setIntegral_congr_fun measurableSet_Ioi
      intro x hx
      have hxp : 0 < x := hx
      simp only [LogTest.physical, ite_eq_left hxp, Real.exp_log hxp, Algebra.smul_def]
      push_cast
      ring_nf; rfl
    _ = _ := by
      convert! integral_comp_log_Ioi_zero (fun u ↦ Complex.besselJ (n : ℂ) (Real.exp u) * g.profile u) using 1

theorem holomorphicTransform_upper {Y : ℝ} (g : LogTest Y) (n : ℕ) :
    ‖holomorphicTransform g.physical n‖ ≤
      2 * derivativeBudget g * (1 / 100 : ℝ) ^ n / (n.factorial : ℝ) := by
  let C : ℝ := 2 * (1 / 100 : ℝ) ^ n / (n.factorial : ℝ)
  have hC : 0 ≤ C := by dsimp [C]; positivity
  rw [holomorphicTransform_eq_logIntegral]
  calc
    _ ≤ ∫ u : ℝ, C * ‖g.profile u‖ := by
      apply norm_integral_le_of_norm_le (g.integrable.norm.const_mul C)
      apply Filter.Eventually.of_forall
      intro u
      by_cases hu : g.profile u = 0
      · simp [hu]
      · rw [norm_mul]
        exact mul_le_mul_of_nonneg_right (norm_besselJ_nat_small (Real.exp_pos u) (g.window u hu).2.2 n)
          (norm_nonneg _)
    _ = C * ∫ u : ℝ, ‖g.profile u‖ := integral_const_mul _ _
    _ ≤ C * derivativeBudget g := mul_le_mul_of_nonneg_left (integral_norm_le_derivativeBudget g) hC
    _ = _ := by dsimp [C]; ring

end
end Erdos287.BesselTransform
end

-- Source: Erdos287/BesselTransform/FourierParts.lean (github.com/Galuisss/erdos-287-lean) ; modified
section
namespace Erdos287.BesselTransform

noncomputable section

open MeasureTheory Set
open scoped Topology

def laplaceMoment {Y : ℝ} (g : LogTest Y) (j : ℕ) (z : ℂ) : ℂ :=
  ∫ u : ℝ, Complex.exp (z * (u : ℂ)) * iteratedDeriv j g.profile u

lemma laplaceMoment_integrable {Y : ℝ} (g : LogTest Y) (j : ℕ) (z : ℂ) :
    Integrable (fun u : ℝ ↦ Complex.exp (z * (u : ℂ)) * iteratedDeriv j g.profile u) := by
  have hc : Continuous (fun u : ℝ ↦ Complex.exp (z * (u : ℂ))) := by fun_prop
  have hf := ContDiff.continuous_iteratedDeriv j g.smooth (by simp)
  have hs : HasCompactSupport (fun u : ℝ ↦ iteratedDeriv j g.profile u) :=
    g.iteratedDeriv_compact j
  exact (hc.mul hf).integrable_of_hasCompactSupport hs.mul_left

lemma hasDerivAt_exp_linear (z : ℂ) (u : ℝ) :
    HasDerivAt (fun u : ℝ ↦ Complex.exp (z * (u : ℂ))) (z * Complex.exp (z * (u : ℂ))) u := by
  convert! ((hasDerivAt_id u).ofReal_comp.const_mul z).cexp using 1
  simp [mul_comm]

lemma LogTest.hasDerivAt_iteratedDeriv {Y : ℝ} (g : LogTest Y) (j : ℕ) (u : ℝ) :
    HasDerivAt (fun u : ℝ ↦ iteratedDeriv j g.profile u)
      (iteratedDeriv (j + 1) g.profile u) u := by
  have hd := (ContDiff.differentiable_iteratedDeriv j g.smooth (by exact_mod_cast ENat.natCast_lt_top j) u).hasDerivAt
  rw [iteratedDeriv_succ]
  convert! hd using 1

theorem laplaceMoment_succ {Y : ℝ} (g : LogTest Y) (j : ℕ) (z : ℂ) :
    laplaceMoment g (j + 1) z = -z * laplaceMoment g j z := by
  have hu : ∀ u ∈ tsupport (fun u : ℝ ↦ iteratedDeriv j g.profile u),
      HasDerivAt (fun u : ℝ ↦ Complex.exp (z * (u : ℂ)))
        (z * Complex.exp (z * (u : ℂ))) u := fun u _ ↦ hasDerivAt_exp_linear z u
  have hv : ∀ u ∈ tsupport (fun u : ℝ ↦ Complex.exp (z * (u : ℂ))),
      HasDerivAt (fun u : ℝ ↦ iteratedDeriv j g.profile u)
        (iteratedDeriv (j + 1) g.profile u) u :=
    fun u _ ↦ g.hasDerivAt_iteratedDeriv j u
  have hmul : Integrable (fun u : ℝ ↦ (z * Complex.exp (z * (u : ℂ))) *
      iteratedDeriv j g.profile u) := by
    convert! (laplaceMoment_integrable g j z).const_mul z using 1
    funext u
    ring
  have h := integral_mul_deriv_eq_deriv_mul_of_integrable hu hv
    (laplaceMoment_integrable g (j + 1) z) hmul (laplaceMoment_integrable g j z)
  change laplaceMoment g (j + 1) z = -∫ u : ℝ,
    (z * Complex.exp (z * (u : ℂ))) * iteratedDeriv j g.profile u at h
  rw [show (fun u : ℝ ↦ (z * Complex.exp (z * (u : ℂ))) * iteratedDeriv j g.profile u) =
    (fun u : ℝ ↦ z * (Complex.exp (z * (u : ℂ)) * iteratedDeriv j g.profile u)) by
      funext u; ring, integral_const_mul] at h
  simpa only [laplaceMoment, neg_mul] using h

lemma laplaceMoment_eq_power {Y : ℝ} (g : LogTest Y) (j : ℕ) (z : ℂ) :
    laplaceMoment g j z = (-z) ^ j * laplaceMoment g 0 z := by
  induction j with
  | zero => simp
  | succ j ih => rw [laplaceMoment_succ, ih, pow_succ]; ring

theorem laplaceMoment_four {Y : ℝ} (g : LogTest Y) {z : ℂ} (hz : z ≠ 0) :
    laplaceMoment g 0 z = z⁻¹ ^ 4 * laplaceMoment g 4 z := by
  rw [laplaceMoment_eq_power g 4 z, neg_pow]
  norm_num
  field_simp [hz]

end
end Erdos287.BesselTransform
end

-- Source: Erdos287/TauCetiPort/Hecke/FourierSum.lean (github.com/Galuisss/erdos-287-lean) ; modified
/-
Copyright (c) 2026 The Erdős 287 contributors. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.TauCeti.
-/
section
seal Real.instZero Real.instOne Real.instAdd Real.instNeg Real.instMul Real.instInv Real.instLT Real.instLE Real.instMax Real.instMin
section

namespace Erdos287.TauCetiPort.Hecke

open MeasureTheory MaassPoincare

noncomputable section

end

end Erdos287.TauCetiPort.Hecke
end
end

-- Source: Erdos287/BesselTransform/GammaFactor.lean (github.com/Galuisss/erdos-287-lean) ; modified
section
namespace Erdos287.BesselTransform

noncomputable section

open BesselOrder
open scoped Topology

lemma norm_Gamma_one_add_imag_neg (y : ℝ) :
    ‖Complex.Gamma (1 + (-y : ℂ) * Complex.I)‖ =
      ‖Complex.Gamma (1 + (y : ℂ) * Complex.I)‖ := by
  have h : 1 + (-y : ℂ) * Complex.I = starRingEnd ℂ (1 + (y : ℂ) * Complex.I) := by
    simp
  rw [h, Complex.Gamma_conj, Complex.norm_conj]

lemma norm_Gamma_one_add_imag_abs (y : ℝ) :
    ‖Complex.Gamma (1 + ((|y| : ℝ) : ℂ) * Complex.I)‖ =
      ‖Complex.Gamma (1 + (y : ℂ) * Complex.I)‖ := by
  rcases le_total 0 y with hy | hy
  · rw [abs_of_nonneg hy]
  · rw [abs_of_nonpos hy, Complex.ofReal_neg, norm_Gamma_one_add_imag_neg]

theorem inv_norm_Gamma_one_add_imag_le_exp_four {y : ℝ} (hy : |y| ≤ 2) :
    ‖Complex.Gamma (1 + (y : ℂ) * Complex.I)‖⁻¹ ≤ Real.exp 4 := by
  have h := exp_neg_le_norm_Gamma_one_add_imag_sq (abs_nonneg y)
  rw [norm_Gamma_one_add_imag_abs] at h
  have he : Real.exp (-8) ≤ Real.exp (-Real.pi * |y|) :=
    Real.exp_le_exp.mpr (by nlinarith [Real.pi_lt_four, abs_nonneg y])
  have hs : Real.exp (-8) = Real.exp (-4) ^ 2 := by rw [← Real.exp_nat_mul]; norm_num
  have hn : Real.exp (-4) ≤ ‖Complex.Gamma (1 + (y : ℂ) * Complex.I)‖ := by
    rw [hs] at he
    nlinarith [norm_nonneg (Complex.Gamma (1 + (y : ℂ) * Complex.I)), Real.exp_pos (-4)]
  have hi := one_div_le_one_div_of_le (Real.exp_pos (-4)) hn
  simpa only [one_div, Real.exp_neg, inv_inv] using hi

def gammaFactorNorm (t : ℝ) : ℝ :=
  Real.pi / (2 * Real.sinh (Real.pi * t) *
    ‖Complex.Gamma (1 + ((2 * t : ℝ) : ℂ) * Complex.I)‖)

lemma gammaFactorNorm_sq {t : ℝ} (ht : 0 < t) :
    gammaFactorNorm t ^ 2 = Real.pi / (4 * t) *
      (Real.cosh (Real.pi * t) / Real.sinh (Real.pi * t)) := by
  have hs : 0 < Real.sinh (Real.pi * t) := Real.sinh_pos_iff.mpr (by positivity)
  have hc : 0 < Real.cosh (Real.pi * t) := Real.cosh_pos _
  unfold gammaFactorNorm
  rw [div_pow, mul_pow, mul_pow, norm_Gamma_one_add_imag_sq (by positivity : 2 * t ≠ 0),
    show Real.pi * (2 * t) = 2 * (Real.pi * t) by ring, Real.sinh_two_mul]
  field_simp [hs.ne', hc.ne', ht.ne']
  ring

lemma cosh_le_two_mul_sinh {t : ℝ} (ht : 1 ≤ t) :
    Real.cosh (Real.pi * t) ≤ 2 * Real.sinh (Real.pi * t) := by
  have hv : 1 ≤ Real.pi * t := by nlinarith [Real.pi_gt_three]
  have he : (3 : ℝ) ≤ Real.exp (Real.pi * t) ^ 2 := by
    rw [← Real.exp_nat_mul]
    norm_num only [Nat.cast_ofNat]
    nlinarith [Real.add_one_le_exp (2 * (Real.pi * t))]
  have he' : 3 / Real.exp (Real.pi * t) ≤ Real.exp (Real.pi * t) :=
    (div_le_iff₀ (Real.exp_pos _)).mpr (by nlinarith)
  rw [Real.cosh_eq, Real.sinh_eq, Real.exp_neg]
  simp only [div_eq_mul_inv] at he'
  nlinarith

theorem gammaFactorNorm_le_two {t : ℝ} (ht : 1 ≤ t) : gammaFactorNorm t ≤ 2 := by
  have htp : 0 < t := by linarith
  have hs : 0 < Real.sinh (Real.pi * t) := Real.sinh_pos_iff.mpr (by positivity)
  have h₁ : Real.pi / (4 * t) ≤ 1 :=
    (div_le_iff₀ (by positivity)).mpr (by nlinarith [Real.pi_lt_four])
  have h₂ : Real.cosh (Real.pi * t) / Real.sinh (Real.pi * t) ≤ 2 :=
    (div_le_iff₀ hs).mpr (cosh_le_two_mul_sinh ht)
  have h : gammaFactorNorm t ^ 2 ≤ 2 := by
    rw [gammaFactorNorm_sq htp]
    calc
      _ ≤ (1 : ℝ) * 2 := mul_le_mul h₁ h₂ (by positivity) (by norm_num)
      _ = 2 := by ring
  nlinarith

end
end Erdos287.BesselTransform
end

-- Source: Erdos287/KuznetsovRadial/SameSignMehlerComplex.lean (github.com/Galuisss/erdos-287-lean) ; modified
section
seal Real.instZero Real.instOne Real.instAdd Real.instNeg Real.instMul Real.instInv Real.instLT Real.instLE Real.instMax Real.instMin
section

namespace Erdos287.KuznetsovRadial

noncomputable section

open MeasureTheory Set Filter
open scoped Topology


set_option maxHeartbeats 700000 in
def mehlerComplexAngle (ν : ℂ) (A θ : ℝ) : ℂ :=
  Complex.exp (ν * (mehlerAngleHeight A θ : ℂ)) * (mehlerAngleWeight A θ : ℂ)

set_option maxHeartbeats 700000 in
def mehlerComplexJoint (ν : ℂ) (A : ℝ) (vθ : ℝ × ℝ) : ℂ :=
  mehlerComplexAngle ν A vθ.2 *
    (Complex.exp (ν * ((vθ.1 - mehlerAngleHeight A vθ.2 : ℝ) : ℂ)) /
      (Real.cosh (vθ.1 - mehlerAngleHeight A vθ.2) : ℂ))

set_option maxHeartbeats 700000 in
lemma continuous_mehlerComplexAngle (ν : ℂ) (A : ℝ) : Continuous (mehlerComplexAngle ν A) := by
  exact (Complex.continuous_exp.comp
    ((continuous_const : Continuous (fun _ : ℝ => ν)).mul
      (Complex.continuous_ofReal.comp (continuous_mehlerAngleHeight A)))).mul
    (Complex.continuous_ofReal.comp (continuous_mehlerAngleWeight A))

set_option maxHeartbeats 700000 in
lemma continuous_mehlerComplexJoint (ν : ℂ) (A : ℝ) : Continuous (mehlerComplexJoint ν A) := by
  have hh : Continuous (fun vθ : ℝ × ℝ => vθ.1 - mehlerAngleHeight A vθ.2) :=
    continuous_fst.sub ((continuous_mehlerAngleHeight A).comp continuous_snd)
  exact ((continuous_mehlerComplexAngle ν A).comp continuous_snd).mul
    ((Complex.continuous_exp.comp
      ((continuous_const : Continuous (fun _ : ℝ × ℝ => ν)).mul (Complex.continuous_ofReal.comp hh))).div
      (Complex.continuous_ofReal.comp (Real.continuous_cosh.comp hh))
      (fun vθ => Complex.ofReal_ne_zero.mpr (Real.cosh_pos _).ne'))

set_option maxHeartbeats 700000 in
lemma integrable_mehlerComplexJoint {ν : ℂ} (hν : |ν.re| < 1) (A : ℝ) :
    Integrable (mehlerComplexJoint ν A) (volume.prod (volume.restrict (Ioc 0 Real.pi))) := by
  have hm := (continuous_mehlerComplexJoint ν A).aestronglyMeasurable
    (μ := volume.prod (volume.restrict (Ioc (0 : ℝ) Real.pi)))
  apply (integrable_prod_iff' hm).mpr
  constructor
  · apply Eventually.of_forall
    intro θ
    change Integrable (fun v : ℝ => mehlerComplexAngle ν A θ *
      (Complex.exp (ν * ((v - mehlerAngleHeight A θ : ℝ) : ℂ)) /
        (Real.cosh (v - mehlerAngleHeight A θ) : ℂ)))
    exact (((sech_complex_integral ν hν).1).comp_sub_right (mehlerAngleHeight A θ)).const_mul _
  · have he (θ : ℝ) : (∫ v : ℝ, ‖mehlerComplexJoint ν A (v, θ)‖) =
        ‖mehlerComplexAngle ν A θ‖ *
          ∫ v : ℝ, ‖Complex.exp (ν * (v : ℂ)) / (Real.cosh v : ℂ)‖ := by
      simp only [mehlerComplexJoint, norm_mul]
      rw [integral_const_mul]
      have ht := integral_add_right_eq_self
        (fun v : ℝ => ‖Complex.exp (ν * (v : ℂ)) / (Real.cosh v : ℂ)‖)
        (-mehlerAngleHeight A θ) (μ := (volume : Measure ℝ))
      simpa only [sub_eq_add_neg] using congrArg (fun z : ℝ => ‖mehlerComplexAngle ν A θ‖ * z) ht
    simp_rw [he]
    exact (((continuous_mehlerComplexAngle ν A).norm).mul_const _).continuousOn.integrableOn_Icc.mono_set Ioc_subset_Icc_self

set_option maxHeartbeats 700000 in
lemma mehlerComplexJoint_eq (ν : ℂ) (A : ℝ) (vθ : ℝ × ℝ) :
    mehlerComplexJoint ν A vθ = Complex.exp (ν * (vθ.1 : ℂ)) * mehlerSechJoint A vθ := by
  have he : Complex.exp (ν * (mehlerAngleHeight A vθ.2 : ℂ)) *
      Complex.exp (ν * ((vθ.1 - mehlerAngleHeight A vθ.2 : ℝ) : ℂ)) =
        Complex.exp (ν * (vθ.1 : ℂ)) := by
    rw [← Complex.exp_add]
    congr 1
    push_cast
    ring
  simp only [mehlerComplexJoint, mehlerComplexAngle, mehlerSechJoint, div_eq_mul_inv]
  linear_combination (mehlerAngleWeight A vθ.2 : ℂ) *
    (Real.cosh (vθ.1 - mehlerAngleHeight A vθ.2) : ℂ)⁻¹ * he

set_option maxHeartbeats 700000 in
theorem integral_mehlerRow_complex {ν : ℂ} (hν : |ν.re| < 1) (A : ℝ) :
    (∫ v : ℝ, Complex.exp (ν * (v : ℂ)) * mehlerRow A v) =
      (Complex.cos ((Real.pi : ℂ) * ν / 2))⁻¹ * ∫ θ : ℝ in 0..Real.pi, mehlerComplexAngle ν A θ := by
  have hj := integrable_mehlerComplexJoint hν A
  have hh := integral_integral_swap (f := fun v θ : ℝ => mehlerComplexJoint ν A (v, θ)) hj
  have hl : (∫ v : ℝ, ∫ θ : ℝ in Ioc 0 Real.pi, mehlerComplexJoint ν A (v, θ)) =
      (Real.pi : ℂ) * ∫ v : ℝ, Complex.exp (ν * (v : ℂ)) * mehlerRow A v := by
    simp_rw [mehlerComplexJoint_eq, integral_const_mul, integral_mehlerSechJoint]
    rw [← integral_const_mul]
    exact integral_congr_ae (Eventually.of_forall (fun v => by ring))
  have hr : (∫ θ : ℝ in Ioc 0 Real.pi, ∫ v : ℝ, mehlerComplexJoint ν A (v, θ)) =
      ((Real.pi : ℂ) / Complex.cos ((Real.pi : ℂ) * ν / 2)) *
        ∫ θ : ℝ in 0..Real.pi, mehlerComplexAngle ν A θ := by
    have he (θ : ℝ) : (∫ v : ℝ, mehlerComplexJoint ν A (v, θ)) =
        ((Real.pi : ℂ) / Complex.cos ((Real.pi : ℂ) * ν / 2)) * mehlerComplexAngle ν A θ := by
      simp only [mehlerComplexJoint]
      rw [integral_const_mul]
      have ht := integral_add_right_eq_self
        (fun v : ℝ => Complex.exp (ν * (v : ℂ)) / (Real.cosh v : ℂ))
        (-mehlerAngleHeight A θ) (μ := (volume : Measure ℝ))
      have ht' : (∫ v : ℝ, Complex.exp (ν * ((v - mehlerAngleHeight A θ : ℝ) : ℂ)) /
          (Real.cosh (v - mehlerAngleHeight A θ) : ℂ)) =
          (Real.pi : ℂ) / Complex.cos ((Real.pi : ℂ) * ν / 2) := by
        simpa only [sub_eq_add_neg] using ht.trans (sech_complex_integral ν hν).2
      rw [ht']
      ring
    simp_rw [he]
    rw [integral_const_mul, ← intervalIntegral.integral_of_le Real.pi_pos.le]
  rw [hl, hr] at hh
  apply mul_left_cancel₀ (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)
  rw [hh]
  ring

end

end Erdos287.KuznetsovRadial
end
end

-- Source: Erdos287/KuznetsovRadial/SameSignMehlerBounds.lean (github.com/Galuisss/erdos-287-lean) ; modified
section
seal Real.instZero Real.instOne Real.instAdd Real.instNeg Real.instMul Real.instInv Real.instLT Real.instLE Real.instMax Real.instMin
section

namespace Erdos287.KuznetsovRadial

noncomputable section

lemma norm_mehlerRow_le_cosh_inv (A v : ℝ) : ‖mehlerRow A v‖ ≤ 1 / Real.cosh v := by
  have hr : 0 < Real.sqrt (1 + A ^ 2 + (Real.sinh v) ^ 2) := Real.sqrt_pos.mpr (by positivity)
  have hg : Real.cosh v ≤ Real.sqrt (1 + A ^ 2 + (Real.sinh v) ^ 2) :=
    Real.le_sqrt_of_sq_le (by nlinarith [Real.cosh_sq_sub_sinh_sq v, sq_nonneg A])
  rw [mehlerRow, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (one_div_pos.mpr hr)]
  exact one_div_le_one_div_of_le (Real.cosh_pos v) hg

lemma norm_exp_div_cosh_le_two {ν : ℂ} (hν : |ν.re| < 1) (u : ℝ) :
    ‖Complex.exp (ν * (u : ℂ)) / (Real.cosh u : ℂ)‖ ≤ 2 := by
  have he : ν.re * u ≤ |u| := by
    calc
      _ ≤ |ν.re * u| := le_abs_self _
      _ = |ν.re| * |u| := abs_mul _ _
      _ ≤ _ := mul_le_of_le_one_left (abs_nonneg u) hν.le
  have hb : Real.exp |u| ≤ 2 * Real.cosh u := by
    rw [Real.cosh_eq]
    rcases le_total 0 u with hu | hu
    · rw [abs_of_nonneg hu]
      linarith [Real.exp_pos (-u)]
    · rw [abs_of_nonpos hu]
      linarith [Real.exp_pos u]
  rw [norm_div, Complex.norm_exp, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
    mul_zero, sub_zero, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.cosh_pos _)]
  exact (div_le_iff₀ (Real.cosh_pos u)).mpr ((Real.exp_le_exp.mpr he).trans hb)

theorem norm_mehlerComplexAngle_le_two {ν : ℂ} (hν : |ν.re| < 1) (A θ : ℝ) :
    ‖mehlerComplexAngle ν A θ‖ ≤ 2 := by
  have he : mehlerComplexAngle ν A θ =
      Complex.exp (ν * (mehlerAngleHeight A θ : ℂ)) / (Real.cosh (mehlerAngleHeight A θ) : ℂ) := by
    simp only [mehlerComplexAngle, mehlerAngleWeight, Complex.ofReal_div, Complex.ofReal_one]
    ring
  rw [he]
  exact norm_exp_div_cosh_le_two hν _

end

end Erdos287.KuznetsovRadial
end
end

-- Source: Erdos287/ClassicalDI/Bessel/Difference.lean (github.com/Galuisss/erdos-287-lean) ; modified
section
namespace Erdos287.ClassicalDI.Bessel

noncomputable section

open Erdos287.BesselSeries Erdos287.BesselOrder
open scoped Topology

lemma log_argument_le_neg_four {x : ℝ} (hx : 0 < x) (hx' : x ≤ 1 / 100) :
    Real.log (x / 2) ≤ -4 := by
  have he : Real.exp 4 ≤ (200 : ℝ) := by
    calc
      Real.exp 4 = (Real.exp 1) ^ 4 := by rw [← Real.exp_nat_mul]; norm_num
      _ ≤ (3 : ℝ) ^ 4 := pow_le_pow_left₀ (Real.exp_pos _).le Real.exp_one_lt_three.le _
      _ ≤ 200 := by norm_num
  have hq : (200 : ℝ) ≤ 2 / x := (le_div_iff₀ hx).mpr (by linarith)
  have hl := Real.log_le_log (Real.exp_pos 4) (he.trans hq)
  rw [Real.log_exp] at hl
  rw [Real.log_div (by norm_num) hx.ne'] at hl
  rw [Real.log_div hx.ne' (by norm_num)]
  linarith

lemma remainder_logSlope_le_half {x z : ℝ} (hx : 0 ≤ x) (hx' : x ≤ 1 / 100)
    (hz : -(1 / 2 : ℝ) ≤ z) : deriv (realR x) z / (1 + realR x z) ≤ 1 / 2 := by
  apply (div_le_iff₀ (one_add_realR_pos hx hx' hz)).mpr
  have hr := (abs_le.mp (abs_realR_le hx hx' hz)).1
  have hd := (abs_le.mp (abs_deriv_realR_le hx hx' hz)).2
  have hsq := small_argument_sq hx hx'
  nlinarith

theorem deriv_logJ_le_neg_half {x z : ℝ} (hx : 0 < x) (hx' : x ≤ 1 / 100)
    (hz : -(1 / 2 : ℝ) ≤ z) (hz' : z ≤ 1 / 2) : deriv (logJ x) z ≤ -(1 / 2 : ℝ) := by
  rw [(hasDerivAt_logJ hx hx' hz).deriv]
  have hl := log_argument_le_neg_four hx hx'
  have hg := (abs_le.mp (abs_psi_le_three (by linarith : (1 / 2 : ℝ) ≤ 1 + z) (by linarith : 1 + z ≤ 2))).1
  have hr := remainder_logSlope_le_half hx.le hx' hz
  rw [add_comm 1 z] at hg
  linarith

lemma antitoneOn_logJ_add_half {x : ℝ} (hx : 0 < x) (hx' : x ≤ 1 / 100) :
    AntitoneOn (fun z : ℝ ↦ logJ x z + z / 2) (Set.Icc (-(1 / 2)) (1 / 2)) := by
  let D : Set ℝ := Set.Icc (-(1 / 2)) (1 / 2)
  have hd : ∀ z ∈ D, HasDerivAt (fun z : ℝ ↦ logJ x z + z / 2)
      (deriv (logJ x) z + 1 / 2) z := by
    intro z hz
    have hlog := (hasDerivAt_logJ hx hx' hz.1).differentiableAt.hasDerivAt
    convert! hlog.add ((hasDerivAt_id z).div_const 2) using 1
  apply antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc _ _)
    (fun z hz ↦ (hd z hz).continuousAt.continuousWithinAt)
    (fun z hz ↦ (hd z (interior_subset hz)).hasDerivWithinAt)
  intro z hz
  have h := deriv_logJ_le_neg_half hx hx' (interior_subset hz).1 (interior_subset hz).2
  linarith

theorem J_order_comparison {x r : ℝ} (hx : 0 < x) (hx' : x ≤ 1 / 100)
    (hr : 0 ≤ r) (hr' : r ≤ 1 / 4) :
    J x (2 * r) ≤ Real.exp (-2 * r) * J x (-2 * r) := by
  have hlo : -(1 / 2 : ℝ) ≤ -2 * r := by linarith
  have hhi : 2 * r ≤ (1 / 2 : ℝ) := by linarith
  have h := antitoneOn_logJ_add_half hx hx'
    (show -2 * r ∈ Set.Icc (-(1 / 2)) (1 / 2) from ⟨hlo, by linarith⟩)
    (show 2 * r ∈ Set.Icc (-(1 / 2)) (1 / 2) from ⟨by linarith, hhi⟩)
    (by linarith : -2 * r ≤ 2 * r)
  have hexp := Real.exp_le_exp.mpr (show logJ x (2 * r) ≤ -2 * r + logJ x (-2 * r) by linarith)
  rw [Real.exp_add, exp_logJ hx hx' (by linarith), exp_logJ hx hx' hlo] at hexp
  exact hexp

lemma J_negative_order_lower {x r : ℝ} (hx : 0 < x) (hx' : x ≤ 1 / 100)
    (hr : 0 ≤ r) (hr' : r ≤ 1 / 4) :
    (2 / x) ^ (2 * r) / 4 ≤ J x (-2 * r) := by
  have hz : -(1 / 2 : ℝ) ≤ -2 * r := by linarith
  have hg : Real.Gamma (-2 * r + 1) ≤ 2 := Gamma_le_two (by linarith) (by linarith)
  have hgp : 0 < Real.Gamma (-2 * r + 1) := Real.Gamma_pos_of_pos (by linarith)
  have hrlo := (abs_le.mp (abs_realR_le hx.le hx' hz)).1
  have hsq := small_argument_sq hx.le hx'
  have hpow : (x / 2) ^ (-2 * r) = (2 / x) ^ (2 * r) := by
    rw [show -2 * r = -(2 * r) by ring, Real.rpow_neg (by positivity), ← Real.inv_rpow (by positivity)]
    congr 1
    field_simp
  rw [J, hpow]
  have hp : 0 < (2 / x) ^ (2 * r) := Real.rpow_pos_of_pos (by positivity) _
  calc
    (2 / x) ^ (2 * r) / 4 = ((2 / x) ^ (2 * r) / 2) * (1 / 2) := by ring
    _ ≤ (2 / x) ^ (2 * r) / Real.Gamma (-2 * r + 1) * (1 + realR x (-2 * r)) := by
      apply mul_le_mul
      · exact div_le_div_of_nonneg_left hp.le hgp hg
      · linarith
      · norm_num
      · positivity

theorem J_order_difference_lower {x r : ℝ} (hx : 0 < x) (hx' : x ≤ 1 / 100)
    (hr : 0 ≤ r) (hr' : r ≤ 1 / 4) :
    (2 / x) ^ (2 * r) * (1 - Real.exp (-2 * r)) / 4 ≤
      J x (-2 * r) - J x (2 * r) := by
  have hcomp := J_order_comparison hx hx' hr hr'
  have hlo := J_negative_order_lower hx hx' hr hr'
  have he : Real.exp (-2 * r) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
  have hm := mul_le_mul_of_nonneg_right hlo (sub_nonneg.mpr he)
  nlinarith

lemma one_sub_exp_neg_two_mul_ge {r : ℝ} (hr : 0 ≤ r) (hr' : r ≤ 1 / 4) :
    r ≤ 1 - Real.exp (-2 * r) := by
  have he := Real.add_one_le_exp (2 * r)
  have hp : 0 < 1 + 2 * r := by linarith
  have hi : Real.exp (-2 * r) ≤ 1 / (1 + 2 * r) := by
    rw [show -2 * r = -(2 * r) by ring, Real.exp_neg, ← one_div]
    apply one_div_le_one_div_of_le hp
    linarith
  have hq : 1 / (1 + 2 * r) ≤ 1 - r := (div_le_iff₀ hp).mpr (by nlinarith)
  linarith

theorem J_order_difference_lower_linear {x r : ℝ} (hx : 0 < x) (hx' : x ≤ 1 / 100)
    (hr : 0 ≤ r) (hr' : r ≤ 1 / 4) :
    r * (2 / x) ^ (2 * r) / 4 ≤ J x (-2 * r) - J x (2 * r) := by
  have h := J_order_difference_lower hx hx' hr hr'
  have hp : 0 < (2 / x) ^ (2 * r) := Real.rpow_pos_of_pos (by positivity) _
  have hm := mul_le_mul_of_nonneg_left (one_sub_exp_neg_two_mul_ge hr hr') hp.le
  nlinarith

theorem nAtive_besselJ_order_difference_lower {x r : ℝ} (hx : 0 < x) (hx' : x ≤ 1 / 100)
    (hr : 0 ≤ r) (hr' : r ≤ 1 / 4) :
    (2 / x) ^ (2 * r) * (1 - Real.exp (-2 * r)) / 4 ≤
      (Complex.besselJ (-2 * r : ℝ) x - Complex.besselJ (2 * r : ℝ) x).re := by
  rw [besselJ_eq_ofReal hx.le (by linarith : -(1 / 2 : ℝ) ≤ -2 * r),
    besselJ_eq_ofReal hx.le (by linarith : -(1 / 2 : ℝ) ≤ 2 * r)]
  simpa using J_order_difference_lower hx hx' hr hr'

theorem nAtive_besselJ_order_difference_lower_scale {x r Y : ℝ}
    (hx : 0 < x) (hx' : x ≤ 1 / 100) (hr : 0 ≤ r) (hr' : r ≤ 1 / 4)
    (hY : 0 ≤ Y) (hYx : Y * x ≤ 2) :
    r * Y ^ (2 * r) / 4 ≤
      (Complex.besselJ (-2 * r : ℝ) x - Complex.besselJ (2 * r : ℝ) x).re := by
  have hp : Y ^ (2 * r) ≤ (2 / x) ^ (2 * r) :=
    Real.rpow_le_rpow hY ((le_div_iff₀ hx).mpr hYx) (by positivity)
  rw [besselJ_eq_ofReal hx.le (by linarith : -(1 / 2 : ℝ) ≤ -2 * r),
    besselJ_eq_ofReal hx.le (by linarith : -(1 / 2 : ℝ) ≤ 2 * r)]
  have h := J_order_difference_lower_linear hx hx' hr hr'
  have hm := mul_le_mul_of_nonneg_left hp hr
  simp only [Complex.sub_re, Complex.ofReal_re]
  linarith

theorem nAtive_besselJ_order_difference_pos {x r : ℝ} (hx : 0 < x) (hx' : x ≤ 1 / 100)
    (hr : 0 < r) (hr' : r ≤ 1 / 4) :
    0 < (Complex.besselJ (-2 * r : ℝ) x - Complex.besselJ (2 * r : ℝ) x).re := by
  rw [besselJ_eq_ofReal hx.le (by linarith : -(1 / 2 : ℝ) ≤ -2 * r),
    besselJ_eq_ofReal hx.le (by linarith : -(1 / 2 : ℝ) ≤ 2 * r)]
  simp only [Complex.sub_re, Complex.ofReal_re]
  exact lt_of_lt_of_le (by positivity : 0 < r * (2 / x) ^ (2 * r) / 4)
    (J_order_difference_lower_linear hx hx' hr.le hr')

end
end Erdos287.ClassicalDI.Bessel
end

-- Source: Erdos287/ClassicalDI/Bessel/LogAverage.lean (github.com/Galuisss/erdos-287-lean) ; modified
section
namespace Erdos287.ClassicalDI.Bessel

noncomputable section

open MeasureTheory Set Erdos287.BesselOrder
open scoped Topology

def logAverage (Y : ℝ) (f : ℝ → ℝ) : ℝ :=
  ∫ t : ℝ, logDensity t * f (logArgument Y t)

theorem logAverage_eq_integral {Y : ℝ} (hY : 0 < Y) (f : ℝ → ℝ) :
    logAverage Y f = ∫ x in Ioi (0 : ℝ), phi Y x / x * f x := by
  have hC : 0 < 1000 * Y := by positivity
  symm
  calc
    _ = ∫ x in Ioi (0 : ℝ), x⁻¹ •
        (logDensity (Real.log x + Real.log (1000 * Y)) * f (Real.exp (Real.log x))) := by
      apply setIntegral_congr_fun measurableSet_Ioi
      intro x hx
      have hxp : 0 < x := hx
      simp [phi, hxp, Real.exp_log hxp, smul_eq_mul, div_eq_mul_inv]
      ring
    _ = ∫ t : ℝ, logDensity (t + Real.log (1000 * Y)) * f (Real.exp t) := by
      convert! integral_comp_log_Ioi_zero
        (fun t ↦ logDensity (t + Real.log (1000 * Y)) * f (Real.exp t)) using 1
    _ = logAverage Y f := by
      have he := integral_add_right_eq_self
        (fun t : ℝ ↦ logDensity t * f (logArgument Y t)) (Real.log (1000 * Y)) (μ := volume)
      convert! he using 1
      congr 1
      funext t
      simp [logArgument, Real.exp_add, Real.exp_log hC, ne_of_gt hC]

lemma logAverage_integrable {Y : ℝ} {f : ℝ → ℝ}
    (hf : Continuous (fun t ↦ f (logArgument Y t))) :
    Integrable (fun t : ℝ ↦ logDensity t * f (logArgument Y t)) :=
  (logDensity_contDiff.continuous.mul hf).integrable_of_hasCompactSupport
    logDensity_hasCompactSupport.mul_right

theorem integrable_phi_mul {Y : ℝ} (hY : 0 < Y) {f : ℝ → ℝ}
    (hf : Continuous (fun t ↦ f (logArgument Y t))) :
    IntegrableOn (fun x ↦ phi Y x / x * f x) (Ioi 0) := by
  have hC : 0 < 1000 * Y := by positivity
  have hi : Integrable (fun t : ℝ ↦
      logDensity (t + Real.log (1000 * Y)) * f (Real.exp t)) := by
    have ht := (logAverage_integrable hf).comp_add_right (Real.log (1000 * Y))
    convert! ht using 1
    funext t
    simp [logArgument, Real.exp_add, Real.exp_log hC, ne_of_gt hC]
  have hl := (integrableOn_comp_log_Ioi_zero
    (fun t ↦ logDensity (t + Real.log (1000 * Y)) * f (Real.exp t))).mpr hi
  apply hl.congr
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
  have hxp : 0 < x := hx
  simp [phi, hxp, Real.exp_log hxp, smul_eq_mul, div_eq_mul_inv]
  ring

lemma logAverage_ge {Y C : ℝ} {f : ℝ → ℝ}
    (hf : Continuous (fun t ↦ f (logArgument Y t)))
    (hlo : ∀ t ∈ Function.support logDensity, C ≤ f (logArgument Y t)) :
    C ≤ logAverage Y f := by
  calc
    C = ∫ t : ℝ, logDensity t * C := by rw [integral_mul_const, integral_logDensity]; ring
    _ ≤ logAverage Y f := by
      apply integral_mono (logDensity_integrable.mul_const C) (logAverage_integrable hf)
      intro t
      by_cases ht : logDensity t = 0
      · simp [ht]
      · exact mul_le_mul_of_nonneg_left (hlo t ht) (logDensity_nonneg t)

def besselDifference (r x : ℝ) : ℝ :=
  (Complex.besselJ (-2 * r : ℝ) x - Complex.besselJ (2 * r : ℝ) x).re

lemma continuous_besselDifference_logArgument {Y : ℝ} (hY : 0 < Y) (r : ℝ) :
    Continuous (fun t ↦ besselDifference r (logArgument Y t)) := by
  have hcurve : Continuous (fun t : ℝ ↦ (logArgument Y t : ℂ)) := by
    unfold logArgument
    fun_prop
  have hJ (z : ℂ) : Continuous (fun t : ℝ ↦ Complex.besselJ z (logArgument Y t)) := by
    apply continuous_iff_continuousAt.mpr
    intro t
    change ContinuousAt ((Complex.besselJ z) ∘ (fun t : ℝ ↦ (logArgument Y t : ℂ))) t
    exact ContinuousAt.comp (f := fun t : ℝ ↦ (logArgument Y t : ℂ)) (x := t)
      (Complex.analyticAt_besselJ z (Complex.ofReal_mem_slitPlane.mpr
        (logArgument_pos hY t))).continuousAt hcurve.continuousAt
  exact Complex.continuous_re.comp ((hJ (-2 * r : ℝ)).sub (hJ (2 * r : ℝ)))

theorem integrable_phi_besselDifference {Y : ℝ} (hY : 0 < Y) (r : ℝ) :
    IntegrableOn (fun x ↦ phi Y x / x * besselDifference r x) (Ioi 0) :=
  integrable_phi_mul hY (continuous_besselDifference_logArgument hY r)

theorem logAverage_besselDifference_lower {Y r : ℝ} (hY : 1 ≤ Y)
    (hr : 0 ≤ r) (hr' : r ≤ 1 / 4) :
    r * Y ^ (2 * r) / 4 ≤ logAverage Y (besselDifference r) := by
  apply logAverage_ge (continuous_besselDifference_logArgument (by linarith) r)
  intro t ht
  have hb := logArgument_support_bounds hY ht
  exact nAtive_besselJ_order_difference_lower_scale hb.1 hb.2.1 hr hr'
    (by linarith) hb.2.2

end
end Erdos287.ClassicalDI.Bessel
end

-- Source: Erdos287/ClassicalDI/Bessel/SourceLower.lean (github.com/Galuisss/erdos-287-lean) ; modified
section
namespace Erdos287.ClassicalDI.Bessel

noncomputable section

open MeasureTheory Set Erdos287.BesselOrder
open scoped Topology

def sameSignTransformReal (g : ℝ → ℝ) (t : ℂ) : ℂ :=
  (Real.pi : ℂ) / Complex.sinh ((Real.pi : ℂ) * t) *
    ∫ x in Ioi (0 : ℝ),
      (Complex.besselJ (2 * Complex.I * t) x - Complex.besselJ (-2 * Complex.I * t) x) /
        (2 * Complex.I) * (g x / x : ℂ)

def exceptionalTransform (Y r : ℝ) : ℝ :=
  -(Real.pi / (2 * Real.sin (Real.pi * r))) * logAverage Y (besselDifference r)

lemma sin_exceptional_pos {r : ℝ} (hr : 0 < r) (hr' : r ≤ 1 / 4) :
    0 < Real.sin (Real.pi * r) :=
  Real.sin_pos_of_pos_of_lt_pi (by positivity) (by nlinarith [Real.pi_pos])

lemma besselDifference_eq_ofReal {x r : ℝ} (hx : 0 < x)
    (hr : 0 ≤ r) (hr' : r ≤ 1 / 4) :
    Complex.besselJ (-2 * r : ℝ) x - Complex.besselJ (2 * r : ℝ) x =
      (besselDifference r x : ℂ) := by
  rw [besselJ_eq_ofReal hx.le (by linarith : -(1 / 2 : ℝ) ≤ -2 * r),
    besselJ_eq_ofReal hx.le (by linarith : -(1 / 2 : ℝ) ≤ 2 * r)]
  unfold besselDifference
  rw [besselJ_eq_ofReal hx.le (by linarith : -(1 / 2 : ℝ) ≤ -2 * r),
    besselJ_eq_ofReal hx.le (by linarith : -(1 / 2 : ℝ) ≤ 2 * r)]
  simp

theorem sameSignTransformReal_exceptional {Y r : ℝ} (hY : 0 < Y)
    (hr : 0 < r) (hr' : r ≤ 1 / 4) :
    sameSignTransformReal (phi Y) ((r : ℂ) * Complex.I) = (exceptionalTransform Y r : ℂ) := by
  have hord₁ : 2 * Complex.I * ((r : ℂ) * Complex.I) = ((-2 * r : ℝ) : ℂ) := by
    push_cast
    ring_nf
    simp [Complex.I_sq]
  have hord₂ : -2 * Complex.I * ((r : ℂ) * Complex.I) = ((2 * r : ℝ) : ℂ) := by
    push_cast
    ring_nf
    simp [Complex.I_sq]
  have hsinh : Complex.sinh ((Real.pi : ℂ) * ((r : ℂ) * Complex.I)) =
      (Real.sin (Real.pi * r) : ℂ) * Complex.I := by
    rw [← mul_assoc, Complex.sinh_mul_I, ← Complex.ofReal_mul, ← Complex.ofReal_sin]
  have hsin : (Real.sin (Real.pi * r) : ℂ) ≠ 0 := by
    exact_mod_cast (sin_exceptional_pos hr hr').ne'
  rw [sameSignTransformReal, hord₁, hord₂, hsinh]
  have hint : (∫ x in Ioi (0 : ℝ),
      (Complex.besselJ (-2 * r : ℝ) x - Complex.besselJ (2 * r : ℝ) x) /
        (2 * Complex.I) * (phi Y x / x : ℂ)) =
      ((∫ x in Ioi (0 : ℝ), phi Y x / x * besselDifference r x : ℝ) : ℂ) /
        (2 * Complex.I) := by
    calc
      _ = ∫ x in Ioi (0 : ℝ),
          ((phi Y x / x * besselDifference r x : ℝ) : ℂ) / (2 * Complex.I) := by
        apply setIntegral_congr_fun measurableSet_Ioi
        intro x hx
        dsimp only
        rw [besselDifference_eq_ofReal (show 0 < x from hx) hr.le hr']
        push_cast
        ring
      _ = _ := by
        simp_rw [div_eq_mul_inv]
        rw [integral_mul_const]
        congr 1
        convert! integral_complex_ofReal (μ := volume.restrict (Ioi (0 : ℝ)))
          (f := fun x ↦ phi Y x * x⁻¹ * besselDifference r x) using 1
  rw [hint, exceptionalTransform, logAverage_eq_integral hY]
  push_cast
  field_simp [hsin, Complex.I_ne_zero]
  ring_nf
  simp [Complex.I_sq]

theorem neg_exceptionalTransform_lower {Y r : ℝ} (hY : 1 ≤ Y)
    (hr : 0 < r) (hr' : r ≤ 1 / 4) :
    Y ^ (2 * r) / 16 ≤ -exceptionalTransform Y r := by
  have hs := sin_exceptional_pos hr hr'
  have hcoef : 0 < Real.pi / (2 * Real.sin (Real.pi * r)) := by positivity
  have hc : (1 / 2 : ℝ) ≤ Real.pi / (2 * Real.sin (Real.pi * r)) * r := by
    rw [div_mul_eq_mul_div]
    apply (le_div_iff₀ (by positivity : 0 < 2 * Real.sin (Real.pi * r))).mpr
    nlinarith [Real.sin_le (show 0 ≤ Real.pi * r by positivity)]
  have hlow := logAverage_besselDifference_lower hY hr.le hr'
  have hm := mul_le_mul_of_nonneg_left hlow hcoef.le
  have hp : 0 < Y ^ (2 * r) := Real.rpow_pos_of_pos (by linarith) _
  have hmc := mul_le_mul_of_nonneg_right hc hp.le
  unfold exceptionalTransform
  nlinarith

theorem exceptionalTransform_neg {Y r : ℝ} (hY : 1 ≤ Y)
    (hr : 0 < r) (hr' : r ≤ 1 / 4) : exceptionalTransform Y r < 0 := by
  have h := neg_exceptionalTransform_lower hY hr hr'
  have hp : 0 < Y ^ (2 * r) := Real.rpow_pos_of_pos (by linarith) _
  linarith

def sameSignSpectralWeight (g : ℝ → ℝ) (t : ℂ) : ℂ :=
  sameSignTransformReal g t / Complex.cosh ((Real.pi : ℂ) * t)

lemma cos_exceptional_pos {r : ℝ} (hr : 0 ≤ r) (hr' : r ≤ 1 / 4) :
    0 < Real.cos (Real.pi * r) := by
  apply Real.cos_pos_of_mem_Ioo
  constructor <;> nlinarith [Real.pi_pos]

theorem sameSignSpectralWeight_exceptional_lower {Y r : ℝ} (hY : 1 ≤ Y)
    (hr : 0 < r) (hr' : r ≤ 1 / 4) :
    (sameSignSpectralWeight (phi Y) ((r : ℂ) * Complex.I)).re < 0 ∧
      Y ^ (2 * r) / 16 ≤ ‖sameSignSpectralWeight (phi Y) ((r : ℂ) * Complex.I)‖ := by
  have hc := cos_exceptional_pos hr.le hr'
  have ht := exceptionalTransform_neg hY hr hr'
  have hcosh : Complex.cosh ((Real.pi : ℂ) * ((r : ℂ) * Complex.I)) =
      (Real.cos (Real.pi * r) : ℂ) := by
    rw [← mul_assoc, Complex.cosh_mul_I, ← Complex.ofReal_mul, ← Complex.ofReal_cos]
  rw [sameSignSpectralWeight, sameSignTransformReal_exceptional (by linarith) hr hr', hcosh,
    ← Complex.ofReal_div]
  constructor
  · change exceptionalTransform Y r / Real.cos (Real.pi * r) < 0
    exact div_neg_of_neg_of_pos ht hc
  · rw [Complex.norm_real, Real.norm_eq_abs, abs_of_neg (div_neg_of_neg_of_pos ht hc)]
    have hlo := neg_exceptionalTransform_lower hY hr hr'
    have hle : -exceptionalTransform Y r ≤ -exceptionalTransform Y r / Real.cos (Real.pi * r) := by
      apply (le_div_iff₀ hc).mpr
      have hh := mul_le_mul_of_nonneg_left (Real.cos_le_one (Real.pi * r)) (by linarith : 0 ≤ -exceptionalTransform Y r)
      simpa using hh
    rw [← neg_div]
    exact hlo.trans hle

end
end Erdos287.ClassicalDI.Bessel
end

-- Source: Erdos287/ClassicalDI/Bessel/UpperKernel.lean (github.com/Galuisss/erdos-287-lean) ; modified
section
namespace Erdos287.ClassicalDI.Bessel

noncomputable section

open Erdos287.BesselOrder Erdos287.BesselSeries
open scoped Topology

lemma abs_logGamma_one_add {z : ℝ} (hz : -(1 / 2 : ℝ) ≤ z) (hz' : z ≤ 1 / 2) :
    |logGamma (z + 1)| ≤ 3 * |z| := by
  have h := Convex.norm_image_sub_le_of_norm_deriv_le (f := logGamma) (C := 3)
    (s := Set.Icc (1 / 2 : ℝ) 2)
    (fun s hs ↦ differentiableAt_logGamma (by linarith [hs.1]))
    (fun s hs ↦ by simpa only [psi, Real.norm_eq_abs] using abs_psi_le_three hs.1 hs.2)
    (convex_Icc _ _) (by norm_num : (1 : ℝ) ∈ Set.Icc (1 / 2) 2)
    (show z + 1 ∈ Set.Icc (1 / 2) 2 by constructor <;> linarith)
  simpa [logGamma, Real.Gamma_one, Real.norm_eq_abs] using h

lemma inv_Gamma_one_add_le_nine {z : ℝ} (hz : -(1 / 2 : ℝ) ≤ z) (hz' : z ≤ 1 / 2) :
    (Real.Gamma (z + 1))⁻¹ ≤ 9 := by
  have hlog := (abs_le.mp (abs_logGamma_one_add hz hz')).1
  have haz : |z| ≤ (1 / 2 : ℝ) := abs_le.mpr ⟨hz, hz'⟩
  have hp : 0 < Real.Gamma (z + 1) := Real.Gamma_pos_of_pos (by linarith)
  have he : Real.exp (-2) ≤ Real.Gamma (z + 1) := by
    rw [← Real.exp_log hp]
    exact Real.exp_le_exp.mpr (by dsimp [logGamma] at hlog; linarith)
  have hi := one_div_le_one_div_of_le (Real.exp_pos (-2)) he
  simp only [Real.exp_neg, one_div, inv_inv] at hi
  have he : Real.exp (2 : ℝ) ≤ 9 := by
    rw [show (2 : ℝ) = 1 + 1 by norm_num, Real.exp_add]
    nlinarith [Real.exp_one_lt_three, Real.exp_pos 1]
  exact hi.trans he

lemma rpow_order_le {x a z : ℝ} (hx : 0 < x) (hx' : x ≤ 1 / 100) (hz : -a ≤ z) :
    (x / 2) ^ z ≤ (2 / x) ^ a := by
  have hp : 0 < x / 2 := by positivity
  have hb : 1 ≤ 2 / x := (le_div_iff₀ hx).mpr (by linarith)
  have he : (x / 2) ^ z = (2 / x) ^ (-z) := by
    rw [Real.rpow_neg (by positivity), ← Real.inv_rpow (by positivity)]
    congr 1
    field_simp
  rw [he]
  exact Real.rpow_le_rpow_of_exponent_le hb (by linarith)

lemma J_le_power {x a z : ℝ} (hx : 0 < x) (hx' : x ≤ 1 / 100)
    (hz : -(1 / 2 : ℝ) ≤ z) (hz' : z ≤ 1 / 2) (hza : -a ≤ z) :
    J x z ≤ 18 * (2 / x) ^ a := by
  have hΓ := inv_Gamma_one_add_le_nine hz hz'
  have hR := (abs_le.mp (abs_realR_le hx.le hx' hz)).2
  have hsq := small_argument_sq hx.le hx'
  have hp := rpow_order_le hx hx' hza
  rw [J, div_eq_mul_inv]
  calc
    _ ≤ ((2 / x) ^ a * 9) * 2 := by
      apply mul_le_mul
      · exact mul_le_mul hp hΓ
          (inv_nonneg.mpr (Real.Gamma_pos_of_pos (by linarith)).le) (by positivity)
      · linarith
      · exact (one_add_realR_pos hx.le hx' hz).le
      · positivity
    _ = _ := by ring

lemma abs_remainder_logSlope_le_half {x z : ℝ} (hx : 0 ≤ x) (hx' : x ≤ 1 / 100)
    (hz : -(1 / 2 : ℝ) ≤ z) :
    |deriv (realR x) z / (1 + realR x z)| ≤ 1 / 2 := by
  rw [abs_div, abs_of_pos (one_add_realR_pos hx hx' hz)]
  apply (div_le_iff₀ (one_add_realR_pos hx hx' hz)).mpr
  have hr := (abs_le.mp (abs_realR_le hx hx' hz)).1
  have hd := abs_deriv_realR_le hx hx' hz
  have hsq := small_argument_sq hx hx'
  nlinarith

lemma abs_deriv_logJ_le {x z : ℝ} (hx : 0 < x) (hx' : x ≤ 1 / 100)
    (hz : -(1 / 2 : ℝ) ≤ z) (hz' : z ≤ 1 / 2) :
    |deriv (logJ x) z| ≤ Real.log (2 / x) + 4 := by
  rw [(hasDerivAt_logJ hx hx' hz).deriv]
  have hlog : |Real.log (x / 2)| = Real.log (2 / x) := by
    rw [abs_of_neg (lt_of_le_of_lt (log_argument_le_neg_four hx hx') (by norm_num))]
    rw [Real.log_div hx.ne' (by norm_num), Real.log_div (by norm_num) hx.ne']
    ring
  have hg := abs_psi_le_three (by linarith : (1 / 2 : ℝ) ≤ 1 + z) (by linarith : 1 + z ≤ 2)
  rw [add_comm 1 z] at hg
  calc
    _ ≤ |Real.log (x / 2)| + |psi (z + 1)| +
        |deriv (realR x) z / (1 + realR x z)| :=
      (abs_add_le _ _).trans (add_le_add (abs_sub _ _) le_rfl)
    _ ≤ _ := by rw [hlog]; linarith [abs_remainder_logSlope_le_half hx.le hx' hz]

lemma hasDerivAt_J {x z : ℝ} (hx : 0 < x) (hx' : x ≤ 1 / 100)
    (hz : -(1 / 2 : ℝ) ≤ z) :
    HasDerivAt (J x) (J x z * deriv (logJ x) z) z := by
  have hp := (Real.hasStrictDerivAt_const_rpow (show 0 < x / 2 by positivity) z).hasDerivAt
  have hΓ := (Real.differentiableAt_Gamma (s := z + 1) (fun n ↦ by
    have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    linarith)).hasDerivAt.comp z ((hasDerivAt_id z).add_const 1)
  have hr := (hasDerivAt_realR hx.le hx' hz).differentiableAt.hasDerivAt
  have hΓ0 := (Real.Gamma_pos_of_pos (show 0 < z + 1 by linarith)).ne'
  have hR0 := (one_add_realR_pos hx.le hx' hz).ne'
  convert! (hp.div hΓ hΓ0).mul (hr.const_add 1) using 1
  rw [(hasDerivAt_logJ hx hx' hz).deriv]
  simp only [J, psi_eq (show 0 < z + 1 by linarith), Function.comp_apply, id_eq, Pi.div_apply]
  field_simp [hΓ0, hR0]
  <;> ring

lemma abs_deriv_J_le {x a z : ℝ} (hx : 0 < x) (hx' : x ≤ 1 / 100)
    (hz : -(1 / 2 : ℝ) ≤ z) (hz' : z ≤ 1 / 2) (hza : -a ≤ z) :
    |deriv (J x) z| ≤ 18 * (2 / x) ^ a * (Real.log (2 / x) + 4) := by
  rw [(hasDerivAt_J hx hx' hz).deriv, abs_mul, abs_of_pos (J_pos hx hx' hz)]
  exact mul_le_mul (J_le_power hx hx' hz hz' hza)
    (abs_deriv_logJ_le hx hx' hz hz') (abs_nonneg _) (by positivity)

theorem abs_J_order_difference_upper {x r : ℝ} (hx : 0 < x) (hx' : x ≤ 1 / 100)
    (hr : 0 ≤ r) (hr' : r ≤ 1 / 4) :
    |J x (-2 * r) - J x (2 * r)| ≤
      72 * r * (2 / x) ^ (2 * r) * (Real.log (2 / x) + 4) := by
  have h := Convex.norm_image_sub_le_of_norm_deriv_le (f := J x)
    (C := 18 * (2 / x) ^ (2 * r) * (Real.log (2 / x) + 4))
    (s := Set.Icc (-2 * r) (2 * r))
    (fun z hz ↦ (hasDerivAt_J hx hx' (by linarith [hz.1])).differentiableAt)
    (fun z hz ↦ by
      simpa only [Real.norm_eq_abs] using abs_deriv_J_le hx hx'
        (by linarith [hz.1]) (by linarith [hz.2]) (by linarith [hz.1]))
    (convex_Icc _ _) (by constructor <;> linarith : -2 * r ∈ Set.Icc (-2 * r) (2 * r))
    (by constructor <;> linarith : 2 * r ∈ Set.Icc (-2 * r) (2 * r))
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (by linarith : 0 ≤ 2 * r - -2 * r)] at h
  rw [abs_sub_comm]
  nlinarith

end
end Erdos287.ClassicalDI.Bessel
end

