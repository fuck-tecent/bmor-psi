import Mathlib.Analysis.Fourier.Inversion
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Conjectures.Goldbach.BlueKloostermanModulationV2.Pack10
import Conjectures.Goldbach.BlueKloostermanModulationV2.Pack31
import Conjectures.Goldbach.BlueKloostermanModulationV2.Pack35

/-
Machine-merged proof bundle for task L-goldbach-blue-kloosterman-modulation-v2 (file 43 of 64).
Contains source files adapted from the repository github.com/Galuisss/erdos-287-lean at commit 5c8d4de04cfcc78f4fe458a526186930c3f3a6ef,
licensed under the Apache License, Version 2.0. Modified: merged into one file, comments removed,
unused declarations removed, proofs repaired for toolchain v4.36.0, module-system markers removed.
The licence text is the file LICENSE at the root of this repository.
-/

-- Source: Erdos287/KuznetsovRadial/SameSignHankelSchwartz.lean (github.com/Galuisss/erdos-287-lean) ; modified
section
namespace Erdos287.KuznetsovRadial

noncomputable section

open MeasureTheory Set Filter BesselTransform FourierTransform
open scoped Topology FourierTransform ComplexConjugate


set_option maxHeartbeats 1800000 in
def realAxisSchwartz (F : SchwartzMap ℂ ℂ) : SchwartzMap ℝ ℂ :=
  SchwartzMap.compCLMOfAntilipschitz ℂ Complex.ofRealCLM.hasTemperateGrowth
    Complex.isometry_ofReal.antilipschitz F

set_option maxHeartbeats 1800000 in
lemma integrable_realAxisSchwartz_mul (F : SchwartzMap ℂ ℂ) :
    Integrable (fun r : ℝ => (r : ℂ) * F r) := by
  have hh : (fun r : ℝ => (r : ℂ)).HasTemperateGrowth := Complex.ofRealCLM.hasTemperateGrowth
  have hi : Integrable (SchwartzMap.smulLeftCLM ℂ (fun r : ℝ => (r : ℂ)) (realAxisSchwartz F))
      (volume : Measure ℝ) := (SchwartzMap.smulLeftCLM ℂ (fun r : ℝ => (r : ℂ)) (realAxisSchwartz F)).integrable
  have hi' : Integrable (fun r : ℝ => (r : ℂ) * realAxisSchwartz F r) := by
    simpa only [SchwartzMap.smulLeftCLM_apply hh, smul_eq_mul] using hi
  exact hi'

set_option maxHeartbeats 1800000 in
def radialSchwartzPolarKernel (F : SchwartzMap ℂ ℂ) (ξ : ℝ) (p : ℝ × ℝ) : ℂ :=
  Complex.exp (((-2 * Real.pi * ξ * p.1 * Real.cos p.2 : ℝ) : ℂ) * Complex.I) *
    ((p.1 : ℂ) * F p.1)

set_option maxHeartbeats 1800000 in
lemma integrable_radialSchwartzPolarKernel (F : SchwartzMap ℂ ℂ) (ξ : ℝ) :
    IntegrableOn (radialSchwartzPolarKernel F ξ) (Ioi (0 : ℝ) ×ˢ Ioo (-Real.pi) Real.pi) := by
  have hg := (integrable_realAxisSchwartz_mul F).integrableOn (s := Ioi (0 : ℝ))
  have hi : IntegrableOn (fun _ : ℝ => (1 : ℝ)) (Ioo (-Real.pi) Real.pi) := integrableOn_const (by simp)
  rw [IntegrableOn, Measure.volume_eq_prod, ← Measure.prod_restrict]
  have hc : Continuous (radialSchwartzPolarKernel F ξ) := by unfold radialSchwartzPolarKernel; fun_prop
  apply (hg.norm.mul_prod hi).mono' hc.aestronglyMeasurable
  apply Eventually.of_forall
  intro p
  simp only [radialSchwartzPolarKernel, norm_mul, Complex.norm_exp, Complex.mul_re,
    Complex.ofReal_re, Complex.I_re, Complex.ofReal_im, Complex.I_im, mul_zero, zero_mul,
    sub_zero, Real.exp_zero, one_mul, mul_one, le_refl]

set_option maxHeartbeats 1800000 in
lemma radialSchwartzPolarKernel_inner_integral (F : SchwartzMap ℂ ℂ) (ξ r : ℝ) :
    (∫ θ : ℝ in Ioo (-Real.pi) Real.pi, radialSchwartzPolarKernel F ξ (r, θ)) =
      ((2 * Real.pi : ℝ) : ℂ) * nAtiveJNat 0 ((2 * Real.pi * ξ * r : ℝ) : ℂ) *
        ((r : ℂ) * F r) := by
  unfold radialSchwartzPolarKernel
  simp only [Prod.fst, Prod.snd]
  rw [integral_mul_const, ← integral_Ioc_eq_integral_Ioo,
    ← intervalIntegral.integral_of_le (by linarith [Real.pi_pos] : -Real.pi ≤ Real.pi)]
  have he : (fun θ : ℝ => Complex.exp (((-2 * Real.pi * ξ * r * Real.cos θ : ℝ) : ℂ) * Complex.I)) =
      fun θ : ℝ => Complex.exp ((((-2 * Real.pi * ξ * r : ℝ) : ℂ) * (Real.cos θ : ℂ)) * Complex.I) := by
    funext θ
    push_cast
    rfl
  rw [he, integral_exp_cos_eq_nAtiveJNat_zero]
  rw [show (((-2 * Real.pi * ξ * r : ℝ) : ℂ)) = -(((2 * Real.pi * ξ * r : ℝ) : ℂ)) by push_cast; ring,
    nAtiveJNat_neg]
  simp only [pow_zero, one_mul]
  push_cast
  rfl

set_option maxHeartbeats 1800000 in
theorem radialSchwartz_fourier_real (F : SchwartzMap ℂ ℂ)
    (hF : ∀ z : ℂ, F z = F (‖z‖ : ℝ)) (ξ : ℝ) :
    (𝓕 F : SchwartzMap ℂ ℂ) ξ =
      ((2 * Real.pi : ℝ) : ℂ) * ∫ r : ℝ in Ioi 0,
        nAtiveJNat 0 ((2 * Real.pi * ξ * r : ℝ) : ℂ) * ((r : ℂ) * F r) := by
  rw [SchwartzMap.fourier_coe, Real.fourier_eq', ← Complex.integral_comp_polarCoord_symm]
  trans ∫ p : ℝ × ℝ in Ioi (0 : ℝ) ×ˢ Ioo (-Real.pi) Real.pi, radialSchwartzPolarKernel F ξ p
  · apply setIntegral_congr_fun (measurableSet_Ioi.prod measurableSet_Ioo)
    intro p hp
    have hr : 0 < p.1 := hp.1
    dsimp only
    rw [hF (Complex.polarCoord.symm p), Complex.norm_polarCoord_symm, abs_of_pos hr]
    have hinner : inner ℝ (Complex.polarCoord.symm p) (ξ : ℂ) = ξ * p.1 * Real.cos p.2 := by
      simp only [Complex.inner, Complex.polarCoord_symm_apply, map_mul, map_add,
        Complex.conj_ofReal, Complex.conj_I, Complex.mul_re, Complex.add_re,
        Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im, mul_zero,
        zero_mul, sub_zero, add_zero, Complex.neg_re]
      ring
    rw [hinner]
    simp only [Algebra.smul_def, radialSchwartzPolarKernel, Algebra.algebraMap_self_apply]
    change (p.1 : ℂ) * (Complex.exp _ * F p.1) = _
    field_simp
    <;> ring
  · have hi := integrable_radialSchwartzPolarKernel F ξ
    rw [Measure.volume_eq_prod] at hi ⊢
    rw [setIntegral_prod _ hi]
    simp_rw [radialSchwartzPolarKernel_inner_integral]
    rw [← integral_const_mul]
    apply integral_congr_ae
    exact Eventually.of_forall (fun r => by ring)

end

end Erdos287.KuznetsovRadial
end

-- Source: Erdos287/KuznetsovRadial/SameSignHankelInversion.lean (github.com/Galuisss/erdos-287-lean) ; modified
section
namespace Erdos287.KuznetsovRadial

noncomputable section

open MeasureTheory Set Filter BesselTransform SpectralProbe FourierTransform
open scoped Topology FourierTransform


set_option maxHeartbeats 240000 in
lemma integrable_hankelSourceTransform_kernel {Y : ℝ} (g : LogTest Y) (hY : 0 < Y) (s : ℝ) :
    IntegrableOn (fun r : ℝ => nAtiveJNat 0 (s * r) * g.physical r) (Ioi 0) := by
  have hg : IntegrableOn g.physical (Ioi 0) :=
    ((logTest_physical_contDiff g hY).continuous.integrable_of_hasCompactSupport
      (logTest_physical_hasCompactSupport g hY)).integrableOn
  have hc : Continuous (fun r : ℝ => nAtiveJNat 0 (s * r) * g.physical r) := by
    have hcont := (logTest_physical_contDiff g hY).continuous
    exact ((continuous_nAtiveJNat 0).comp (continuous_const.mul Complex.continuous_ofReal)).mul hcont
  apply hg.norm.mono' hc.aestronglyMeasurable
  exact Eventually.of_forall (fun r => by
    rw [norm_mul]
    have hJ := norm_nAtiveJNat_zero_real_le_one (s * r)
    simp only [Complex.ofReal_mul] at hJ
    exact mul_le_of_le_one_left (norm_nonneg (g.physical r)) hJ)

set_option maxHeartbeats 240000 in
theorem continuous_hankelSourceTransform {Y : ℝ} (g : LogTest Y) (hY : 0 < Y) :
    Continuous (hankelSourceTransform g) := by
  apply continuous_iff_continuousAt.mpr
  intro s
  unfold hankelSourceTransform
  apply continuousAt_of_dominated (bound := fun r : ℝ => ‖g.physical r‖)
  · exact Eventually.of_forall (fun t => (integrable_hankelSourceTransform_kernel g hY t).aestronglyMeasurable)
  · apply Eventually.of_forall
    intro t
    exact Eventually.of_forall (fun r => by
      rw [norm_mul]
      have hJ := norm_nAtiveJNat_zero_real_le_one (t * r)
      simp only [Complex.ofReal_mul] at hJ
      exact mul_le_of_le_one_left (norm_nonneg (g.physical r)) hJ)
  · exact (((logTest_physical_contDiff g hY).continuous.integrable_of_hasCompactSupport
      (logTest_physical_hasCompactSupport g hY)).norm).integrableOn
  · exact Eventually.of_forall (fun r => by
      have hc : Continuous (fun t : ℝ => nAtiveJNat 0 (t * r) * g.physical r) := by exact ((continuous_nAtiveJNat 0).comp (Complex.continuous_ofReal.mul continuous_const)).mul continuous_const
      exact hc.continuousAt)

set_option maxHeartbeats 240000 in
theorem integrable_hankelSourceTransform_weight {Y : ℝ} (g : LogTest Y) (hY : 0 < Y) :
    IntegrableOn (fun s : ℝ => (s : ℂ) * hankelSourceTransform g s) (Ioi 0) := by
  have hi := (integrable_realAxisSchwartz_mul (𝓕 (radialHankelSchwartz g hY))).integrableOn (s := Ioi (0 : ℝ))
  have he : (fun r : ℝ => (r : ℂ) * (𝓕 (radialHankelSchwartz g hY) : SchwartzMap ℂ ℂ) r) =
      fun r : ℝ => (((2 * Real.pi * r : ℝ) : ℂ) * hankelSourceTransform g (2 * Real.pi * r)) := by
    funext r
    rw [radialHankelSchwartz_fourier_real]
    push_cast
    ring
  rw [he] at hi
  have hh := (integrableOn_Ioi_comp_mul_left_iff
    (fun s : ℝ => (s : ℂ) * hankelSourceTransform g s) 0
      (by positivity : 0 < 2 * Real.pi)).mp hi
  simpa only [mul_zero] using hh

set_option maxHeartbeats 240000 in
lemma radialSchwartz_inverse_real (F : SchwartzMap ℂ ℂ)
    (hF : ∀ z : ℂ, F z = F (‖z‖ : ℝ)) (x : ℝ) :
    (𝓕⁻ F : SchwartzMap ℂ ℂ) x =
      ((2 * Real.pi : ℝ) : ℂ) * ∫ r : ℝ in Ioi 0,
        nAtiveJNat 0 ((2 * Real.pi * x * r : ℝ) : ℂ) * ((r : ℂ) * F r) := by
  rw [SchwartzMap.fourierInv_coe, Real.fourierInv_eq_fourier_neg]
  have hh := radialSchwartz_fourier_real F hF (-x)
  rw [SchwartzMap.fourier_coe] at hh
  simp only [Complex.ofReal_neg] at hh
  rw [hh]
  refine congrArg (HMul.hMul _) ?_
  apply integral_congr_ae
  apply Eventually.of_forall
  intro r
  dsimp only
  rw [show (((2 * Real.pi * (-x) * r : ℝ) : ℂ)) = -(((2 * Real.pi * x * r : ℝ) : ℂ)) by
    push_cast; ring, nAtiveJNat_neg]
  simp only [pow_zero, one_mul]

set_option maxHeartbeats 240000 in
theorem hankelSourceTransform_inverse {Y : ℝ} (g : LogTest Y) (hY : 0 < Y) {x : ℝ} (hx : 0 < x) :
    g.physical x / (x : ℂ) = ∫ s : ℝ in Ioi 0,
      nAtiveJNat 0 ((x * s : ℝ) : ℂ) * ((s : ℂ) * hankelSourceTransform g s) := by
  have hi := radialSchwartz_inverse_real (𝓕 (radialHankelSchwartz g hY))
    (radialHankelSchwartz_fourier_norm g hY) x
  rw [fourierInv_fourier_eq, radialHankelSchwartz_real g hY hx.le] at hi
  simp_rw [radialHankelSchwartz_fourier_real] at hi
  let G : ℝ → ℂ := fun s => nAtiveJNat 0 ((x * s : ℝ) : ℂ) * ((s : ℂ) * hankelSourceTransform g s)
  calc
    _ = ((2 * Real.pi : ℝ) : ℂ) * ∫ r : ℝ in Ioi 0,
        nAtiveJNat 0 ((2 * Real.pi * x * r : ℝ) : ℂ) *
          ((r : ℂ) * (((2 * Real.pi : ℝ) : ℂ) * hankelSourceTransform g (2 * Real.pi * r))) := hi
    _ = ((2 * Real.pi : ℝ) : ℂ) * ∫ r : ℝ in Ioi 0, G (2 * Real.pi * r) := by
      refine congrArg (HMul.hMul _) ?_
      apply integral_congr_ae
      exact Eventually.of_forall (fun r => by
        dsimp only [G]
        rw [show x * (2 * Real.pi * r) = 2 * Real.pi * x * r by ring]
        push_cast
        ring)
    _ = _ := by
      have hh := integral_comp_mul_left_Ioi' G 0 (by positivity : 0 < 2 * Real.pi)
      rw [mul_zero, Algebra.smul_def] at hh
      convert! hh using 1

end

end Erdos287.KuznetsovRadial
end

-- Source: Erdos287/KuznetsovRadial/SameSignHankelLowIntegral.lean (github.com/Galuisss/erdos-287-lean) ; modified
section
namespace Erdos287.KuznetsovRadial

noncomputable section

open MeasureTheory Set Filter BesselTransform
open scoped Topology


set_option maxHeartbeats 600000 in
theorem hankelSourceTransform_logIntegral {Y : ℝ} (g : LogTest Y) (s : ℝ) :
    hankelSourceTransform g s = ∫ u : ℝ,
      (Real.exp u : ℂ) * nAtiveJNat 0 ((s * Real.exp u : ℝ) : ℂ) * g.profile u := by
  rw [hankelSourceTransform, ← integral_comp_exp]
  apply integral_congr_ae
  apply Eventually.of_forall
  intro u
  simp only [LogTest.physical, ite_eq_left (Real.exp_pos u), Real.log_exp, Algebra.smul_def]
  change (Real.exp u : ℂ) * (nAtiveJNat 0 ((s : ℂ) * (Real.exp u : ℂ)) * g.profile u) = _
  push_cast
  ring

set_option maxHeartbeats 600000 in
def lowHankelSourceKernel {Y : ℝ} (g : LogTest Y) (x : ℝ) (p : ℝ × ℝ) : ℂ :=
  (p.1 : ℂ) * nAtiveJNat 0 ((x * p.1 : ℝ) : ℂ) *
    ((Real.exp p.2 : ℂ) * nAtiveJNat 0 ((p.1 * Real.exp p.2 : ℝ) : ℂ) * g.profile p.2)

set_option maxHeartbeats 600000 in
lemma norm_lowHankelSourceKernel_le {Y : ℝ} (g : LogTest Y) (x : ℝ) (p : ℝ × ℝ) :
    ‖lowHankelSourceKernel g x p‖ ≤ |p.1| * (Real.exp p.2 * ‖g.profile p.2‖) := by
  have hx := norm_nAtiveJNat_zero_real_le_one (x * p.1)
  have hy := norm_nAtiveJNat_zero_real_le_one (p.1 * Real.exp p.2)
  rw [lowHankelSourceKernel, norm_mul, norm_mul, norm_mul, norm_mul,
    Complex.norm_real, Real.norm_eq_abs, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos (Real.exp_pos p.2)]
  calc
    _ ≤ |p.1| * 1 * (Real.exp p.2 * 1 * ‖g.profile p.2‖) := by gcongr
    _ = _ := by ring

set_option maxHeartbeats 600000 in
lemma integrable_lowHankelSourceKernel {Y : ℝ} (g : LogTest Y) (x : ℝ) :
    Integrable (lowHankelSourceKernel g x)
      ((volume.restrict (Ioc (0 : ℝ) 1)).prod volume) := by
  have hr : IntegrableOn (fun r : ℝ => |r|) (Ioc 0 1) :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le (by norm_num : (0 : ℝ) ≤ 1)).mp
      (continuous_abs.intervalIntegrable 0 1)
  have hu : Integrable (fun u : ℝ => Real.exp u * ‖g.profile u‖) := by
    have hc : Continuous (fun u : ℝ => Real.exp u * ‖g.profile u‖) := by
      have hgc := g.smooth.continuous
      fun_prop
    exact hc.integrable_of_hasCompactSupport g.compact.norm.mul_left
  have hc : Continuous (lowHankelSourceKernel g x) := by
    unfold lowHankelSourceKernel
    have hgc := g.smooth.continuous
    exact ((Complex.continuous_ofReal.comp continuous_fst).mul ((continuous_nAtiveJNat 0).comp (Complex.continuous_ofReal.comp (continuous_const.mul continuous_fst)))).mul (((Complex.continuous_ofReal.comp (Real.continuous_exp.comp continuous_snd)).mul ((continuous_nAtiveJNat 0).comp (Complex.continuous_ofReal.comp (continuous_fst.mul (Real.continuous_exp.comp continuous_snd))))).mul (hgc.comp continuous_snd))
  exact (hr.mul_prod hu).mono' hc.aestronglyMeasurable
    (Eventually.of_forall (norm_lowHankelSourceKernel_le g x))

set_option maxHeartbeats 600000 in
lemma integral_lowHankelSourceKernel_left {Y : ℝ} (g : LogTest Y) (x u : ℝ) :
    (∫ r : ℝ in Ioc 0 1, lowHankelSourceKernel g x (r, u)) =
      ((Real.exp u : ℂ) * hankelZeroLowKernel x (Real.exp u)) * g.profile u := by
  rw [hankelZeroLowKernel, intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1)]
  rw [mul_comm (Real.exp u : ℂ), ← integral_mul_const, ← integral_mul_const]
  apply integral_congr_ae
  apply Eventually.of_forall
  intro r
  simp only [lowHankelSourceKernel, Prod.fst, Prod.snd, Complex.ofReal_mul]
  rw [mul_comm (r : ℂ) (Real.exp u : ℂ)]
  ring

set_option maxHeartbeats 600000 in
lemma integral_lowHankelSourceKernel_right {Y : ℝ} (g : LogTest Y) (x r : ℝ) :
    (∫ u : ℝ, lowHankelSourceKernel g x (r, u)) =
      (r : ℂ) * nAtiveJNat 0 ((x * r : ℝ) : ℂ) * hankelSourceTransform g r := by
  rw [hankelSourceTransform_logIntegral, ← integral_const_mul]
  rfl

set_option maxHeartbeats 600000 in
theorem neumannProjection_eq_lowHankelIntegral {Y : ℝ} (g : LogTest Y) {x : ℝ} (hx : 0 < x) :
    neumannProjection g x = (x : ℂ) * ∫ r : ℝ in 0..1,
      nAtiveJNat 0 ((x * r : ℝ) : ℂ) * ((r : ℂ) * hankelSourceTransform g r) := by
  rw [neumannProjection_eq_hankelZeroLowIntegral g hx]
  calc
    _ = (x : ℂ) * ∫ u : ℝ, ∫ r : ℝ in Ioc 0 1, lowHankelSourceKernel g x (r, u) := by
      rw [← integral_const_mul]
      apply integral_congr_ae
      exact Eventually.of_forall (fun u => by dsimp only; rw [integral_lowHankelSourceKernel_left]; ring)
    _ = (x : ℂ) * ∫ r : ℝ in Ioc 0 1, ∫ u : ℝ, lowHankelSourceKernel g x (r, u) := by
      rw [integral_integral_swap (f := fun r u : ℝ => lowHankelSourceKernel g x (r, u))
        (integrable_lowHankelSourceKernel g x)]
    _ = _ := by
      simp_rw [integral_lowHankelSourceKernel_right]
      rw [intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1)]
      congr 1
      apply integral_congr_ae
      exact Eventually.of_forall (fun r => by ring)

end

end Erdos287.KuznetsovRadial
end

-- Source: Erdos287/KuznetsovRadial/SameSignHankelComplement.lean (github.com/Galuisss/erdos-287-lean) ; modified
section
namespace Erdos287.KuznetsovRadial

noncomputable section

open MeasureTheory Set Filter BesselTransform
open scoped Topology


set_option maxHeartbeats 400000 in
def hankelContinuousComplement {Y : ℝ} (g : LogTest Y) (x : ℝ) : ℂ :=
  (x : ℂ) * ∫ s : ℝ in Ioi 1,
    nAtiveJNat 0 ((x * s : ℝ) : ℂ) * ((s : ℂ) * hankelSourceTransform g s)

set_option maxHeartbeats 400000 in
lemma integrable_hankelInverse_kernel {Y : ℝ} (g : LogTest Y) (hY : 0 < Y) (x : ℝ) :
    IntegrableOn (fun s : ℝ => nAtiveJNat 0 ((x * s : ℝ) : ℂ) *
      ((s : ℂ) * hankelSourceTransform g s)) (Ioi 0) := by
  have hc : Continuous (fun s : ℝ => nAtiveJNat 0 ((x * s : ℝ) : ℂ)) := by exact (continuous_nAtiveJNat 0).comp (Complex.continuous_ofReal.comp (continuous_const.mul continuous_id))
  exact (integrable_hankelSourceTransform_weight g hY).bdd_mul hc.aestronglyMeasurable
    (Eventually.of_forall (fun s => norm_nAtiveJNat_zero_real_le_one (x * s)))

set_option maxHeartbeats 400000 in
theorem physical_eq_neumannProjection_add_hankelContinuousComplement {Y : ℝ} (g : LogTest Y)
    (hY : 0 < Y) {x : ℝ} (hx : 0 < x) :
    g.physical x = neumannProjection g x + hankelContinuousComplement g x := by
  have hsplit := intervalIntegral.integral_Ioi_sub_Ioi (integrable_hankelInverse_kernel g hY x)
    (by norm_num : (0 : ℝ) ≤ 1)
  have hi := hankelSourceTransform_inverse g hY hx
  have hl := neumannProjection_eq_lowHankelIntegral g hx
  have hxC : (x : ℂ) ≠ 0 := by exact_mod_cast hx.ne'
  rw [hankelContinuousComplement, hl]
  calc
    _ = (x : ℂ) * ∫ s : ℝ in Ioi 0,
        nAtiveJNat 0 ((x * s : ℝ) : ℂ) * ((s : ℂ) * hankelSourceTransform g s) := by
      rw [← hi]
      field_simp
    _ = _ := by linear_combination (x : ℂ) * hsplit

set_option maxHeartbeats 400000 in
theorem hankelContinuousComplement_eq_physical_sub_neumannProjection {Y : ℝ} (g : LogTest Y)
    (hY : 0 < Y) {x : ℝ} (hx : 0 < x) :
    hankelContinuousComplement g x = g.physical x - neumannProjection g x := by
  rw [physical_eq_neumannProjection_add_hankelContinuousComplement g hY hx]
  ring

end

end Erdos287.KuznetsovRadial
end

-- Source: Erdos287/KuznetsovRadial/SameSignHankelPairing.lean (github.com/Galuisss/erdos-287-lean) ; modified
section
namespace Erdos287.KuznetsovRadial

noncomputable section

open MeasureTheory Set Filter BesselTransform
open scoped Topology FourierTransform ComplexConjugate ComplexInnerProductSpace


set_option maxHeartbeats 800000 in
def schwartzProductConj (F G : SchwartzMap ℂ ℂ) : SchwartzMap ℂ ℂ :=
  SchwartzMap.pairing (ContinuousLinearMap.mul ℝ ℂ) F
    (G.postcompCLM Complex.conjCLE.toContinuousLinearMap)

set_option maxHeartbeats 800000 in
lemma schwartzProductConj_apply (F G : SchwartzMap ℂ ℂ) (z : ℂ) :
    schwartzProductConj F G z = F z * conj (G z) := by
  change F z * Complex.conjCLE (G z) = _
  rw [Complex.conjCLE_apply]

set_option maxHeartbeats 800000 in
theorem radialSchwartzPair_integral (F G : SchwartzMap ℂ ℂ)
    (hF : ∀ z : ℂ, F z = F (‖z‖ : ℝ)) (hG : ∀ z : ℂ, G z = G (‖z‖ : ℝ)) :
    (∫ z : ℂ, F z * conj (G z)) = (2 * Real.pi : ℂ) *
      ∫ r : ℝ in Ioi 0, (r : ℂ) * (F r * conj (G r)) := by
  let H := schwartzProductConj F G
  have hH : ∀ z : ℂ, H z = H (‖z‖ : ℝ) := by
    intro z
    simp only [H, schwartzProductConj_apply]
    rw [hF z, hG z]
  have hh := radialSchwartz_fourier_real H hH 0
  have hzero : (𝓕 H : SchwartzMap ℂ ℂ) 0 = ∫ z : ℂ, H z := by
    rw [SchwartzMap.fourier_coe, Real.fourier_eq]
    simp
  have hJ : nAtiveJNat 0 0 = 1 := by simp [nAtiveJNat, Complex.besselJ_zero]
  rw [Complex.ofReal_zero, hzero] at hh
  simpa only [zero_mul, mul_zero, Complex.ofReal_zero, hJ, one_mul, H, schwartzProductConj_apply,
    Complex.ofReal_mul, Complex.ofReal_ofNat] using hh

set_option maxHeartbeats 800000 in
theorem radialSchwartzPair_plancherel (F G : SchwartzMap ℂ ℂ)
    (hF : ∀ z : ℂ, F z = F (‖z‖ : ℝ)) (hG : ∀ z : ℂ, G z = G (‖z‖ : ℝ))
    (hFF : ∀ z : ℂ, (𝓕 F : SchwartzMap ℂ ℂ) z = (𝓕 F : SchwartzMap ℂ ℂ) (‖z‖ : ℝ))
    (hFG : ∀ z : ℂ, (𝓕 G : SchwartzMap ℂ ℂ) z = (𝓕 G : SchwartzMap ℂ ℂ) (‖z‖ : ℝ)) :
    (∫ r : ℝ in Ioi 0, (r : ℂ) * (F r * conj (G r))) =
      ∫ r : ℝ in Ioi 0, (r : ℂ) * ((𝓕 F : SchwartzMap ℂ ℂ) r * conj ((𝓕 G : SchwartzMap ℂ ℂ) r)) := by
  have hh := SchwartzMap.integral_inner_fourier_fourier G F
  simp only [RCLike.inner_apply] at hh
  have he : (∫ z : ℂ, (𝓕 F : SchwartzMap ℂ ℂ) z * conj ((𝓕 G : SchwartzMap ℂ ℂ) z)) =
      ∫ z : ℂ, F z * conj (G z) := by
    simpa only [mul_comm] using hh
  rw [radialSchwartzPair_integral _ _ hFF hFG, radialSchwartzPair_integral F G hF hG] at he
  have hπ : (2 * Real.pi : ℂ) ≠ 0 := mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)
  exact (mul_left_cancel₀ hπ he).symm

end

end Erdos287.KuznetsovRadial
end

-- Source: Erdos287/KuznetsovRadial/SameSignNativeHankelPairing.lean (github.com/Galuisss/erdos-287-lean) ; modified
section
namespace Erdos287.KuznetsovRadial

noncomputable section

open MeasureTheory Set Filter BesselTransform
open scoped Topology FourierTransform ComplexConjugate


end

end Erdos287.KuznetsovRadial
end

-- Source: Erdos287/KuznetsovRadial/SameSignLaplaceParts.lean (github.com/Galuisss/erdos-287-lean) ; modified
section
namespace Erdos287.KuznetsovRadial

noncomputable section

open MeasureTheory Set Filter BesselTransform
open scoped Topology ContDiff


set_option maxHeartbeats 600000 in
def compactLaplaceMoment (f : ℝ → ℂ) (j : ℕ) (z : ℂ) : ℂ :=
  ∫ x : ℝ, Complex.exp (z * (x : ℂ)) * iteratedDeriv j f x

set_option maxHeartbeats 600000 in
lemma compact_iteratedDeriv {f : ℝ → ℂ} (hc : HasCompactSupport f) (j : ℕ) :
    HasCompactSupport (iteratedDeriv j f) := by
  induction j with
  | zero => exact hc
  | succ j ih => simpa only [iteratedDeriv_succ] using ih.deriv

set_option maxHeartbeats 600000 in
lemma compact_tsupport_iteratedDeriv_subset (f : ℝ → ℂ) (j : ℕ) :
    tsupport (iteratedDeriv j f) ⊆ tsupport f := by
  induction j with
  | zero => exact Subset.rfl
  | succ j ih => rw [iteratedDeriv_succ]; exact tsupport_deriv_subset.trans ih

set_option maxHeartbeats 600000 in
lemma integrable_compactLaplaceMoment {f : ℝ → ℂ} (hf : ContDiff ℝ ∞ f) (hc : HasCompactSupport f)
    (j : ℕ) (z : ℂ) :
    Integrable (fun x : ℝ => Complex.exp (z * (x : ℂ)) * iteratedDeriv j f x) := by
  have hd := ContDiff.continuous_iteratedDeriv j hf (by simp)
  have he : Continuous (fun x : ℝ => Complex.exp (z * (x : ℂ))) := by fun_prop
  exact (he.mul hd).integrable_of_hasCompactSupport (compact_iteratedDeriv hc j).mul_left

set_option maxHeartbeats 600000 in
lemma hasDerivAt_compact_iteratedDeriv {f : ℝ → ℂ} (hf : ContDiff ℝ ∞ f) (j : ℕ) (x : ℝ) :
    HasDerivAt (iteratedDeriv j f) (iteratedDeriv (j + 1) f x) x := by
  have hd := (ContDiff.differentiable_iteratedDeriv j hf (by exact_mod_cast ENat.natCast_lt_top j) x).hasDerivAt
  simpa only [iteratedDeriv_succ] using hd

set_option maxHeartbeats 600000 in
theorem compactLaplaceMoment_succ {f : ℝ → ℂ} (hf : ContDiff ℝ ∞ f) (hc : HasCompactSupport f)
    (j : ℕ) (z : ℂ) : compactLaplaceMoment f (j + 1) z = -z * compactLaplaceMoment f j z := by
  have hu : ∀ x ∈ tsupport (iteratedDeriv j f),
      HasDerivAt (fun x : ℝ => Complex.exp (z * (x : ℂ)))
        (z * Complex.exp (z * (x : ℂ))) x := fun x _ => hasDerivAt_exp_linear z x
  have hv : ∀ x ∈ tsupport (fun x : ℝ => Complex.exp (z * (x : ℂ))),
      HasDerivAt (iteratedDeriv j f) (iteratedDeriv (j + 1) f x) x :=
    fun x _ => hasDerivAt_compact_iteratedDeriv hf j x
  have hi : Integrable (fun x : ℝ => (z * Complex.exp (z * (x : ℂ))) * iteratedDeriv j f x) := by
    convert! (integrable_compactLaplaceMoment hf hc j z).const_mul z using 1
    funext x
    ring
  have hh := integral_mul_deriv_eq_deriv_mul_of_integrable hu hv
    (integrable_compactLaplaceMoment hf hc (j + 1) z) hi (integrable_compactLaplaceMoment hf hc j z)
  change compactLaplaceMoment f (j + 1) z =
    -(∫ x : ℝ, (z * Complex.exp (z * (x : ℂ))) * iteratedDeriv j f x) at hh
  rw [show (fun x : ℝ => (z * Complex.exp (z * (x : ℂ))) * iteratedDeriv j f x) =
    fun x : ℝ => z * (Complex.exp (z * (x : ℂ)) * iteratedDeriv j f x) by funext x; ring,
      integral_const_mul] at hh
  simpa only [compactLaplaceMoment, neg_mul] using hh

set_option maxHeartbeats 600000 in
lemma compactLaplaceMoment_two {f : ℝ → ℂ} (hf : ContDiff ℝ ∞ f) (hc : HasCompactSupport f) (z : ℂ) :
    compactLaplaceMoment f 2 z = z ^ 2 * compactLaplaceMoment f 0 z := by
  rw [show 2 = 1 + 1 by rfl, compactLaplaceMoment_succ hf hc 1 z,
    show 1 = 0 + 1 by rfl, compactLaplaceMoment_succ hf hc 0 z]
  ring

set_option maxHeartbeats 600000 in
lemma norm_compactLaplaceMoment_left {f : ℝ → ℂ} (hf : ContDiff ℝ ∞ f) (hc : HasCompactSupport f)
    (hpos : ∀ x ∈ tsupport f, 0 ≤ x) (j : ℕ) {z : ℂ} (hz : z.re ≤ 0) :
    ‖compactLaplaceMoment f j z‖ ≤ ∫ x : ℝ, ‖iteratedDeriv j f x‖ := by
  have hi : Integrable (iteratedDeriv j f) :=
    (ContDiff.continuous_iteratedDeriv j hf (by simp)).integrable_of_hasCompactSupport (compact_iteratedDeriv hc j)
  apply norm_integral_le_of_norm_le hi.norm
  apply Eventually.of_forall
  intro x
  by_cases hx : iteratedDeriv j f x = 0
  · simp only [hx, mul_zero, norm_zero, le_refl]
  have hxp := hpos x (compact_tsupport_iteratedDeriv_subset f j (subset_tsupport _ hx))
  rw [norm_mul, Complex.norm_exp]
  have he : (z * (x : ℂ)).re ≤ 0 := by
    simpa only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero] using
      mul_nonpos_of_nonpos_of_nonneg hz hxp
  exact mul_le_of_le_one_left (norm_nonneg _) (Real.exp_le_one_iff.mpr he)

set_option maxHeartbeats 600000 in
def physicalDensitySecondBudget {Y : ℝ} (g : LogTest Y) : ℝ :=
  ∫ x : ℝ, ‖iteratedDeriv 2 (physicalSourceDensity g) x‖

set_option maxHeartbeats 600000 in
def physicalSourceLaplace {Y : ℝ} (g : LogTest Y) (z : ℂ) : ℂ :=
  compactLaplaceMoment (physicalSourceDensity g) 0 z

set_option maxHeartbeats 600000 in
theorem physicalSourceLaplace_second_bound {Y : ℝ} (g : LogTest Y) (hY : 0 < Y) {z : ℂ} (hz : z.re ≤ 0) :
    ‖z‖ ^ 2 * ‖physicalSourceLaplace g z‖ ≤ physicalDensitySecondBudget g := by
  have hh := compactLaplaceMoment_two (physicalSourceDensity_contDiff g hY)
    (physicalSourceDensity_hasCompactSupport g hY) z
  have hn := congrArg norm hh
  rw [norm_mul, norm_pow] at hn
  rw [physicalSourceLaplace, ← hn]
  exact norm_compactLaplaceMoment_left (physicalSourceDensity_contDiff g hY)
    (physicalSourceDensity_hasCompactSupport g hY) (fun x hx => tsupport_physicalSourceDensity_nonneg g hx) 2 hz

end

end Erdos287.KuznetsovRadial
end

-- Source: Erdos287/KuznetsovRadial/SameSignDampedCosine.lean (github.com/Galuisss/erdos-287-lean) ; modified
section
namespace Erdos287.KuznetsovRadial

noncomputable section

open MeasureTheory Set Filter BesselTransform
open scoped Topology


set_option maxHeartbeats 600000 in
theorem physicalSourceLaplace_logIntegral {Y : ℝ} (g : LogTest Y) (z : ℂ) :
    physicalSourceLaplace g z = ∫ u : ℝ, Complex.exp (z * (Real.exp u : ℂ)) * g.profile u := by
  unfold physicalSourceLaplace compactLaplaceMoment
  simp only [iteratedDeriv_zero]
  calc
    _ = ∫ x : ℝ in Ioi 0, Complex.exp (z * (x : ℂ)) * physicalSourceDensity g x := by
      symm
      apply setIntegral_eq_integral_of_forall_compl_eq_zero
      intro x hx
      have hx' : ¬0 < x := hx
      simp only [physicalSourceDensity, LogTest.physical, ite_eq_right hx', zero_div, mul_zero]
    _ = ∫ u : ℝ, Real.exp u •
        (Complex.exp (z * (Real.exp u : ℂ)) * physicalSourceDensity g (Real.exp u)) :=
      (integral_comp_exp _).symm
    _ = _ := by
      apply integral_congr_ae
      apply Eventually.of_forall
      intro u
      simp only [physicalSourceDensity, LogTest.physical, ite_eq_left (Real.exp_pos u), Real.log_exp,
        Algebra.smul_def]
      change (Real.exp u : ℂ) * (Complex.exp (z * (Real.exp u : ℂ)) *
        (g.profile u / (Real.exp u : ℂ))) = _
      field_simp

set_option maxHeartbeats 600000 in
def physicalDampedCosine {Y : ℝ} (g : LogTest Y) (ε q : ℝ) : ℂ :=
  (physicalSourceLaplace g (-((ε : ℂ) + Complex.I) * (q : ℂ)) +
    physicalSourceLaplace g (-((ε : ℂ) - Complex.I) * (q : ℂ))) / 2

set_option maxHeartbeats 600000 in
lemma dampedCosine_exp_pair (ε q : ℝ) :
    (Complex.exp (-((ε : ℂ) + Complex.I) * (q : ℂ)) +
      Complex.exp (-((ε : ℂ) - Complex.I) * (q : ℂ))) / 2 =
        (Real.exp (-ε * q) : ℂ) * Complex.cos (q : ℂ) := by
  have hp : -((ε : ℂ) + Complex.I) * (q : ℂ) =
      ((-ε * q : ℝ) : ℂ) + -((q : ℂ) * Complex.I) := by push_cast; ring
  have hm : -((ε : ℂ) - Complex.I) * (q : ℂ) =
      ((-ε * q : ℝ) : ℂ) + ((q : ℂ) * Complex.I) := by push_cast; ring
  rw [hp, hm, Complex.exp_add, Complex.exp_add, ← Complex.ofReal_exp]
  have hh := exp_pair_eq_two_cos (q : ℂ)
  linear_combination (Real.exp (-ε * q) : ℂ) * hh / 2

set_option maxHeartbeats 600000 in
theorem physicalDampedCosine_logIntegral {Y : ℝ} (g : LogTest Y) (ε q : ℝ) :
    physicalDampedCosine g ε q = ∫ u : ℝ,
      ((Real.exp (-ε * (q * Real.exp u)) : ℂ) * Complex.cos ((q * Real.exp u : ℝ) : ℂ)) * g.profile u := by
  have hi (z : ℂ) : Integrable (fun u : ℝ => Complex.exp (z * (Real.exp u : ℂ)) * g.profile u) := by
    have hc : Continuous (fun u : ℝ => Complex.exp (z * (Real.exp u : ℂ)) * g.profile u) := by
      have hg := g.smooth.continuous
      fun_prop
    exact hc.integrable_of_hasCompactSupport g.compact.mul_left
  rw [physicalDampedCosine, physicalSourceLaplace_logIntegral, physicalSourceLaplace_logIntegral,
    ← integral_add (hi _) (hi _)]
  simp only [div_eq_mul_inv]
  rw [← integral_mul_const]
  apply integral_congr_ae
  apply Eventually.of_forall
  intro u
  dsimp only
  have hh := dampedCosine_exp_pair ε (q * Real.exp u)
  simp only [Complex.ofReal_mul] at hh
  have hp : (-((ε : ℂ) + Complex.I) * (q : ℂ)) * (Real.exp u : ℂ) =
      -((ε : ℂ) + Complex.I) * ((q : ℂ) * (Real.exp u : ℂ)) := by ring
  have hm : (-((ε : ℂ) - Complex.I) * (q : ℂ)) * (Real.exp u : ℂ) =
      -((ε : ℂ) - Complex.I) * ((q : ℂ) * (Real.exp u : ℂ)) := by ring
  rw [hp, hm]
  simp only [Complex.ofReal_mul, show -ε * (q * Real.exp u) = -ε * q * Real.exp u by ring] at hh ⊢
  linear_combination g.profile u * hh

set_option maxHeartbeats 600000 in
lemma physicalSourceLaplace_damped_bound {Y : ℝ} (g : LogTest Y) (hY : 0 < Y)
    {ε q : ℝ} (hε : 0 ≤ ε) (hq : 0 < q) (σ : ℝ) (hσ : σ ^ 2 = 1) :
    ‖physicalSourceLaplace g (-((ε : ℂ) + (σ : ℂ) * Complex.I) * (q : ℂ))‖ ≤
      physicalDensitySecondBudget g / q ^ 2 := by
  let z : ℂ := -((ε : ℂ) + (σ : ℂ) * Complex.I) * (q : ℂ)
  have hz : z.re ≤ 0 := by
    dsimp [z]
    simp only [Complex.mul_re, Complex.neg_re, Complex.add_re, Complex.ofReal_re,
      Complex.I_re, Complex.ofReal_im, Complex.I_im, mul_zero, zero_mul, sub_zero, add_zero]
    exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hε) hq.le
  have hzi : z.im = -σ * q := by simp [z, Complex.mul_im]
  have hnorm : q ^ 2 ≤ ‖z‖ ^ 2 := by
    have hh := sq_le_sq₀ (abs_nonneg z.im) (norm_nonneg z) |>.mpr (Complex.abs_im_le_norm z)
    rw [sq_abs, hzi, mul_pow, neg_sq, hσ, one_mul] at hh
    exact hh
  apply (le_div_iff₀ (sq_pos_of_pos hq)).mpr
  calc
    _ ≤ ‖z‖ ^ 2 * ‖physicalSourceLaplace g z‖ := by
      rw [mul_comm]
      exact mul_le_mul_of_nonneg_right hnorm (norm_nonneg _)
    _ ≤ _ := physicalSourceLaplace_second_bound g hY hz

set_option maxHeartbeats 600000 in
theorem norm_physicalDampedCosine_le {Y : ℝ} (g : LogTest Y) (hY : 0 < Y)
    {ε q : ℝ} (hε : 0 ≤ ε) (hq : 0 < q) :
    ‖physicalDampedCosine g ε q‖ ≤ physicalDensitySecondBudget g / q ^ 2 := by
  have hp := physicalSourceLaplace_damped_bound g hY hε hq 1 (by norm_num)
  have hm := physicalSourceLaplace_damped_bound g hY hε hq (-1) (by norm_num)
  simp only [Complex.ofReal_one, one_mul] at hp
  simp only [Complex.ofReal_neg, Complex.ofReal_one, neg_one_mul, ← sub_eq_add_neg] at hm
  rw [physicalDampedCosine, norm_div, show ‖(2 : ℂ)‖ = 2 by norm_num]
  exact (div_le_div_of_nonneg_right ((norm_add_le _ _).trans (add_le_add hp hm)) (by norm_num)).trans_eq (by ring)

end

end Erdos287.KuznetsovRadial
end

-- Source: Erdos287/KuznetsovRadial/SameSignKSourceFubini.lean (github.com/Galuisss/erdos-287-lean) ; modified
section
namespace Erdos287.KuznetsovRadial

noncomputable section

open MeasureTheory Set Filter BesselTransform
open scoped Topology


set_option maxHeartbeats 700000 in
lemma shiftedKArgument_re (ε σ x : ℝ) :
    (((ε : ℂ) + (σ : ℂ) * Complex.I) * (x : ℂ)).re = ε * x := by simp [Complex.mul_re]

set_option maxHeartbeats 700000 in
lemma norm_shiftedComplexKIntegrand_le (ν : ℂ) (ε σ x v : ℝ) :
    ‖complexKIntegrand ν (((ε : ℂ) + (σ : ℂ) * Complex.I) * (x : ℂ)) v‖ ≤
      SpectralKernel.integrand ν.re (ε * x) v := by
  rw [norm_complexKIntegrand, shiftedKArgument_re]
  exact norm_kIntegrand_le _ _ _

set_option maxHeartbeats 700000 in
def complexKSourceJoint {Y : ℝ} (g : LogTest Y) (ν : ℂ) (ε : ℝ) (p : ℝ × ℝ) : ℂ :=
  (complexKIntegrand ν (((ε : ℂ) + Complex.I) * (Real.exp p.2 : ℂ)) p.1 +
    complexKIntegrand ν (((ε : ℂ) - Complex.I) * (Real.exp p.2 : ℂ)) p.1) * g.profile p.2

set_option maxHeartbeats 700000 in
lemma norm_complexKSourceJoint_le {Y : ℝ} (g : LogTest Y) (hY : 0 < Y) (ν : ℂ)
    {ε : ℝ} (hε : 0 < ε) (p : ℝ × ℝ) :
    ‖complexKSourceJoint g ν ε p‖ ≤
      (2 * SpectralKernel.integrand ν.re (ε * (Real.exp (-10) / Y)) p.1) * ‖g.profile p.2‖ := by
  by_cases hu : g.profile p.2 = 0
  · simp only [complexKSourceJoint, hu, mul_zero, norm_zero, le_refl]
  have hl : Real.exp (-10) / Y ≤ Real.exp p.2 := by
    exact (div_le_iff₀ hY).mpr (by simpa only [mul_comm] using (g.window p.2 hu).1)
  have hheight : SpectralKernel.integrand ν.re (ε * Real.exp p.2) p.1 ≤
      SpectralKernel.integrand ν.re (ε * (Real.exp (-10) / Y)) p.1 := by
    unfold SpectralKernel.integrand
    apply mul_le_mul_of_nonneg_right _ (Real.cosh_pos _).le
    apply Real.exp_le_exp.mpr
    exact mul_le_mul_of_nonneg_right (neg_le_neg (mul_le_mul_of_nonneg_left hl hε.le)) (Real.cosh_pos _).le
  have hp := norm_shiftedComplexKIntegrand_le ν ε 1 (Real.exp p.2) p.1
  have hm := norm_shiftedComplexKIntegrand_le ν ε (-1) (Real.exp p.2) p.1
  simp only [Complex.ofReal_one, one_mul] at hp
  simp only [Complex.ofReal_neg, Complex.ofReal_one, neg_one_mul, ← sub_eq_add_neg] at hm
  rw [complexKSourceJoint, norm_mul]
  apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
  exact (norm_add_le _ _).trans ((add_le_add (hp.trans hheight) (hm.trans hheight)).trans_eq (by ring))

set_option maxHeartbeats 700000 in
lemma integrable_complexKSourceJoint {Y : ℝ} (g : LogTest Y) (hY : 0 < Y) (ν : ℂ)
    {ε : ℝ} (hε : 0 < ε) :
    Integrable (complexKSourceJoint g ν ε) ((volume.restrict (Ici (0 : ℝ))).prod volume) := by
  have hl : 0 < ε * (Real.exp (-10) / Y) := by positivity
  have hc : Continuous (complexKSourceJoint g ν ε) := by
    unfold complexKSourceJoint complexKIntegrand
    have hg := g.smooth.continuous
    fun_prop
  exact (((SpectralKernel.integrable_integrand ν.re hl).const_mul 2).mul_prod g.integrable.norm).mono'
    hc.aestronglyMeasurable (Eventually.of_forall (norm_complexKSourceJoint_le g hY ν hε))

set_option maxHeartbeats 700000 in
lemma complexKSourceJoint_integral_v {Y : ℝ} (g : LogTest Y) (ν : ℂ) {ε : ℝ} (hε : 0 < ε) (u : ℝ) :
    (∫ v : ℝ in Ici 0, complexKSourceJoint g ν ε (v, u)) =
      (complexKIntegral ν (((ε : ℂ) + Complex.I) * (Real.exp u : ℂ)) +
        complexKIntegral ν (((ε : ℂ) - Complex.I) * (Real.exp u : ℂ))) * g.profile u := by
  have hp : 0 < (((ε : ℂ) + Complex.I) * (Real.exp u : ℂ)).re := by
    simpa only [← shiftedKArgument_re ε 1 (Real.exp u), Complex.ofReal_one, one_mul] using
      mul_pos hε (Real.exp_pos u)
  have hm : 0 < (((ε : ℂ) - Complex.I) * (Real.exp u : ℂ)).re := by
    simpa only [← shiftedKArgument_re ε (-1) (Real.exp u), Complex.ofReal_neg, Complex.ofReal_one,
      neg_one_mul, ← sub_eq_add_neg] using mul_pos hε (Real.exp_pos u)
  simp only [complexKSourceJoint, Prod.fst, Prod.snd]
  rw [integral_mul_const, integral_add (integrable_complexKIntegrand ν hp) (integrable_complexKIntegrand ν hm)]
  rfl

set_option maxHeartbeats 700000 in
lemma complexKSourceJoint_integral_u {Y : ℝ} (g : LogTest Y) (ν : ℂ) (ε v : ℝ) :
    (∫ u : ℝ, complexKSourceJoint g ν ε (v, u)) =
      2 * Complex.cosh (ν * (v : ℂ)) * physicalDampedCosine g ε (Real.cosh v) := by
  rw [physicalDampedCosine_logIntegral, ← integral_const_mul]
  apply integral_congr_ae
  apply Eventually.of_forall
  intro u
  dsimp only [complexKSourceJoint, complexKIntegrand]
  have hh := dampedCosine_exp_pair ε (Real.cosh v * Real.exp u)
  simp only [Complex.ofReal_mul] at hh
  have hp : -(((ε : ℂ) + Complex.I) * (Real.exp u : ℂ)) * (Real.cosh v : ℂ) =
      -((ε : ℂ) + Complex.I) * ((Real.cosh v : ℂ) * (Real.exp u : ℂ)) := by ring
  have hm : -(((ε : ℂ) - Complex.I) * (Real.exp u : ℂ)) * (Real.cosh v : ℂ) =
      -((ε : ℂ) - Complex.I) * ((Real.cosh v : ℂ) * (Real.exp u : ℂ)) := by ring
  rw [hp, hm]
  simp only [Complex.ofReal_mul,
    show -ε * (Real.cosh v * Real.exp u) = -ε * Real.cosh v * Real.exp u by ring] at hh ⊢
  linear_combination (2 * Complex.cosh (ν * (v : ℂ)) * g.profile u) * hh

set_option maxHeartbeats 700000 in
theorem complexKAbelAverage_eq_orderCosine {Y : ℝ} (g : LogTest Y) (hY : 0 < Y) (ν : ℂ)
    {ε : ℝ} (hε : 0 < ε) :
    complexKAbelAverage g ν ε = 2 * ∫ v : ℝ in Ici 0,
      Complex.cosh (ν * (v : ℂ)) * physicalDampedCosine g ε (Real.cosh v) := by
  unfold complexKAbelAverage
  calc
    _ = ∫ u : ℝ, ∫ v : ℝ in Ici 0, complexKSourceJoint g ν ε (v, u) := by
      apply integral_congr_ae
      exact Eventually.of_forall (fun u => (complexKSourceJoint_integral_v g ν hε u).symm)
    _ = ∫ v : ℝ in Ici 0, ∫ u : ℝ, complexKSourceJoint g ν ε (v, u) := by
      rw [integral_integral_swap (f := fun v u : ℝ => complexKSourceJoint g ν ε (v, u))
        (integrable_complexKSourceJoint g hY ν hε)]
    _ = _ := by
      simp_rw [complexKSourceJoint_integral_u]
      rw [← integral_const_mul]
      apply integral_congr_ae
      exact Eventually.of_forall (fun v => by ring)

end

end Erdos287.KuznetsovRadial
end

-- Source: Erdos287/KuznetsovRadial/SameSignOrderCosineLimit.lean (github.com/Galuisss/erdos-287-lean) ; modified
section
namespace Erdos287.KuznetsovRadial

noncomputable section

open MeasureTheory Set Filter BesselTransform
open scoped Topology


set_option maxHeartbeats 700000 in
lemma norm_dampedCosine_log_integrand_le {Y : ℝ} (g : LogTest Y) {ε q : ℝ}
    (hε : 0 ≤ ε) (hq : 0 ≤ q) (u : ℝ) :
    ‖((Real.exp (-ε * (q * Real.exp u)) : ℂ) * Complex.cos ((q * Real.exp u : ℝ) : ℂ)) * g.profile u‖ ≤
      ‖g.profile u‖ := by
  have he : Real.exp (-ε * (q * Real.exp u)) ≤ 1 :=
    Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hε) (by positivity))
  have hc : ‖Complex.cos ((q * Real.exp u : ℝ) : ℂ)‖ ≤ 1 := by
    rw [← Complex.ofReal_cos, Complex.norm_real, Real.norm_eq_abs]
    exact Real.abs_cos_le_one _
  rw [norm_mul, norm_mul, Complex.norm_of_nonneg (Real.exp_pos _).le]
  have hh := mul_le_mul he hc (norm_nonneg _) (by norm_num : (0 : ℝ) ≤ 1)
  simpa only [one_mul] using mul_le_mul_of_nonneg_right hh (norm_nonneg (g.profile u))

set_option maxHeartbeats 700000 in
lemma physicalDampedCosine_tendsto_zero {Y : ℝ} (g : LogTest Y) {q : ℝ} (hq : 0 ≤ q) :
    Tendsto (fun ε : ℝ => physicalDampedCosine g ε q) (𝓝[>] (0 : ℝ))
      (𝓝 (physicalDampedCosine g 0 q)) := by
  have hm : ∀ ε : ℝ, AEStronglyMeasurable (fun u : ℝ =>
      ((Real.exp (-ε * (q * Real.exp u)) : ℂ) * Complex.cos ((q * Real.exp u : ℝ) : ℂ)) * g.profile u) := by
    intro ε
    apply Continuous.aestronglyMeasurable
    have hg := g.smooth.continuous
    fun_prop
  have hb : ∀ᶠ ε : ℝ in 𝓝[>] 0, ∀ᵐ u : ℝ,
      ‖((Real.exp (-ε * (q * Real.exp u)) : ℂ) * Complex.cos ((q * Real.exp u : ℝ) : ℂ)) * g.profile u‖ ≤ ‖g.profile u‖ := by
    filter_upwards [self_mem_nhdsWithin] with ε hε
    exact Eventually.of_forall (norm_dampedCosine_log_integrand_le g hε.le hq)
  have hl : ∀ᵐ u : ℝ, Tendsto (fun ε : ℝ =>
      ((Real.exp (-ε * (q * Real.exp u)) : ℂ) * Complex.cos ((q * Real.exp u : ℝ) : ℂ)) * g.profile u)
      (𝓝[>] 0) (𝓝 (((Real.exp (-(0 : ℝ) * (q * Real.exp u)) : ℂ) *
        Complex.cos ((q * Real.exp u : ℝ) : ℂ)) * g.profile u)) := by
    apply Eventually.of_forall
    intro u
    have hc : Continuous (fun ε : ℝ => ((Real.exp (-ε * (q * Real.exp u)) : ℂ) *
      Complex.cos ((q * Real.exp u : ℝ) : ℂ)) * g.profile u) :=
      ((Complex.continuous_ofReal.comp (Real.continuous_exp.comp
        (continuous_neg.mul continuous_const))).mul continuous_const).mul continuous_const
    exact hc.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  simpa only [physicalDampedCosine_logIntegral] using
    tendsto_integral_filter_of_dominated_convergence (fun u : ℝ => ‖g.profile u‖)
      (Eventually.of_forall hm) hb g.integrable.norm hl

set_option maxHeartbeats 700000 in
lemma continuous_physicalDampedCosine_cosh {Y : ℝ} (g : LogTest Y) {ε : ℝ} (hε : 0 ≤ ε) :
    Continuous (fun v : ℝ => physicalDampedCosine g ε (Real.cosh v)) := by
  apply continuous_iff_continuousAt.mpr
  intro v
  simp_rw [physicalDampedCosine_logIntegral]
  apply continuousAt_of_dominated (bound := fun u : ℝ => ‖g.profile u‖)
  · apply Eventually.of_forall
    intro w
    apply Continuous.aestronglyMeasurable
    have hg := g.smooth.continuous
    fun_prop
  · exact Eventually.of_forall (fun w => Eventually.of_forall
      (norm_dampedCosine_log_integrand_le g hε (Real.cosh_pos w).le))
  · exact g.integrable.norm
  · exact Eventually.of_forall (fun u => by
      have hc : Continuous (fun w : ℝ => ((Real.exp (-ε * (Real.cosh w * Real.exp u)) : ℂ) *
        Complex.cos ((Real.cosh w * Real.exp u : ℝ) : ℂ)) * g.profile u) := by fun_prop
      exact hc.continuousAt)

set_option maxHeartbeats 700000 in
lemma cosh_order_quadratic_majorant {ν : ℂ} (hν : |ν.re| ≤ 1) {v : ℝ} (hv : 0 ≤ v) :
    ‖Complex.cosh (ν * (v : ℂ))‖ / (Real.cosh v) ^ 2 ≤ 4 * Real.exp (-v) := by
  have hn : ‖Complex.cosh (ν * (v : ℂ))‖ ≤ Real.exp v := by
    have hh := norm_cosh_le_real_cosh (ν * (v : ℂ))
    simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero] at hh
    calc
      _ ≤ Real.cosh (ν.re * v) := hh
      _ = Real.cosh (|ν.re| * v) := by
        rw [← Real.cosh_abs (ν.re * v), abs_mul, abs_of_nonneg hv]
      _ ≤ Real.exp (|ν.re| * v) := SpectralKernel.cosh_le_exp_of_nonneg (by positivity)
      _ ≤ Real.exp v := Real.exp_le_exp.mpr (by nlinarith)
  have hc : Real.exp v ≤ 2 * Real.cosh v := by
    rw [Real.cosh_eq]
    linarith [Real.exp_pos (-v)]
  have hs : (Real.exp v) ^ 2 ≤ 4 * (Real.cosh v) ^ 2 := by
    nlinarith [Real.cosh_pos v, Real.exp_pos v]
  calc
    _ ≤ Real.exp v / (Real.cosh v) ^ 2 := div_le_div_of_nonneg_right hn (sq_nonneg _)
    _ ≤ 4 / Real.exp v := (div_le_div_iff₀ (sq_pos_of_pos (Real.cosh_pos _)) (Real.exp_pos _)).mpr (by nlinarith)
    _ = _ := by rw [Real.exp_neg]; ring

set_option maxHeartbeats 700000 in
lemma norm_orderCosine_integrand_le {Y : ℝ} (g : LogTest Y) (hY : 0 < Y) {ν : ℂ}
    (hν : |ν.re| ≤ 1) {ε v : ℝ} (hε : 0 ≤ ε) (hv : 0 ≤ v) :
    ‖Complex.cosh (ν * (v : ℂ)) * physicalDampedCosine g ε (Real.cosh v)‖ ≤
      (4 * physicalDensitySecondBudget g) * Real.exp (-v) := by
  have hB : 0 ≤ physicalDensitySecondBudget g := integral_nonneg (fun _ => norm_nonneg _)
  rw [norm_mul]
  apply (mul_le_mul_of_nonneg_left (norm_physicalDampedCosine_le g hY hε (Real.cosh_pos v)) (norm_nonneg _)).trans
  calc
    _ = physicalDensitySecondBudget g * (‖Complex.cosh (ν * (v : ℂ))‖ / (Real.cosh v) ^ 2) := by ring
    _ ≤ physicalDensitySecondBudget g * (4 * Real.exp (-v)) :=
      mul_le_mul_of_nonneg_left (cosh_order_quadratic_majorant hν hv) hB
    _ = _ := by ring

set_option maxHeartbeats 700000 in
theorem orderCosine_integral_tendsto_zero {Y : ℝ} (g : LogTest Y) (hY : 0 < Y) {ν : ℂ}
    (hν : |ν.re| ≤ 1) :
    Tendsto (fun ε : ℝ => ∫ v : ℝ in Ici 0,
      Complex.cosh (ν * (v : ℂ)) * physicalDampedCosine g ε (Real.cosh v)) (𝓝[>] 0)
      (𝓝 (∫ v : ℝ in Ici 0, Complex.cosh (ν * (v : ℂ)) * physicalDampedCosine g 0 (Real.cosh v))) := by
  have hi : IntegrableOn (fun v : ℝ => (4 * physicalDensitySecondBudget g) * Real.exp (-v)) (Ici 0) := by
    have he : IntegrableOn (fun v : ℝ => Real.exp (-v)) (Ici 0) := by
      rw [integrableOn_Ici_iff_integrableOn_Ioi]
      simpa only [neg_one_mul] using integrableOn_exp_mul_Ioi (by norm_num : (-1 : ℝ) < 0) 0
    exact he.const_mul _
  refine tendsto_integral_filter_of_dominated_convergence
    (fun v : ℝ => (4 * physicalDensitySecondBudget g) * Real.exp (-v)) ?_ ?_ hi ?_
  · filter_upwards [self_mem_nhdsWithin] with ε hε
    exact ((by fun_prop : Continuous (fun v : ℝ => Complex.cosh (ν * (v : ℂ)))).mul
      (continuous_physicalDampedCosine_cosh g hε.le)).aestronglyMeasurable
  · filter_upwards [self_mem_nhdsWithin] with ε hε
    filter_upwards [ae_restrict_mem measurableSet_Ici] with v hv
    exact norm_orderCosine_integrand_le g hY hν hε.le hv
  · exact Eventually.of_forall (fun v => (physicalDampedCosine_tendsto_zero g (Real.cosh_pos v).le).const_mul _)

end

end Erdos287.KuznetsovRadial
end

-- Source: Erdos287/KuznetsovRadial/SameSignOrderCosine.lean (github.com/Galuisss/erdos-287-lean) ; modified
section
namespace Erdos287.KuznetsovRadial

noncomputable section

open MeasureTheory Set Filter BesselTransform
open scoped Topology


set_option maxHeartbeats 600000 in
def physicalCosineSource {Y : ℝ} (g : LogTest Y) (q : ℝ) : ℂ :=
  ∫ u : ℝ, Complex.cos ((q * Real.exp u : ℝ) : ℂ) * g.profile u

set_option maxHeartbeats 600000 in
lemma physicalDampedCosine_zero {Y : ℝ} (g : LogTest Y) (q : ℝ) :
    physicalDampedCosine g 0 q = physicalCosineSource g q := by
  rw [physicalDampedCosine_logIntegral]
  simp only [neg_zero, zero_mul, Real.exp_zero, Complex.ofReal_one, one_mul, physicalCosineSource]

set_option maxHeartbeats 600000 in
theorem sameSignTransform_eq_orderCosine {Y : ℝ} (g : LogTest Y) (hY : 0 < Y) {t : ℂ}
    (ht : t ≠ 0) (hν : 2 * Complex.I * t ∈ BesselConnection.orderStrip)
    (hs : Complex.sin ((Real.pi : ℂ) * (2 * Complex.I * t)) ≠ 0) :
    sameSignTransform g.physical t = -2 * ∫ v : ℝ in Ici 0,
      Complex.cosh ((2 * Complex.I * t) * (v : ℂ)) * physicalCosineSource g (Real.cosh v) := by
  have hν' : |(2 * Complex.I * t).re| ≤ 1 := by
    have hh := hν
    change -(1 / 2 : ℝ) < (2 * Complex.I * t).re ∧ (2 * Complex.I * t).re < 1 / 2 at hh
    exact abs_le.mpr ⟨by linarith [hh.1], by linarith [hh.2]⟩
  have hlim := (orderCosine_integral_tendsto_zero g hY hν').const_mul (2 : ℂ)
  have hlim' : Tendsto (complexKAbelAverage g (2 * Complex.I * t)) (𝓝[>] 0)
      (𝓝 (2 * ∫ v : ℝ in Ici 0,
        Complex.cosh ((2 * Complex.I * t) * (v : ℂ)) * physicalDampedCosine g 0 (Real.cosh v))) := by
    apply hlim.congr'
    filter_upwards [self_mem_nhdsWithin] with ε hε
    exact (complexKAbelAverage_eq_orderCosine g hY (2 * Complex.I * t) hε).symm
  have hh := tendsto_nhds_unique (complexKAbelAverage_tendsto_sameSignTransform g ht hν hs) hlim'
  simp only [physicalDampedCosine_zero] at hh
  linear_combination -hh

set_option maxHeartbeats 600000 in
def realOrderCosineAverage {Y : ℝ} (g : LogTest Y) (t : ℝ) : ℂ :=
  ∫ v : ℝ in Ici 0, Complex.cos ((2 * t * v : ℝ) : ℂ) * physicalCosineSource g (Real.cosh v)

set_option maxHeartbeats 600000 in
theorem sameSignTransform_eq_realOrderCosine_nonzero {Y : ℝ} (g : LogTest Y) (hY : 0 < Y)
    {t : ℝ} (ht : t ≠ 0) :
    sameSignTransform g.physical (t : ℂ) = -2 * realOrderCosineAverage g t := by
  have hν : 2 * Complex.I * (t : ℂ) ∈ BesselConnection.orderStrip := by
    norm_num [BesselConnection.orderStrip, Complex.mul_re]
  have hs : Complex.sin ((Real.pi : ℂ) * (2 * Complex.I * (t : ℂ))) ≠ 0 := by
    rw [show 2 * Complex.I * (t : ℂ) = ((2 * t : ℝ) : ℂ) * Complex.I by push_cast; ring]
    exact BesselConnection.sin_pi_imag_ne_zero (mul_ne_zero (by norm_num) ht)
  rw [sameSignTransform_eq_orderCosine g hY (Complex.ofReal_ne_zero.mpr ht) hν hs, realOrderCosineAverage]
  refine congrArg (HMul.hMul _) ?_
  apply integral_congr_ae
  exact Eventually.of_forall (fun v => by
    dsimp only
    rw [show (2 * Complex.I * (t : ℂ)) * (v : ℂ) = (((2 * t * v : ℝ) : ℂ) * Complex.I) by push_cast; ring,
      Complex.cosh_mul_I])

end

end Erdos287.KuznetsovRadial
end

-- Source: Erdos287/KuznetsovRadial/SameSignCosineFourier.lean (github.com/Galuisss/erdos-287-lean) ; modified
section
namespace Erdos287.KuznetsovRadial

noncomputable section

open MeasureTheory Set Filter BesselTransform
open scoped Topology FourierTransform


set_option maxHeartbeats 700000 in
def cosineHeatProfile {Y : ℝ} (g : LogTest Y) (v : ℝ) : ℂ :=
  physicalCosineSource g (Real.cosh v)

set_option maxHeartbeats 700000 in
lemma continuous_cosineHeatProfile {Y : ℝ} (g : LogTest Y) : Continuous (cosineHeatProfile g) := by
  unfold cosineHeatProfile
  simpa only [physicalDampedCosine_zero] using
    continuous_physicalDampedCosine_cosh g (ε := 0) (by norm_num)

set_option maxHeartbeats 700000 in
lemma cosineHeatProfile_neg {Y : ℝ} (g : LogTest Y) (v : ℝ) :
    cosineHeatProfile g (-v) = cosineHeatProfile g v := by simp only [cosineHeatProfile, Real.cosh_neg]

set_option maxHeartbeats 700000 in
lemma norm_cosineHeatProfile_le {Y : ℝ} (g : LogTest Y) (hY : 0 < Y) (v : ℝ) :
    ‖cosineHeatProfile g v‖ ≤ (4 * physicalDensitySecondBudget g) * Real.exp (-|v|) := by
  have hh := norm_orderCosine_integrand_le g hY (ν := 0) (by simp) (ε := 0)
    (v := |v|) (by norm_num) (abs_nonneg v)
  simpa only [zero_mul, Complex.cosh_zero, one_mul, Real.cosh_abs,
    physicalDampedCosine_zero, cosineHeatProfile] using hh

set_option maxHeartbeats 700000 in
theorem integrable_cosineHeatProfile {Y : ℝ} (g : LogTest Y) (hY : 0 < Y) :
    Integrable (cosineHeatProfile g) := by
  have hm : IntegrableOn (cosineHeatProfile g) (Iic 0) := by
    apply ((integrableOn_exp_mul_Iic (by norm_num : (0 : ℝ) < 1) 0).const_mul
      (4 * physicalDensitySecondBudget g)).mono' (continuous_cosineHeatProfile g).aestronglyMeasurable
    filter_upwards [ae_restrict_mem measurableSet_Iic] with v hv
    have hv' : v ≤ 0 := hv
    simpa only [one_mul, abs_of_nonpos hv', neg_neg] using norm_cosineHeatProfile_le g hY v
  have hp : IntegrableOn (cosineHeatProfile g) (Ioi 0) := by
    apply ((integrableOn_exp_mul_Ioi (by norm_num : (-1 : ℝ) < 0) 0).const_mul
      (4 * physicalDensitySecondBudget g)).mono' (continuous_cosineHeatProfile g).aestronglyMeasurable
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with v hv
    have hv' : 0 < v := hv
    simpa only [neg_one_mul, abs_of_pos hv'] using norm_cosineHeatProfile_le g hY v
  simpa only [Iic_union_Ioi, integrableOn_univ] using hm.union hp

set_option maxHeartbeats 700000 in
lemma integrable_cosineHeat_fourierIntegrand {Y : ℝ} (g : LogTest Y) (hY : 0 < Y) (w : ℝ) :
    Integrable (fun v : ℝ => Complex.exp (((-2 * Real.pi * w * v : ℝ) : ℂ) * Complex.I) * cosineHeatProfile g v) := by
  have hc : Continuous (fun v : ℝ => Complex.exp (((-2 * Real.pi * w * v : ℝ) : ℂ) * Complex.I) * cosineHeatProfile g v) :=
    (by fun_prop : Continuous (fun v : ℝ => Complex.exp (((-2 * Real.pi * w * v : ℝ) : ℂ) * Complex.I))).mul
      (continuous_cosineHeatProfile g)
  apply (integrable_cosineHeatProfile g hY).norm.mono' hc.aestronglyMeasurable
  exact Eventually.of_forall (fun v => by
    simp only [norm_mul, Complex.norm_exp, Complex.mul_re, Complex.ofReal_re,
      Complex.I_re, Complex.ofReal_im, Complex.I_im, mul_zero, zero_mul, sub_zero,
      Real.exp_zero, one_mul, le_refl])

set_option maxHeartbeats 700000 in
theorem cosineHeatProfile_fourier_cosine {Y : ℝ} (g : LogTest Y) (hY : 0 < Y) (w : ℝ) :
    𝓕 (cosineHeatProfile g) w = 2 * realOrderCosineAverage g (Real.pi * w) := by
  let F : ℝ → ℂ := fun v => Complex.exp (((-2 * Real.pi * w * v : ℝ) : ℂ) * Complex.I) * cosineHeatProfile g v
  have hF : Integrable F := integrable_cosineHeat_fourierIntegrand g hY w
  have hfourier : 𝓕 (cosineHeatProfile g) w = ∫ v : ℝ, F v := by
    rw [Real.fourier_eq']
    apply integral_congr_ae
    exact Eventually.of_forall (fun v => by
      simp only [F, RCLike.inner_apply, conj_trivial, smul_eq_mul]
      congr 1
      congr 1
      push_cast
      ring)
  have hneg : (∫ v : ℝ in Ioi 0, F (-v)) = ∫ v : ℝ in Iic 0, F v := by
    simpa only [neg_zero] using integral_comp_neg_Ioi 0 F
  have hpair (v : ℝ) : F v + F (-v) =
      2 * (Complex.cos (((2 * (Real.pi * w) * v : ℝ) : ℂ)) * physicalCosineSource g (Real.cosh v)) := by
    dsimp only [F]
    rw [cosineHeatProfile_neg]
    have hp : (((-2 * Real.pi * w * v : ℝ) : ℂ) * Complex.I) =
        -((((2 * (Real.pi * w) * v : ℝ) : ℂ)) * Complex.I) := by push_cast; ring
    have hm : (((-2 * Real.pi * w * (-v) : ℝ) : ℂ) * Complex.I) =
        ((((2 * (Real.pi * w) * v : ℝ) : ℂ)) * Complex.I) := by push_cast; ring
    rw [hp, hm]
    have hh := exp_pair_eq_two_cos (((2 * (Real.pi * w) * v : ℝ) : ℂ))
    change _ = 2 * (Complex.cos _ * cosineHeatProfile g v)
    linear_combination cosineHeatProfile g v * hh
  rw [hfourier]
  calc
    _ = (∫ v : ℝ in Iic 0, F v) + ∫ v : ℝ in Ioi 0, F v :=
      (intervalIntegral.integral_Iic_add_Ioi hF.integrableOn hF.integrableOn).symm
    _ = ∫ v : ℝ in Ioi 0, F v + F (-v) := by
      rw [integral_add hF.integrableOn hF.comp_neg.integrableOn, hneg, add_comm]
    _ = _ := by
      simp_rw [hpair]
      rw [integral_const_mul, ← integral_Ici_eq_integral_Ioi]
      rfl

set_option maxHeartbeats 700000 in
theorem cosineHeatProfile_fourier {Y : ℝ} (g : LogTest Y) (hY : 1 ≤ Y) (w : ℝ) :
    𝓕 (cosineHeatProfile g) w = -sameSignTransform g.physical ((Real.pi * w : ℝ) : ℂ) := by
  have hYp : 0 < Y := lt_of_lt_of_le zero_lt_one hY
  have hF : Continuous (𝓕 (cosineHeatProfile g)) :=
    VectorFourier.fourierIntegral_continuous Real.continuous_fourierChar
      (innerSL ℝ).continuous₂ (integrable_cosineHeatProfile g hYp)
  have hG : Continuous (fun w : ℝ => -sameSignTransform g.physical ((Real.pi * w : ℝ) : ℂ)) := by
    exact ((continuous_sameSignTransform_real g hY).comp (continuous_const.mul continuous_id)).neg
  have he : 𝓕 (cosineHeatProfile g) = fun w : ℝ => -sameSignTransform g.physical ((Real.pi * w : ℝ) : ℂ) := by
    apply Continuous.ext_on (dense_compl_singleton (0 : ℝ)) hF hG
    intro w hw
    dsimp only
    have hw' : w ≠ 0 := by simpa only [mem_compl_iff, mem_singleton_iff] using hw
    rw [cosineHeatProfile_fourier_cosine g hYp,
      sameSignTransform_eq_realOrderCosine_nonzero g hYp (mul_ne_zero Real.pi_ne_zero hw')]
    ring
  exact congrFun he w

end

end Erdos287.KuznetsovRadial
end

-- Source: Erdos287/KuznetsovRadial/SameSignOrderInverse.lean (github.com/Galuisss/erdos-287-lean) ; modified
section
namespace Erdos287.KuznetsovRadial

noncomputable section

open MeasureTheory Set Filter BesselTransform
open scoped Topology FourierTransform


end

end Erdos287.KuznetsovRadial
end

-- Source: Erdos287/KuznetsovRadial/SameSignFourierMarginal.lean (github.com/Galuisss/erdos-287-lean) ; modified
section
namespace Erdos287.KuznetsovRadial

noncomputable section

open MeasureTheory Set Filter
open scoped Topology FourierTransform


set_option maxHeartbeats 500000 in
def schwartzSliceBudget (F : SchwartzMap ℂ ℂ) : ℝ :=
  (SchwartzMap.seminorm ℂ 0 0) F + (SchwartzMap.seminorm ℂ 2 0) F

set_option maxHeartbeats 500000 in
lemma norm_schwartz_horizontal_slice_le (F : SchwartzMap ℂ ℂ) (s t : ℝ) :
    ‖F ((s : ℂ) + (t : ℂ) * Complex.I)‖ ≤ schwartzSliceBudget F / (1 + t ^ 2) := by
  let z : ℂ := (s : ℂ) + (t : ℂ) * Complex.I
  have h0 := SchwartzMap.norm_le_seminorm ℂ F z
  have h2 := SchwartzMap.norm_pow_mul_le_seminorm ℂ F 2 z
  have him : z.im = t := by simp [z, Complex.mul_im]
  have hn : t ^ 2 ≤ ‖z‖ ^ 2 := by
    have hh := Complex.abs_im_le_norm z
    rw [him] at hh
    nlinarith [sq_abs t, abs_nonneg t, norm_nonneg z]
  apply (le_div_iff₀ (by positivity : 0 < 1 + t ^ 2)).mpr
  change ‖F z‖ * (1 + t ^ 2) ≤ _
  unfold schwartzSliceBudget
  nlinarith [mul_le_mul_of_nonneg_right hn (norm_nonneg (F z))]

set_option maxHeartbeats 500000 in
def schwartzComplexMarginal (F : SchwartzMap ℂ ℂ) (s : ℝ) : ℂ :=
  ∫ t : ℝ, F ((s : ℂ) + (t : ℂ) * Complex.I)

set_option maxHeartbeats 500000 in
lemma integrable_schwartz_horizontal_slice (F : SchwartzMap ℂ ℂ) (s : ℝ) :
    Integrable (fun t : ℝ => F ((s : ℂ) + (t : ℂ) * Complex.I)) := by
  have hc : Continuous (fun t : ℝ => F ((s : ℂ) + (t : ℂ) * Complex.I)) := by fun_prop
  apply (integrable_inv_one_add_sq.const_mul (schwartzSliceBudget F)).mono' hc.aestronglyMeasurable
  exact Eventually.of_forall (fun t => by
    simpa only [div_eq_mul_inv] using norm_schwartz_horizontal_slice_le F s t)

set_option maxHeartbeats 500000 in
theorem continuous_schwartzComplexMarginal (F : SchwartzMap ℂ ℂ) :
    Continuous (schwartzComplexMarginal F) := by
  apply continuous_iff_continuousAt.mpr
  intro s
  unfold schwartzComplexMarginal
  apply continuousAt_of_dominated (bound := fun t : ℝ => schwartzSliceBudget F * (1 + t ^ 2)⁻¹)
  · exact Eventually.of_forall (fun r => (integrable_schwartz_horizontal_slice F r).aestronglyMeasurable)
  · exact Eventually.of_forall (fun r => Eventually.of_forall (fun t => by
      simpa only [div_eq_mul_inv] using norm_schwartz_horizontal_slice_le F r t))
  · exact integrable_inv_one_add_sq.const_mul _
  · exact Eventually.of_forall (fun t => by
      have hc : Continuous (fun r : ℝ => F ((r : ℂ) + (t : ℂ) * Complex.I)) := by fun_prop
      exact hc.continuousAt)

set_option maxHeartbeats 500000 in
theorem integrable_schwartzComplexPlane (F : SchwartzMap ℂ ℂ) :
    Integrable (fun p : ℝ × ℝ => F ((p.1 : ℂ) + (p.2 : ℂ) * Complex.I)) (volume.prod volume) := by
  have hh : Integrable ((F : ℂ → ℂ) ∘ Complex.measurableEquivRealProd.symm) (volume : Measure (ℝ × ℝ)) :=
    Complex.volume_preserving_equiv_real_prod.symm.integrable_comp_of_integrable F.integrable
  rw [Measure.volume_eq_prod] at hh
  apply hh.congr
  exact Eventually.of_forall (fun p => by
    dsimp only [Function.comp_apply]
    have he : Complex.measurableEquivRealProd.symm p = (p.1 : ℂ) + (p.2 : ℂ) * Complex.I := by
      apply Complex.ext <;> simp [Complex.measurableEquivRealProd_symm_apply]
    rw [he])

set_option maxHeartbeats 500000 in
theorem integrable_schwartzComplexMarginal (F : SchwartzMap ℂ ℂ) :
    Integrable (schwartzComplexMarginal F) := by
  exact (integrable_schwartzComplexPlane F).integral_prod_left

end

end Erdos287.KuznetsovRadial
end

-- Source: Erdos287/KuznetsovRadial/SameSignFourierSlice.lean (github.com/Galuisss/erdos-287-lean) ; modified
section
namespace Erdos287.KuznetsovRadial

noncomputable section

open MeasureTheory Set Filter
open scoped Topology FourierTransform ComplexConjugate


set_option maxHeartbeats 700000 in
def sliceInverseKernel (F : SchwartzMap ℂ ℂ) (x : ℝ) (p : ℝ × ℝ) : ℂ :=
  Complex.exp ((((2 * Real.pi * p.1 * x : ℝ) : ℂ)) * Complex.I) *
    (𝓕 F : SchwartzMap ℂ ℂ) ((p.1 : ℂ) + (p.2 : ℂ) * Complex.I)

set_option maxHeartbeats 700000 in
lemma integrable_sliceInverseKernel (F : SchwartzMap ℂ ℂ) (x : ℝ) :
    Integrable (sliceInverseKernel F x) (volume.prod volume) := by
  have hc : Continuous (sliceInverseKernel F x) := by unfold sliceInverseKernel; fun_prop
  apply (integrable_schwartzComplexPlane (𝓕 F)).norm.mono' hc.aestronglyMeasurable
  exact Eventually.of_forall (fun p => by
    simp only [sliceInverseKernel, norm_mul, Complex.norm_exp, Complex.mul_re, Complex.ofReal_re,
      Complex.I_re, Complex.ofReal_im, Complex.I_im, mul_zero, zero_mul, sub_zero,
      Real.exp_zero, one_mul, le_refl])

set_option maxHeartbeats 700000 in
theorem schwartzComplexMarginal_fourier_inverse (F : SchwartzMap ℂ ℂ) (x : ℝ) :
    𝓕⁻ (schwartzComplexMarginal (𝓕 F)) x = F (x : ℂ) := by
  have hi0 : (𝓕⁻ (𝓕 F : SchwartzMap ℂ ℂ) : SchwartzMap ℂ ℂ) = F := FourierTransform.fourierInv_fourier_eq F
  have hi := congrArg (fun G : SchwartzMap ℂ ℂ => G (x : ℂ)) hi0
  rw [SchwartzMap.fourierInv_coe, Real.fourierInv_eq'] at hi
  have hinner (z : ℂ) : inner ℝ z (x : ℂ) = x * z.re := by simp [Complex.inner, Complex.mul_re]
  have hcomplex : (∫ z : ℂ, Complex.exp (((2 * Real.pi * z.re * x : ℝ) : ℂ) * Complex.I) *
      (𝓕 F : SchwartzMap ℂ ℂ) z) = F (x : ℂ) := by
    convert hi using 1
    apply integral_congr_ae
    exact Eventually.of_forall (fun z => by
      simp only [hinner, smul_eq_mul]
      congr 1
      congr 1
      push_cast
      ring)
  rw [Real.fourierInv_eq']
  trans ∫ s : ℝ, ∫ t : ℝ, sliceInverseKernel F x (s, t)
  · apply integral_congr_ae
    apply Eventually.of_forall
    intro s
    simp only [RCLike.inner_apply, conj_trivial, smul_eq_mul, schwartzComplexMarginal]
    rw [← integral_const_mul]
    apply integral_congr_ae
    exact Eventually.of_forall (fun t => by
      simp only [sliceInverseKernel, Prod.fst, Prod.snd]
      congr 1
      congr 1
      push_cast
      ring)
  · rw [← integral_prod _ (integrable_sliceInverseKernel F x)]
    trans ∫ z : ℂ, Complex.exp (((2 * Real.pi * z.re * x : ℝ) : ℂ) * Complex.I) *
      (𝓕 F : SchwartzMap ℂ ℂ) z
    · have hh := Complex.volume_preserving_equiv_real_prod.symm.integral_comp'
        (fun z : ℂ => Complex.exp (((2 * Real.pi * z.re * x : ℝ) : ℂ) * Complex.I) *
          (𝓕 F : SchwartzMap ℂ ℂ) z)
      rw [Measure.volume_eq_prod] at hh
      convert hh using 1
      apply integral_congr_ae
      exact Eventually.of_forall (fun p => by
        dsimp only [sliceInverseKernel]
        have he : Complex.measurableEquivRealProd.symm p = (p.1 : ℂ) + (p.2 : ℂ) * Complex.I := by
          apply Complex.ext <;> simp [Complex.measurableEquivRealProd_symm_apply]
        rw [he]
        simp)
    · exact hcomplex

set_option maxHeartbeats 700000 in
theorem schwartzComplexMarginal_fourier_slice (F : SchwartzMap ℂ ℂ) (s : ℝ) :
    schwartzComplexMarginal (𝓕 F) s = 𝓕 (realAxisSchwartz F : ℝ → ℂ) s := by
  let M : ℝ → ℂ := schwartzComplexMarginal (𝓕 F)
  have hM : Integrable M := integrable_schwartzComplexMarginal (𝓕 F)
  have he : 𝓕⁻ M = (realAxisSchwartz F : ℝ → ℂ) := by
    funext x
    exact schwartzComplexMarginal_fourier_inverse F x
  have hInv : Integrable (𝓕⁻ M) := by rw [he]; exact (realAxisSchwartz F).integrable
  have hFourier : Integrable (𝓕 M) := by
    apply hInv.comp_neg.congr
    exact Eventually.of_forall (fun x => by
      dsimp only
      rw [Real.fourierInv_eq_fourier_neg, neg_neg])
  have hh := hM.fourier_fourierInv_eq hFourier
    (continuous_schwartzComplexMarginal (𝓕 F)).continuousAt (v := s)
  rw [he] at hh
  exact hh.symm

end

end Erdos287.KuznetsovRadial
end

-- Source: Erdos287/KuznetsovRadial/SameSignPhysicalFourier.lean (github.com/Galuisss/erdos-287-lean) ; modified
section
namespace Erdos287.KuznetsovRadial

noncomputable section

open MeasureTheory Set Filter BesselTransform
open scoped Topology FourierTransform


set_option maxHeartbeats 600000 in
lemma physicalSourceLaplace_fourier {Y : ℝ} (g : LogTest Y) (hY : 0 < Y) (s : ℝ) :
    physicalSourceLaplace g (-(((2 * Real.pi * s : ℝ) : ℂ)) * Complex.I) =
      (𝓕 (physicalSourceSchwartz g hY) : SchwartzMap ℝ ℂ) s := by
  rw [SchwartzMap.fourier_coe, Real.fourier_eq']
  unfold physicalSourceLaplace compactLaplaceMoment
  simp only [iteratedDeriv_zero, RCLike.inner_apply, conj_trivial, smul_eq_mul]
  apply integral_congr_ae
  exact Eventually.of_forall (fun x => by
    change Complex.exp _ * physicalSourceDensity g x = Complex.exp _ * physicalSourceDensity g x
    congr 1
    congr 1
    push_cast
    ring)

set_option maxHeartbeats 600000 in
def negativePhysicalSourceSchwartz {Y : ℝ} (g : LogTest Y) (hY : 0 < Y) : SchwartzMap ℝ ℂ :=
  SchwartzMap.compCLMOfContinuousLinearEquiv ℂ
    (LinearIsometryEquiv.neg ℝ (E := ℝ)).toContinuousLinearEquiv (physicalSourceSchwartz g hY)

set_option maxHeartbeats 600000 in
lemma negativePhysicalSourceSchwartz_apply {Y : ℝ} (g : LogTest Y) (hY : 0 < Y) (x : ℝ) :
    negativePhysicalSourceSchwartz g hY x = physicalSourceDensity g (-x) := rfl

set_option maxHeartbeats 600000 in
lemma realAxis_radialSource_even_decomposition {Y : ℝ} (g : LogTest Y) (hY : 0 < Y) :
    realAxisSchwartz (radialHankelSchwartz g hY) =
      physicalSourceSchwartz g hY + negativePhysicalSourceSchwartz g hY := by
  apply SchwartzMap.ext
  intro x
  change radialHankelSchwartz g hY (x : ℂ) = physicalSourceDensity g x + physicalSourceDensity g (-x)
  rw [radialHankelSchwartz_apply, Complex.norm_real, Real.norm_eq_abs]
  rcases le_or_gt 0 x with hx | hx
  · rw [abs_of_nonneg hx]
    have hn : ¬0 < -x := not_lt_of_ge (neg_nonpos.mpr hx)
    simp only [physicalSourceDensity, LogTest.physical, ite_eq_right hn, zero_div, add_zero]
  · rw [abs_of_neg hx]
    have hn : ¬0 < x := not_lt_of_ge hx.le
    simp only [physicalSourceDensity, LogTest.physical, ite_eq_right hn, zero_div, zero_add]

set_option maxHeartbeats 600000 in
lemma negativePhysicalSourceSchwartz_fourier {Y : ℝ} (g : LogTest Y) (hY : 0 < Y) (s : ℝ) :
    (𝓕 (negativePhysicalSourceSchwartz g hY) : SchwartzMap ℝ ℂ) s =
      (𝓕 (physicalSourceSchwartz g hY) : SchwartzMap ℝ ℂ) (-s) := by
  have hh := Real.fourier_comp_linearIsometry (LinearIsometryEquiv.neg ℝ (E := ℝ))
    (physicalSourceSchwartz g hY : ℝ → ℂ) s
  exact hh

set_option maxHeartbeats 600000 in
lemma physicalDampedCosine_zero_fourier {Y : ℝ} (g : LogTest Y) (hY : 0 < Y) (s : ℝ) :
    physicalDampedCosine g 0 (2 * Real.pi * s) =
      ((𝓕 (physicalSourceSchwartz g hY) : SchwartzMap ℝ ℂ) s +
        (𝓕 (physicalSourceSchwartz g hY) : SchwartzMap ℝ ℂ) (-s)) / 2 := by
  rw [physicalDampedCosine]
  simp only [Complex.ofReal_zero, zero_add, zero_sub]
  rw [show -Complex.I * (((2 * Real.pi * s : ℝ) : ℂ)) =
    -(((2 * Real.pi * s : ℝ) : ℂ)) * Complex.I by ring, physicalSourceLaplace_fourier g hY]
  rw [show -(-Complex.I) * (((2 * Real.pi * s : ℝ) : ℂ)) =
    -(((2 * Real.pi * (-s) : ℝ) : ℂ)) * Complex.I by push_cast; ring,
    physicalSourceLaplace_fourier g hY]

set_option maxHeartbeats 600000 in
theorem realAxis_radialSource_fourier {Y : ℝ} (g : LogTest Y) (hY : 0 < Y) (s : ℝ) :
    (𝓕 (realAxisSchwartz (radialHankelSchwartz g hY)) : SchwartzMap ℝ ℂ) s =
      2 * physicalCosineSource g (2 * Real.pi * s) := by
  rw [realAxis_radialSource_even_decomposition, FourierTransform.fourier_add]
  simp only [SchwartzMap.add_apply]
  rw [negativePhysicalSourceSchwartz_fourier]
  have hh := physicalDampedCosine_zero_fourier g hY s
  rw [physicalDampedCosine_zero] at hh
  linear_combination -2 * hh

end

end Erdos287.KuznetsovRadial
end

-- Source: Erdos287/KuznetsovRadial/SameSignAbelRow.lean (github.com/Galuisss/erdos-287-lean) ; modified
section
namespace Erdos287.KuznetsovRadial

noncomputable section

open MeasureTheory Set Filter BesselTransform
open scoped Topology FourierTransform


set_option maxHeartbeats 600000 in
lemma positive_scale_complex_norm {c : ℝ} (hc : 0 < c) (q t : ℝ) :
    c * ‖((q / c : ℝ) : ℂ) + (t : ℂ) * Complex.I‖ = Real.sqrt (q ^ 2 + (c * t) ^ 2) := by
  have hn : ‖((q / c : ℝ) : ℂ) + (t : ℂ) * Complex.I‖ = Real.sqrt ((q / c) ^ 2 + t ^ 2) := by
    rw [Complex.norm_def, Complex.normSq_add_mul_I]
  rw [hn]
  calc
    _ = Real.sqrt (c ^ 2) * Real.sqrt ((q / c) ^ 2 + t ^ 2) := by rw [Real.sqrt_sq hc.le]
    _ = Real.sqrt (c ^ 2 * ((q / c) ^ 2 + t ^ 2)) := (Real.sqrt_mul (sq_nonneg c) _).symm
    _ = _ := by congr 1; field_simp <;> ring

set_option maxHeartbeats 600000 in
def hankelAbelRow {Y : ℝ} (g : LogTest Y) (q t : ℝ) : ℂ :=
  hankelSourceTransform g (Real.sqrt (q ^ 2 + t ^ 2))

set_option maxHeartbeats 600000 in
lemma radialSource_fourier_scaled_row {Y : ℝ} (g : LogTest Y) (hY : 0 < Y) (q t : ℝ) :
    (𝓕 (radialHankelSchwartz g hY) : SchwartzMap ℂ ℂ)
      (((q / (2 * Real.pi) : ℝ) : ℂ) + (t : ℂ) * Complex.I) =
        ((2 * Real.pi : ℝ) : ℂ) * hankelAbelRow g q (2 * Real.pi * t) := by
  rw [radialHankelSchwartz_fourier, positive_scale_complex_norm (by positivity : 0 < 2 * Real.pi)]
  rfl

set_option maxHeartbeats 600000 in
theorem integrable_hankelAbelRow {Y : ℝ} (g : LogTest Y) (hY : 0 < Y) (q : ℝ) :
    Integrable (hankelAbelRow g q) := by
  let c : ℝ := 2 * Real.pi
  have hc : c ≠ 0 := by dsimp [c]; positivity
  have hline := (integrable_schwartz_horizontal_slice (𝓕 (radialHankelSchwartz g hY)) (q / c)).const_mul
    ((c : ℂ)⁻¹)
  have hs : Integrable (fun t : ℝ => hankelAbelRow g q (c * t)) := by
    apply hline.congr
    apply Eventually.of_forall
    intro t
    dsimp only [c]
    rw [radialSource_fourier_scaled_row]
    field_simp
  have hh := hs.comp_mul_left' (inv_ne_zero hc)
  apply hh.congr
  exact Eventually.of_forall (fun t => by
    dsimp only [Function.comp_apply]
    rw [mul_inv_cancel_left₀ hc])

set_option maxHeartbeats 600000 in
theorem physicalCosineSource_eq_hankelAbelRow {Y : ℝ} (g : LogTest Y) (hY : 0 < Y) (q : ℝ) :
    2 * physicalCosineSource g q = ∫ t : ℝ, hankelAbelRow g q t := by
  let c : ℝ := 2 * Real.pi
  have hc : 0 < c := by dsimp [c]; positivity
  have haxis : 𝓕 (realAxisSchwartz (radialHankelSchwartz g hY) : ℝ → ℂ) (q / c) =
      2 * physicalCosineSource g q := by
    have hh := realAxis_radialSource_fourier g hY (q / c)
    rw [SchwartzMap.fourier_coe] at hh
    rw [show 2 * Real.pi * (q / c) = q by dsimp [c]; field_simp] at hh
    exact hh
  calc
    _ = schwartzComplexMarginal (𝓕 (radialHankelSchwartz g hY)) (q / c) := by
      rw [schwartzComplexMarginal_fourier_slice, haxis]
    _ = ∫ t : ℝ, (c : ℂ) * hankelAbelRow g q (c * t) := by
      unfold schwartzComplexMarginal
      apply integral_congr_ae
      exact Eventually.of_forall (fun t => radialSource_fourier_scaled_row g hY q t)
    _ = _ := by
      rw [integral_const_mul]
      have hh : (∫ t : ℝ, hankelAbelRow g q t) = c • ∫ t : ℝ, hankelAbelRow g q (c * t) := by
        rw [Measure.integral_comp_mul_left, abs_of_pos (inv_pos.mpr hc), smul_smul,
          mul_inv_cancel₀ hc.ne', one_smul]
      rw [Complex.real_smul] at hh
      exact hh.symm

set_option maxHeartbeats 600000 in
lemma hankelAbelRow_neg {Y : ℝ} (g : LogTest Y) (q t : ℝ) :
    hankelAbelRow g q (-t) = hankelAbelRow g q t := by simp only [hankelAbelRow, neg_sq]

set_option maxHeartbeats 600000 in
theorem physicalCosineSource_eq_positive_hankelAbelRow {Y : ℝ} (g : LogTest Y) (hY : 0 < Y) (q : ℝ) :
    physicalCosineSource g q = ∫ t : ℝ in Ioi 0, hankelAbelRow g q t := by
  have hi := integrable_hankelAbelRow g hY q
  have hn : (∫ t : ℝ in Ioi 0, hankelAbelRow g q (-t)) = ∫ t : ℝ in Iic 0, hankelAbelRow g q t := by
    simpa only [neg_zero] using integral_comp_neg_Ioi 0 (hankelAbelRow g q)
  simp only [hankelAbelRow_neg] at hn
  have hh := intervalIntegral.integral_Iic_add_Ioi (b := 0) hi.integrableOn hi.integrableOn
  rw [← hn, ← physicalCosineSource_eq_hankelAbelRow g hY q] at hh
  linear_combination -hh / 2

end

end Erdos287.KuznetsovRadial
end

-- Source: Erdos287/KuznetsovRadial/SameSignAbelCoordinates.lean (github.com/Galuisss/erdos-287-lean) ; modified
section
namespace Erdos287.KuznetsovRadial

noncomputable section

open MeasureTheory Set Filter BesselTransform
open scoped Topology


set_option maxHeartbeats 500000 in
def abelSquareRadius (q r : ℝ) : ℝ := Real.sqrt (r ^ 2 - q ^ 2)

set_option maxHeartbeats 500000 in
lemma abelSquareRadius_argument_pos {q r : ℝ} (hq : 0 < q) (hr : q < r) : 0 < r ^ 2 - q ^ 2 := by
  nlinarith

set_option maxHeartbeats 500000 in
lemma abelSquareRadius_pos {q r : ℝ} (hq : 0 < q) (hr : q < r) : 0 < abelSquareRadius q r :=
  Real.sqrt_pos.mpr (abelSquareRadius_argument_pos hq hr)

set_option maxHeartbeats 500000 in
lemma hasDerivAt_abelSquareRadius {q r : ℝ} (hq : 0 < q) (hr : q < r) :
    HasDerivAt (abelSquareRadius q) (r / abelSquareRadius q r) r := by
  have hh := ((hasDerivAt_id r).pow 2).sub_const (q ^ 2)
  have hd := (Real.hasDerivAt_sqrt (abelSquareRadius_argument_pos hq hr).ne').comp r hh
  convert! hd using 1
  simp only [abelSquareRadius, id_eq, pow_one]
  ring

set_option maxHeartbeats 500000 in
lemma abelSquareRadius_injOn {q : ℝ} (hq : 0 < q) : InjOn (abelSquareRadius q) (Ioi q) := by
  intro r hr s hs he
  have hh := congrArg (fun t : ℝ => t ^ 2) he
  unfold abelSquareRadius at hh
  rw [Real.sq_sqrt (abelSquareRadius_argument_pos hq hr).le,
    Real.sq_sqrt (abelSquareRadius_argument_pos hq hs).le] at hh
  have hrp : 0 < r := hq.trans hr
  have hsp : 0 < s := hq.trans hs
  nlinarith

set_option maxHeartbeats 500000 in
lemma abelSquareRadius_image {q : ℝ} (hq : 0 < q) : abelSquareRadius q '' Ioi q = Ioi 0 := by
  ext t
  constructor
  · rintro ⟨r, hr, rfl⟩
    exact abelSquareRadius_pos hq hr
  · intro ht
    have ht' : 0 < t := ht
    let r := Real.sqrt (q ^ 2 + t ^ 2)
    have hr : q < r := by
      have hh := Real.sq_sqrt (show 0 ≤ q ^ 2 + t ^ 2 by positivity)
      have hn := Real.sqrt_nonneg (q ^ 2 + t ^ 2)
      dsimp only [r]
      nlinarith [sq_pos_of_pos ht']
    refine ⟨r, hr, ?_⟩
    unfold abelSquareRadius
    dsimp only [r]
    rw [Real.sq_sqrt (by positivity : 0 ≤ q ^ 2 + t ^ 2), add_sub_cancel_left]
    exact Real.sqrt_sq ht.le

set_option maxHeartbeats 500000 in
lemma sqrt_add_abelSquareRadius_sq {q r : ℝ} (hq : 0 < q) (hr : q < r) :
    Real.sqrt (q ^ 2 + abelSquareRadius q r ^ 2) = r := by
  rw [abelSquareRadius, Real.sq_sqrt (abelSquareRadius_argument_pos hq hr).le,
    show q ^ 2 + (r ^ 2 - q ^ 2) = r ^ 2 by ring, Real.sqrt_sq (hq.trans hr).le]

set_option maxHeartbeats 500000 in
theorem integral_abelSquareRadius {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {q : ℝ} (hq : 0 < q) (f : ℝ → E) :
    (∫ t : ℝ in Ioi 0, f (Real.sqrt (q ^ 2 + t ^ 2))) =
      ∫ r : ℝ in Ioi q, (r / abelSquareRadius q r) • f r := by
  have hh := integral_image_eq_integral_abs_deriv_smul (s := Ioi q) measurableSet_Ioi
    (fun r hr => (hasDerivAt_abelSquareRadius hq hr).hasDerivWithinAt) (abelSquareRadius_injOn hq)
    (fun t : ℝ => f (Real.sqrt (q ^ 2 + t ^ 2)))
  rw [abelSquareRadius_image hq] at hh
  rw [hh]
  apply setIntegral_congr_fun measurableSet_Ioi
  intro r hr
  dsimp only
  rw [sqrt_add_abelSquareRadius_sq hq hr,
    abs_of_pos (div_pos (hq.trans hr) (abelSquareRadius_pos hq hr))]

set_option maxHeartbeats 500000 in
theorem integrable_abelSquareRadius_iff {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {q : ℝ} (hq : 0 < q) (f : ℝ → E) :
    IntegrableOn (fun t : ℝ => f (Real.sqrt (q ^ 2 + t ^ 2))) (Ioi 0) ↔
      IntegrableOn (fun r : ℝ => (r / abelSquareRadius q r) • f r) (Ioi q) := by
  have hh := integrableOn_image_iff_integrableOn_abs_deriv_smul (s := Ioi q) measurableSet_Ioi
    (fun r hr => (hasDerivAt_abelSquareRadius hq hr).hasDerivWithinAt) (abelSquareRadius_injOn hq)
    (fun t : ℝ => f (Real.sqrt (q ^ 2 + t ^ 2)))
  rw [abelSquareRadius_image hq] at hh
  have he : (fun r : ℝ => |r / abelSquareRadius q r| • f (Real.sqrt (q ^ 2 + abelSquareRadius q r ^ 2)))
      =ᵐ[volume.restrict (Ioi q)] (fun r : ℝ => (r / abelSquareRadius q r) • f r) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr
    rw [sqrt_add_abelSquareRadius_sq hq hr,
      abs_of_pos (div_pos (hq.trans hr) (abelSquareRadius_pos hq hr))]
  exact hh.trans (integrable_congr he)

set_option maxHeartbeats 500000 in
lemma abelSquareRadius_sqrt_add_sq {q t : ℝ} (hq : 0 < q) (ht : 0 ≤ t) :
    abelSquareRadius q (Real.sqrt (q ^ 2 + t ^ 2)) = t := by
  rw [abelSquareRadius, Real.sq_sqrt (by positivity : 0 ≤ q ^ 2 + t ^ 2), add_sub_cancel_left,
    Real.sqrt_sq ht]

set_option maxHeartbeats 500000 in
theorem integral_radialSquareShift {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {q : ℝ} (hq : 0 < q) (f : ℝ → E) :
    (∫ t : ℝ in Ioi 0, t • f (Real.sqrt (q ^ 2 + t ^ 2))) = ∫ r : ℝ in Ioi q, r • f r := by
  calc
    _ = ∫ t : ℝ in Ioi 0, abelSquareRadius q (Real.sqrt (q ^ 2 + t ^ 2)) •
        f (Real.sqrt (q ^ 2 + t ^ 2)) := by
      apply setIntegral_congr_fun measurableSet_Ioi
      intro t ht
      dsimp only
      rw [abelSquareRadius_sqrt_add_sq hq (le_of_lt ht)]
    _ = ∫ r : ℝ in Ioi q, (r / abelSquareRadius q r) • (abelSquareRadius q r • f r) :=
      integral_abelSquareRadius hq (fun r => abelSquareRadius q r • f r)
    _ = _ := by
      apply setIntegral_congr_fun measurableSet_Ioi
      intro r hr
      dsimp only
      rw [smul_smul, div_mul_cancel₀ _ (abelSquareRadius_pos hq hr).ne']

end

end Erdos287.KuznetsovRadial
end

-- Source: Erdos287/KuznetsovRadial/SameSignHankelDecay.lean (github.com/Galuisss/erdos-287-lean) ; modified
section
namespace Erdos287.KuznetsovRadial

noncomputable section

open MeasureTheory Set Filter BesselTransform
open scoped Topology FourierTransform


set_option maxHeartbeats 600000 in
def hankelFourthBudget {Y : ℝ} (g : LogTest Y) (hY : 0 < Y) : ℝ :=
  (2 * Real.pi) ^ 3 * (SchwartzMap.seminorm ℂ 4 0) (𝓕 (radialHankelSchwartz g hY))

set_option maxHeartbeats 600000 in
lemma hankelFourthBudget_nonneg {Y : ℝ} (g : LogTest Y) (hY : 0 < Y) :
    0 ≤ hankelFourthBudget g hY := by
  unfold hankelFourthBudget
  exact mul_nonneg (by positivity) (apply_nonneg _ _)

set_option maxHeartbeats 600000 in
theorem hankelSourceTransform_fourth_bound {Y : ℝ} (g : LogTest Y) (hY : 0 < Y)
    {r : ℝ} (hr : 0 < r) : r ^ 4 * ‖hankelSourceTransform g r‖ ≤ hankelFourthBudget g hY := by
  let c : ℝ := 2 * Real.pi
  have hc : 0 < c := by dsimp [c]; positivity
  have he := radialHankelSchwartz_fourier_real g hY (r / c)
  rw [show 2 * Real.pi * (r / c) = r by dsimp [c]; field_simp] at he
  have hs := SchwartzMap.norm_pow_mul_le_seminorm ℂ (𝓕 (radialHankelSchwartz g hY)) 4 ((r / c : ℝ) : ℂ)
  rw [he, norm_mul, Complex.norm_of_nonneg (by positivity : 0 ≤ 2 * Real.pi),
    Complex.norm_real, Real.norm_eq_abs, abs_of_pos (div_pos hr hc)] at hs
  change (r / c) ^ 4 * (c * ‖hankelSourceTransform g r‖) ≤ _ at hs
  calc
    _ = c ^ 3 * ((r / c) ^ 4 * (c * ‖hankelSourceTransform g r‖)) := by field_simp <;> ring
    _ ≤ c ^ 3 * (SchwartzMap.seminorm ℂ 4 0) (𝓕 (radialHankelSchwartz g hY)) :=
      mul_le_mul_of_nonneg_left hs (by positivity)
    _ = _ := rfl

set_option maxHeartbeats 600000 in
def doubleHankelAbelRow {Y : ℝ} (g : LogTest Y) (q : ℝ) (p : ℝ × ℝ) : ℂ :=
  hankelSourceTransform g (Real.sqrt (q ^ 2 + p.1 ^ 2 + p.2 ^ 2))

set_option maxHeartbeats 600000 in
lemma norm_doubleHankelAbelRow_le {Y : ℝ} (g : LogTest Y) (hY : 0 < Y) {q : ℝ}
    (hq : 1 ≤ q) (p : ℝ × ℝ) :
    ‖doubleHankelAbelRow g q p‖ ≤
      hankelFourthBudget g hY / ((1 + p.1 ^ 2) * (1 + p.2 ^ 2)) := by
  let r := Real.sqrt (q ^ 2 + p.1 ^ 2 + p.2 ^ 2)
  have hq2 : 1 ≤ q ^ 2 := by nlinarith
  have hrs : r ^ 2 = q ^ 2 + p.1 ^ 2 + p.2 ^ 2 := Real.sq_sqrt (by positivity)
  have hr : 0 < r := Real.sqrt_pos.mpr (by nlinarith [sq_nonneg p.1, sq_nonneg p.2])
  have hbase : 1 + p.1 ^ 2 + p.2 ^ 2 ≤ r ^ 2 := by nlinarith
  have hprod : (1 + p.1 ^ 2) * (1 + p.2 ^ 2) ≤ (1 + p.1 ^ 2 + p.2 ^ 2) ^ 2 := by
    nlinarith [sq_nonneg p.1, sq_nonneg p.2, sq_nonneg (p.1 ^ 2), sq_nonneg (p.2 ^ 2),
      mul_nonneg (sq_nonneg p.1) (sq_nonneg p.2)]
  have hpow : (1 + p.1 ^ 2 + p.2 ^ 2) ^ 2 ≤ r ^ 4 := by
    have hh := (sq_le_sq₀ (by positivity : 0 ≤ 1 + p.1 ^ 2 + p.2 ^ 2) (sq_nonneg r)).mpr hbase
    simpa only [← pow_mul] using hh
  apply (le_div_iff₀ (by positivity : 0 < (1 + p.1 ^ 2) * (1 + p.2 ^ 2))).mpr
  change ‖hankelSourceTransform g r‖ * ((1 + p.1 ^ 2) * (1 + p.2 ^ 2)) ≤ _
  calc
    _ ≤ ‖hankelSourceTransform g r‖ * r ^ 4 := mul_le_mul_of_nonneg_left (hprod.trans hpow) (norm_nonneg _)
    _ ≤ _ := by simpa only [mul_comm] using hankelSourceTransform_fourth_bound g hY hr

set_option maxHeartbeats 600000 in
theorem integrable_doubleHankelAbelRow {Y : ℝ} (g : LogTest Y) (hY : 0 < Y) {q : ℝ} (hq : 1 ≤ q) :
    Integrable (doubleHankelAbelRow g q) (volume.prod volume) := by
  have hc : Continuous (doubleHankelAbelRow g q) :=
    (continuous_hankelSourceTransform g hY).comp (by fun_prop)
  apply ((integrable_inv_one_add_sq.mul_prod integrable_inv_one_add_sq).const_mul (hankelFourthBudget g hY)).mono'
    hc.aestronglyMeasurable
  apply Eventually.of_forall
  intro p
  simpa only [div_eq_mul_inv, mul_inv_rev, mul_comm, mul_left_comm, mul_assoc] using
    norm_doubleHankelAbelRow_le g hY hq p

end

end Erdos287.KuznetsovRadial
end

-- Source: Erdos287/KuznetsovRadial/SameSignAbelRadialMass.lean (github.com/Galuisss/erdos-287-lean) ; modified
section
namespace Erdos287.KuznetsovRadial

noncomputable section

open MeasureTheory Set Filter BesselTransform
open scoped Topology


set_option maxHeartbeats 700000 in
theorem integrable_radialSquareShift_iff {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {q : ℝ} (hq : 0 < q) (f : ℝ → E) :
    IntegrableOn (fun t : ℝ => t • f (Real.sqrt (q ^ 2 + t ^ 2))) (Ioi 0) ↔
      IntegrableOn (fun r : ℝ => r • f r) (Ioi q) := by
  have hh := integrable_abelSquareRadius_iff hq (fun r => abelSquareRadius q r • f r)
  have heL : (fun t : ℝ => abelSquareRadius q (Real.sqrt (q ^ 2 + t ^ 2)) •
      f (Real.sqrt (q ^ 2 + t ^ 2))) =ᵐ[volume.restrict (Ioi 0)]
      (fun t : ℝ => t • f (Real.sqrt (q ^ 2 + t ^ 2))) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    rw [abelSquareRadius_sqrt_add_sq hq (le_of_lt ht)]
  have heR : (fun r : ℝ => (r / abelSquareRadius q r) • (abelSquareRadius q r • f r))
      =ᵐ[volume.restrict (Ioi q)] (fun r : ℝ => r • f r) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr
    rw [smul_smul, div_mul_cancel₀ _ (abelSquareRadius_pos hq hr).ne']
  exact (integrable_congr heL).symm.trans (hh.trans (integrable_congr heR))

set_option maxHeartbeats 700000 in
lemma integrable_radialShift_hankelSource {Y : ℝ} (g : LogTest Y) (hY : 0 < Y) {q : ℝ} (hq : 0 < q) :
    IntegrableOn (fun r : ℝ => r • hankelSourceTransform g (Real.sqrt (q ^ 2 + r ^ 2))) (Ioi 0) := by
  apply (integrable_radialSquareShift_iff hq (hankelSourceTransform g)).mpr
  have hh := (integrable_hankelSourceTransform_weight g hY).mono_set (Ioi_subset_Ioi hq.le)
  apply hh.congr
  exact Eventually.of_forall (fun r => by dsimp only; rw [Complex.real_smul])

set_option maxHeartbeats 700000 in
def radialAbelPlane {Y : ℝ} (g : LogTest Y) (q : ℝ) (z : ℂ) : ℂ :=
  hankelSourceTransform g (Real.sqrt (q ^ 2 + ‖z‖ ^ 2))

set_option maxHeartbeats 700000 in
theorem radialAbelPlane_integral {Y : ℝ} (g : LogTest Y) (hY : 0 < Y) {q : ℝ} (hq : 0 < q) :
    (∫ z : ℂ, radialAbelPlane g q z) =
      (2 * Real.pi : ℝ) • ∫ s : ℝ in Ioi q, s • hankelSourceTransform g s := by
  have hr := integrable_radialShift_hankelSource g hY hq
  have hθ : IntegrableOn (fun _ : ℝ => (1 : ℂ)) (Ioo (-Real.pi) Real.pi) := integrableOn_const (by simp)
  have hp : IntegrableOn (fun p : ℝ × ℝ => p.1 • hankelSourceTransform g (Real.sqrt (q ^ 2 + p.1 ^ 2)))
      (Ioi (0 : ℝ) ×ˢ Ioo (-Real.pi) Real.pi) (volume.prod volume) := by
    rw [IntegrableOn, ← Measure.prod_restrict]
    apply (hr.mul_prod hθ).congr
    exact Eventually.of_forall (fun p => by simp only [mul_one])
  rw [← Complex.integral_comp_polarCoord_symm, polarCoord_target]
  simp only [radialAbelPlane, Complex.norm_polarCoord_symm, sq_abs]
  rw [Measure.volume_eq_prod]
  rw [setIntegral_prod _ hp]
  simp only [Prod.fst, setIntegral_const,
    Real.volume_real_Ioo_of_le (by linarith [Real.pi_pos] : -Real.pi ≤ Real.pi)]
  rw [show Real.pi - -Real.pi = 2 * Real.pi by ring, integral_smul, integral_radialSquareShift hq]

set_option maxHeartbeats 700000 in
def twiceAbelSource {Y : ℝ} (g : LogTest Y) (q : ℝ) : ℂ :=
  ∫ t : ℝ, physicalCosineSource g (Real.sqrt (q ^ 2 + t ^ 2))

set_option maxHeartbeats 700000 in
lemma doubleHankelAbelRow_integral_inner {Y : ℝ} (g : LogTest Y) (hY : 0 < Y) (q t : ℝ) :
    (∫ u : ℝ, doubleHankelAbelRow g q (t, u)) =
      2 * physicalCosineSource g (Real.sqrt (q ^ 2 + t ^ 2)) := by
  have hh := physicalCosineSource_eq_hankelAbelRow g hY (Real.sqrt (q ^ 2 + t ^ 2))
  simpa only [doubleHankelAbelRow, Prod.fst, Prod.snd, hankelAbelRow,
    Real.sq_sqrt (show 0 ≤ q ^ 2 + t ^ 2 by positivity), add_assoc] using hh.symm

set_option maxHeartbeats 700000 in
lemma doubleHankelAbelRow_integral {Y : ℝ} (g : LogTest Y) (hY : 0 < Y) {q : ℝ} (hq : 1 ≤ q) :
    (∫ p : ℝ × ℝ, doubleHankelAbelRow g q p ∂volume.prod volume) = 2 * twiceAbelSource g q := by
  rw [integral_prod _ (integrable_doubleHankelAbelRow g hY hq)]
  simp_rw [doubleHankelAbelRow_integral_inner g hY q]
  rw [integral_const_mul]
  rfl

set_option maxHeartbeats 700000 in
lemma doubleHankelAbelRow_eq_radialPlane_integral {Y : ℝ} (g : LogTest Y) (q : ℝ) :
    (∫ p : ℝ × ℝ, doubleHankelAbelRow g q p ∂volume.prod volume) = ∫ z : ℂ, radialAbelPlane g q z := by
  have hh := Complex.volume_preserving_equiv_real_prod.symm.integral_comp' (radialAbelPlane g q)
  rw [Measure.volume_eq_prod] at hh
  convert hh using 1
  apply integral_congr_ae
  exact Eventually.of_forall (fun p => by
    dsimp only [doubleHankelAbelRow, radialAbelPlane]
    have hn : ‖Complex.measurableEquivRealProd.symm p‖ ^ 2 = p.1 ^ 2 + p.2 ^ 2 := by
      rw [Complex.sq_norm, Complex.normSq_apply]
      simp [Complex.measurableEquivRealProd_symm_apply, pow_two]
    rw [hn]
    congr 1
    congr 1
    ring)

set_option maxHeartbeats 700000 in
theorem twiceAbelSource_eq_hankelTail {Y : ℝ} (g : LogTest Y) (hY : 0 < Y) {q : ℝ} (hq : 1 ≤ q) :
    twiceAbelSource g q = (Real.pi : ℂ) * ∫ s : ℝ in Ioi q, (s : ℂ) * hankelSourceTransform g s := by
  have hh := doubleHankelAbelRow_eq_radialPlane_integral g q
  rw [doubleHankelAbelRow_integral g hY hq, radialAbelPlane_integral g hY (lt_of_lt_of_le zero_lt_one hq)] at hh
  simp only [Complex.real_smul, Complex.ofReal_mul, Complex.ofReal_ofNat] at hh
  linear_combination hh / 2

end

end Erdos287.KuznetsovRadial
end

-- Source: Erdos287/KuznetsovRadial/SameSignAbelInverse.lean (github.com/Galuisss/erdos-287-lean) ; modified
section
namespace Erdos287.KuznetsovRadial

noncomputable section

open MeasureTheory Set Filter BesselTransform
open scoped Topology


set_option maxHeartbeats 600000 in
def hankelTailMass {Y : ℝ} (g : LogTest Y) (q : ℝ) : ℂ :=
  ∫ s : ℝ in Ioi q, (s : ℂ) * hankelSourceTransform g s

set_option maxHeartbeats 600000 in
theorem integrable_twiceAbelSource {Y : ℝ} (g : LogTest Y) (hY : 0 < Y) {q : ℝ} (hq : 1 ≤ q) :
    Integrable (fun t : ℝ => physicalCosineSource g (Real.sqrt (q ^ 2 + t ^ 2))) := by
  have hi := ((integrable_doubleHankelAbelRow g hY hq).integral_prod_left).const_mul ((2 : ℂ)⁻¹)
  apply hi.congr
  exact Eventually.of_forall (fun t => by
    dsimp only
    rw [doubleHankelAbelRow_integral_inner g hY q t]
    field_simp)

set_option maxHeartbeats 600000 in
theorem hasDerivAt_hankelTailMass {Y : ℝ} (g : LogTest Y) (hY : 0 < Y) {q : ℝ} (hq : 0 < q) :
    HasDerivAt (hankelTailMass g) (-((q : ℂ) * hankelSourceTransform g q)) q := by
  let F : ℝ → ℂ := fun s => (s : ℂ) * hankelSourceTransform g s
  let b : ℝ := q / 2
  have hb : 0 < b := by dsimp [b]; positivity
  have hbq : b < q := by dsimp [b]; linarith
  have hF : Continuous F := Complex.continuous_ofReal.mul (continuous_hankelSourceTransform g hY)
  have hi : IntegrableOn F (Ioi b) :=
    (integrable_hankelSourceTransform_weight g hY).mono_set (Ioi_subset_Ioi hb.le)
  have he : hankelTailMass g =ᶠ[𝓝 q] (fun r : ℝ => hankelTailMass g b - ∫ s : ℝ in b..r, F s) := by
    filter_upwards [isOpen_Ioi.mem_nhds (Set.mem_Ioi.mpr hbq)] with r hr
    have hh := intervalIntegral.integral_Ioi_sub_Ioi hi hr.le
    change hankelTailMass g b - hankelTailMass g r = ∫ s : ℝ in b..r, F s at hh
    linear_combination -hh
  have hd := intervalIntegral.integral_hasDerivAt_right (hF.intervalIntegrable b q)
    hF.aestronglyMeasurable.stronglyMeasurableAtFilter hF.continuousAt
  exact (hd.const_sub (hankelTailMass g b)).congr_of_eventuallyEq he

set_option maxHeartbeats 600000 in
theorem hasDerivAt_twiceAbelSource {Y : ℝ} (g : LogTest Y) (hY : 0 < Y) {q : ℝ} (hq : 1 < q) :
    HasDerivAt (twiceAbelSource g) (-(Real.pi : ℂ) * (q : ℂ) * hankelSourceTransform g q) q := by
  have he : twiceAbelSource g =ᶠ[𝓝 q] (fun r : ℝ => (Real.pi : ℂ) * hankelTailMass g r) := by
    filter_upwards [isOpen_Ioi.mem_nhds (Set.mem_Ioi.mpr hq)] with r hr
    exact twiceAbelSource_eq_hankelTail g hY hr.le
  have hd := ((hasDerivAt_hankelTailMass g hY (lt_trans zero_lt_one hq)).const_mul (Real.pi : ℂ)).congr_of_eventuallyEq he
  convert! hd using 1
  ring

set_option maxHeartbeats 600000 in
theorem hankelSourceTransform_eq_twiceAbel_deriv {Y : ℝ} (g : LogTest Y) (hY : 0 < Y)
    {q : ℝ} (hq : 1 < q) :
    hankelSourceTransform g q =
      -(1 / ((Real.pi : ℂ) * (q : ℂ))) * deriv (twiceAbelSource g) q := by
  rw [(hasDerivAt_twiceAbelSource g hY hq).deriv]
  have hqC : (q : ℂ) ≠ 0 := by exact_mod_cast (lt_trans zero_lt_one hq).ne'
  have hπ : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  field_simp

end

end Erdos287.KuznetsovRadial
end

