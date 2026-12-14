import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.Distribution.SchwartzSpace.Fourier
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.InnerProductSpace.Orthonormal
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import Mathlib.Topology.Algebra.InfiniteSum.TsumUniformlyOn
import Conjectures.Goldbach.BlueKloostermanModulationV2.Pack01
import Conjectures.Goldbach.BlueKloostermanModulationV2.Pack05
import Conjectures.Goldbach.BlueKloostermanModulationV2.Pack06
import Conjectures.Goldbach.BlueKloostermanModulationV2.Pack09
import Conjectures.Goldbach.BlueKloostermanModulationV2.Pack10
import Conjectures.Goldbach.BlueKloostermanModulationV2.Pack14
import Conjectures.Goldbach.BlueKloostermanModulationV2.Pack15
import Conjectures.Goldbach.BlueKloostermanModulationV2.Pack16
import Conjectures.Goldbach.BlueKloostermanModulationV2.Pack17
import Conjectures.Goldbach.BlueKloostermanModulationV2.Pack20
import Conjectures.Goldbach.BlueKloostermanModulationV2.Pack21
import Conjectures.Goldbach.BlueKloostermanModulationV2.Pack22
import Conjectures.Goldbach.BlueKloostermanModulationV2.Pack23
import Conjectures.Goldbach.BlueKloostermanModulationV2.Pack25
import Conjectures.Goldbach.BlueKloostermanModulationV2.Pack29

/-
Machine-merged proof bundle for task L-goldbach-blue-kloosterman-modulation-v2 (file 30 of 64).
Contains source files adapted from the repository github.com/Galuisss/erdos-287-lean at commit 5c8d4de04cfcc78f4fe458a526186930c3f3a6ef,
licensed under the Apache License, Version 2.0. Modified: merged into one file, comments removed,
unused declarations removed, proofs repaired for toolchain v4.36.0, module-system markers removed.
The licence text is the file LICENSE at the root of this repository.
-/

-- Source: Erdos287/KuznetsovRadial/KAverage.lean (github.com/Galuisss/erdos-287-lean) ; modified
section
noncomputable section

open MeasureTheory Set Filter
open scoped Topology

namespace Erdos287.KuznetsovRadial

open SpectralResolution MaassPoincare

variable {KSpace : Type*} [TopologicalSpace KSpace] [CompactSpace KSpace]

def complexifyProfile : C(KSpace, ℝ) →L[ℝ] C(KSpace, ℂ) :=
  ContinuousLinearMap.compLeftContinuous ℝ KSpace Complex.ofRealCLM

omit [CompactSpace KSpace] in
@[simp] lemma complexifyProfile_apply (f : C(KSpace, ℝ)) (r : KSpace) :
    complexifyProfile f r = (f r : ℂ) := rfl

def kAverageIntegrand (p : C(KSpace, ℝ)) (a : ℝ) (φ : ℝ → ℂ) (y : ℝ) : C(KSpace, ℂ) :=
  (1 / y ^ 2 : ℝ) • (φ y • complexifyProfile (whittakerProfile p a y))

def averagedKProfile (p : C(KSpace, ℝ)) (a : ℝ) (φ : ℝ → ℂ) : C(KSpace, ℂ) :=
  ∫ y in Ioi (0 : ℝ), kAverageIntegrand p a φ y

lemma whittakerProfile_continuousOn (p : C(KSpace, ℝ)) {a : ℝ} (ha : 0 < a) :
    ContinuousOn (whittakerProfile p a) (Ioi 0) :=
  fun _ hy => (hasDerivAt_whittakerProfile p ha hy).continuousAt.continuousWithinAt

lemma integrable_kAverageIntegrand (p : C(KSpace, ℝ)) {a : ℝ} (ha : 0 < a)
    {φ : ℝ → ℂ} (hφ : Continuous φ) {b B : ℝ} (hb : 0 < b)
    (hcut : ∀ y, φ y ≠ 0 → b ≤ y ∧ y ≤ B) :
    IntegrableOn (kAverageIntegrand p a φ) (Ioi (0 : ℝ)) := by
  have hquot : ContinuousOn (fun y : ℝ => 1 / y ^ 2) (Icc b B) :=
    (continuousOn_const (c := (1 : ℝ))).div (g := fun y : ℝ => y ^ 2) (continuous_id.pow 2).continuousOn
      (fun y (hy : y ∈ Icc b B) => pow_ne_zero _ (ne_of_gt (hb.trans_le hy.1)))
  have hw : ContinuousOn (fun y => complexifyProfile (whittakerProfile p a y)) (Icc b B) :=
    complexifyProfile.continuous.comp_continuousOn
      ((whittakerProfile_continuousOn p ha).mono (fun _ hy => hb.trans_le hy.1))
  have hc : ContinuousOn (kAverageIntegrand p a φ) (Icc b B) := hquot.smul (hφ.continuousOn.smul hw)
  apply (hc.integrableOn_compact isCompact_Icc).of_forall_sdiff_eq_zero measurableSet_Ioi
  rintro y ⟨_, hy⟩
  have hz : φ y = 0 := by by_contra hn; exact hy (hcut y hn)
  simp only [kAverageIntegrand, hz, zero_smul, smul_zero]

lemma averagedKProfile_apply (p : C(KSpace, ℝ)) {a : ℝ} (ha : 0 < a)
    {φ : ℝ → ℂ} (hφ : Continuous φ) {b B : ℝ} (hb : 0 < b)
    (hcut : ∀ y, φ y ≠ 0 → b ≤ y ∧ y ≤ B) (r : KSpace) :
    averagedKProfile p a φ r =
      ∫ y in Ioi (0 : ℝ), (1 / y ^ 2 : ℝ) •
        (φ y * ((Real.sqrt y * (BesselTransform.K (spectralOrder (p r)) (a * y)).re : ℝ) : ℂ)) := by
  rw [averagedKProfile, ContinuousMap.integral_apply (integrable_kAverageIntegrand p ha hφ hb hcut)]
  apply setIntegral_congr_fun measurableSet_Ioi
  intro y hy
  simp only [kAverageIntegrand, ContinuousMap.smul_apply, complexifyProfile_apply, smul_eq_mul,
    whittakerProfile_apply p ha hy]

section Operators

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

def complexCFCRealMap (M : H →L[ℂ] H) (hM : IsSelfAdjoint M) :
    C(spectrum ℝ M, ℂ) →L[ℝ] (H →L[ℂ] H) :=
  (cfcL (R := ℝ) hM).comp (ContinuousLinearMap.compLeftContinuous ℝ (spectrum ℝ M) Complex.reCLM) +
    Complex.I • (cfcL (R := ℝ) hM).comp (ContinuousLinearMap.compLeftContinuous ℝ (spectrum ℝ M) Complex.imCLM)

lemma complexCFCRealMap_apply (M : H →L[ℂ] H) (hM : IsSelfAdjoint M) (f : C(spectrum ℝ M, ℂ)) :
    complexCFCRealMap M hM f = complexContinuousCalculus M hM f := rfl

lemma complexCFCRealMap_complexify_smul (M : H →L[ℂ] H) (hM : IsSelfAdjoint M)
    (z : ℂ) (f : C(spectrum ℝ M, ℝ)) :
    complexCFCRealMap M hM (z • complexifyProfile f) = z • cfcHom (R := ℝ) hM f := by
  rw [complexCFCRealMap_apply]
  have hre : continuousRealPart (z • complexifyProfile f) = z.re • f := by
    ext r
    simp only [continuousRealPart, ContinuousMap.coe_mk, ContinuousMap.smul_apply,
      complexifyProfile_apply, smul_eq_mul, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      mul_zero, sub_zero]
  have him : continuousImaginaryPart (z • complexifyProfile f) = z.im • f := by
    ext r
    simp only [continuousImaginaryPart, ContinuousMap.coe_mk, ContinuousMap.smul_apply,
      complexifyProfile_apply, smul_eq_mul, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
      mul_zero, zero_add]
  rw [complexContinuousCalculus, hre, him, map_smul, map_smul]
  have hz : (z.re : ℂ) + Complex.I * (z.im : ℂ) = z := by simpa only [mul_comm] using Complex.re_add_im z
  simp only [RCLike.real_smul_eq_coe_smul (K := ℂ), smul_smul, ← add_smul]
  congr 1

theorem complexCFC_averagedKProfile (M : H →L[ℂ] H) (hM : IsSelfAdjoint M)
    {a : ℝ} (ha : 0 < a) {φ : ℝ → ℂ} (hφ : Continuous φ) {b B : ℝ} (hb : 0 < b)
    (hcut : ∀ y, φ y ≠ 0 → b ≤ y ∧ y ≤ B) :
    complexContinuousCalculus M hM (averagedKProfile (operatorCoordinate M) a φ) =
      ∫ y in Ioi (0 : ℝ), (1 / y ^ 2 : ℝ) • (φ y • physicalKOperator M hM a y) := by
  have hi := integrable_kAverageIntegrand (operatorCoordinate M) ha hφ hb hcut
  have hh := (complexCFCRealMap M hM).integral_comp_comm hi
  change (∫ y in Ioi (0 : ℝ), complexCFCRealMap M hM (kAverageIntegrand (operatorCoordinate M) a φ y)) =
    complexCFCRealMap M hM (averagedKProfile (operatorCoordinate M) a φ) at hh
  rw [complexCFCRealMap_apply M hM (averagedKProfile (operatorCoordinate M) a φ)] at hh
  rw [← hh]
  apply setIntegral_congr_fun measurableSet_Ioi
  intro y _
  dsimp only
  rw [kAverageIntegrand, map_smul, complexCFCRealMap_complexify_smul]
  rfl

theorem averagedKProfile_vector_integral (M : H →L[ℂ] H) (hM : IsSelfAdjoint M)
    {a : ℝ} (ha : 0 < a) {φ : ℝ → ℂ} (hφ : Continuous φ) {b B : ℝ} (hb : 0 < b)
    (hcut : ∀ y, φ y ≠ 0 → b ≤ y ∧ y ≤ B) (ρ : H) :
    complexContinuousCalculus M hM (averagedKProfile (operatorCoordinate M) a φ) ρ =
      ∫ y in Ioi (0 : ℝ), (1 / y ^ 2 : ℝ) • (φ y • physicalKOperator M hM a y ρ) := by
  have hi := (complexCFCRealMap M hM).integrable_comp
    (integrable_kAverageIntegrand (operatorCoordinate M) ha hφ hb hcut)
  have he : (fun y => complexCFCRealMap M hM (kAverageIntegrand (operatorCoordinate M) a φ y)) =
      (fun y => (1 / y ^ 2 : ℝ) • (φ y • physicalKOperator M hM a y)) := by
    funext y
    rw [kAverageIntegrand, map_smul, complexCFCRealMap_complexify_smul]
    rfl
  rw [he] at hi
  rw [complexCFC_averagedKProfile M hM ha hφ hb hcut, ContinuousLinearMap.integral_apply hi ρ]
  rfl

end Operators

theorem band_project_poincare_eq_K_calculus {N : ℕ} (hN : 0 < N) (T : ℝ) (n : ℤ) (hn : n ≠ 0)
    {φ : ℝ → ℂ} (hφ : Continuous φ) {b B : ℝ} (hb : 0 < b)
    (hcut : ∀ y, φ y ≠ 0 → b ≤ y ∧ y ≤ B) :
    surfaceSpectralProjection hN (Icc 0 T) measurableSet_Icc (poincareL2 hN n hφ hb hcut) =
      complexContinuousCalculus (bandLaplacian hN T) (bandLaplacian_isSelfAdjoint hN T)
        (averagedKProfile (operatorCoordinate (bandLaplacian hN T)) (bandFourierFrequency n) φ)
        (bandRadialCoefficient hN T n hn) := by
  rw [SpectralProbe.band_project_poincare_eq_radial_integral,
    averagedKProfile_vector_integral _ _ (bandFourierFrequency_pos hn) hφ hb hcut]
  apply setIntegral_congr_fun measurableSet_Ioi
  intro y hy
  rw [SpectralProbe.weightedBandRadial, (bandRadialVector_K_factorization hN T n hn hy).1]
  rfl

end Erdos287.KuznetsovRadial
end
end

-- Source: Erdos287/BesselConnection/ProbePhysical.lean (github.com/Galuisss/erdos-287-lean) ; modified
section
namespace Erdos287.SpectralProbe

noncomputable section

open MeasureTheory Set Filter BesselConnection BesselTransform
open scoped Topology

def highChirpedProbe (tstar s : ℝ) : ℂ :=
  (probeR (1000 * s) : ℂ) * ((1000 * s : ℝ) : ℂ) ^ ((tstar : ℂ) * Complex.I)

theorem highChirpedProbe_eq (tstar : ℝ) :
    highChirpedProbe tstar = chirpedProbe tstar (1 / 1000) := by
  funext s
  have he : s / (1 / 1000 : ℝ) = 1000 * s := by ring
  by_cases hs : 0 < s
  · have hz : ((1000 * s : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by positivity)
    simp only [highChirpedProbe, chirpedProbe, scaledProbe, probe, he, multiplicativePhase]
    congr 1
    rw [Complex.cpow_def_of_ne_zero hz, ← Complex.ofReal_log (by positivity : (0 : ℝ) ≤ 1000 * s)]
    congr 1
    ring
  · have hz : probeR (1000 * s) = 0 := by
      by_contra hn
      have h := (probeR_support hn).1
      nlinarith
    simp only [highChirpedProbe, chirpedProbe, scaledProbe, probe, he, hz,
      Complex.ofReal_zero, zero_mul]

def highPhysicalAverage (t tstar : ℝ) : ℂ :=
  ∫ s in Ioi (0 : ℝ), highChirpedProbe tstar s * K ((t : ℂ) * Complex.I) (2 * Real.pi * s) / (s : ℂ)

theorem highPhysicalAverage_eq (t tstar : ℝ) :
    highPhysicalAverage t tstar = highFrequencyAverage t tstar := by
  let F : ℝ → ℂ := fun s =>
    highChirpedProbe tstar s * K ((t : ℂ) * Complex.I) (2 * Real.pi * s) / (s : ℂ)
  let G : ℝ → ℂ := fun y =>
    (probeR y : ℂ) * (y : ℂ) ^ ((tstar : ℂ) * Complex.I) *
      K ((t : ℂ) * Complex.I) (2 * Real.pi / 1000 * y) / (y : ℂ)
  have hs := integral_comp_mul_left_Ioi' F 0 (by norm_num : (0 : ℝ) < 1 / 1000)
  simp only [mul_zero] at hs
  change (1 / 1000 : ℝ) • (∫ y in Ioi (0 : ℝ), F (1 / 1000 * y)) = highPhysicalAverage t tstar at hs
  have hscale : highPhysicalAverage t tstar = ∫ y in Ioi (0 : ℝ), G y := by
    rw [← hs, ← integral_smul]
    apply setIntegral_congr_fun measurableSet_Ioi
    intro y hy
    have hy0 : (y : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt hy)
    have he : (1000 : ℝ) * (1 / 1000 * y) = y := by ring
    have ha : 2 * Real.pi * (1 / 1000 * y) = 2 * Real.pi / 1000 * y := by ring
    simp only [F, G, highChirpedProbe, he, ha, Algebra.smul_def]
    change ((1 / 1000 : ℝ) : ℂ) * _ = _
    push_cast
    field_simp
  rw [hscale, ← integral_comp_exp]
  have hwhole : (∫ v : ℝ, Real.exp v • G (Real.exp v)) =
      ∫ v : ℝ, (logProbe v : ℂ) * logPhase tstar v *
        K ((t : ℂ) * Complex.I) (highArgument v) := by
    apply integral_congr_ae
    apply Eventually.of_forall
    intro v
    simp only [G, Algebra.smul_def, cpow_exp_imag, logProbe, highArgument]
    change (Real.exp v : ℂ) * _ = _
    field_simp
  rw [hwhole]
  change _ = ∫ v in Icc (0 : ℝ) (Real.log 2), (logProbe v : ℂ) * logPhase tstar v *
    K ((t : ℂ) * Complex.I) (highArgument v)
  rw [← setIntegral_univ]
  apply setIntegral_eq_of_subset_of_forall_sdiff_eq_zero MeasurableSet.univ (subset_univ _)
  intro v hv
  have hz : logProbe v = 0 := by
    by_contra h
    apply hv.2
    apply logRaw_support
    intro hr
    apply h
    change logRaw v / mass = 0
    rw [hr, zero_div]
  rw [hz, Complex.ofReal_zero, zero_mul, zero_mul]

theorem highPhysicalAverage_lower {t tstar : ℝ} (ht : 10 ≤ t) (hmatch : |tstar - t| ≤ 1 / 2) :
    (3 / 10 : ℝ) * ‖Complex.Gamma ((t : ℂ) * Complex.I)‖ ≤ ‖highPhysicalAverage t tstar‖ := by
  rw [highPhysicalAverage_eq]
  exact highFrequencyAverage_lower ht hmatch

end
end Erdos287.SpectralProbe
end

-- Source: Erdos287/BesselConnection/ImaginaryGamma.lean (github.com/Galuisss/erdos-287-lean) ; modified
section
namespace Erdos287.BesselConnection

noncomputable section

open BesselTransform

theorem norm_Gamma_imag_sq {t : ℝ} (ht : t ≠ 0) :
    ‖Complex.Gamma ((t : ℂ) * Complex.I)‖ ^ 2 =
      Real.pi / (t * Real.sinh (Real.pi * t)) := by
  have hν : (t : ℂ) * Complex.I ≠ 0 := mul_ne_zero (Complex.ofReal_ne_zero.mpr ht) Complex.I_ne_zero
  have hs : Real.sinh (Real.pi * t) ≠ 0 :=
    mt Real.sinh_eq_zero.mp (mul_ne_zero Real.pi_ne_zero ht)
  have hn : ‖Complex.Gamma (1 + (t : ℂ) * Complex.I)‖ ^ 2 =
      t ^ 2 * ‖Complex.Gamma ((t : ℂ) * Complex.I)‖ ^ 2 := by
    rw [add_comm 1, Complex.Gamma_add_one _ hν, norm_mul, norm_mul, Complex.norm_I,
      mul_one, Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs]
  have h := norm_Gamma_one_add_imag_sq ht
  rw [hn] at h
  have he := (eq_div_iff hs).mp h
  apply (eq_div_iff (mul_ne_zero ht hs)).mpr
  apply mul_left_cancel₀ ht
  linear_combination he

theorem inv_one_add_le_cosh_mul_norm_Gamma_imag_sq {t : ℝ} (ht : 0 < t) :
    1 / (1 + t) ≤ Real.cosh (Real.pi * t) * ‖Complex.Gamma ((t : ℂ) * Complex.I)‖ ^ 2 := by
  rw [norm_Gamma_imag_sq ht.ne', ← mul_div_assoc]
  have hs : 0 < Real.sinh (Real.pi * t) := Real.sinh_pos_iff.mpr (by positivity)
  have hc : Real.sinh (Real.pi * t) ≤ Real.cosh (Real.pi * t) := by
    have h := Real.exp_pos (-(Real.pi * t))
    rw [← Real.cosh_sub_sinh] at h
    linarith
  have hp : (1 : ℝ) ≤ Real.pi := by linarith [Real.pi_gt_three]
  have ht' : t ≤ Real.pi * (1 + t) := by nlinarith
  apply (div_le_div_iff₀ (by positivity : 0 < 1 + t) (mul_pos ht hs)).mpr
  have h1 := mul_le_mul_of_nonneg_left hc ht.le
  have h2 := mul_le_mul_of_nonneg_right ht' (Real.cosh_pos (Real.pi * t)).le
  nlinarith

end
end Erdos287.BesselConnection

namespace Erdos287.SpectralProbe

noncomputable section

theorem highPhysicalAverage_weighted_sq_lower {t tstar : ℝ} (ht : 10 ≤ t)
    (hmatch : |tstar - t| ≤ 1 / 2) :
    (9 / 100 : ℝ) / (1 + t) ≤ Real.cosh (Real.pi * t) * ‖highPhysicalAverage t tstar‖ ^ 2 := by
  have h := highPhysicalAverage_lower ht hmatch
  have hsq := pow_le_pow_left₀ (by positivity : 0 ≤ (3 / 10 : ℝ) *
    ‖Complex.Gamma ((t : ℂ) * Complex.I)‖) h 2
  have hΓ := BesselConnection.inv_one_add_le_cosh_mul_norm_Gamma_imag_sq
    (by linarith : 0 < t)
  have h1 := mul_le_mul_of_nonneg_left hsq (Real.cosh_pos (Real.pi * t)).le
  have h2 := mul_le_mul_of_nonneg_left hΓ (by norm_num : (0 : ℝ) ≤ 9 / 100)
  calc
    _ = (9 / 100 : ℝ) * (1 / (1 + t)) := by ring
    _ ≤ (9 / 100 : ℝ) * (Real.cosh (Real.pi * t) * ‖Complex.Gamma ((t : ℂ) * Complex.I)‖ ^ 2) := h2
    _ = Real.cosh (Real.pi * t) * ((3 / 10 : ℝ) * ‖Complex.Gamma ((t : ℂ) * Complex.I)‖) ^ 2 := by ring
    _ ≤ _ := h1

end
end Erdos287.SpectralProbe
end

-- Source: Erdos287/SpectralProbe/HighFrequency.lean (github.com/Galuisss/erdos-287-lean) ; modified
section
namespace Erdos287.SpectralProbe

noncomputable section

open MeasureTheory Set MaassPoincare
open scoped ComplexConjugate

lemma complexProbeAverage_eq_highPhysicalAverage (t τ : ℝ) :
    complexProbeAverage (chirpedProbe τ (1 / 1000)) (fun s => BesselTransform.kCosine t (2 * Real.pi * s)) =
      highPhysicalAverage t τ := by
  unfold complexProbeAverage highPhysicalAverage
  rw [highChirpedProbe_eq]
  apply setIntegral_congr_fun measurableSet_Ioi
  intro s _
  dsimp only
  rw [BesselTransform.K_imag_eq_kCosine]
  simp only [Complex.real_smul, Complex.ofReal_div, Complex.ofReal_one]
  ring

end

end Erdos287.SpectralProbe
end

-- Source: Erdos287/SpectralProbe/ContinuousHigh.lean (github.com/Galuisss/erdos-287-lean) ; modified
section
namespace Erdos287.SpectralProbe

noncomputable section

open MeasureTheory Set Filter BesselConnection BesselTransform SpectralResolution
open scoped Topology

lemma realK_antitone_argument (r : ℝ) {x y : ℝ} (hx : 0 < x) (hxy : x ≤ y) :
    SpectralKernel.K r y ≤ SpectralKernel.K r x := by
  exact integral_mono (SpectralKernel.integrable_integrand r (hx.trans_le hxy))
    (SpectralKernel.integrable_integrand r hx) (fun v => SpectralKernel.integrand_antitone_argument r v hxy)

lemma highFrequencyAverage_continuous (τ : ℝ) : Continuous (fun t => highFrequencyAverage t τ) := by
  apply continuous_iff_continuousAt.mpr
  intro t
  unfold highFrequencyAverage
  let a : ℝ := 2 * Real.pi / 1000
  have ha : 0 < a := by dsimp only [a]; positivity
  apply continuousAt_of_dominated
    (bound := fun v => logProbe v * SpectralKernel.K 0 a)
  · exact Eventually.of_forall (fun t => (integrable_highFrequencyAverage t τ).aestronglyMeasurable)
  · apply Eventually.of_forall
    intro s
    filter_upwards [ae_restrict_mem measurableSet_Icc] with v hv
    rw [norm_mul, norm_mul, norm_logPhase, mul_one, Complex.norm_of_nonneg (logProbe_nonneg v)]
    have hvarg : a ≤ highArgument v := by
      have hvexp : 1 ≤ Real.exp v := Real.one_le_exp hv.1
      change a ≤ a * Real.exp v
      simpa only [mul_one] using mul_le_mul_of_nonneg_left hvexp ha.le
    have hh := norm_K_le_realK ((s : ℂ) * Complex.I) (highArgument_pos v)
    simp only [Complex.mul_re, Complex.ofReal_re, Complex.I_re, Complex.ofReal_im, Complex.I_im,
      mul_zero, zero_mul, sub_zero] at hh
    exact mul_le_mul_of_nonneg_left (hh.trans (realK_antitone_argument 0 ha hvarg)) (logProbe_nonneg v)
  · exact (continuous_logProbe.mul_const _).continuousOn.integrableOn_compact isCompact_Icc
  · filter_upwards [] with v
    have hK : ContinuousAt (fun s : ℝ => K ((s : ℂ) * Complex.I) (highArgument v)) t :=
      (hasDerivAt_K_order ((t : ℂ) * Complex.I) (highArgument_pos v)).continuousAt.comp
        (f := fun s : ℝ => (s : ℂ) * Complex.I)
        (Complex.continuous_ofReal.mul_const Complex.I).continuousAt
    exact continuousAt_const.mul hK

lemma highPhysicalAverage_continuous (τ : ℝ) : Continuous (fun t => highPhysicalAverage t τ) := by
  simpa only [highPhysicalAverage_eq] using highFrequencyAverage_continuous τ

lemma highPhysicalAverage_weight_lower {t τ : ℝ} (ht : 10 ≤ t) (_hτ : 0 ≤ τ)
    (hmatch : |τ - t| ≤ 1 / 2) :
    1 / Real.cosh (Real.pi * t) ≤ (25 * (1 + τ)) * ‖highPhysicalAverage t τ‖ ^ 2 := by
  have hA := highPhysicalAverage_weighted_sq_lower ht hmatch
  have hbase := (div_le_iff₀ (by linarith : 0 < 1 + t)).mp hA
  have hconst : (100 / 9 : ℝ) * (1 + t) ≤ 25 * (1 + τ) := by
    have hh := (abs_le.mp hmatch).1
    linarith
  apply (div_le_iff₀ (Real.cosh_pos _)).mpr
  have hh := mul_le_mul_of_nonneg_right hconst
    (mul_nonneg (Real.cosh_pos (Real.pi * t)).le (sq_nonneg ‖highPhysicalAverage t τ‖))
  nlinarith

section Spectrum

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

def regularSpectralWeight (R : H →L[ℂ] H) : BoundedBorelFunction (spectrum ℝ R) where
  toFun t := 1 / Real.cosh (Real.pi * Real.sqrt (t.val - 1 / 4))
  measurable := by fun_prop
  bound := 1
  norm_le t := by
    rw [Real.norm_eq_abs, abs_of_pos (by positivity)]
    exact (div_le_one (Real.cosh_pos _)).mpr (Real.one_le_cosh _)

def highAverageProfile (R : H →L[ℂ] H) (τ : ℝ) : C(spectrum ℝ R, ℂ) :=
  ⟨fun t => highPhysicalAverage (Real.sqrt (t.val - 1 / 4)) τ,
    (highPhysicalAverage_continuous τ).comp (Real.continuous_sqrt.comp (continuous_subtype_val.sub continuous_const))⟩

theorem continuous_high_spectral_bound (R : H →L[ℂ] H) (hR : IsSelfAdjoint R) (u : H)
    {τ : ℝ} (hτ : 0 ≤ τ)
    (hrange : ∀ᵐ r ∂scalarMeasure R hR u,
      10 ≤ Real.sqrt (r.val - 1 / 4) ∧ |τ - Real.sqrt (r.val - 1 / 4)| ≤ 1 / 2) :
    (∫ r, regularSpectralWeight R r ∂scalarMeasure R hR u) ≤
      (25 * (1 + τ)) * ‖complexContinuousCalculus R hR (highAverageProfile R τ) u‖ ^ 2 := by
  rw [← spectrumComplexBorelCalculus_continuous]
  apply spectrumComplexBorelCalculus_weighted_bound
  filter_upwards [hrange] with r hr
  exact highPhysicalAverage_weight_lower hr.1 hτ hr.2

end Spectrum

end

end Erdos287.SpectralProbe
end

-- Source: Erdos287/SpectralProbe/ContinuousLow.lean (github.com/Galuisss/erdos-287-lean) ; modified
section
namespace Erdos287.SpectralProbe

noncomputable section

open MeasureTheory Set Filter BesselConnection BesselTransform SpectralResolution
open scoped Topology

lemma regularAverage_continuous {u : ℝ} (hu : 0 < u) : Continuous (fun t => regularAverage t u) := by
  apply continuous_iff_continuousAt.mpr
  intro t
  unfold regularAverage
  let a : ℝ := 2 * Real.pi * u
  have ha : 0 < a := by dsimp only [a]; positivity
  apply continuousAt_of_dominated
    (bound := fun s => probeR (s / u) * SpectralKernel.K 0 a / s)
  · exact Eventually.of_forall (fun t => (integrable_regularAverage t hu).aestronglyMeasurable)
  · apply Eventually.of_forall
    intro v
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
    have hs0 : 0 < s := hs
    by_cases hz : probeR (s / u) = 0
    · simp only [hz, zero_mul, zero_div, norm_zero, le_refl]
    · have hcut := probeR_scaled_support hu hz
      have hx : 0 < 2 * Real.pi * s := by positivity
      have hkn : ‖kCosine v (2 * Real.pi * s)‖ ≤ SpectralKernel.K 0 (2 * Real.pi * s) := by
        have hh := norm_K_le_realK ((v : ℂ) * Complex.I) hx
        simpa only [K_imag_eq_kCosine, Complex.norm_real, Complex.mul_re, Complex.ofReal_re,
          Complex.I_re, Complex.ofReal_im, Complex.I_im, mul_zero, zero_mul, sub_zero] using hh
      have hxy : a ≤ 2 * Real.pi * s := mul_le_mul_of_nonneg_left hcut.1 (by positivity)
      have heq : probeR (s / u) * kCosine v (2 * Real.pi * s) / s =
          (probeR (s / u) / s) * kCosine v (2 * Real.pi * s) := by ring
      rw [heq, norm_mul, Real.norm_of_nonneg (div_nonneg (probeR_nonneg (s / u)) hs0.le)]
      have hh := mul_le_mul_of_nonneg_left (hkn.trans (realK_antitone_argument 0 ha hxy))
        (div_nonneg (probeR_nonneg (s / u)) hs0.le)
      convert hh using 1; ring
  · exact integrable_probe_times hu continuousOn_const
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
    have hs0 : 0 < s := hs
    have hx : 0 < 2 * Real.pi * s := by positivity
    have hK : ContinuousAt (fun v : ℝ => K ((v : ℂ) * Complex.I) (2 * Real.pi * s)) t :=
      (hasDerivAt_K_order ((t : ℂ) * Complex.I) hx).continuousAt.comp
        (f := fun v : ℝ => (v : ℂ) * Complex.I)
        (Complex.continuous_ofReal.mul_const Complex.I).continuousAt
    have hc : ContinuousAt (fun v : ℝ => kCosine v (2 * Real.pi * s)) t := by
      have hh := Complex.continuous_re.continuousAt.comp hK
      change ContinuousAt (fun v : ℝ => (K ((v : ℂ) * Complex.I) (2 * Real.pi * s)).re) t at hh
      have he : (fun v : ℝ => (K ((v : ℂ) * Complex.I) (2 * Real.pi * s)).re) =
          fun v : ℝ => kCosine v (2 * Real.pi * s) := by
        funext v
        rw [K_imag_eq_kCosine, Complex.ofReal_re]
      rwa [he] at hh
    exact (continuousAt_const.mul hc).div_const s

lemma regularAverage_weight_lower {t : ℝ} (ht : |t| ≤ 10) :
    1 / Real.cosh (Real.pi * t) ≤ Real.exp 260000 * ‖(regularAverage t 10000 : ℂ)‖ ^ 2 := by
  have hA := regularAverage_smallFrequency_lower ht
  have hA0 : 0 ≤ regularAverage t 10000 := (Real.exp_pos _).le.trans hA
  have hsq := pow_le_pow_left₀ (Real.exp_pos (-130000)).le hA 2
  have he : Real.exp 260000 * Real.exp (-130000) ^ 2 = 1 := by
    rw [sq, ← mul_assoc, ← Real.exp_add, ← Real.exp_add]
    norm_num
  have hh := mul_le_mul_of_nonneg_left hsq (Real.exp_pos 260000).le
  rw [he] at hh
  have hw : 1 / Real.cosh (Real.pi * t) ≤ 1 :=
    (div_le_one (Real.cosh_pos _)).mpr (Real.one_le_cosh _)
  rw [Complex.norm_real, Real.norm_of_nonneg hA0]
  exact hw.trans hh

section Spectrum

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

def lowAverageProfile (R : H →L[ℂ] H) : C(spectrum ℝ R, ℂ) :=
  ⟨fun t => (regularAverage (Real.sqrt (t.val - 1 / 4)) 10000 : ℂ),
    Complex.continuous_ofReal.comp ((regularAverage_continuous (by norm_num : (0 : ℝ) < 10000)).comp
      (Real.continuous_sqrt.comp (continuous_subtype_val.sub continuous_const)))⟩

theorem continuous_low_spectral_bound (R : H →L[ℂ] H) (hR : IsSelfAdjoint R) (u : H)
    (hrange : ∀ᵐ r ∂scalarMeasure R hR u, Real.sqrt (r.val - 1 / 4) ≤ 10) :
    (∫ r, regularSpectralWeight R r ∂scalarMeasure R hR u) ≤
      Real.exp 260000 * ‖complexContinuousCalculus R hR (lowAverageProfile R) u‖ ^ 2 := by
  rw [← spectrumComplexBorelCalculus_continuous]
  apply spectrumComplexBorelCalculus_weighted_bound
  filter_upwards [hrange] with r hr
  exact regularAverage_weight_lower (by rwa [abs_of_nonneg (Real.sqrt_nonneg _)])

end Spectrum

end

end Erdos287.SpectralProbe
end

-- Source: Erdos287/KuznetsovRadial/ScaledAverage.lean (github.com/Galuisss/erdos-287-lean) ; modified
section
noncomputable section

open MeasureTheory Set Filter
open scoped Topology ComplexConjugate

namespace Erdos287.KuznetsovRadial

open SpectralResolution SpectralProbe MaassPoincare PoincareBound

variable {KSpace : Type*} [TopologicalSpace KSpace] [CompactSpace KSpace]

def nAtiveProbeProfile (p : C(KSpace, ℝ)) (g : ℝ → ℂ) : C(KSpace, ℂ) :=
  averagedKProfile p (2 * Real.pi) (sqrtProfile g 1)

lemma averagedKProfile_sqrtProfile_apply (p : C(KSpace, ℝ)) {c : ℝ} (hc : 0 < c)
    {g : ℝ → ℂ} (hg : Continuous g) {l U : ℝ} (hl : 0 < l)
    (hcut : ∀ s, g s ≠ 0 → l ≤ s ∧ s ≤ U) (r : KSpace) :
    averagedKProfile p (2 * Real.pi * c) (sqrtProfile g c) r =
      complexProbeAverage g (fun s => (BesselTransform.K (spectralOrder (p r)) (2 * Real.pi * s)).re) := by
  let k : ℝ → ℝ := fun s => (BesselTransform.K (spectralOrder (p r)) (2 * Real.pi * s)).re
  rw [averagedKProfile_apply p (by positivity) (sqrtProfile_continuous hg c) (div_pos hl hc)
    (fun _ hy => sqrtProfile_heightSupport hc hcut hy) r]
  calc
    _ = ∫ y in Ioi (0 : ℝ), (1 / y ^ 2 : ℝ) • (sqrtProfile g c y *
        conj ((Real.sqrt y : ℂ) * 1 * (k (c * y) : ℂ))) := by
      apply setIntegral_congr_fun measurableSet_Ioi
      intro y _
      dsimp only
      rw [show (2 * Real.pi * c) * y = 2 * Real.pi * (c * y) by ring]
      simp only [k, Complex.ofReal_mul, map_mul, Complex.conj_ofReal, mul_one]
    _ = complexProbeAverage g k := by
      simpa only [map_one, one_mul] using complex_logProbe_pairing_of_ae
        (fun y => (Real.sqrt y : ℂ) * 1 * (k (c * y) : ℂ)) g k 1 hc EventuallyEq.rfl

lemma nAtiveProbeProfile_apply (p : C(KSpace, ℝ)) {g : ℝ → ℂ} (hg : Continuous g)
    {l U : ℝ} (hl : 0 < l) (hcut : ∀ s, g s ≠ 0 → l ≤ s ∧ s ≤ U) (r : KSpace) :
    nAtiveProbeProfile p g r =
      complexProbeAverage g (fun s => (BesselTransform.K (spectralOrder (p r)) (2 * Real.pi * s)).re) := by
  simpa only [nAtiveProbeProfile, mul_one] using
    averagedKProfile_sqrtProfile_apply p (by norm_num : (0 : ℝ) < 1) hg hl hcut r

theorem averagedKProfile_sqrtProfile (p : C(KSpace, ℝ)) {c : ℝ} (hc : 0 < c)
    {g : ℝ → ℂ} (hg : Continuous g) {l U : ℝ} (hl : 0 < l)
    (hcut : ∀ s, g s ≠ 0 → l ≤ s ∧ s ≤ U) :
    averagedKProfile p (2 * Real.pi * c) (sqrtProfile g c) = nAtiveProbeProfile p g := by
  ext r
  rw [averagedKProfile_sqrtProfile_apply p hc hg hl hcut,
    nAtiveProbeProfile_apply p hg hl hcut]

lemma nAtiveProbeProfile_regular_apply (p : C(KSpace, ℝ)) {g : ℝ → ℂ} (hg : Continuous g)
    {l U : ℝ} (hl : 0 < l) (hcut : ∀ s, g s ≠ 0 → l ≤ s ∧ s ≤ U)
    {r : KSpace} (hr : 1 / 4 ≤ p r) :
    nAtiveProbeProfile p g r = complexProbeAverage g
      (fun s => BesselTransform.kCosine (Real.sqrt (p r - 1 / 4)) (2 * Real.pi * s)) := by
  rw [nAtiveProbeProfile_apply p hg hl hcut]
  simp only [spectralOrder_of_ge hr, BesselTransform.K_imag_eq_kCosine, Complex.ofReal_re]

theorem band_project_scaledPoincare_eq_nAtive_calculus {N : ℕ} (hN : 0 < N) (T : ℝ)
    (n : ℤ) (hn : n ≠ 0) {g : ℝ → ℂ} (hg : Continuous g) {l U : ℝ} (hl : 0 < l)
    (hgcut : ∀ s, g s ≠ 0 → l ≤ s ∧ s ≤ U) {b B : ℝ} (hb : 0 < b)
    (hcut : ∀ y, sqrtProfile g (n.natAbs : ℝ) y ≠ 0 → b ≤ y ∧ y ≤ B) :
    surfaceSpectralProjection hN (Icc 0 T) measurableSet_Icc
      (poincareL2 hN n (sqrtProfile_continuous hg _) hb hcut) =
      complexContinuousCalculus (bandLaplacian hN T) (bandLaplacian_isSelfAdjoint hN T)
        (nAtiveProbeProfile (operatorCoordinate (bandLaplacian hN T)) g)
        (bandRadialCoefficient hN T n hn) := by
  rw [band_project_poincare_eq_K_calculus hN T n hn (sqrtProfile_continuous hg _) hb hcut]
  have hprofile := averagedKProfile_sqrtProfile (operatorCoordinate (bandLaplacian hN T))
    (show (0 : ℝ) < n.natAbs by exact_mod_cast Int.natAbs_pos.mpr hn) hg hl hgcut
  exact congrArg (fun f : C(spectrum ℝ (bandLaplacian hN T), ℂ) =>
    complexContinuousCalculus (bandLaplacian hN T) (bandLaplacian_isSelfAdjoint hN T) f
      (bandRadialCoefficient hN T n hn)) hprofile

lemma complexProbeAverage_scaledProbe (t u : ℝ) :
    complexProbeAverage (scaledProbe u) (fun s => BesselTransform.kCosine t (2 * Real.pi * s)) =
      (regularAverage t u : ℂ) := by
  unfold complexProbeAverage regularAverage scaledProbe probe
  rw [← integral_complex_ofReal]
  apply setIntegral_congr_fun measurableSet_Ioi
  intro s _
  simp only [Complex.real_smul, Complex.ofReal_div, Complex.ofReal_one, Complex.ofReal_mul]
  ring

lemma nAtiveProbeProfile_low_regular (p : C(KSpace, ℝ)) {r : KSpace} (hr : 1 / 4 ≤ p r) :
    nAtiveProbeProfile p (scaledProbe 10000) r = (regularAverage (Real.sqrt (p r - 1 / 4)) 10000 : ℂ) := by
  rw [nAtiveProbeProfile_regular_apply p (scaledProbe_continuous 10000)
    (by norm_num : (0 : ℝ) < 10000)
    (fun s hs => scaledProbe_support (by norm_num : (0 : ℝ) < 10000) hs) hr,
    complexProbeAverage_scaledProbe]

lemma nAtiveProbeProfile_high_regular (p : C(KSpace, ℝ)) (τ : ℝ)
    {r : KSpace} (hr : 1 / 4 ≤ p r) :
    nAtiveProbeProfile p (chirpedProbe τ (1 / 1000)) r =
      highPhysicalAverage (Real.sqrt (p r - 1 / 4)) τ := by
  rw [nAtiveProbeProfile_regular_apply p (chirpedProbe_continuous τ (by norm_num))
    (by norm_num : (0 : ℝ) < 1 / 1000)
    (fun s hs => chirpedProbe_support τ (by norm_num : (0 : ℝ) < 1 / 1000) hs) hr,
    complexProbeAverage_eq_highPhysicalAverage]

end Erdos287.KuznetsovRadial
end
end

-- Source: Erdos287/SpectralProbe/BandCoefficient.lean (github.com/Galuisss/erdos-287-lean) ; modified
section
namespace Erdos287.SpectralProbe

noncomputable section

open MeasureTheory Set MaassPoincare KuznetsovRadial PoincareBound SpectralResolution

def bandCoefficientVector {N : ℕ} (hN : 0 < N) (T : ℝ) (I : Finset ℤ) (a : ℤ → ℂ)
    (hn0 : ∀ n ∈ I, n ≠ 0) : Lp ℂ 2 (quotientArea N) :=
  ∑ n : I, a n • bandRadialCoefficient hN T n (hn0 n n.property)

lemma bandCoefficientVector_projection {N : ℕ} (hN : 0 < N) (T : ℝ) (I : Finset ℤ) (a : ℤ → ℂ)
    (hn0 : ∀ n ∈ I, n ≠ 0) :
    surfaceSpectralProjection hN (Icc 0 T) measurableSet_Icc (bandCoefficientVector hN T I a hn0) =
      bandCoefficientVector hN T I a hn0 := by
  simp only [bandCoefficientVector, map_sum, map_smul, bandRadialCoefficient_projection]

theorem band_project_scaledCombination_eq_nAtive_calculus {N : ℕ} (hN : 0 < N) (T : ℝ)
    (I : Finset ℤ) (a : ℤ → ℂ) (g : ℝ → ℂ) (hg : Continuous g) {P l U : ℝ}
    (hP : 0 < P) (hl : 0 < l) (hcut : ∀ s, g s ≠ 0 → l ≤ s ∧ s ≤ U)
    (hn0 : ∀ n ∈ I, n ≠ 0) (hnP : ∀ n ∈ I, (n.natAbs : ℝ) ≤ 2 * P) :
    surfaceSpectralProjection hN (Icc 0 T) measurableSet_Icc
      (scaledCombinationL2 hN I a g hg hl hP hcut hn0 hnP) =
        complexContinuousCalculus (bandLaplacian hN T) (bandLaplacian_isSelfAdjoint hN T)
          (nAtiveProbeProfile (operatorCoordinate (bandLaplacian hN T)) g)
          (bandCoefficientVector hN T I a hn0) := by
  have hcont : ∀ n ∈ I, Continuous (scaledProfile g n) := fun n _ => sqrtProfile_continuous hg _
  have hheight := scaledProfile_heightSupport I hl hP hcut hn0 hnP
  have hb : 0 < l / (2 * P) := div_pos hl (mul_pos (by norm_num) hP)
  have heq := combinationL2_eq_sum hN I a (scaledProfile g) hcont hb hheight
  change scaledCombinationL2 hN I a g hg hl hP hcut hn0 hnP = _ at heq
  rw [heq, map_sum]
  simp_rw [map_smul]
  unfold bandCoefficientVector
  rw [map_sum]
  simp_rw [map_smul]
  apply Finset.sum_congr rfl
  intro n hn
  congr 1
  exact band_project_scaledPoincare_eq_nAtive_calculus hN T n (hn0 n n.property) hg hl hcut hb
    (hheight n n.property)

end

end Erdos287.SpectralProbe
end

-- Source: Erdos287/SpectralProbe/LogTestProfile.lean (github.com/Galuisss/erdos-287-lean) ; modified
section
namespace Erdos287.SpectralProbe

noncomputable section

open MeasureTheory Set Filter BesselTransform
open scoped Topology

lemma logTest_physical_support {Y : ℝ} (g : LogTest Y) (hY : 0 < Y) {x : ℝ}
    (hx : g.physical x ≠ 0) : Real.exp (-10) / Y ≤ x ∧ x ≤ Real.exp 10 / Y ∧ x ≤ 1 / 100 := by
  have hx0 : 0 < x := by
    by_contra hn
    exact hx (by simp only [LogTest.physical, hn, ↓reduceIte])
  have hn : g.profile (Real.log x) ≠ 0 := by simpa only [LogTest.physical, hx0, ↓reduceIte] using hx
  have hh := g.window (Real.log x) hn
  rw [Real.exp_log hx0] at hh
  exact ⟨(div_le_iff₀ hY).mpr (by linarith [hh.1]), (le_div_iff₀ hY).mpr (by linarith [hh.2.1]), hh.2.2⟩

lemma logTest_physical_continuous {Y : ℝ} (g : LogTest Y) (hY : 0 < Y) : Continuous g.physical := by
  apply continuous_iff_continuousAt.mpr
  intro x
  by_cases hx : 0 < x
  · have he : g.physical =ᶠ[𝓝 x] fun t => g.profile (Real.log t) := by
      filter_upwards [isOpen_Ioi.mem_nhds (Set.mem_Ioi.mpr hx)] with t ht
      exact ite_eq_left ht
    exact ((g.smooth.continuous.continuousAt).comp (Real.continuousAt_log hx.ne')).congr_of_eventuallyEq he
  · have hl : 0 < Real.exp (-10) / Y := div_pos (Real.exp_pos _) hY
    have hxl : x < Real.exp (-10) / Y := lt_of_le_of_lt (not_lt.mp hx) hl
    have he : g.physical =ᶠ[𝓝 x] 0 := by
      filter_upwards [isOpen_Iio.mem_nhds hxl] with t ht
      by_contra hn
      exact not_le_of_gt ht (logTest_physical_support g hY hn).1
    exact continuousAt_const.congr_of_eventuallyEq he

def diNativeTest {Y : ℝ} (g : LogTest Y) (s : ℝ) : ℂ := g.physical (2 * Real.pi * s)

lemma diNativeTest_continuous {Y : ℝ} (g : LogTest Y) (hY : 0 < Y) : Continuous (diNativeTest g) :=
  (logTest_physical_continuous g hY).comp (continuous_const.mul continuous_id)

lemma diNativeTest_support {Y : ℝ} (g : LogTest Y) (hY : 0 < Y) {s : ℝ} (hs : diNativeTest g s ≠ 0) :
    (Real.exp (-10) / Y) / (2 * Real.pi) ≤ s ∧ s ≤ (Real.exp 10 / Y) / (2 * Real.pi) := by
  have hh := logTest_physical_support g hY hs
  have hp : 0 < 2 * Real.pi := by positivity
  exact ⟨(div_le_iff₀ hp).mpr (by linarith [hh.1]), (le_div_iff₀ hp).mpr (by linarith [hh.2.1])⟩

end

end Erdos287.SpectralProbe
end

-- Source: Erdos287/SpectralProbe/ProjectionBounds.lean (github.com/Galuisss/erdos-287-lean) ; modified
section
namespace Erdos287.SpectralProbe

noncomputable section

open MeasureTheory Set MaassPoincare SpectralResolution
open scoped ComplexConjugate

lemma surfaceSpectralProjection_norm_le {N : ℕ} (hN : 0 < N) (B : Set ℝ)
    (hB : MeasurableSet B) (u : Lp ℂ 2 (quotientArea N)) :
    ‖surfaceSpectralProjection hN B hB u‖ ≤ ‖u‖ := by
  have he : ‖surfaceSpectralProjection hN B hB‖ ≤ 1 :=
    IsStarProjection.norm_le _ (surfaceSpectralProjection_isStarProjection hN B hB)
  calc
    _ ≤ ‖surfaceSpectralProjection hN B hB‖ * ‖u‖ := (surfaceSpectralProjection hN B hB).le_opNorm u
    _ ≤ _ := by simpa only [one_mul] using mul_le_mul_of_nonneg_right he (norm_nonneg u)

theorem continuous_unit_high_large_sieve_of_projection {N : ℕ} (hN : 0 < N)
    (M : Lp ℂ 2 (quotientArea N) →L[ℂ] Lp ℂ 2 (quotientArea N)) (hM : IsSelfAdjoint M)
    (u : Lp ℂ 2 (quotientArea N)) (B : Set ℝ) (hB : MeasurableSet B)
    (I : Finset ℤ) (a : ℤ → ℂ) {P : ℝ} (hP : 0 < P)
    (hn0 : ∀ n ∈ I, n ≠ 0) (hnP : ∀ n ∈ I, (n.natAbs : ℝ) ≤ 2 * P)
    {τ : ℝ} (hτ : 0 ≤ τ)
    (hrange : ∀ᵐ r ∂scalarMeasure M hM u,
      10 ≤ Real.sqrt (r.val - 1 / 4) ∧ |τ - Real.sqrt (r.val - 1 / 4)| ≤ 1 / 2)
    (hprobe : complexContinuousCalculus M hM (highAverageProfile M τ) u =
      surfaceSpectralProjection hN B hB
        (chirpedVector hN I (fun n => conj (a n)) P hP hn0 hnP τ)) :
    (∫ r, regularSpectralWeight M r ∂scalarMeasure M hM u) ≤
      1000000 * (1 + τ) * (1 + P / N) * ∑ n ∈ I, ‖a n‖ ^ 2 := by
  have hN0 : (0 : ℝ) < N := by exact_mod_cast hN
  have hmass : 0 ≤ (1 + τ) * (1 + P / N) * ∑ n ∈ I, ‖a n‖ ^ 2 := by positivity
  calc
    _ ≤ (25 * (1 + τ)) * ‖complexContinuousCalculus M hM (highAverageProfile M τ) u‖ ^ 2 :=
      continuous_high_spectral_bound M hM u hτ hrange
    _ ≤ (25 * (1 + τ)) * ‖chirpedVector hN I (fun n => conj (a n)) P hP hn0 hnP τ‖ ^ 2 := by
      rw [hprobe]
      exact mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (norm_nonneg _) (surfaceSpectralProjection_norm_le hN B hB _) 2) (by positivity)
    _ ≤ (25 * (1 + τ)) * (14000 * (1 + P / N) * ∑ n ∈ I, ‖a n‖ ^ 2) := by
      have hh := chirpedVector_norm_sq_le hN I (fun n => conj (a n)) P hP hn0 hnP τ
      simp only [Complex.norm_conj] at hh
      exact mul_le_mul_of_nonneg_left hh (by positivity)
    _ = 350000 * ((1 + τ) * (1 + P / N) * ∑ n ∈ I, ‖a n‖ ^ 2) := by ring
    _ ≤ _ := by
      simpa only [mul_assoc] using mul_le_mul_of_nonneg_right (by norm_num : (350000 : ℝ) ≤ 1000000) hmass

theorem continuous_low_large_sieve_of_projection {N : ℕ} (hN : 0 < N)
    (M : Lp ℂ 2 (quotientArea N) →L[ℂ] Lp ℂ 2 (quotientArea N)) (hM : IsSelfAdjoint M)
    (u : Lp ℂ 2 (quotientArea N)) (B : Set ℝ) (hB : MeasurableSet B)
    (I : Finset ℤ) (a : ℤ → ℂ) {P : ℝ} (hP : 0 < P)
    (hn0 : ∀ n ∈ I, n ≠ 0) (hnP : ∀ n ∈ I, (n.natAbs : ℝ) ≤ 2 * P)
    (hrange : ∀ᵐ r ∂scalarMeasure M hM u, Real.sqrt (r.val - 1 / 4) ≤ 10)
    (hprobe : complexContinuousCalculus M hM (lowAverageProfile M) u =
      surfaceSpectralProjection hN B hB
        (lowVector hN I (fun n => conj (a n)) P hP hn0 hnP)) :
    (∫ r, regularSpectralWeight M r ∂scalarMeasure M hM u) ≤
      Real.exp 300000 * (1 + P / N) * ∑ n ∈ I, ‖a n‖ ^ 2 := by
  have hconst : Real.exp 260000 * 2 ≤ Real.exp 300000 := by
    have htwo : (2 : ℝ) ≤ Real.exp 40000 := by linarith [Real.add_one_le_exp (40000 : ℝ)]
    have hm := mul_le_mul_of_nonneg_left htwo (Real.exp_pos 260000).le
    rw [← Real.exp_add] at hm
    norm_num at hm ⊢
    exact hm
  have hN0 : (0 : ℝ) < N := by exact_mod_cast hN
  have hmass : 0 ≤ (1 + P / N) * ∑ n ∈ I, ‖a n‖ ^ 2 := by positivity
  calc
    _ ≤ Real.exp 260000 * ‖complexContinuousCalculus M hM (lowAverageProfile M) u‖ ^ 2 :=
      continuous_low_spectral_bound M hM u hrange
    _ ≤ Real.exp 260000 * ‖lowVector hN I (fun n => conj (a n)) P hP hn0 hnP‖ ^ 2 := by
      rw [hprobe]
      exact mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (norm_nonneg _) (surfaceSpectralProjection_norm_le hN B hB _) 2) (Real.exp_pos _).le
    _ ≤ Real.exp 260000 * (2 * (1 + P / N) * ∑ n ∈ I, ‖a n‖ ^ 2) := by
      have hh := lowVector_norm_sq_le hN I (fun n => conj (a n)) P hP hn0 hnP
      simp only [Complex.norm_conj] at hh
      exact mul_le_mul_of_nonneg_left hh (Real.exp_pos _).le
    _ = (Real.exp 260000 * 2) * ((1 + P / N) * ∑ n ∈ I, ‖a n‖ ^ 2) := by ring
    _ ≤ _ := by simpa only [mul_assoc] using mul_le_mul_of_nonneg_right hconst hmass

end

end Erdos287.SpectralProbe
end

-- Source: Erdos287/KuznetsovRadial/SameSignTestResidues.lean (github.com/Galuisss/erdos-287-lean) ; modified
section
namespace Erdos287.KuznetsovRadial

noncomputable section

open MeasureTheory Set Filter BesselTransform
open scoped Topology


set_option maxHeartbeats 1600000 in
def normalizedSameSignTransform {Y : ℝ} (g : LogTest Y) (t : ℂ) : ℂ :=
  (Real.pi : ℂ) / (Complex.I * Complex.sinh (2 * (Real.pi : ℂ) * t)) *
    (besselIntegral g (2 * Complex.I * t) - besselIntegral g (-2 * Complex.I * t))

set_option maxHeartbeats 1600000 in
lemma normalizedSameSignTransform_eq_integral {Y : ℝ} (g : LogTest Y) (t : ℂ) :
    normalizedSameSignTransform g t =
      ∫ u : ℝ, normalizedSameSignKernel t (Real.exp u) * g.profile u := by
  unfold normalizedSameSignTransform besselIntegral normalizedSameSignKernel
  rw [← integral_sub (besselIntegral_integrable g _) (besselIntegral_integrable g _), ← integral_const_mul]
  apply integral_congr_ae
  exact Eventually.of_forall (fun _ => by dsimp only; ring)

set_option maxHeartbeats 1600000 in
lemma normalizedSameSignTransform_eq {Y : ℝ} (g : LogTest Y) {t : ℂ} (ht : t ≠ 0)
    (hs : Complex.sinh ((Real.pi : ℂ) * t) ≠ 0) (hc : Complex.cosh ((Real.pi : ℂ) * t) ≠ 0) :
    normalizedSameSignTransform g t = sameSignTransform g.physical t / Complex.cosh ((Real.pi : ℂ) * t) := by
  rw [normalizedSameSignTransform_eq_integral, sameSignTransform_eq_logIntegral,
    div_eq_mul_inv, ← integral_mul_const]
  apply integral_congr_ae
  apply Eventually.of_forall
  intro u
  dsimp only
  rw [normalizedSameSignKernel_eq ht hs hc]
  simp only [div_eq_mul_inv]
  ring

set_option maxHeartbeats 1600000 in
lemma besselIntegral_difference_holomorphicPole {Y : ℝ} (g : LogTest Y) (k : ℕ) :
    besselIntegral g (2 * Complex.I * holomorphicPole k) -
      besselIntegral g (-2 * Complex.I * holomorphicPole k) =
        -2 * holomorphicTransform g.physical (2 * k + 1) := by
  rw [holomorphicTransform_eq_logIntegral]
  unfold besselIntegral
  rw [← integral_sub (besselIntegral_integrable g _) (besselIntegral_integrable g _), ← integral_const_mul]
  apply integral_congr_ae
  apply Eventually.of_forall
  intro u
  dsimp only
  rw [← sub_mul, nAtiveJ_difference_holomorphicPole]
  ring

set_option maxHeartbeats 1600000 in
theorem normalizedSameSignTransform_holomorphicPole_limit {Y : ℝ} (g : LogTest Y) (k : ℕ) :
    Tendsto (fun t : ℂ => (t - holomorphicPole k) * normalizedSameSignTransform g t)
      (𝓝[≠] (holomorphicPole k)) (𝓝 (-Complex.I * holomorphicTransform g.physical (2 * k + 1))) := by
  have hJ := continuous_besselIntegral_order g
  have hp : Continuous (fun t : ℂ => besselIntegral g (2 * Complex.I * t)) := hJ.comp (by fun_prop)
  have hm : Continuous (fun t : ℂ => besselIntegral g (-2 * Complex.I * t)) := hJ.comp (by fun_prop)
  have hh := ((tendsto_holomorphicPole_reciprocal k).mul_const ((Real.pi : ℂ) / Complex.I)).mul
    ((hp.sub hm).continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
  simp only [Pi.sub_apply] at hh
  rw [besselIntegral_difference_holomorphicPole] at hh
  have hconst : ((-2 * (Real.pi : ℂ))⁻¹ * ((Real.pi : ℂ) / Complex.I)) * (-2) = -Complex.I := by
    have hπ : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
    field_simp
    <;> simp [Complex.I_sq]
  have hv : ((-2 * (Real.pi : ℂ))⁻¹ * ((Real.pi : ℂ) / Complex.I)) *
      (-2 * holomorphicTransform g.physical (2 * k + 1)) =
        -Complex.I * holomorphicTransform g.physical (2 * k + 1) := by rw [← mul_assoc, hconst]
  rw [hv] at hh
  convert hh using 1
  funext t
  unfold normalizedSameSignTransform
  simp only [div_eq_mul_inv, mul_inv_rev]
  ring

end

end Erdos287.KuznetsovRadial
end

-- Source: Erdos287/KuznetsovRadial/SameSignNeumann.lean (github.com/Galuisss/erdos-287-lean) ; modified
section
namespace Erdos287.KuznetsovRadial

noncomputable section

open MeasureTheory Set Filter BesselTransform BesselSeries
open scoped Topology


set_option maxHeartbeats 1800000 in
lemma norm_nAtiveJ_nat_argument (n : ℕ) (z : ℂ) :
    ‖Complex.besselJ (n : ℂ) z‖ ≤
      (‖z‖ / 2) ^ n / (n.factorial : ℝ) * Real.exp (‖z‖ ^ 2 / 3) := by
  have hν : -(1 / 4 : ℝ) ≤ (n : ℂ).re := by
    simp only [Complex.natCast_re]
    have hn := Nat.cast_nonneg (α := ℝ) n
    linarith
  have hν' : -(1 / 2 : ℝ) ≤ (n : ℂ).re := by linarith
  let w := -(z / 2) ^ 2
  have hw : 4 * ‖w‖ / 3 = ‖z‖ ^ 2 / 3 := by
    simp only [w, norm_neg, norm_pow, norm_div, show ‖(2 : ℂ)‖ = 2 by norm_num]
    ring
  have hcoeff (j : ℕ) : ‖term w (n : ℂ) j‖ ≤ (‖z‖ ^ 2 / 3) ^ j / (j.factorial : ℝ) := by
    have hh := norm_term_le_factorial hν w j
    rw [hw] at hh
    apply hh.trans
    have hj : (1 : ℝ) ≤ j.factorial := by
      exact_mod_cast (show 1 ≤ j.factorial by have hh := Nat.factorial_pos j; omega)
    apply div_le_div_of_nonneg_left (by positivity) (by positivity)
    nlinarith
  have hsum : ‖∑' j : ℕ, term w (n : ℂ) j‖ ≤ Real.exp (‖z‖ ^ 2 / 3) := by
    apply (norm_tsum_le_tsum_norm (summable_norm_term_all hν' w)).trans
    have hh := (summable_norm_term_all hν' w).tsum_le_tsum hcoeff
      (Real.summable_pow_div_factorial (‖z‖ ^ 2 / 3))
    have he : (∑' j : ℕ, (‖z‖ ^ 2 / 3) ^ j / (j.factorial : ℝ)) = Real.exp (‖z‖ ^ 2 / 3) := by
      rw [Real.exp_eq_exp_ℝ]
      exact (NormedSpace.expSeries_div_hasSum_exp (‖z‖ ^ 2 / 3)).tsum_eq
    exact hh.trans_eq he
  rw [Complex.besselJ, regularized_eq_tsum hν', Complex.cpow_natCast, Complex.Gamma_nat_eq_factorial,
    norm_mul, norm_pow, norm_div, norm_div, Complex.norm_natCast]
  norm_num only [show ‖(2 : ℂ)‖ = 2 by norm_num]
  apply (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hsum (by positivity)) (by positivity)).trans_eq
  ring

set_option maxHeartbeats 1800000 in
def neumannTerm {Y : ℝ} (g : LogTest Y) (n : ℕ) (z : ℂ) : ℂ :=
  (2 * (n : ℂ)) * holomorphicTransform g.physical n * Complex.besselJ (n : ℂ) z

set_option maxHeartbeats 1800000 in
def neumannProjection {Y : ℝ} (g : LogTest Y) (z : ℂ) : ℂ :=
  ∑' k : ℕ, neumannTerm g (2 * k + 1) z

set_option maxHeartbeats 1800000 in
lemma norm_holomorphicTransform_le_budget {Y : ℝ} (g : LogTest Y) (n : ℕ) :
    ‖holomorphicTransform g.physical n‖ ≤ 2 * derivativeBudget g := by
  apply (holomorphicTransform_upper g n).trans
  have hD := derivativeBudget_nonneg g
  have hp : (1 / 100 : ℝ) ^ n ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  have hn : (1 : ℝ) ≤ n.factorial := by
    exact_mod_cast (show 1 ≤ n.factorial by have hh := Nat.factorial_pos n; omega)
  calc
    _ ≤ (2 * derivativeBudget g) / (n.factorial : ℝ) :=
      div_le_div_of_nonneg_right (by nlinarith) (by positivity)
    _ ≤ _ := div_le_self (by positivity) hn

set_option maxHeartbeats 1800000 in
lemma norm_neumannTerm_le {Y : ℝ} (g : LogTest Y) {R : ℝ} (hR : 0 ≤ R)
    (n : ℕ) {z : ℂ} (hz : ‖z‖ ≤ R) :
    ‖neumannTerm g n z‖ ≤
      (4 * derivativeBudget g * Real.exp (R ^ 2 / 3)) * (2 * R) ^ n / (n.factorial : ℝ) := by
  have hD := derivativeBudget_nonneg g
  have hJ : ‖Complex.besselJ (n : ℂ) z‖ ≤ R ^ n / (n.factorial : ℝ) * Real.exp (R ^ 2 / 3) := by
    apply (norm_nAtiveJ_nat_argument n z).trans
    gcongr
    · exact (div_le_self (norm_nonneg z) (by norm_num : (1 : ℝ) ≤ 2)).trans hz
  have hn : (n : ℝ) ≤ (2 : ℝ) ^ n := by exact_mod_cast (Nat.lt_two_pow_self (n := n)).le
  rw [neumannTerm, norm_mul, norm_mul, norm_mul, Complex.norm_natCast]
  norm_num only [show ‖(2 : ℂ)‖ = 2 by norm_num]
  calc
    _ ≤ (2 * (n : ℝ)) * (2 * derivativeBudget g) *
        (R ^ n / (n.factorial : ℝ) * Real.exp (R ^ 2 / 3)) := by
      gcongr
      exact norm_holomorphicTransform_le_budget g n
    _ ≤ (2 * (2 : ℝ) ^ n) * (2 * derivativeBudget g) *
        (R ^ n / (n.factorial : ℝ) * Real.exp (R ^ 2 / 3)) := by gcongr
    _ = _ := by rw [mul_pow]; ring

set_option maxHeartbeats 1800000 in
theorem summable_norm_neumannProjection {Y : ℝ} (g : LogTest Y) (z : ℂ) :
    Summable (fun k : ℕ => ‖neumannTerm g (2 * k + 1) z‖) := by
  have hs : Summable (fun n : ℕ =>
      (4 * derivativeBudget g * Real.exp (‖z‖ ^ 2 / 3)) * (2 * ‖z‖) ^ n / (n.factorial : ℝ)) := by
    simpa only [mul_div_assoc] using (Real.summable_pow_div_factorial (2 * ‖z‖)).mul_left
      (4 * derivativeBudget g * Real.exp (‖z‖ ^ 2 / 3))
  have hodd : Function.Injective (fun k : ℕ => 2 * k + 1) := by
    intro a b h
    change 2 * a + 1 = 2 * b + 1 at h
    omega
  exact Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun k => norm_neumannTerm_le g (norm_nonneg z) _ le_rfl)
    (hs.comp_injective hodd)

set_option maxHeartbeats 1800000 in
theorem summableLocallyUniformly_neumannProjection {Y : ℝ} (g : LogTest Y) :
    SummableLocallyUniformlyOn (fun k : ℕ => neumannTerm g (2 * k + 1)) (univ : Set ℂ) := by
  apply SummableLocallyUniformlyOn_of_locally_bounded isOpen_univ
  intro K _ hK
  obtain ⟨R, hR, hbound⟩ := hK.isBounded.exists_pos_norm_le
  let b : ℕ → ℝ := fun n => (4 * derivativeBudget g * Real.exp (R ^ 2 / 3)) *
    (2 * R) ^ (2 * n + 1) / ((2 * n + 1).factorial : ℝ)
  have hs : Summable b := by
    have hh : Summable (fun n : ℕ => (4 * derivativeBudget g * Real.exp (R ^ 2 / 3)) *
        (2 * R) ^ n / (n.factorial : ℝ)) := by
      simpa only [mul_div_assoc] using (Real.summable_pow_div_factorial (2 * R)).mul_left
        (4 * derivativeBudget g * Real.exp (R ^ 2 / 3))
    exact hh.comp_injective (by intro a b h; change 2 * a + 1 = 2 * b + 1 at h; omega)
  exact ⟨b, hs, fun n z hz => norm_neumannTerm_le g hR.le _ (hbound z hz)⟩

set_option maxHeartbeats 1800000 in
theorem differentiable_neumannProjection {Y : ℝ} (g : LogTest Y) : Differentiable ℂ (neumannProjection g) := by
  apply differentiableOn_univ.mp
  apply (summableLocallyUniformly_neumannProjection g).differentiableOn isOpen_univ
  intro k z _
  have hJ : DifferentiableAt ℂ (Complex.besselJ ((2 * k + 1 : ℕ) : ℂ)) z := by
    simpa only [Int.cast_natCast] using (Complex.analyticAt_besselJ_int (2 * k + 1 : ℕ) z).differentiableAt
  exact hJ.const_mul _

end

end Erdos287.KuznetsovRadial
end

-- Source: Erdos287/KuznetsovRadial/PhysicalSmooth.lean (github.com/Galuisss/erdos-287-lean) ; modified
section
namespace Erdos287.KuznetsovRadial

noncomputable section

open MeasureTheory Set Filter BesselTransform SpectralProbe
open scoped Topology ContDiff

theorem logTest_physical_contDiff {Y : ℝ} (g : LogTest Y) (hY : 0 < Y) :
    ContDiff ℝ ∞ g.physical := by
  apply contDiff_iff_contDiffAt.mpr
  intro x
  by_cases hx : 0 < x
  · have he : g.physical =ᶠ[𝓝 x] fun t => g.profile (Real.log t) := by
      filter_upwards [isOpen_Ioi.mem_nhds (Set.mem_Ioi.mpr hx)] with t ht
      exact ite_eq_left ht
    exact (g.smooth.contDiffAt.comp x (Real.contDiffAt_log.mpr hx.ne')).congr_of_eventuallyEq he
  · have hl : 0 < Real.exp (-10) / Y := div_pos (Real.exp_pos _) hY
    have hxl : x < Real.exp (-10) / Y := lt_of_le_of_lt (not_lt.mp hx) hl
    have he : g.physical =ᶠ[𝓝 x] 0 := by
      filter_upwards [isOpen_Iio.mem_nhds (Set.mem_Iio.mpr hxl)] with t ht
      by_contra hn
      exact not_le_of_gt ht (logTest_physical_support g hY hn).1
    exact contDiffAt_const.congr_of_eventuallyEq he

theorem logTest_physical_hasCompactSupport {Y : ℝ} (g : LogTest Y) (hY : 0 < Y) :
    HasCompactSupport g.physical :=
  HasCompactSupport.of_support_subset_isCompact isCompact_Icc
    (fun _ hx => ⟨(logTest_physical_support g hY hx).1, (logTest_physical_support g hY hx).2.1⟩)

end

end Erdos287.KuznetsovRadial
end

-- Source: Erdos287/KuznetsovRadial/SameSignLommel.lean (github.com/Galuisss/erdos-287-lean) ; modified
section
namespace Erdos287.KuznetsovRadial

noncomputable section

open Set Filter BesselTransform
open scoped Topology


set_option maxHeartbeats 1800000 in
def nAtiveJNat (n : ℕ) (z : ℂ) : ℂ := Complex.besselJ (n : ℂ) z

set_option maxHeartbeats 1800000 in
def weightedJProduct (n : ℕ) (x y : ℂ) : ℂ :=
  (n : ℂ) * nAtiveJNat n x * nAtiveJNat n y

set_option maxHeartbeats 1800000 in
def lommelOrderWronskian (n : ℕ) (x y : ℂ) : ℂ :=
  nAtiveJNat (n + 1) x * nAtiveJNat n y - nAtiveJNat n x * nAtiveJNat (n + 1) y

set_option maxHeartbeats 1800000 in
lemma summable_norm_nAtiveJNat (z : ℂ) : Summable (fun n : ℕ => ‖nAtiveJNat n z‖) := by
  have hs := (Real.summable_pow_div_factorial (‖z‖ / 2)).mul_right (Real.exp (‖z‖ ^ 2 / 3))
  exact Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun n => norm_nAtiveJ_nat_argument n z) hs

set_option maxHeartbeats 1800000 in
lemma norm_weightedJProduct_le (n : ℕ) (x y : ℂ) :
    ‖weightedJProduct n x y‖ ≤
      (Real.exp (‖x‖ ^ 2 / 3) * Real.exp (‖y‖ ^ 2 / 3)) *
        (‖x‖ * ‖y‖ / 2) ^ n / (n.factorial : ℝ) := by
  have hn : (n : ℝ) ≤ (2 : ℝ) ^ n := by exact_mod_cast (Nat.lt_two_pow_self (n := n)).le
  have hfact : (1 : ℝ) ≤ n.factorial := by
    exact_mod_cast (show 1 ≤ n.factorial by have hh := Nat.factorial_pos n; omega)
  have hy : ‖nAtiveJNat n y‖ ≤ (‖y‖ / 2) ^ n * Real.exp (‖y‖ ^ 2 / 3) := by
    apply (norm_nAtiveJ_nat_argument n y).trans
    gcongr
    exact div_le_self (by positivity) hfact
  rw [weightedJProduct, norm_mul, norm_mul, Complex.norm_natCast]
  calc
    _ ≤ (2 : ℝ) ^ n *
        ((‖x‖ / 2) ^ n / (n.factorial : ℝ) * Real.exp (‖x‖ ^ 2 / 3)) *
        ((‖y‖ / 2) ^ n * Real.exp (‖y‖ ^ 2 / 3)) := by
      exact mul_le_mul (mul_le_mul hn (norm_nAtiveJ_nat_argument n x) (norm_nonneg _) (by positivity))
        hy (norm_nonneg _) (by positivity)
    _ = _ := by
      rw [show ‖x‖ * ‖y‖ / 2 = 2 * (‖x‖ / 2) * (‖y‖ / 2) by ring,
        mul_pow, mul_pow]
      ring

set_option maxHeartbeats 1800000 in
lemma summable_norm_weightedJProduct (x y : ℂ) :
    Summable (fun n : ℕ => ‖weightedJProduct n x y‖) := by
  have hs : Summable (fun n : ℕ =>
      (Real.exp (‖x‖ ^ 2 / 3) * Real.exp (‖y‖ ^ 2 / 3)) *
        (‖x‖ * ‖y‖ / 2) ^ n / (n.factorial : ℝ)) := by
    simpa only [mul_div_assoc] using (Real.summable_pow_div_factorial (‖x‖ * ‖y‖ / 2)).mul_left
      (Real.exp (‖x‖ ^ 2 / 3) * Real.exp (‖y‖ ^ 2 / 3))
  exact Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun n => norm_weightedJProduct_le n x y) hs

set_option maxHeartbeats 1800000 in
lemma weightedJProduct_lommel_step (n : ℕ) {x y : ℂ} (hx : x ≠ 0) (hy : y ≠ 0) :
    (2 * (x - y)) * weightedJProduct (n + 1) x y =
      x * y * (lommelOrderWronskian n x y - lommelOrderWronskian (n + 1) x y) := by
  have hrecx := nAtiveJ_order_recurrence (n : ℂ) x hx
  have hrecy := nAtiveJ_order_recurrence (n : ℂ) y hy
  unfold weightedJProduct lommelOrderWronskian nAtiveJNat
  simp only [Nat.cast_add, Nat.cast_one, Nat.cast_ofNat] at *
  simp only [show (n : ℂ) + 1 + 1 = (n : ℂ) + 2 by ring]
  rw [hrecx, hrecy]
  field_simp
  <;> ring

set_option maxHeartbeats 1800000 in
lemma weightedJProduct_sum_lommel (L : ℕ) {x y : ℂ} (hx : x ≠ 0) (hy : y ≠ 0) :
    (2 * (x - y)) * (∑ n ∈ Finset.range L, weightedJProduct (n + 1) x y) =
      x * y * (lommelOrderWronskian 0 x y - lommelOrderWronskian L x y) := by
  induction L with
  | zero => simp
  | succ L ih =>
    rw [Finset.sum_range_succ, mul_add, ih, weightedJProduct_lommel_step L hx hy]
    ring

set_option maxHeartbeats 1800000 in
lemma tendsto_lommelOrderWronskian (x y : ℂ) :
    Tendsto (fun n : ℕ => lommelOrderWronskian n x y) atTop (𝓝 0) := by
  have hx := (summable_norm_nAtiveJNat x).of_norm.tendsto_atTop_zero
  have hy := (summable_norm_nAtiveJNat y).of_norm.tendsto_atTop_zero
  have hx' := hx.comp (Filter.tendsto_add_atTop_nat 1)
  have hy' := hy.comp (Filter.tendsto_add_atTop_nat 1)
  simpa only [lommelOrderWronskian, Function.comp_apply, mul_zero, zero_mul, sub_zero] using
    (hx'.mul hy).sub (hx.mul hy')

set_option maxHeartbeats 1800000 in
theorem weightedJProduct_tsum_lommel {x y : ℂ} (hx : x ≠ 0) (hy : y ≠ 0) :
    (2 * (x - y)) * (∑' n : ℕ, weightedJProduct n x y) =
      x * y * (nAtiveJNat 1 x * nAtiveJNat 0 y - nAtiveJNat 0 x * nAtiveJNat 1 y) := by
  have hs := (summable_norm_weightedJProduct x y).of_norm
  have he : (∑' n : ℕ, weightedJProduct n x y) = ∑' n : ℕ, weightedJProduct (n + 1) x y := by
    have hh := (hs.sum_add_tsum_nat_add 1).symm
    simpa only [Finset.sum_range_one, weightedJProduct, Nat.cast_zero, zero_mul, zero_add] using hh
  rw [he]
  have hh := ((hs.comp_injective Nat.succ_injective).hasSum.mul_left (2 * (x - y))).tendsto_sum_nat
  simp only [Function.comp_apply, Nat.succ_eq_add_one] at hh
  have hl := ((tendsto_const_nhds : Tendsto (fun _ : ℕ => lommelOrderWronskian 0 x y)
    atTop (𝓝 (lommelOrderWronskian 0 x y))).sub (tendsto_lommelOrderWronskian x y)).const_mul (x * y)
  have heq : (fun L : ℕ => ∑ n ∈ Finset.range L,
      (2 * (x - y)) * weightedJProduct (n + 1) x y) =
      fun L : ℕ => x * y * (lommelOrderWronskian 0 x y - lommelOrderWronskian L x y) := by
    funext L
    rw [← Finset.mul_sum]
    exact weightedJProduct_sum_lommel L hx hy
  rw [heq] at hh
  have hlim := tendsto_nhds_unique hh hl
  simpa only [lommelOrderWronskian, zero_add, sub_zero] using hlim

end

end Erdos287.KuznetsovRadial
end

-- Source: Erdos287/KuznetsovRadial/SameSignNeumannKernel.lean (github.com/Galuisss/erdos-287-lean) ; modified
section
namespace Erdos287.KuznetsovRadial

noncomputable section

open Set Filter BesselTransform
open scoped Topology


set_option maxHeartbeats 1800000 in
def neumannKernel (x y : ℂ) : ℂ :=
  ∑' k : ℕ, 2 * weightedJProduct (2 * k + 1) x y

set_option maxHeartbeats 1800000 in
lemma nAtiveJNat_neg (n : ℕ) (z : ℂ) :
    nAtiveJNat n (-z) = (-1 : ℂ) ^ n * nAtiveJNat n z := by
  simpa only [nAtiveJNat, Int.cast_natCast, zpow_natCast] using
    Complex.besselJ_int_neg (n : ℤ) z

set_option maxHeartbeats 1800000 in
lemma weightedJProduct_neg (n : ℕ) (x y : ℂ) :
    weightedJProduct n x (-y) = (-1 : ℂ) ^ n * weightedJProduct n x y := by
  rw [weightedJProduct, nAtiveJNat_neg, weightedJProduct]
  ring

set_option maxHeartbeats 1800000 in
lemma neumannKernel_eq_difference (x y : ℂ) :
    neumannKernel x y = (∑' n : ℕ, weightedJProduct n x y) -
      ∑' n : ℕ, weightedJProduct n x (-y) := by
  let f : ℕ → ℂ := fun n => weightedJProduct n x y - weightedJProduct n x (-y)
  have ha := (summable_norm_weightedJProduct x y).of_norm
  have hb := (summable_norm_weightedJProduct x (-y)).of_norm
  have hs : Summable f := ha.sub hb
  have he (k : ℕ) : f (2 * k) = 0 := by
    simp only [f, weightedJProduct_neg, pow_mul, neg_one_sq, one_pow, one_mul, sub_self]
  have ho (k : ℕ) : f (2 * k + 1) = 2 * weightedJProduct (2 * k + 1) x y := by
    simp only [f, weightedJProduct_neg, pow_add, pow_mul, neg_one_sq, one_pow, pow_one,
      one_mul, neg_one_mul, sub_neg_eq_add]
    ring
  have hsplit := tsum_even_add_odd
    (hs.comp_injective (by intro a b h; change 2 * a = 2 * b at h; omega))
    (hs.comp_injective (by intro a b h; change 2 * a + 1 = 2 * b + 1 at h; omega))
  simp only [he, ho, tsum_zero, zero_add] at hsplit
  exact hsplit.trans (ha.tsum_sub hb)

set_option maxHeartbeats 1800000 in
theorem neumannKernel_lommel {x y : ℂ} (hx : x ≠ 0) (hy : y ≠ 0) :
    (x ^ 2 - y ^ 2) * neumannKernel x y =
      x * y * (x * nAtiveJNat 1 x * nAtiveJNat 0 y - y * nAtiveJNat 0 x * nAtiveJNat 1 y) := by
  have hp := weightedJProduct_tsum_lommel hx hy
  have hm := weightedJProduct_tsum_lommel hx (neg_ne_zero.mpr hy)
  simp only [nAtiveJNat_neg, pow_zero, pow_one, one_mul, neg_one_mul] at hm
  rw [neumannKernel_eq_difference]
  linear_combination ((x + y) / 2) * hp - ((x - y) / 2) * hm

set_option maxHeartbeats 1800000 in
theorem neumannKernel_eq_lommel {x y : ℂ} (hx : x ≠ 0) (hy : y ≠ 0)
    (hxy : x ^ 2 ≠ y ^ 2) :
    neumannKernel x y =
      x * y * (x * nAtiveJNat 1 x * nAtiveJNat 0 y - y * nAtiveJNat 0 x * nAtiveJNat 1 y) /
        (x ^ 2 - y ^ 2) := by
  apply (eq_div_iff (sub_ne_zero.mpr hxy)).mpr
  simpa only [mul_comm] using neumannKernel_lommel hx hy

end

end Erdos287.KuznetsovRadial
end

-- Source: Erdos287/KuznetsovRadial/SameSignArgumentDerivative.lean (github.com/Galuisss/erdos-287-lean) ; modified
section
namespace Erdos287.KuznetsovRadial

noncomputable section

open Set Filter HolomorphicPoincare
open scoped Topology


set_option maxHeartbeats 1800000 in
def natBesselSeriesTerm (n j : ℕ) (z : ℂ) : ℂ :=
  z ^ j / ((j.factorial : ℂ) * ((n + j).factorial : ℂ))

set_option maxHeartbeats 1800000 in
lemma norm_natBesselSeriesTerm_le (n j : ℕ) {R : ℝ} (hR : 0 ≤ R) {z : ℂ} (hz : ‖z‖ ≤ R) :
    ‖natBesselSeriesTerm n j z‖ ≤ R ^ j / (j.factorial : ℝ) := by
  have hn : (1 : ℝ) ≤ (n + j).factorial := by
    exact_mod_cast (show 1 ≤ (n + j).factorial by have hh := Nat.factorial_pos (n + j); omega)
  rw [natBesselSeriesTerm, norm_div, norm_pow, norm_mul, Complex.norm_natCast, Complex.norm_natCast]
  apply div_le_div₀ (by positivity) (pow_le_pow_left₀ (norm_nonneg z) hz j) (by positivity)
  nlinarith [show (0 : ℝ) ≤ j.factorial by positivity]

set_option maxHeartbeats 1800000 in
lemma hasDerivAt_natBesselSeriesTerm (n j : ℕ) (z : ℂ) :
    HasDerivAt (natBesselSeriesTerm n j)
      (((j : ℂ) * z ^ (j - 1)) / ((j.factorial : ℂ) * ((n + j).factorial : ℂ))) z := by
  unfold natBesselSeriesTerm
  convert! ((hasDerivAt_id z).pow j).div_const
    ((j.factorial : ℂ) * ((n + j).factorial : ℂ)) using 1
  simp only [id_eq, mul_one]

set_option maxHeartbeats 1800000 in
lemma deriv_natBesselSeriesTerm_zero (n : ℕ) (z : ℂ) :
    deriv (natBesselSeriesTerm n 0) z = 0 := by
  rw [(hasDerivAt_natBesselSeriesTerm n 0 z).deriv]
  simp

set_option maxHeartbeats 1800000 in
lemma deriv_natBesselSeriesTerm_succ (n j : ℕ) (z : ℂ) :
    deriv (natBesselSeriesTerm n (j + 1)) z = natBesselSeriesTerm (n + 1) j z := by
  have hj : (j + 1 : ℂ) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero j
  have hf : (j.factorial : ℂ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero j
  have hnf : ((n + j + 1).factorial : ℂ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero _
  rw [(hasDerivAt_natBesselSeriesTerm n (j + 1) z).deriv]
  simp only [Nat.add_sub_cancel, Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one,
    natBesselSeriesTerm]
  rw [show n + 1 + j = n + (j + 1) by omega]
  field_simp
  <;> ring

set_option maxHeartbeats 1800000 in
theorem hasDerivAt_besselSeries (n : ℕ) (z : ℂ) :
    HasDerivAt (besselSeries n) (besselSeries (n + 1) z) z := by
  let U : Set ℂ := Metric.ball 0 (‖z‖ + 1)
  let b : ℕ → ℝ := fun j => (‖z‖ + 1) ^ j / (j.factorial : ℝ)
  have hb : Summable b := Real.summable_pow_div_factorial _
  have hF : ∀ j : ℕ, DifferentiableOn ℂ (natBesselSeriesTerm n j) U := by
    intro j w _
    exact (hasDerivAt_natBesselSeriesTerm n j w).differentiableAt.differentiableWithinAt
  have hbound : ∀ j : ℕ, ∀ w : ℂ, w ∈ U → ‖natBesselSeriesTerm n j w‖ ≤ b j := by
    intro j w hw
    apply norm_natBesselSeriesTerm_le n j (by positivity)
    exact (by simpa only [U, Metric.mem_ball, dist_zero_right] using hw : ‖w‖ < ‖z‖ + 1).le
  have hz : z ∈ U := by simp [U]
  have hdiff := (Complex.differentiableOn_tsum_of_summable_norm hb hF Metric.isOpen_ball hbound).differentiableAt
    (Metric.isOpen_ball.mem_nhds hz)
  have hd := Complex.hasSum_deriv_of_summable_norm hb hF Metric.isOpen_ball hbound hz
  have he : (fun w : ℂ => ∑' j : ℕ, natBesselSeriesTerm n j w) = besselSeries n := rfl
  rw [he] at hd hdiff
  apply hdiff.hasDerivAt.congr_deriv
  have hsum := (hd.summable.sum_add_tsum_nat_add 1).symm
  simp only [Finset.sum_range_one, deriv_natBesselSeriesTerm_zero, zero_add,
    deriv_natBesselSeriesTerm_succ] at hsum
  exact hd.tsum_eq.symm.trans hsum

set_option maxHeartbeats 1800000 in
lemma nAtiveJNat_eq_series (n : ℕ) (z : ℂ) :
    nAtiveJNat n z = (z / 2) ^ n * besselSeries n (-(z / 2) ^ 2) := by
  have hh := besselJ_nat_eq_series n (z / 2)
  simpa only [nAtiveJNat, mul_div_cancel₀ _ (by norm_num : (2 : ℂ) ≠ 0)] using hh

set_option maxHeartbeats 1800000 in
lemma besselSeries_contiguous (n : ℕ) (z : ℂ) :
    besselSeries n z = (n + 1 : ℂ) * besselSeries (n + 1) z + z * besselSeries (n + 2) z := by
  have hh := regularized01_contiguous ((n : ℂ) + 1) z
  rw [regularizedHGFun_nat_eq_besselSeries] at hh
  have h₁ : (n : ℂ) + 1 + 1 = ((n + 1 : ℕ) : ℂ) + 1 := by push_cast; ring
  have h₂ : (n : ℂ) + 1 + 2 = ((n + 2 : ℕ) : ℂ) + 1 := by push_cast; ring
  rw [h₁, h₂, regularizedHGFun_nat_eq_besselSeries, regularizedHGFun_nat_eq_besselSeries] at hh
  exact hh

set_option maxHeartbeats 1800000 in
theorem hasDerivAt_nAtiveJNat_zero (z : ℂ) :
    HasDerivAt (nAtiveJNat 0) (-nAtiveJNat 1 z) z := by
  have ha : HasDerivAt (fun w : ℂ => -(w / 2) ^ 2) (-z / 2) z := by
    have hh := (((hasDerivAt_id z).div_const 2).pow 2).neg
    simp only [Pi.pow_apply, id_eq, pow_one, Nat.cast_ofNat] at hh
    convert hh using 1 <;> ring
  have hh := (hasDerivAt_besselSeries 0 (-(z / 2) ^ 2)).comp z ha
  have he : nAtiveJNat 0 = fun w : ℂ => besselSeries 0 (-(w / 2) ^ 2) := by
    funext w
    simp only [nAtiveJNat_eq_series, pow_zero, one_mul]
  rw [he]
  simp only [Function.comp_def] at hh
  apply hh.congr_deriv
  rw [nAtiveJNat_eq_series]
  simp only [pow_one]
  ring

set_option maxHeartbeats 1800000 in
theorem hasDerivAt_mul_nAtiveJNat_one (z : ℂ) :
    HasDerivAt (fun w : ℂ => w * nAtiveJNat 1 w) (z * nAtiveJNat 0 z) z := by
  have ha : HasDerivAt (fun w : ℂ => -(w / 2) ^ 2) (-z / 2) z := by
    have hh := (((hasDerivAt_id z).div_const 2).pow 2).neg
    simp only [Pi.pow_apply, id_eq, pow_one, Nat.cast_ofNat] at hh
    convert hh using 1 <;> ring
  have hh := ((hasDerivAt_id z).mul
    (((hasDerivAt_id z).div_const 2).mul ((hasDerivAt_besselSeries 1 (-(z / 2) ^ 2)).comp z ha)))
  have he : (fun w : ℂ => w * nAtiveJNat 1 w) =
      fun w : ℂ => w * ((w / 2) * besselSeries 1 (-(w / 2) ^ 2)) := by
    funext w
    simp only [nAtiveJNat_eq_series, pow_one]
  rw [he]
  simp only [Function.comp_def, Pi.mul_apply, id_eq] at hh
  apply hh.congr_deriv
  rw [nAtiveJNat_eq_series, pow_zero, one_mul, besselSeries_contiguous 0]
  norm_num only [Nat.cast_zero, zero_add, one_mul]
  ring

end

end Erdos287.KuznetsovRadial
end

-- Source: Erdos287/KuznetsovRadial/SameSignNeumannIntegral.lean (github.com/Galuisss/erdos-287-lean) ; modified
section
namespace Erdos287.KuznetsovRadial

noncomputable section

open MeasureTheory Set Filter BesselTransform
open scoped Topology


set_option maxHeartbeats 1800000 in
def neumannKernelSourceTerm {Y : ℝ} (g : LogTest Y) (z : ℂ) (k : ℕ) (u : ℝ) : ℂ :=
  2 * weightedJProduct (2 * k + 1) z (Real.exp u) * g.profile u

set_option maxHeartbeats 1800000 in
def neumannKernelSourceMajorant {Y : ℝ} (g : LogTest Y) (z : ℂ) (n : ℕ) : ℝ :=
  (2 * Real.exp (‖z‖ ^ 2 / 3) * Real.exp ((1 / 100 : ℝ) ^ 2 / 3)) *
    (‖z‖ * (1 / 100 : ℝ) / 2) ^ n / (n.factorial : ℝ)

set_option maxHeartbeats 1800000 in
lemma neumannKernelSourceMajorant_nonneg {Y : ℝ} (g : LogTest Y) (z : ℂ) (n : ℕ) :
    0 ≤ neumannKernelSourceMajorant g z n := by
  unfold neumannKernelSourceMajorant
  positivity

set_option maxHeartbeats 1800000 in
lemma summable_neumannKernelSourceMajorant {Y : ℝ} (g : LogTest Y) (z : ℂ) :
    Summable (fun k : ℕ => neumannKernelSourceMajorant g z (2 * k + 1)) := by
  have hs : Summable (neumannKernelSourceMajorant g z) := by
    change Summable (fun n : ℕ =>
      (2 * Real.exp (‖z‖ ^ 2 / 3) * Real.exp ((1 / 100 : ℝ) ^ 2 / 3)) *
        (‖z‖ * (1 / 100 : ℝ) / 2) ^ n / (n.factorial : ℝ))
    simpa only [mul_div_assoc] using (Real.summable_pow_div_factorial (‖z‖ * (1 / 100 : ℝ) / 2)).mul_left
      (2 * Real.exp (‖z‖ ^ 2 / 3) * Real.exp ((1 / 100 : ℝ) ^ 2 / 3))
  exact hs.comp_injective (by intro a b h; change 2 * a + 1 = 2 * b + 1 at h; omega)

set_option maxHeartbeats 1800000 in
lemma norm_neumannKernelSourceTerm_le {Y : ℝ} (g : LogTest Y) (z : ℂ) (k : ℕ) (u : ℝ) :
    ‖neumannKernelSourceTerm g z k u‖ ≤
      neumannKernelSourceMajorant g z (2 * k + 1) * ‖g.profile u‖ := by
  by_cases hu : g.profile u = 0
  · simp only [neumannKernelSourceTerm, hu, mul_zero, norm_zero, le_refl]
  have hu' : Real.exp u ≤ 1 / 100 := (g.window u hu).2.2
  have hy : ‖((Real.exp u : ℝ) : ℂ)‖ ≤ 1 / 100 := by
    simpa only [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos u)] using hu'
  have hh := norm_weightedJProduct_le (2 * k + 1) z (Real.exp u)
  rw [neumannKernelSourceTerm, norm_mul, norm_mul, show ‖(2 : ℂ)‖ = 2 by norm_num]
  apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
  apply (mul_le_mul_of_nonneg_left hh (by norm_num)).trans
  unfold neumannKernelSourceMajorant
  calc
    _ ≤ 2 * ((Real.exp (‖z‖ ^ 2 / 3) * Real.exp ((1 / 100 : ℝ) ^ 2 / 3)) *
        (‖z‖ * (1 / 100 : ℝ) / 2) ^ (2 * k + 1) / ((2 * k + 1).factorial : ℝ)) := by
      gcongr
    _ = _ := by ring

set_option maxHeartbeats 1800000 in
lemma neumannKernelSourceTerm_eq_const {Y : ℝ} (g : LogTest Y) (z : ℂ) (k : ℕ) :
    neumannKernelSourceTerm g z k = fun u : ℝ =>
      (2 * ((2 * k + 1 : ℕ) : ℂ) * nAtiveJNat (2 * k + 1) z) *
        (Complex.besselJ ((2 * k + 1 : ℕ) : ℂ) (Real.exp u) * g.profile u) := by
  funext u
  unfold neumannKernelSourceTerm weightedJProduct nAtiveJNat
  ring

set_option maxHeartbeats 1800000 in
lemma integrable_neumannKernelSourceTerm {Y : ℝ} (g : LogTest Y) (z : ℂ) (k : ℕ) :
    Integrable (neumannKernelSourceTerm g z k) := by
  rw [neumannKernelSourceTerm_eq_const]
  exact (besselIntegral_integrable g _).const_mul _

set_option maxHeartbeats 1800000 in
lemma integral_neumannKernelSourceTerm {Y : ℝ} (g : LogTest Y) (z : ℂ) (k : ℕ) :
    (∫ u : ℝ, neumannKernelSourceTerm g z k u) = neumannTerm g (2 * k + 1) z := by
  rw [neumannKernelSourceTerm_eq_const, integral_const_mul, ← holomorphicTransform_eq_logIntegral]
  unfold neumannTerm nAtiveJNat
  ring

set_option maxHeartbeats 1800000 in
lemma summable_integral_norm_neumannKernelSourceTerm {Y : ℝ} (g : LogTest Y) (z : ℂ) :
    Summable (fun k : ℕ => ∫ u : ℝ, ‖neumannKernelSourceTerm g z k u‖) := by
  have hD := derivativeBudget_nonneg g
  apply Summable.of_nonneg_of_le (fun k => integral_nonneg (fun _ => norm_nonneg _)) _
    ((summable_neumannKernelSourceMajorant g z).mul_right (derivativeBudget g))
  intro k
  have hM := neumannKernelSourceMajorant_nonneg g z (2 * k + 1)
  calc
    _ ≤ ∫ u : ℝ, neumannKernelSourceMajorant g z (2 * k + 1) * ‖g.profile u‖ := by
      exact integral_mono_ae (integrable_neumannKernelSourceTerm g z k).norm
        (g.integrable.norm.const_mul _) (Eventually.of_forall (norm_neumannKernelSourceTerm_le g z k))
    _ = neumannKernelSourceMajorant g z (2 * k + 1) * ∫ u : ℝ, ‖g.profile u‖ := integral_const_mul _ _
    _ ≤ _ := mul_le_mul_of_nonneg_left (integral_norm_le_derivativeBudget g) hM

set_option maxHeartbeats 1800000 in
theorem neumannProjection_eq_kernelIntegral {Y : ℝ} (g : LogTest Y) (z : ℂ) :
    neumannProjection g z = ∫ u : ℝ, neumannKernel z (Real.exp u) * g.profile u := by
  unfold neumannProjection
  simp_rw [← integral_neumannKernelSourceTerm g z]
  rw [integral_tsum_of_summable_integral_norm
    (integrable_neumannKernelSourceTerm g z) (summable_integral_norm_neumannKernelSourceTerm g z)]
  apply integral_congr_ae
  apply Eventually.of_forall
  intro u
  simp only [neumannKernelSourceTerm, neumannKernel, tsum_mul_right]

set_option maxHeartbeats 1800000 in
theorem neumannProjection_eq_lommelIntegral {Y : ℝ} (g : LogTest Y) {x : ℝ} (hx : 0 < x) :
    neumannProjection g x = ∫ u : ℝ,
      (((x : ℂ) * (Real.exp u : ℂ) *
          ((x : ℂ) * nAtiveJNat 1 x * nAtiveJNat 0 (Real.exp u) -
            (Real.exp u : ℂ) * nAtiveJNat 0 x * nAtiveJNat 1 (Real.exp u))) /
        ((x : ℂ) ^ 2 - (Real.exp u : ℂ) ^ 2)) * g.profile u := by
  rw [neumannProjection_eq_kernelIntegral]
  apply integral_congr_ae
  filter_upwards [volume.ae_ne (Real.log x)] with u hu
  have hxy : (x : ℂ) ^ 2 ≠ (Real.exp u : ℂ) ^ 2 := by
    intro h
    have hR : x ^ 2 = (Real.exp u) ^ 2 := by exact_mod_cast h
    have he : Real.exp u = x := by nlinarith [Real.exp_pos u]
    have hh := congrArg Real.log he
    exact hu (by simpa only [Real.log_exp] using hh)
  rw [neumannKernel_eq_lommel (Complex.ofReal_ne_zero.mpr hx.ne')
    (Complex.ofReal_ne_zero.mpr (Real.exp_pos u).ne') hxy]

end

end Erdos287.KuznetsovRadial
end

-- Source: Erdos287/KuznetsovRadial/SameSignHankelProjection.lean (github.com/Galuisss/erdos-287-lean) ; modified
section
namespace Erdos287.KuznetsovRadial

noncomputable section

open MeasureTheory Set Filter BesselTransform
open scoped Topology


set_option maxHeartbeats 1800000 in
lemma continuous_nAtiveJNat (n : ℕ) : Continuous (nAtiveJNat n) := by
  apply Differentiable.continuous (𝕜 := ℂ)
  intro z
  convert! (Complex.analyticAt_besselJ_int (n : ℤ) z).differentiableAt using 1

set_option maxHeartbeats 1800000 in
def hankelLommelPrimitive (x y z : ℂ) : ℂ :=
  (x * z) * nAtiveJNat 1 (x * z) * nAtiveJNat 0 (y * z) -
    (y * z) * nAtiveJNat 1 (y * z) * nAtiveJNat 0 (x * z)

set_option maxHeartbeats 1800000 in
lemma hasDerivAt_hankelLommelPrimitive (x y z : ℂ) :
    HasDerivAt (hankelLommelPrimitive x y)
      (z * (x ^ 2 - y ^ 2) * nAtiveJNat 0 (x * z) * nAtiveJNat 0 (y * z)) z := by
  have hx := (hasDerivAt_mul_nAtiveJNat_one (x * z)).comp z ((hasDerivAt_id z).const_mul x)
  have hy := (hasDerivAt_mul_nAtiveJNat_one (y * z)).comp z ((hasDerivAt_id z).const_mul y)
  have hx0 := (hasDerivAt_nAtiveJNat_zero (x * z)).comp z ((hasDerivAt_id z).const_mul x)
  have hy0 := (hasDerivAt_nAtiveJNat_zero (y * z)).comp z ((hasDerivAt_id z).const_mul y)
  have hh := (hx.mul hy0).sub (hy.mul hx0)
  simp only [Function.comp_def, Pi.mul_apply, id_eq] at hh
  change HasDerivAt (hankelLommelPrimitive x y) _ z at hh
  apply hh.congr_deriv
  ring

set_option maxHeartbeats 1800000 in
def hankelZeroLowKernel (x y : ℂ) : ℂ :=
  ∫ r : ℝ in 0..1, (r : ℂ) * nAtiveJNat 0 (x * r) * nAtiveJNat 0 (y * r)

set_option maxHeartbeats 1800000 in
theorem hankelZeroLowKernel_lommel (x y : ℂ) :
    (x ^ 2 - y ^ 2) * hankelZeroLowKernel x y =
      x * nAtiveJNat 1 x * nAtiveJNat 0 y - y * nAtiveJNat 0 x * nAtiveJNat 1 y := by
  have hd (r : ℝ) : HasDerivAt (fun s : ℝ => hankelLommelPrimitive x y s)
      ((r : ℂ) * (x ^ 2 - y ^ 2) * nAtiveJNat 0 (x * r) * nAtiveJNat 0 (y * r)) r :=
    (hasDerivAt_hankelLommelPrimitive x y r).comp_ofReal
  have hJ0 := continuous_nAtiveJNat 0
  have hc : Continuous (fun r : ℝ =>
      (r : ℂ) * (x ^ 2 - y ^ 2) * nAtiveJNat 0 (x * r) * nAtiveJNat 0 (y * r)) := by fun_prop
  calc
    _ = ∫ r : ℝ in 0..1,
        (r : ℂ) * (x ^ 2 - y ^ 2) * nAtiveJNat 0 (x * r) * nAtiveJNat 0 (y * r) := by
      rw [hankelZeroLowKernel, ← intervalIntegral.integral_const_mul]
      apply intervalIntegral.integral_congr
      intro r _
      ring
    _ = hankelLommelPrimitive x y 1 - hankelLommelPrimitive x y 0 :=
      intervalIntegral.integral_eq_sub_of_hasDerivAt (fun r _ => hd r) (hc.intervalIntegrable _ _)
    _ = _ := by simp only [hankelLommelPrimitive, mul_one, mul_zero, zero_mul, sub_self, sub_zero]; ring

set_option maxHeartbeats 1800000 in
theorem neumannKernel_eq_hankelZeroLowKernel {x y : ℂ} (hx : x ≠ 0) (hy : y ≠ 0)
    (hxy : x ^ 2 ≠ y ^ 2) :
    neumannKernel x y = x * y * hankelZeroLowKernel x y := by
  apply mul_left_cancel₀ (sub_ne_zero.mpr hxy)
  rw [neumannKernel_lommel hx hy]
  calc
    _ = x * y * ((x ^ 2 - y ^ 2) * hankelZeroLowKernel x y) := by rw [hankelZeroLowKernel_lommel]
    _ = _ := by ring

set_option maxHeartbeats 1800000 in
theorem neumannProjection_eq_hankelZeroLowIntegral {Y : ℝ} (g : LogTest Y) {x : ℝ} (hx : 0 < x) :
    neumannProjection g x = ∫ u : ℝ,
      ((x : ℂ) * (Real.exp u : ℂ) * hankelZeroLowKernel x (Real.exp u)) * g.profile u := by
  rw [neumannProjection_eq_kernelIntegral]
  apply integral_congr_ae
  filter_upwards [volume.ae_ne (Real.log x)] with u hu
  have hxy : (x : ℂ) ^ 2 ≠ (Real.exp u : ℂ) ^ 2 := by
    intro h
    have hR : x ^ 2 = (Real.exp u) ^ 2 := by exact_mod_cast h
    have he : Real.exp u = x := by nlinarith [Real.exp_pos u]
    have hh := congrArg Real.log he
    exact hu (by simpa only [Real.log_exp] using hh)
  rw [neumannKernel_eq_hankelZeroLowKernel (Complex.ofReal_ne_zero.mpr hx.ne')
    (Complex.ofReal_ne_zero.mpr (Real.exp_pos u).ne') hxy]

end

end Erdos287.KuznetsovRadial
end

-- Source: Erdos287/KuznetsovRadial/SameSignPoisson.lean (github.com/Galuisss/erdos-287-lean) ; modified
section
namespace Erdos287.KuznetsovRadial

noncomputable section

open MeasureTheory Set Filter BesselTransform HolomorphicPoincare
open scoped Topology


set_option maxHeartbeats 1800000 in
lemma integral_sin_even_factorial (n : ℕ) :
    (∫ θ : ℝ in 0..Real.pi, Real.sin θ ^ (2 * n)) =
      Real.pi * ((2 * n).factorial : ℝ) / ((4 : ℝ) ^ n * (n.factorial : ℝ) ^ 2) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have he : 2 * (n + 1) = 2 * n + 2 := by omega
    rw [he, integral_sin_pow, ih]
    simp only [Real.sin_zero, Real.sin_pi, zero_pow (by omega : 2 * n + 1 ≠ 0),
      zero_mul, sub_self, zero_div, zero_add]
    rw [show 2 * n + 2 = (2 * n + 1) + 1 by omega, Nat.factorial_succ,
      Nat.factorial_succ, Nat.factorial_succ]
    push_cast
    rw [pow_succ]
    field_simp
    <;> ring

set_option maxHeartbeats 1800000 in
def jZeroPoissonTerm (z : ℂ) (n : ℕ) (θ : ℝ) : ℂ :=
  (-1 : ℂ) ^ n * (z * (Real.sin θ : ℂ)) ^ (2 * n) / ((2 * n).factorial : ℂ)

set_option maxHeartbeats 1800000 in
lemma norm_jZeroPoissonTerm_le (z : ℂ) (n : ℕ) (θ : ℝ) :
    ‖jZeroPoissonTerm z n θ‖ ≤ ‖z‖ ^ (2 * n) / ((2 * n).factorial : ℝ) := by
  have hs : ‖((Real.sin θ : ℝ) : ℂ)‖ ≤ 1 := by
    simpa only [Complex.norm_real, Real.norm_eq_abs] using Real.abs_sin_le_one θ
  rw [jZeroPoissonTerm, norm_div, norm_mul, norm_pow, norm_pow, norm_neg, norm_one,
    one_pow, one_mul, norm_mul, Complex.norm_natCast]
  gcongr
  exact mul_le_of_le_one_right (norm_nonneg z) hs

set_option maxHeartbeats 1800000 in
lemma integrable_jZeroPoissonTerm (z : ℂ) (n : ℕ) :
    IntegrableOn (jZeroPoissonTerm z n) (Ioc (0 : ℝ) Real.pi) := by
  apply (intervalIntegrable_iff_integrableOn_Ioc_of_le Real.pi_pos.le).mp
  apply Continuous.intervalIntegrable
  unfold jZeroPoissonTerm
  fun_prop

set_option maxHeartbeats 1800000 in
lemma integral_jZeroPoissonTerm (z : ℂ) (n : ℕ) :
    (∫ θ : ℝ in Ioc 0 Real.pi, jZeroPoissonTerm z n θ) =
      (Real.pi : ℂ) * natBesselSeriesTerm 0 n (-(z / 2) ^ 2) := by
  rw [← intervalIntegral.integral_of_le Real.pi_pos.le]
  have he : jZeroPoissonTerm z n = fun θ : ℝ =>
      ((-1 : ℂ) ^ n * z ^ (2 * n) / ((2 * n).factorial : ℂ)) *
        ((Real.sin θ : ℂ) ^ (2 * n)) := by
    funext θ
    unfold jZeroPoissonTerm
    rw [mul_pow]
    ring
  rw [he, intervalIntegral.integral_const_mul]
  have hm : (∫ θ : ℝ in 0..Real.pi, (Real.sin θ : ℂ) ^ (2 * n)) =
      (((Real.pi * ((2 * n).factorial : ℝ) / ((4 : ℝ) ^ n * (n.factorial : ℝ) ^ 2)) : ℝ) : ℂ) := by
    simp_rw [← Complex.ofReal_pow]
    rw [intervalIntegral.integral_ofReal, integral_sin_even_factorial]
  rw [hm]
  have hfact : ((2 * n).factorial : ℂ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero _
  have hn : (n.factorial : ℂ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero _
  have hp : (-(z / 2) ^ 2) ^ n = (-1 : ℂ) ^ n * z ^ (2 * n) / (4 : ℂ) ^ n := by
    rw [show -(z / 2) ^ 2 = (-1 : ℂ) * z ^ 2 / 4 by ring, div_pow, mul_pow, ← pow_mul]
  unfold natBesselSeriesTerm
  simp only [zero_add, Complex.ofReal_div, Complex.ofReal_mul, Complex.ofReal_pow,
    Complex.ofReal_natCast, Complex.ofReal_ofNat, hp]
  field_simp
  <;> ring

set_option maxHeartbeats 1800000 in
lemma summable_integral_norm_jZeroPoissonTerm (z : ℂ) :
    Summable (fun n : ℕ => ∫ θ : ℝ in Ioc 0 Real.pi, ‖jZeroPoissonTerm z n θ‖) := by
  have hs := ((Real.summable_pow_div_factorial ‖z‖).comp_injective
    (by intro a b h; change 2 * a = 2 * b at h; omega)).mul_right Real.pi
  apply Summable.of_nonneg_of_le (fun _ => integral_nonneg (fun _ => norm_nonneg _)) _ hs
  intro n
  calc
    _ ≤ ∫ _θ : ℝ in Ioc 0 Real.pi, ‖z‖ ^ (2 * n) / ((2 * n).factorial : ℝ) :=
      integral_mono_ae (integrable_jZeroPoissonTerm z n).norm
        (integrableOn_const (by simp [Real.pi_pos.ne']))
          (Eventually.of_forall (norm_jZeroPoissonTerm_le z n))
    _ = _ := by simp [Measure.real, Real.volume_Ioc, Real.pi_pos.le]; ring

set_option maxHeartbeats 1800000 in
theorem integral_cos_sin_eq_nAtiveJNat_zero (z : ℂ) :
    (∫ θ : ℝ in 0..Real.pi, Complex.cos (z * (Real.sin θ : ℂ))) =
      (Real.pi : ℂ) * nAtiveJNat 0 z := by
  rw [intervalIntegral.integral_of_le Real.pi_pos.le]
  have hh := integral_tsum_of_summable_integral_norm
    (integrable_jZeroPoissonTerm z) (summable_integral_norm_jZeroPoissonTerm z)
  have hsum (θ : ℝ) : (∑' n : ℕ, jZeroPoissonTerm z n θ) = Complex.cos (z * (Real.sin θ : ℂ)) :=
    (Complex.hasSum_cos _).tsum_eq
  simp_rw [hsum, integral_jZeroPoissonTerm] at hh
  rw [tsum_mul_left] at hh
  rw [nAtiveJNat_eq_series, pow_zero, one_mul]
  exact hh.symm

set_option maxHeartbeats 1800000 in
theorem nAtiveJNat_zero_real_integral (x : ℝ) :
    nAtiveJNat 0 x =
      (((Real.pi)⁻¹ * ∫ θ : ℝ in 0..Real.pi, Real.cos (x * Real.sin θ) : ℝ) : ℂ) := by
  have hh := integral_cos_sin_eq_nAtiveJNat_zero x
  have hreal : (∫ θ : ℝ in 0..Real.pi, Complex.cos ((x : ℂ) * (Real.sin θ : ℂ))) =
      ((∫ θ : ℝ in 0..Real.pi, Real.cos (x * Real.sin θ) : ℝ) : ℂ) := by
    simp_rw [← Complex.ofReal_mul, ← Complex.ofReal_cos]
    exact intervalIntegral.integral_ofReal
  rw [hreal] at hh
  have hπ : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  push_cast
  rw [hh]
  field_simp

set_option maxHeartbeats 1800000 in
theorem norm_nAtiveJNat_zero_real_le_one (x : ℝ) : ‖nAtiveJNat 0 x‖ ≤ 1 := by
  have hb : ‖∫ θ : ℝ in 0..Real.pi,
      Complex.cos ((x : ℂ) * (Real.sin θ : ℂ))‖ ≤ Real.pi := by
    have hh := intervalIntegral.norm_integral_le_of_norm_le_const
      (a := 0) (b := Real.pi) (C := 1) (f := fun θ : ℝ =>
        Complex.cos ((x : ℂ) * (Real.sin θ : ℂ))) (fun θ _ => by
          rw [← Complex.ofReal_mul, ← Complex.ofReal_cos, Complex.norm_real, Real.norm_eq_abs]
          exact Real.abs_cos_le_one _)
    simpa only [sub_zero, abs_of_pos Real.pi_pos, one_mul] using hh
  rw [integral_cos_sin_eq_nAtiveJNat_zero, norm_mul, Complex.norm_of_nonneg Real.pi_pos.le] at hb
  exact (mul_le_mul_iff_right₀ Real.pi_pos).mp (by simpa only [mul_one] using hb)

end

end Erdos287.KuznetsovRadial
end

-- Source: Erdos287/KuznetsovRadial/SameSignAngular.lean (github.com/Galuisss/erdos-287-lean) ; modified
section
namespace Erdos287.KuznetsovRadial

noncomputable section

open MeasureTheory Set Filter
open scoped Topology


set_option maxHeartbeats 1800000 in
lemma integral_cos_cos_eq_nAtiveJNat_zero (z : ℂ) :
    (∫ θ : ℝ in 0..Real.pi, Complex.cos (z * (Real.cos θ : ℂ))) =
      (Real.pi : ℂ) * nAtiveJNat 0 z := by
  let f : ℝ → ℂ := fun θ => Complex.cos (z * (Real.sin θ : ℂ))
  have hp : Function.Periodic f Real.pi := by
    intro θ
    simp only [f, Real.sin_add_pi, Complex.ofReal_neg, mul_neg, Complex.cos_neg]
  have he : (fun θ : ℝ => Complex.cos (z * (Real.cos θ : ℂ))) =
      fun θ : ℝ => f (θ + Real.pi / 2) := by
    funext θ
    simp only [f, Real.sin_add_pi_div_two]
  rw [he, intervalIntegral.integral_comp_add_right]
  have hh := hp.intervalIntegral_add_eq (Real.pi / 2) 0
  have hbounds : Real.pi + Real.pi / 2 = Real.pi / 2 + Real.pi := by ring
  rw [zero_add, hbounds]
  rw [hh]
  simpa only [f, zero_add] using integral_cos_sin_eq_nAtiveJNat_zero z

set_option maxHeartbeats 1800000 in
lemma integral_sin_cos_eq_zero (z : ℂ) :
    (∫ θ : ℝ in 0..Real.pi, Complex.sin (z * (Real.cos θ : ℂ))) = 0 := by
  let f : ℝ → ℂ := fun θ => Complex.sin (z * (Real.cos θ : ℂ))
  have he (θ : ℝ) : f (Real.pi - θ) = -f θ := by
    simp only [f, Real.cos_pi_sub, Complex.ofReal_neg, mul_neg, Complex.sin_neg]
  have hh := intervalIntegral.integral_comp_sub_left (a := 0) (b := Real.pi) f Real.pi
  simp_rw [he] at hh
  rw [intervalIntegral.integral_neg] at hh
  simp only [sub_self, sub_zero] at hh
  change (∫ θ : ℝ in 0..Real.pi, f θ) = 0
  linear_combination -hh / 2

set_option maxHeartbeats 1800000 in
lemma integral_exp_cos_half (z : ℂ) :
    (∫ θ : ℝ in 0..Real.pi, Complex.exp ((z * (Real.cos θ : ℂ)) * Complex.I)) =
      (Real.pi : ℂ) * nAtiveJNat 0 z := by
  simp_rw [Complex.exp_mul_I]
  rw [intervalIntegral.integral_add, intervalIntegral.integral_mul_const,
    integral_sin_cos_eq_zero, zero_mul, add_zero, integral_cos_cos_eq_nAtiveJNat_zero]
  · exact (by fun_prop : Continuous (fun θ : ℝ => Complex.cos (z * (Real.cos θ : ℂ)))).intervalIntegrable _ _
  · exact (by fun_prop : Continuous (fun θ : ℝ => Complex.sin (z * (Real.cos θ : ℂ)) * Complex.I)).intervalIntegrable _ _

set_option maxHeartbeats 1800000 in
theorem integral_exp_cos_eq_nAtiveJNat_zero (z : ℂ) :
    (∫ θ : ℝ in -Real.pi..Real.pi, Complex.exp ((z * (Real.cos θ : ℂ)) * Complex.I)) =
      (2 * Real.pi : ℂ) * nAtiveJNat 0 z := by
  let f : ℝ → ℂ := fun θ => Complex.exp ((z * (Real.cos θ : ℂ)) * Complex.I)
  have hc : Continuous f := by fun_prop
  have he : (∫ θ : ℝ in -Real.pi..0, f θ) = ∫ θ : ℝ in 0..Real.pi, f θ := by
    have hh := intervalIntegral.integral_comp_neg (a := 0) (b := Real.pi) f
    simpa only [f, Real.cos_neg, neg_zero] using hh.symm
  rw [← intervalIntegral.integral_add_adjacent_intervals
    (hc.intervalIntegrable (-Real.pi) 0) (hc.intervalIntegrable 0 Real.pi), he]
  change (∫ θ : ℝ in 0..Real.pi, f θ) + (∫ θ : ℝ in 0..Real.pi, f θ) = _
  rw [show (∫ θ : ℝ in 0..Real.pi, f θ) = (Real.pi : ℂ) * nAtiveJNat 0 z by
    exact integral_exp_cos_half z]
  push_cast
  ring

end

end Erdos287.KuznetsovRadial
end

-- Source: Erdos287/KuznetsovRadial/SameSignRadialSource.lean (github.com/Galuisss/erdos-287-lean) ; modified
section
namespace Erdos287.KuznetsovRadial

noncomputable section

open MeasureTheory Set Filter BesselTransform SpectralProbe FourierTransform
open scoped Topology ContDiff FourierTransform


set_option maxHeartbeats 1800000 in
def radialHankelSource {Y : ℝ} (g : LogTest Y) (z : ℂ) : ℂ :=
  g.physical ‖z‖ / (‖z‖ : ℂ)

set_option maxHeartbeats 1800000 in
theorem radialHankelSource_contDiff {Y : ℝ} (g : LogTest Y) (hY : 0 < Y) :
    ContDiff ℝ ∞ (radialHankelSource g) := by
  apply contDiff_iff_contDiffAt.mpr
  intro z
  rcases eq_or_ne z 0 with rfl | hz
  · have hl : 0 < Real.exp (-10) / Y := div_pos (Real.exp_pos _) hY
    have he : radialHankelSource g =ᶠ[𝓝 (0 : ℂ)] 0 := by
      filter_upwards [Metric.ball_mem_nhds (0 : ℂ) hl] with w hw
      have hw' : ‖w‖ < Real.exp (-10) / Y := by simpa only [Metric.mem_ball, dist_zero_right] using hw
      have hg : g.physical ‖w‖ = 0 := by
        by_contra hh
        exact not_le_of_gt hw' (logTest_physical_support g hY hh).1
      simp only [radialHankelSource, hg, zero_div, Pi.zero_apply]
    exact contDiffAt_const.congr_of_eventuallyEq he
  · have hn : ContDiffAt ℝ ∞ (fun w : ℂ => ‖w‖) z := contDiffAt_norm ℝ hz
    have hf := (logTest_physical_contDiff g hY).contDiffAt.comp z hn
    have hd := Complex.ofRealCLM.contDiff.contDiffAt.comp z hn
    convert! hf.mul (hd.inv (Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hz))) using 1
      <;> simp only [Function.comp_apply, radialHankelSource, div_eq_mul_inv, Pi.inv_apply]

set_option maxHeartbeats 1800000 in
theorem radialHankelSource_hasCompactSupport {Y : ℝ} (g : LogTest Y) (hY : 0 < Y) :
    HasCompactSupport (radialHankelSource g) := by
  apply HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0 : ℂ) (Real.exp 10 / Y))
  intro z hz
  have hφ : g.physical ‖z‖ ≠ 0 := by
    intro hh
    exact hz (by simp only [radialHankelSource, hh, zero_div])
  simpa only [Metric.mem_closedBall, dist_zero_right] using (logTest_physical_support g hY hφ).2.1

set_option maxHeartbeats 1800000 in
def radialHankelSchwartz {Y : ℝ} (g : LogTest Y) (hY : 0 < Y) : SchwartzMap ℂ ℂ :=
  (radialHankelSource_hasCompactSupport g hY).toSchwartzMap (radialHankelSource_contDiff g hY)

set_option maxHeartbeats 1800000 in
lemma radialHankelSchwartz_apply {Y : ℝ} (g : LogTest Y) (hY : 0 < Y) (z : ℂ) :
    radialHankelSchwartz g hY z = g.physical ‖z‖ / (‖z‖ : ℂ) := rfl

set_option maxHeartbeats 1800000 in
lemma radialHankelSchwartz_real {Y : ℝ} (g : LogTest Y) (hY : 0 < Y) {x : ℝ} (hx : 0 ≤ x) :
    radialHankelSchwartz g hY x = g.physical x / (x : ℂ) := by
  rw [radialHankelSchwartz_apply, Complex.norm_of_nonneg hx]

set_option maxHeartbeats 1800000 in
lemma radialHankelSchwartz_norm {Y : ℝ} (g : LogTest Y) (hY : 0 < Y) (z : ℂ) :
    radialHankelSchwartz g hY (‖z‖ : ℝ) = radialHankelSchwartz g hY z := by
  rw [radialHankelSchwartz_real g hY (norm_nonneg z)]
  rfl

end

end Erdos287.KuznetsovRadial
end

-- Source: Erdos287/KuznetsovRadial/GramIdentity.lean (github.com/Galuisss/erdos-287-lean) ; modified
section
noncomputable section

open MeasureTheory Set Filter
open scoped Topology ComplexConjugate

namespace Erdos287.KuznetsovRadial

open SpectralResolution MaassPoincare

end Erdos287.KuznetsovRadial
end
end

-- Source: Erdos287/KuznetsovRadial/ScaledGramIdentity.lean (github.com/Galuisss/erdos-287-lean) ; modified
section
noncomputable section

open MeasureTheory Set Filter
open scoped Topology ComplexConjugate

namespace Erdos287.KuznetsovRadial

open SpectralResolution MaassPoincare PoincareBound

def nAtiveProbeSpectralVector {N : ℕ} (hN : 0 < N) (T : ℝ) (n : ℤ) (hn : n ≠ 0)
    (g : ℝ → ℂ) : Lp ℂ 2 (quotientArea N) :=
  complexContinuousCalculus (bandLaplacian hN T) (bandLaplacian_isSelfAdjoint hN T)
    (nAtiveProbeProfile (operatorCoordinate (bandLaplacian hN T)) g) (bandRadialCoefficient hN T n hn)

lemma nAtiveProbeSpectralVector_tendsto {N : ℕ} (hN : 0 < N) (n : ℤ) (hn : n ≠ 0)
    {g : ℝ → ℂ} (hg : Continuous g) {l U : ℝ} (hl : 0 < l)
    (hgcut : ∀ s, g s ≠ 0 → l ≤ s ∧ s ≤ U) {b B : ℝ} (hb : 0 < b)
    (hcut : ∀ y, sqrtProfile g (n.natAbs : ℝ) y ≠ 0 → b ≤ y ∧ y ≤ B) :
    Tendsto (fun j : ℕ => nAtiveProbeSpectralVector hN (j : ℝ) n hn g) atTop
      (𝓝 (poincareL2 hN n (sqrtProfile_continuous hg _) hb hcut)) := by
  have he (j : ℕ) := band_project_scaledPoincare_eq_nAtive_calculus hN (j : ℝ) n hn hg hl hgcut hb hcut
  simpa only [he, nAtiveProbeSpectralVector] using
    surface_band_tendsto hN (poincareL2 hN n (sqrtProfile_continuous hg _) hb hcut)

theorem nAtiveK_scaled_gram_diGeometric {N : ℕ} (hN : 0 < N) (n m : ℤ) (hn : n ≠ 0) (hm : m ≠ 0)
    {g h : ℝ → ℂ} (hg : Continuous g) (hh : Continuous h)
    {l U k V : ℝ} (hl : 0 < l) (hk : 0 < k)
    (hgcut : ∀ s, g s ≠ 0 → l ≤ s ∧ s ≤ U)
    (hhcut : ∀ s, h s ≠ 0 → k ≤ s ∧ s ≤ V)
    {b B c C : ℝ} (hb : 0 < b) (hc : 0 < c)
    (hφcut : ∀ y, sqrtProfile g (n.natAbs : ℝ) y ≠ 0 → b ≤ y ∧ y ≤ B)
    (hψcut : ∀ y, sqrtProfile h (m.natAbs : ℝ) y ≠ 0 → c ≤ y ∧ y ≤ C) :
    Tendsto (fun j : ℕ => inner ℂ
      (nAtiveProbeSpectralVector hN (j : ℝ) m hm h)
      (nAtiveProbeSpectralVector hN (j : ℝ) n hn g)) atTop
      (𝓝 ((if n = m then (∫ r in Ioi (0 : ℝ), (1 / r : ℝ) • (g r * conj (h r))) else 0) +
        ∑ q ∈ activeModuliFinset N hb hc,
          conj (Kloosterman.sum q.val (n : ZMod q.val) (m : ZMod q.val)) *
            ((1 / (q.val : ℝ) : ℝ) • diGeometricProfile g h (n.sign : ℝ) (m.sign : ℝ)
              (4 * Real.pi * Real.sqrt ((n.natAbs : ℝ) * (m.natAbs : ℝ)) / q.val)))) := by
  have hs : Tendsto (fun j : ℕ => inner ℂ
      (nAtiveProbeSpectralVector hN (j : ℝ) m hm h)
      (nAtiveProbeSpectralVector hN (j : ℝ) n hn g)) atTop
      (𝓝 (inner ℂ (poincareL2 hN m (sqrtProfile_continuous hh _) hc hψcut)
        (poincareL2 hN n (sqrtProfile_continuous hg _) hb hφcut))) :=
    (nAtiveProbeSpectralVector_tendsto hN m hm hh hk hhcut hc hψcut).inner
      (nAtiveProbeSpectralVector_tendsto hN n hn hg hl hgcut hb hφcut)
  rw [poincareL2_inner_geometric_kloosterman hN n m (sqrtProfile_continuous hg _)
    (sqrtProfile_continuous hh _) hb hc hφcut hψcut] at hs
  have hdiag : (if n = m then diagonalGram (sqrtProfile g (n.natAbs : ℝ))
      (sqrtProfile h (m.natAbs : ℝ)) else 0) =
      (if n = m then (∫ r in Ioi (0 : ℝ), (1 / r : ℝ) • (g r * conj (h r))) else 0) := by
    by_cases he : n = m
    · subst m
      rw [ite_eq_left rfl, ite_eq_left rfl, diagonalGram_sqrtProfile g h
        (show (0 : ℝ) < n.natAbs by exact_mod_cast Int.natAbs_pos.mpr hn)]
    · simp only [he, ↓reduceIte]
  rw [hdiag] at hs
  have hmod (q : Modulus N) := modulusGram_scaled_eq_diGeometricProfile n m hn hm g h q.val
    (Nat.pos_of_ne_zero (NeZero.ne q.val))
  simpa only [hmod] using hs

end Erdos287.KuznetsovRadial
end
end

-- Source: Erdos287/KuznetsovRadial/SameSignKBoundary.lean (github.com/Galuisss/erdos-287-lean) ; modified
section
namespace Erdos287.KuznetsovRadial

noncomputable section

open MeasureTheory Set Filter BesselTransform BesselSeries
open scoped Topology


set_option maxHeartbeats 700000 in
lemma cpow_mul_positive_real (z ν : ℂ) (hz : z ≠ 0) {x : ℝ} (hx : 0 < x) :
    (z * (x : ℂ)) ^ ν = z ^ ν * (x : ℂ) ^ ν := by
  have hxC : (x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hx.ne'
  rw [Complex.cpow_def_of_ne_zero (mul_ne_zero hz hxC), Complex.log_mul_ofReal x hx z hz,
    Complex.cpow_def_of_ne_zero hz, Complex.cpow_def_of_ne_zero hxC, ← Complex.ofReal_log hx.le,
    (add_mul), Complex.exp_add]
  ring

set_option maxHeartbeats 700000 in
lemma nAtiveI_rotate_pos (ν : ℂ) {x : ℝ} (hx : 0 < x) :
    I ν (Complex.I * (x : ℂ)) =
      Complex.exp (((Real.pi : ℂ) / 2) * Complex.I * ν) * Complex.besselJ ν x := by
  have hx2 : 0 < x / 2 := by positivity
  have he : Complex.I * (x : ℂ) / 2 = Complex.I * ((x / 2 : ℝ) : ℂ) := by push_cast; ring
  have he' : (x : ℂ) / 2 = ((x / 2 : ℝ) : ℂ) := by push_cast; rfl
  unfold I Complex.besselJ
  rw [he, he', cpow_mul_positive_real Complex.I ν Complex.I_ne_zero hx2,
    Complex.cpow_def_of_ne_zero Complex.I_ne_zero, Complex.log_I, mul_pow, Complex.I_sq,
    neg_one_mul]
  ring

set_option maxHeartbeats 700000 in
lemma nAtiveI_rotate_neg (ν : ℂ) {x : ℝ} (hx : 0 < x) :
    I ν (-Complex.I * (x : ℂ)) =
      Complex.exp (-(((Real.pi : ℂ) / 2) * Complex.I * ν)) * Complex.besselJ ν x := by
  have hx2 : 0 < x / 2 := by positivity
  have he : -Complex.I * (x : ℂ) / 2 = -Complex.I * ((x / 2 : ℝ) : ℂ) := by push_cast; ring
  have he' : (x : ℂ) / 2 = ((x / 2 : ℝ) : ℂ) := by push_cast; rfl
  unfold I Complex.besselJ
  rw [he, he', cpow_mul_positive_real (-Complex.I) ν (neg_ne_zero.mpr Complex.I_ne_zero) hx2,
    Complex.cpow_def_of_ne_zero (neg_ne_zero.mpr Complex.I_ne_zero), Complex.log_neg_I,
    mul_pow, neg_sq, Complex.I_sq, neg_one_mul]
  rw [show (-((Real.pi : ℂ) / 2)) * Complex.I * ν =
    -(((Real.pi : ℂ) / 2) * Complex.I * ν) by ring]
  ring

set_option maxHeartbeats 700000 in
def nAtiveKContinuation (ν z : ℂ) : ℂ :=
  (Real.pi : ℂ) / (2 * Complex.sin ((Real.pi : ℂ) * ν)) * (I (-ν) z - I ν z)

set_option maxHeartbeats 700000 in
theorem nAtiveKContinuation_eq_K {ν : ℂ} (hν : ν ∈ BesselConnection.orderStrip)
    (hs : Complex.sin ((Real.pi : ℂ) * ν) ≠ 0) {x : ℝ} (hx : 0 < x) (hx' : x < 1 / 4) :
    nAtiveKContinuation ν x = K ν x :=
  (BesselConnection.K_eq_I_connection hν hs hx hx').symm

set_option maxHeartbeats 700000 in
lemma exp_pair_eq_two_cos (z : ℂ) :
    Complex.exp (z * Complex.I) + Complex.exp (-(z * Complex.I)) = 2 * Complex.cos z := by
  rw [← Complex.cosh_mul_I]
  simp only [Complex.cosh]
  ring

set_option maxHeartbeats 700000 in
theorem nAtiveKContinuation_rotated_sum {ν : ℂ}
    (hs : Complex.sin ((Real.pi : ℂ) * ν) ≠ 0) {x : ℝ} (hx : 0 < x) :
    nAtiveKContinuation ν (Complex.I * (x : ℂ)) +
      nAtiveKContinuation ν (-Complex.I * (x : ℂ)) =
        (Real.pi : ℂ) / (2 * Complex.sin ((Real.pi : ℂ) * ν / 2)) *
          (Complex.besselJ (-ν) x - Complex.besselJ ν x) := by
  have hdouble : Complex.sin ((Real.pi : ℂ) * ν) =
      2 * Complex.sin ((Real.pi : ℂ) * ν / 2) * Complex.cos ((Real.pi : ℂ) * ν / 2) := by
    calc
      _ = Complex.sin (2 * ((Real.pi : ℂ) * ν / 2)) := by congr 1; ring
      _ = _ := Complex.sin_two_mul _
  have hs' : Complex.sin ((Real.pi : ℂ) * ν / 2) ≠ 0 := by
    intro hh
    exact hs (by rw [hdouble, hh]; ring)
  have hc : Complex.cos ((Real.pi : ℂ) * ν / 2) ≠ 0 := by
    intro hh
    exact hs (by rw [hdouble, hh]; ring)
  unfold nAtiveKContinuation
  rw [nAtiveI_rotate_pos (-ν) hx, nAtiveI_rotate_pos ν hx,
    nAtiveI_rotate_neg (-ν) hx, nAtiveI_rotate_neg ν hx]
  have ha : (Real.pi : ℂ) / 2 * Complex.I * ν = ((Real.pi : ℂ) * ν / 2) * Complex.I := by ring
  have ha' : (Real.pi : ℂ) / 2 * Complex.I * (-ν) = -(((Real.pi : ℂ) * ν / 2) * Complex.I) := by ring
  rw [ha, ha', neg_neg]
  calc
    _ = (Real.pi : ℂ) / (2 * Complex.sin ((Real.pi : ℂ) * ν)) *
        (Complex.exp (((Real.pi : ℂ) * ν / 2) * Complex.I) +
          Complex.exp (-(((Real.pi : ℂ) * ν / 2) * Complex.I))) *
            (Complex.besselJ (-ν) x - Complex.besselJ ν x) := by ring
    _ = _ := by
      rw [exp_pair_eq_two_cos, hdouble]
      field_simp
      <;> ring

set_option maxHeartbeats 700000 in
theorem nAtiveKContinuation_rotated_sum_sameSign {t : ℂ} (ht : t ≠ 0)
    (hs : Complex.sin ((Real.pi : ℂ) * (2 * Complex.I * t)) ≠ 0) {x : ℝ} (hx : 0 < x) :
    nAtiveKContinuation (2 * Complex.I * t) (Complex.I * (x : ℂ)) +
      nAtiveKContinuation (2 * Complex.I * t) (-Complex.I * (x : ℂ)) = -sameSignKernel t x := by
  rw [nAtiveKContinuation_rotated_sum hs hx, sameSignKernel, ite_eq_right ht]
  rw [show (Real.pi : ℂ) * (2 * Complex.I * t) / 2 = ((Real.pi : ℂ) * t) * Complex.I by ring,
    Complex.sin_mul_I]
  simp only [div_eq_mul_inv, mul_inv_rev]
  ring

set_option maxHeartbeats 700000 in
def nAtiveKRotatedTestTransform {Y : ℝ} (g : LogTest Y) (ν : ℂ) : ℂ :=
  ∫ u : ℝ, (nAtiveKContinuation ν (Complex.I * (Real.exp u : ℂ)) +
    nAtiveKContinuation ν (-Complex.I * (Real.exp u : ℂ))) * g.profile u

set_option maxHeartbeats 700000 in
lemma integrable_nAtiveKRotatedTestTransform {Y : ℝ} (g : LogTest Y) {t : ℂ} (ht : t ≠ 0)
    (hs : Complex.sin ((Real.pi : ℂ) * (2 * Complex.I * t)) ≠ 0) :
    Integrable (fun u : ℝ => (nAtiveKContinuation (2 * Complex.I * t) (Complex.I * (Real.exp u : ℂ)) +
      nAtiveKContinuation (2 * Complex.I * t) (-Complex.I * (Real.exp u : ℂ))) * g.profile u) := by
  apply (integrable_sameSignKernel_nonzero g ht).neg.congr
  exact Eventually.of_forall (fun u => by
    dsimp only [Pi.neg_apply]
    rw [nAtiveKContinuation_rotated_sum_sameSign ht hs (Real.exp_pos u)]
    ring)

set_option maxHeartbeats 700000 in
theorem nAtiveKRotatedTestTransform_eq_sameSignTransform {Y : ℝ} (g : LogTest Y) {t : ℂ}
    (ht : t ≠ 0) (hs : Complex.sin ((Real.pi : ℂ) * (2 * Complex.I * t)) ≠ 0) :
    nAtiveKRotatedTestTransform g (2 * Complex.I * t) = -sameSignTransform g.physical t := by
  rw [nAtiveKRotatedTestTransform, sameSignTransform_eq_logIntegral, ← integral_neg]
  apply integral_congr_ae
  exact Eventually.of_forall (fun u => by
    dsimp only
    rw [nAtiveKContinuation_rotated_sum_sameSign ht hs (Real.exp_pos u)]
    ring)

end

end Erdos287.KuznetsovRadial
end

-- Source: Erdos287/KuznetsovRadial/SameSignKAnalytic.lean (github.com/Galuisss/erdos-287-lean) ; modified
section
namespace Erdos287.KuznetsovRadial

noncomputable section

open MeasureTheory Set Filter BesselTransform BesselSeries
open scoped Topology


set_option maxHeartbeats 500000 in
lemma analyticAt_nAtiveI_argument (ν : ℂ) {z : ℂ} (hz : z / 2 ∈ Complex.slitPlane) :
    AnalyticAt ℂ (I ν) z := by
  have harg : AnalyticAt ℂ (fun w : ℂ => w / 2) z := analyticAt_id.div_const
  have hp := harg.cpow (analyticAt_const (v := ν)) hz
  have hsq : AnalyticAt ℂ (fun w : ℂ => (w / 2) ^ 2) z := harg.pow 2
  have hHg : AnalyticAt ℂ (fun w : ℂ => Complex.regularizedHGFun 0 {ν + 1} w) ((z / 2) ^ 2) :=
    Complex.analyticAt_regularizedHGFun_of_card_le (a := 0) (b := {ν + 1}) (by simp) _
  have hF : AnalyticAt ℂ (fun w : ℂ => Complex.regularizedHGFun 0 {ν + 1} ((w / 2) ^ 2)) z :=
    hHg.comp (f := fun w : ℂ => (w / 2) ^ 2) (x := z) hsq
  exact hp.mul hF

set_option maxHeartbeats 500000 in
theorem analyticAt_nAtiveKContinuation_argument (ν : ℂ) {z : ℂ} (hz : z / 2 ∈ Complex.slitPlane) :
    AnalyticAt ℂ (nAtiveKContinuation ν) z := by
  exact analyticAt_const.mul ((analyticAt_nAtiveI_argument (-ν) hz).sub (analyticAt_nAtiveI_argument ν hz))

set_option maxHeartbeats 500000 in
lemma imaginary_positive_half_mem_slitPlane {x : ℝ} (hx : 0 < x) :
    (Complex.I * (x : ℂ)) / 2 ∈ Complex.slitPlane := by
  rw [Complex.mem_slitPlane_iff]
  right
  have he : ((Complex.I * (x : ℂ)) / 2).im = x / 2 := by simp [div_eq_mul_inv]
  rw [he]
  exact ne_of_gt (by positivity)

set_option maxHeartbeats 500000 in
lemma imaginary_negative_half_mem_slitPlane {x : ℝ} (hx : 0 < x) :
    (-Complex.I * (x : ℂ)) / 2 ∈ Complex.slitPlane := by
  rw [Complex.mem_slitPlane_iff]
  right
  have he : ((-Complex.I * (x : ℂ)) / 2).im = -(x / 2) := by simp [div_eq_mul_inv]
  rw [he]
  exact neg_ne_zero.mpr (ne_of_gt (by positivity))

set_option maxHeartbeats 500000 in
theorem nAtiveKContinuation_tendsto_positive_boundary (ν : ℂ) {x : ℝ} (hx : 0 < x) :
    Tendsto (fun ε : ℝ => nAtiveKContinuation ν (((ε : ℂ) + Complex.I) * (x : ℂ)))
      (𝓝 (0 : ℝ)) (𝓝 (nAtiveKContinuation ν (Complex.I * (x : ℂ)))) := by
  have hk := (analyticAt_nAtiveKContinuation_argument ν (imaginary_positive_half_mem_slitPlane hx)).continuousAt.tendsto
  have ha : Tendsto (fun ε : ℝ => ((ε : ℂ) + Complex.I) * (x : ℂ))
      (𝓝 0) (𝓝 (Complex.I * (x : ℂ))) := by
    simpa only [Complex.ofReal_zero, zero_add] using
      ((Complex.continuous_ofReal.add_const Complex.I).mul_const (x : ℂ)).continuousAt.tendsto (x := 0)
  exact hk.comp ha

set_option maxHeartbeats 500000 in
theorem nAtiveKContinuation_tendsto_negative_boundary (ν : ℂ) {x : ℝ} (hx : 0 < x) :
    Tendsto (fun ε : ℝ => nAtiveKContinuation ν (((ε : ℂ) - Complex.I) * (x : ℂ)))
      (𝓝 (0 : ℝ)) (𝓝 (nAtiveKContinuation ν (-Complex.I * (x : ℂ)))) := by
  have hk := (analyticAt_nAtiveKContinuation_argument ν (imaginary_negative_half_mem_slitPlane hx)).continuousAt.tendsto
  have ha : Tendsto (fun ε : ℝ => ((ε : ℂ) - Complex.I) * (x : ℂ))
      (𝓝 0) (𝓝 (-Complex.I * (x : ℂ))) := by
    simpa only [Pi.sub_apply, Complex.ofReal_zero, zero_sub] using
      ((Complex.continuous_ofReal.sub (continuous_const : Continuous (fun _ : ℝ => Complex.I))).mul_const
        (x : ℂ)).continuousAt.tendsto (x := 0)
  exact hk.comp ha

end

end Erdos287.KuznetsovRadial
end

-- Source: Erdos287/KuznetsovRadial/SameSignKComplexIntegral.lean (github.com/Galuisss/erdos-287-lean) ; modified
section
namespace Erdos287.KuznetsovRadial

noncomputable section

open MeasureTheory Set Filter BesselTransform
open scoped Topology


set_option maxHeartbeats 700000 in
def complexKIntegrand (ν z : ℂ) (v : ℝ) : ℂ :=
  Complex.exp (-z * (Real.cosh v : ℂ)) * Complex.cosh (ν * (v : ℂ))

set_option maxHeartbeats 700000 in
def complexKFirstIntegrand (ν z : ℂ) (v : ℝ) : ℂ :=
  -(Real.cosh v : ℂ) * complexKIntegrand ν z v

set_option maxHeartbeats 700000 in
def complexKIntegral (ν z : ℂ) : ℂ :=
  ∫ v : ℝ in Ici 0, complexKIntegrand ν z v

set_option maxHeartbeats 700000 in
lemma complexKIntegral_ofReal (ν : ℂ) (x : ℝ) : complexKIntegral ν x = K ν x := by
  unfold complexKIntegral K
  apply integral_congr_ae
  exact Eventually.of_forall (fun v => by
    simp only [complexKIntegrand, kIntegrand, ← Complex.ofReal_neg, ← Complex.ofReal_mul, Complex.ofReal_exp])

set_option maxHeartbeats 700000 in
lemma norm_complexKIntegrand (ν z : ℂ) (v : ℝ) :
    ‖complexKIntegrand ν z v‖ = ‖kIntegrand ν z.re v‖ := by
  rw [complexKIntegrand, kIntegrand, norm_mul, norm_mul, Complex.norm_exp,
    Complex.norm_of_nonneg (Real.exp_pos _).le]
  simp only [Complex.mul_re, Complex.neg_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero]

set_option maxHeartbeats 700000 in
lemma norm_complexKFirstIntegrand (ν z : ℂ) (v : ℝ) :
    ‖complexKFirstIntegrand ν z v‖ = ‖BesselConnection.firstIntegrand ν z.re v‖ := by
  simp only [complexKFirstIntegrand, BesselConnection.firstIntegrand, norm_mul, norm_complexKIntegrand]

set_option maxHeartbeats 700000 in
lemma continuous_complexKIntegrand (ν z : ℂ) : Continuous (complexKIntegrand ν z) := by
  unfold complexKIntegrand
  fun_prop

set_option maxHeartbeats 700000 in
lemma continuous_complexKFirstIntegrand (ν z : ℂ) : Continuous (complexKFirstIntegrand ν z) := by
  unfold complexKFirstIntegrand
  exact (by fun_prop : Continuous (fun v : ℝ => -(Real.cosh v : ℂ))).mul (continuous_complexKIntegrand ν z)

set_option maxHeartbeats 700000 in
theorem integrable_complexKIntegrand (ν : ℂ) {z : ℂ} (hz : 0 < z.re) :
    IntegrableOn (complexKIntegrand ν z) (Ici 0) := by
  apply (integrable_kIntegrand ν hz).norm.mono' (continuous_complexKIntegrand ν z).aestronglyMeasurable
  exact Eventually.of_forall (fun v => (norm_complexKIntegrand ν z v).le)

set_option maxHeartbeats 700000 in
lemma hasDerivAt_complexKIntegrand (ν z : ℂ) (v : ℝ) :
    HasDerivAt (fun w : ℂ => complexKIntegrand ν w v) (complexKFirstIntegrand ν z v) z := by
  have hh := (((hasDerivAt_id z).neg.mul_const (Real.cosh v : ℂ)).cexp).mul_const (Complex.cosh (ν * (v : ℂ)))
  convert! hh using 1
  simp only [complexKFirstIntegrand, complexKIntegrand, Pi.neg_apply, id_eq, neg_mul, one_mul]
  ring

set_option maxHeartbeats 700000 in
theorem hasDerivAt_complexKIntegral (ν : ℂ) {z₀ : ℂ} (hz₀ : 0 < z₀.re) :
    HasDerivAt (complexKIntegral ν) (∫ v : ℝ in Ici 0, complexKFirstIntegrand ν z₀ v) z₀ := by
  let a : ℝ := z₀.re / 2
  have ha : 0 < a := by dsimp [a]; positivity
  have hn : Metric.closedBall z₀ a ∈ 𝓝 z₀ := Metric.closedBall_mem_nhds z₀ ha
  have hb : ∀ᵐ v : ℝ ∂volume.restrict (Ici 0), ∀ z ∈ Metric.closedBall z₀ a,
      ‖complexKFirstIntegrand ν z v‖ ≤ SpectralKernel.integrand (|ν.re| + 1) a v := by
    filter_upwards [ae_restrict_mem measurableSet_Ici] with v hv
    intro z hz
    have hd : ‖z - z₀‖ ≤ a := by simpa only [Metric.mem_closedBall, dist_eq_norm] using hz
    have hr := (Complex.abs_re_le_norm (z - z₀)).trans hd
    simp only [Complex.sub_re] at hr
    have hzr : a ≤ z.re := by dsimp [a] at *; linarith [(abs_le.mp hr).1]
    rw [norm_complexKFirstIntegrand]
    exact BesselConnection.norm_firstIntegrand_le ν hzr hv
  have hh := hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (μ := volume.restrict (Ici (0 : ℝ))) (F := fun z v => complexKIntegrand ν z v)
    (F' := fun z v => complexKFirstIntegrand ν z v)
    (bound := SpectralKernel.integrand (|ν.re| + 1) a) hn
    (Eventually.of_forall (fun z => (continuous_complexKIntegrand ν z).aestronglyMeasurable))
    (integrable_complexKIntegrand ν hz₀) (continuous_complexKFirstIntegrand ν z₀).aestronglyMeasurable
    hb (SpectralKernel.integrable_integrand (|ν.re| + 1) ha)
    (Eventually.of_forall (fun v z _ => hasDerivAt_complexKIntegrand ν z v))
  exact hh.2

set_option maxHeartbeats 700000 in
def kRightHalfPlane : Set ℂ := {z | 0 < z.re}

set_option maxHeartbeats 700000 in
lemma isOpen_kRightHalfPlane : IsOpen kRightHalfPlane := isOpen_lt continuous_const Complex.continuous_re

set_option maxHeartbeats 700000 in
lemma convex_kRightHalfPlane : Convex ℝ kRightHalfPlane := convex_halfSpace_gt Complex.reLm.isLinear 0

set_option maxHeartbeats 700000 in
theorem analyticOnNhd_complexKIntegral (ν : ℂ) :
    AnalyticOnNhd ℂ (complexKIntegral ν) kRightHalfPlane := by
  apply DifferentiableOn.analyticOnNhd _ isOpen_kRightHalfPlane
  intro z hz
  exact (hasDerivAt_complexKIntegral ν hz).differentiableAt.differentiableWithinAt

set_option maxHeartbeats 700000 in
theorem analyticOnNhd_nAtiveKContinuation_right (ν : ℂ) :
    AnalyticOnNhd ℂ (nAtiveKContinuation ν) kRightHalfPlane := by
  intro z hz
  apply analyticAt_nAtiveKContinuation_argument ν
  rw [Complex.mem_slitPlane_iff]
  left
  have he : (z / 2).re = z.re / 2 := by simp
  rw [he]
  exact div_pos hz (by norm_num)

end

end Erdos287.KuznetsovRadial
end

-- Source: Erdos287/KuznetsovRadial/SameSignKContinuation.lean (github.com/Galuisss/erdos-287-lean) ; modified
section
namespace Erdos287.KuznetsovRadial

noncomputable section

open MeasureTheory Set Filter BesselTransform
open scoped Topology


set_option maxHeartbeats 500000 in
theorem complexKIntegral_eq_nAtiveKContinuation {ν : ℂ} (hν : ν ∈ BesselConnection.orderStrip)
    (hs : Complex.sin ((Real.pi : ℂ) * ν) ≠ 0) {z : ℂ} (hz : 0 < z.re) :
    complexKIntegral ν z = nAtiveKContinuation ν z := by
  have hbase : (1 / 8 : ℂ) ∈ kRightHalfPlane := by norm_num [kRightHalfPlane]
  have hcl : (1 / 8 : ℂ) ∈ closure
      ({w : ℂ | complexKIntegral ν w = nAtiveKContinuation ν w} \ {(1 / 8 : ℂ)}) := by
    apply Metric.mem_closure_iff.mpr
    intro ε hε
    let δ : ℝ := min (ε / 2) (1 / 16)
    have hδ : 0 < δ := lt_min (by positivity) (by norm_num)
    have hδle : δ ≤ 1 / 16 := min_le_right _ _
    have hδε : δ < ε := lt_of_le_of_lt (min_le_left _ _) (by linarith)
    let r : ℝ := 1 / 8 + δ
    have hr : 0 < r := by dsimp [r]; positivity
    have hr' : r < 1 / 4 := by dsimp [r]; linarith
    refine ⟨(r : ℂ), ⟨?_, ?_⟩, ?_⟩
    · change complexKIntegral ν r = nAtiveKContinuation ν r
      rw [complexKIntegral_ofReal, nAtiveKContinuation_eq_K hν hs hr hr']
    · intro he
      have hh := congrArg Complex.re (show (r : ℂ) = (1 / 8 : ℂ) from he)
      norm_num at hh
      dsimp [r] at hh
      linarith
    · have hd : dist (1 / 8 : ℂ) (r : ℂ) = δ := by
        rw [dist_eq_norm, show (1 / 8 : ℂ) - (r : ℂ) = -(δ : ℂ) by dsimp [r]; push_cast; ring,
          norm_neg, Complex.norm_of_nonneg hδ.le]
      exact hd.trans_lt hδε
  exact (analyticOnNhd_complexKIntegral ν).eqOn_of_preconnected_of_mem_closure
    (analyticOnNhd_nAtiveKContinuation_right ν) convex_kRightHalfPlane.isPreconnected hbase hcl hz

set_option maxHeartbeats 500000 in
theorem complexKIntegral_tendsto_positive_boundary {ν : ℂ} (hν : ν ∈ BesselConnection.orderStrip)
    (hs : Complex.sin ((Real.pi : ℂ) * ν) ≠ 0) {x : ℝ} (hx : 0 < x) :
    Tendsto (fun ε : ℝ => complexKIntegral ν (((ε : ℂ) + Complex.I) * (x : ℂ)))
      (𝓝[>] (0 : ℝ)) (𝓝 (nAtiveKContinuation ν (Complex.I * (x : ℂ)))) := by
  apply ((nAtiveKContinuation_tendsto_positive_boundary ν hx).mono_left nhdsWithin_le_nhds).congr'
  filter_upwards [self_mem_nhdsWithin] with ε hε
  symm
  apply complexKIntegral_eq_nAtiveKContinuation hν hs
  simpa using mul_pos hε hx

set_option maxHeartbeats 500000 in
theorem complexKIntegral_tendsto_negative_boundary {ν : ℂ} (hν : ν ∈ BesselConnection.orderStrip)
    (hs : Complex.sin ((Real.pi : ℂ) * ν) ≠ 0) {x : ℝ} (hx : 0 < x) :
    Tendsto (fun ε : ℝ => complexKIntegral ν (((ε : ℂ) - Complex.I) * (x : ℂ)))
      (𝓝[>] (0 : ℝ)) (𝓝 (nAtiveKContinuation ν (-Complex.I * (x : ℂ)))) := by
  apply ((nAtiveKContinuation_tendsto_negative_boundary ν hx).mono_left nhdsWithin_le_nhds).congr'
  filter_upwards [self_mem_nhdsWithin] with ε hε
  symm
  apply complexKIntegral_eq_nAtiveKContinuation hν hs
  simpa using mul_pos hε hx

set_option maxHeartbeats 500000 in
theorem complexKIntegral_boundary_sum_tendsto {t : ℂ} (ht : t ≠ 0)
    (hν : 2 * Complex.I * t ∈ BesselConnection.orderStrip)
    (hs : Complex.sin ((Real.pi : ℂ) * (2 * Complex.I * t)) ≠ 0) {x : ℝ} (hx : 0 < x) :
    Tendsto (fun ε : ℝ =>
      complexKIntegral (2 * Complex.I * t) (((ε : ℂ) + Complex.I) * (x : ℂ)) +
        complexKIntegral (2 * Complex.I * t) (((ε : ℂ) - Complex.I) * (x : ℂ)))
      (𝓝[>] (0 : ℝ)) (𝓝 (-sameSignKernel t x)) := by
  have hh := (complexKIntegral_tendsto_positive_boundary hν hs hx).add
    (complexKIntegral_tendsto_negative_boundary hν hs hx)
  rw [nAtiveKContinuation_rotated_sum_sameSign ht hs hx] at hh
  exact hh

end

end Erdos287.KuznetsovRadial
end

-- Source: Erdos287/SpectralKernel/ComplexL2Classification.lean (github.com/Galuisss/erdos-287-lean) ; modified
section
namespace Erdos287.SpectralKernel

noncomputable section

open MeasureTheory Set Filter

end

end Erdos287.SpectralKernel
end

-- Source: Erdos287/SpectralKernel/RegularSurfaceCoefficients.lean (github.com/Galuisss/erdos-287-lean) ; modified
section
namespace Erdos287.SpectralKernel

noncomputable section

open MeasureTheory Set MaassPoincare

end

end Erdos287.SpectralKernel
end

-- Source: Erdos287/SpectralProbe/RegularEigenCoefficients.lean (github.com/Galuisss/erdos-287-lean) ; modified
section
namespace Erdos287.SpectralProbe

noncomputable section

open MeasureTheory Set MaassPoincare

end

end Erdos287.SpectralProbe
end

-- Source: Erdos287/SpectralProbe/RegularSieve.lean (github.com/Galuisss/erdos-287-lean) ; modified
section
namespace Erdos287.SpectralProbe

noncomputable section

open MeasureTheory Set MaassPoincare
open scoped Classical

lemma regular_frequency_budget {T : ℝ} (hT : 1 ≤ T) :
    Real.exp 300000 + 1000000 * (T + 2) ^ 2 ≤ Real.exp 300000 * (1 + T) ^ 2 := by
  have he : (3000000 : ℝ) ≤ Real.exp 300000 := by
    have he0 : (150001 : ℝ) ≤ Real.exp 150000 := by linarith [Real.add_one_le_exp (150000 : ℝ)]
    have hh := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 150001) he0 2
    have heq : Real.exp (150000 : ℝ) ^ 2 = Real.exp 300000 := by
      rw [pow_two, ← Real.exp_add]
      norm_num
    rw [heq] at hh
    norm_num at hh
    linarith
  have hp : (T + 2) ^ 2 ≤ 3 * ((1 + T) ^ 2 - 1) := by nlinarith
  have hn : 0 ≤ (1 + T) ^ 2 - 1 := by nlinarith
  have h1 := mul_le_mul_of_nonneg_left hp (by norm_num : (0 : ℝ) ≤ 1000000)
  have h2 := mul_le_mul_of_nonneg_right he hn
  nlinarith only [h1, h2]

end

end Erdos287.SpectralProbe
end

-- Source: Erdos287/SpectralProbe/ContinuousPartition.lean (github.com/Galuisss/erdos-287-lean) ; modified
section
namespace Erdos287.SpectralProbe

noncomputable section

open MeasureTheory Set SpectralResolution

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

def lowFrequencySet (R : H →L[ℂ] H) : Set (spectrum ℝ R) :=
  {r | Real.sqrt (r.val - 1 / 4) ≤ 10}

def highFrequencySet (R : H →L[ℂ] H) (j : ℕ) : Set (spectrum ℝ R) :=
  {r | 10 < Real.sqrt (r.val - 1 / 4) ∧ (j : ℝ) ≤ Real.sqrt (r.val - 1 / 4) ∧
    Real.sqrt (r.val - 1 / 4) < j + 1}

lemma measurableSet_lowFrequencySet (R : H →L[ℂ] H) : MeasurableSet (lowFrequencySet R) :=
  (isClosed_le (by fun_prop) continuous_const).measurableSet

lemma measurableSet_highFrequencySet (R : H →L[ℂ] H) (j : ℕ) : MeasurableSet (highFrequencySet R j) := by
  have hc : Continuous (fun r : spectrum ℝ R => Real.sqrt (r.val - 1 / 4)) := by fun_prop
  change MeasurableSet ({r : spectrum ℝ R | 10 < Real.sqrt (r.val - 1 / 4)} ∩
    ({r : spectrum ℝ R | (j : ℝ) ≤ Real.sqrt (r.val - 1 / 4)} ∩
      {r : spectrum ℝ R | Real.sqrt (r.val - 1 / 4) < j + 1}))
  exact (isOpen_lt continuous_const hc).measurableSet.inter
    ((isClosed_le continuous_const hc).measurableSet.inter (isOpen_lt hc continuous_const).measurableSet)

lemma highFrequencySet_pairwiseDisjoint (R : H →L[ℂ] H) : Pairwise (fun i j =>
    Disjoint (highFrequencySet R i) (highFrequencySet R j)) := by
  intro i j hij
  apply Set.disjoint_left.mpr
  intro r hi hj
  have hfi := (Nat.floor_eq_iff (Real.sqrt_nonneg (r.val - 1 / 4))).mpr hi.2
  have hfj := (Nat.floor_eq_iff (Real.sqrt_nonneg (r.val - 1 / 4))).mpr hj.2
  exact hij (hfi.symm.trans hfj)

lemma lowFrequencySet_disjoint_high (R : H →L[ℂ] H) (j : ℕ) :
    Disjoint (lowFrequencySet R) (highFrequencySet R j) := by
  apply Set.disjoint_left.mpr
  intro r hl hh
  exact not_lt_of_ge hl hh.1

variable [CompleteSpace H]

theorem continuous_frequency_split (R : H →L[ℂ] H) (hR : IsSelfAdjoint R) (u : H)
    {T : ℝ} (_hT : 0 ≤ T)
    (hrange : ∀ᵐ r ∂scalarMeasure R hR u, Real.sqrt (r.val - 1 / 4) ≤ T) :
    (∫ r, regularSpectralWeight R r ∂scalarMeasure R hR u) =
      (∫ r, regularSpectralWeight R r ∂scalarMeasure R hR
        (spectralProjection R hR (lowFrequencySet R) (measurableSet_lowFrequencySet R) u)) +
      ∑ j ∈ Finset.range (Nat.floor T + 1),
        ∫ r, regularSpectralWeight R r ∂scalarMeasure R hR
          (spectralProjection R hR (highFrequencySet R j) (measurableSet_highFrequencySet R j) u) := by
  let I := Finset.range (Nat.floor T + 1)
  let U : Set (spectrum ℝ R) := lowFrequencySet R ∪ ⋃ j ∈ I, highFrequencySet R j
  have hcov : ∀ᵐ r ∂scalarMeasure R hR u, r ∈ U := by
    filter_upwards [hrange] with r hr
    by_cases ht : Real.sqrt (r.val - 1 / 4) ≤ 10
    · exact Or.inl ht
    · apply Or.inr
      refine mem_iUnion.mpr ⟨Nat.floor (Real.sqrt (r.val - 1 / 4)), mem_iUnion.mpr ⟨?_, ?_⟩⟩
      · exact Finset.mem_range.mpr (Nat.lt_succ_of_le (Nat.floor_mono hr))
      · exact ⟨lt_of_not_ge ht, Nat.floor_le (Real.sqrt_nonneg _), Nat.lt_floor_add_one _⟩
  have hwhole : (∫ r, regularSpectralWeight R r ∂scalarMeasure R hR u) =
      ∫ r in U, regularSpectralWeight R r ∂scalarMeasure R hR u := by
    rw [Measure.restrict_eq_self_of_ae_mem hcov]
  have hint : Integrable (regularSpectralWeight R) (scalarMeasure R hR u) :=
    ((regularSpectralWeight R).memLp _).integrable (by norm_num)
  rw [hwhole]
  change (∫ r in lowFrequencySet R ∪ ⋃ j ∈ I, highFrequencySet R j,
    regularSpectralWeight R r ∂scalarMeasure R hR u) = _
  rw [setIntegral_union (by
    simp only [disjoint_iUnion_right]
    intro j hj
    exact lowFrequencySet_disjoint_high R j)
    (Finset.measurableSet_biUnion I (fun j _ => measurableSet_highFrequencySet R j)) hint.integrableOn hint.integrableOn]
  rw [integral_biUnion_finset I (fun j _ => measurableSet_highFrequencySet R j)
    (fun i _ j _ hij => highFrequencySet_pairwiseDisjoint R hij) (fun _ _ => hint.integrableOn)]
  simp_rw [integral_scalarMeasure_spectralProjection]
  rfl

theorem continuous_regular_bound_of_windows (R : H →L[ℂ] H) (hR : IsSelfAdjoint R) (u : H)
    {T E : ℝ} (hT : 1 ≤ T) (hE : 0 ≤ E)
    (hrange : ∀ᵐ r ∂scalarMeasure R hR u, Real.sqrt (r.val - 1 / 4) ≤ T)
    (hlow : (∫ r, regularSpectralWeight R r ∂scalarMeasure R hR
      (spectralProjection R hR (lowFrequencySet R) (measurableSet_lowFrequencySet R) u)) ≤ Real.exp 300000 * E)
    (hhigh : ∀ j ∈ Finset.range (Nat.floor T + 1),
      (∫ r, regularSpectralWeight R r ∂scalarMeasure R hR
        (spectralProjection R hR (highFrequencySet R j) (measurableSet_highFrequencySet R j) u)) ≤
          1000000 * (1 + ((j : ℝ) + 1 / 2)) * E) :
    (∫ r, regularSpectralWeight R r ∂scalarMeasure R hR u) ≤ Real.exp 300000 * (1 + T) ^ 2 * E := by
  have hT0 : 0 ≤ T := by linarith
  rw [continuous_frequency_split R hR u hT0 hrange]
  have hsum : (∑ j ∈ Finset.range (Nat.floor T + 1),
      ∫ r, regularSpectralWeight R r ∂scalarMeasure R hR
        (spectralProjection R hR (highFrequencySet R j) (measurableSet_highFrequencySet R j) u)) ≤
      1000000 * (T + 2) ^ 2 * E := by
    calc
      _ ≤ ∑ j ∈ Finset.range (Nat.floor T + 1), 1000000 * (1 + ((j : ℝ) + 1 / 2)) * E :=
        Finset.sum_le_sum hhigh
      _ ≤ ∑ _j ∈ Finset.range (Nat.floor T + 1), 1000000 * (T + 2) * E := by
        apply Finset.sum_le_sum
        intro j hj
        have hjN : j ≤ Nat.floor T := Nat.le_of_lt_succ (Finset.mem_range.mp hj)
        have hjR : (j : ℝ) ≤ Nat.floor T := by exact_mod_cast hjN
        have hjT := hjR.trans (Nat.floor_le hT0)
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (by linarith) (by norm_num)) hE
      _ = ((Nat.floor T : ℕ) + 1 : ℝ) * (1000000 * (T + 2) * E) := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
        push_cast
        rfl
      _ ≤ (T + 2) * (1000000 * (T + 2) * E) := by
        apply mul_le_mul_of_nonneg_right _ (by positivity)
        have hh := Nat.floor_le hT0
        linarith
      _ = _ := by ring
  calc
    _ ≤ Real.exp 300000 * E + 1000000 * (T + 2) ^ 2 * E := add_le_add hlow hsum
    _ = (Real.exp 300000 + 1000000 * (T + 2) ^ 2) * E := by ring
    _ ≤ _ := by
      simpa only [mul_assoc] using mul_le_mul_of_nonneg_right (regular_frequency_budget hT) hE

end

end Erdos287.SpectralProbe
end

