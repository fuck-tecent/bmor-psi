import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.InnerProductSpace.JointEigenspace
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.LinearAlgebra.Eigenspace.Triangularizable
import Conjectures.Goldbach.BlueKloostermanModulationV2.Pack05
import Conjectures.Goldbach.BlueKloostermanModulationV2.Pack16
import Conjectures.Goldbach.BlueKloostermanModulationV2.Pack19
import Conjectures.Goldbach.BlueKloostermanModulationV2.Pack21
import Conjectures.Goldbach.BlueKloostermanModulationV2.Pack22
import Conjectures.Goldbach.BlueKloostermanModulationV2.Pack23
import Conjectures.Goldbach.BlueKloostermanModulationV2.Pack24
import Conjectures.Goldbach.BlueKloostermanModulationV2.Pack26
import Conjectures.Goldbach.BlueKloostermanModulationV2.Pack27
import Conjectures.Goldbach.BlueKloostermanModulationV2.Pack28
import Conjectures.Goldbach.BlueKloostermanModulationV2.Pack29
import Conjectures.Goldbach.BlueKloostermanModulationV2.Pack30

/-
Machine-merged proof bundle for task L-goldbach-blue-kloosterman-modulation-v2 (file 31 of 64).
Contains source files adapted from the repository github.com/Galuisss/erdos-287-lean at commit 5c8d4de04cfcc78f4fe458a526186930c3f3a6ef,
licensed under the Apache License, Version 2.0. Modified: merged into one file, comments removed,
unused declarations removed, proofs repaired for toolchain v4.36.0, module-system markers removed.
The licence text is the file LICENSE at the root of this repository.
Third-party copyright notices of the segments in this file:
  Copyright (c) 2026 The Erdős 287 contributors. All rights reserved.
-/

-- Source: Erdos287/KuznetsovRadial/BandCoefficientRestriction.lean (github.com/Galuisss/erdos-287-lean) ; modified
section
namespace Erdos287.KuznetsovRadial

noncomputable section

open MeasureTheory Set Filter MaassPoincare SpectralResolution
open scoped Topology


section Generic

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

set_option maxHeartbeats 1600000 in
lemma cfc_global_borel (R : H →L[ℂ] H) (hR : IsSelfAdjoint R)
    (f : BoundedBorelFunction (spectrum ℝ R)) (F : C(ℝ, ℝ)) :
    cfcHom (R := ℝ) (boundedBorelCalculus_isSelfAdjoint R hR f)
      (F.restrict (spectrum ℝ (boundedBorelCalculus R hR f))) =
      boundedBorelCalculus R hR (f.pullbackContinuous
        (F.restrict (Icc (-(f.bound : ℝ)) (f.bound : ℝ)))) := by
  have he : (F.restrict (Icc (-(f.bound : ℝ)) (f.bound : ℝ))).comp
      (borelSpectrumInclusion R hR f) = F.restrict (spectrum ℝ (boundedBorelCalculus R hR f)) := by
    ext r
    rfl
  simpa only [he] using (boundedBorelCalculus_continuous_comp R hR f
    (F.restrict (Icc (-(f.bound : ℝ)) (f.bound : ℝ)))).symm

set_option maxHeartbeats 1600000 in
theorem cfc_global_borel_projection (R : H →L[ℂ] H) (hR : IsSelfAdjoint R)
    (f g : BoundedBorelFunction (spectrum ℝ R)) (F : C(ℝ, ℝ))
    (s : Set (spectrum ℝ R)) (hs : MeasurableSet s) (he : ∀ r ∈ s, f r = g r) :
    spectralProjection R hR s hs *
      cfcHom (R := ℝ) (boundedBorelCalculus_isSelfAdjoint R hR f)
        (F.restrict (spectrum ℝ (boundedBorelCalculus R hR f))) =
      cfcHom (R := ℝ) (boundedBorelCalculus_isSelfAdjoint R hR g)
        (F.restrict (spectrum ℝ (boundedBorelCalculus R hR g))) * spectralProjection R hR s hs := by
  rw [cfc_global_borel, cfc_global_borel, ← boundedBorelCalculus_indicator,
    ← boundedBorelCalculus_mul, ← boundedBorelCalculus_mul]
  apply boundedBorelCalculus_congr
  intro r
  by_cases hr : r ∈ s
  · simp only [BoundedBorelFunction.mul, BoundedBorelFunction.indicator, indicator_of_mem hr,
      one_mul, mul_one, BoundedBorelFunction.pullbackContinuous, ContinuousMap.restrict_apply]
    exact congrArg F (he r hr)
  · simp only [BoundedBorelFunction.mul, BoundedBorelFunction.indicator, indicator_of_notMem hr,
      zero_mul, mul_zero]

end Generic

set_option maxHeartbeats 1600000 in
def scalarWhittaker (a y : ℝ) (ha : 0 < a) (hy : 0 < y) : C(ℝ, ℝ) where
  toFun r := y ^ (1 / 2 : ℝ) * (BesselTransform.K (spectralOrder r) (a * y)).re
  continuous_toFun := continuous_const.mul (Complex.continuous_re.comp
    ((BesselConnection.differentiable_K_order (mul_pos ha hy)).continuous.comp spectralOrder_continuous))

set_option maxHeartbeats 1600000 in
def scalarWhittakerFirst (a y : ℝ) (ha : 0 < a) (hy : 0 < y) : C(ℝ, ℝ) where
  toFun r := y ^ (1 / 2 : ℝ) * ((1 / (2 * y)) *
    (BesselTransform.K (spectralOrder r) (a * y)).re +
      a * (BesselConnection.firstDerivative (spectralOrder r) (a * y)).re)
  continuous_toFun := continuous_const.mul ((continuous_const.mul (Complex.continuous_re.comp
    ((BesselConnection.differentiable_K_order (mul_pos ha hy)).continuous.comp spectralOrder_continuous))).add
      (continuous_const.mul (Complex.continuous_re.comp
        ((BesselConnection.differentiable_firstDerivative_order (mul_pos ha hy)).continuous.comp spectralOrder_continuous))))

set_option maxHeartbeats 1600000 in
lemma whittakerProfile_eq_scalar {K : Type*} [TopologicalSpace K] [CompactSpace K]
    (q : C(K, ℝ)) {a y : ℝ} (ha : 0 < a) (hy : 0 < y) :
    whittakerProfile q a y = (scalarWhittaker a y ha hy).comp q := by
  ext r
  simp only [whittakerProfile, scalarWhittaker, ContinuousMap.smul_apply,
    ContinuousMap.comp_apply, ContinuousMap.coe_mk, smul_eq_mul, kProfile_apply q (mul_pos ha hy)]
  rfl

set_option maxHeartbeats 1600000 in
lemma whittakerFirstProfile_eq_scalar {K : Type*} [TopologicalSpace K] [CompactSpace K]
    (q : C(K, ℝ)) {a y : ℝ} (ha : 0 < a) (hy : 0 < y) :
    whittakerFirstProfile q a y = (scalarWhittakerFirst a y ha hy).comp q := by
  ext r
  simp only [whittakerFirstProfile, scalarWhittakerFirst, ContinuousMap.smul_apply,
    ContinuousMap.add_apply, ContinuousMap.comp_apply, ContinuousMap.coe_mk, smul_eq_mul,
    kProfile_apply q (mul_pos ha hy), kFirstProfile_apply q (mul_pos ha hy)]
  rfl

set_option maxHeartbeats 1600000 in
def scalarCauchyDenominator (a : ℝ) (ha : 0 < a) : C(ℝ, ℝ) :=
  (scalarWhittaker a (radialBaseHeight a) ha (radialBaseHeight_pos ha)) ^ 2 +
    (scalarWhittakerFirst a (radialBaseHeight a) ha (radialBaseHeight_pos ha)) ^ 2

set_option maxHeartbeats 1600000 in
lemma cauchyDenominatorProfile_eq_scalar {K : Type*} [TopologicalSpace K] [CompactSpace K]
    (q : C(K, ℝ)) {a : ℝ} (ha : 0 < a) :
    cauchyDenominatorProfile q a = (scalarCauchyDenominator a ha).comp q := by
  rw [cauchyDenominatorProfile, whittakerProfile_eq_scalar q ha (radialBaseHeight_pos ha),
    whittakerFirstProfile_eq_scalar q ha (radialBaseHeight_pos ha)]
  rfl

set_option maxHeartbeats 1600000 in
lemma scalarCauchyDenominator_pos {a : ℝ} (ha : 0 < a) (r : ℝ) :
    0 < scalarCauchyDenominator a ha r := by
  have hh := cauchyDenominatorProfile_pos (ContinuousMap.const Unit r) ha ()
  rw [cauchyDenominatorProfile_eq_scalar _ ha] at hh
  exact hh

set_option maxHeartbeats 1600000 in
def scalarCauchyInverse (a : ℝ) (ha : 0 < a) : C(ℝ, ℝ) where
  toFun r := (scalarCauchyDenominator a ha r)⁻¹
  continuous_toFun := (scalarCauchyDenominator a ha).continuous.inv₀
    (fun r => (scalarCauchyDenominator_pos ha r).ne')

set_option maxHeartbeats 1600000 in
lemma cauchyInverseProfile_eq_scalar {K : Type*} [TopologicalSpace K] [CompactSpace K]
    (q : C(K, ℝ)) {a : ℝ} (ha : 0 < a) :
    cauchyInverseProfile q a ha = (scalarCauchyInverse a ha).comp q := by
  ext r
  change (cauchyDenominatorProfile q a r)⁻¹ = (scalarCauchyDenominator a ha (q r))⁻¹
  rw [cauchyDenominatorProfile_eq_scalar q ha]
  rfl

set_option maxHeartbeats 1600000 in
def bandMomentFunction {N : ℕ} (hN : 0 < N) (T : ℝ) :
    BoundedBorelFunction (spectrum ℝ (surfaceResolvent hN)) :=
  (surfaceParameterFunction (spectralBandMoment T)).restrictSpectrum (surfaceResolvent hN)

set_option maxHeartbeats 1600000 in
local instance surfaceRealOperatorCFC {N : ℕ} :
    ContinuousFunctionalCalculus ℝ (Lp ℂ 2 (quotientArea N) →L[ℂ] Lp ℂ 2 (quotientArea N)) IsSelfAdjoint :=
  (fun (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E] =>
    (inferInstance : ContinuousFunctionalCalculus ℝ (E →L[ℂ] E) IsSelfAdjoint)) _

section Coefficients

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

set_option maxHeartbeats 1600000 in
lemma radialCoefficient_eq_global (M : H →L[ℂ] H) (hM : IsSelfAdjoint M)
    {a : ℝ} (ha : 0 < a) (u v : H) :
    radialCoefficient M hM a ha u v =
      cfcHom (R := ℝ) hM ((scalarCauchyInverse a ha).restrict (spectrum ℝ M))
        (cfcHom (R := ℝ) hM ((scalarWhittaker a (radialBaseHeight a) ha
          (radialBaseHeight_pos ha)).restrict (spectrum ℝ M)) u +
        cfcHom (R := ℝ) hM ((scalarWhittakerFirst a (radialBaseHeight a) ha
          (radialBaseHeight_pos ha)).restrict (spectrum ℝ M)) v) := by
  rw [radialCoefficient, physicalKOperator, physicalKFirstOperator,
    cauchyInverseProfile_eq_scalar _ ha,
    whittakerProfile_eq_scalar _ ha (radialBaseHeight_pos ha),
    whittakerFirstProfile_eq_scalar _ ha (radialBaseHeight_pos ha)]
  rfl

set_option maxHeartbeats 1600000 in
theorem radialCoefficient_borel_projection (R : H →L[ℂ] H) (hR : IsSelfAdjoint R)
    (f g : BoundedBorelFunction (spectrum ℝ R))
    (s : Set (spectrum ℝ R)) (hs : MeasurableSet s) (he : ∀ r ∈ s, f r = g r)
    {a : ℝ} (ha : 0 < a) (u v : H) :
    spectralProjection R hR s hs
      (radialCoefficient (boundedBorelCalculus R hR f) (boundedBorelCalculus_isSelfAdjoint R hR f) a ha u v) =
      radialCoefficient (boundedBorelCalculus R hR g) (boundedBorelCalculus_isSelfAdjoint R hR g) a ha
        (spectralProjection R hR s hs u) (spectralProjection R hR s hs v) := by
  have hcomm (F : C(ℝ, ℝ)) (w : H) :
      spectralProjection R hR s hs
        (cfcHom (R := ℝ) (boundedBorelCalculus_isSelfAdjoint R hR f)
          (F.restrict (spectrum ℝ (boundedBorelCalculus R hR f))) w) =
      cfcHom (R := ℝ) (boundedBorelCalculus_isSelfAdjoint R hR g)
        (F.restrict (spectrum ℝ (boundedBorelCalculus R hR g))) (spectralProjection R hR s hs w) :=
    congrArg (fun A : H →L[ℂ] H => A w) (cfc_global_borel_projection R hR f g F s hs he)
  rw [radialCoefficient_eq_global, radialCoefficient_eq_global, hcomm, map_add, hcomm, hcomm]

end Coefficients

set_option maxHeartbeats 1600000 in
theorem bandRadialCoefficient_nested {N : ℕ} (hN : 0 < N) {T U : ℝ} (hTU : T ≤ U)
    (n : ℤ) (hn : n ≠ 0) :
    surfaceSpectralProjection hN (Icc 0 T) measurableSet_Icc (bandRadialCoefficient hN U n hn) =
      bandRadialCoefficient hN T n hn := by
  have he (r : spectrum ℝ (surfaceResolvent hN))
      (hr : operatorParameter (r : ℝ) ∈ Icc 0 T) :
      bandMomentFunction hN U r = bandMomentFunction hN T r := by
    have hru : operatorParameter (r : ℝ) ∈ Icc 0 U := ⟨hr.1, hr.2.trans hTU⟩
    simp only [bandMomentFunction, BoundedBorelFunction.restrictSpectrum, surfaceParameterFunction,
      spectralBandMoment, indicator_of_mem hr, indicator_of_mem hru]
  have hh := radialCoefficient_borel_projection (surfaceResolvent hN) (surfaceResolvent_isSelfAdjoint hN)
    (bandMomentFunction hN U) (bandMomentFunction hN T)
    {r | operatorParameter (r : ℝ) ∈ Icc 0 T}
    (measurableSet_Icc.preimage (operatorParameter_measurable.comp measurable_subtype_coe)) he
    (bandFourierFrequency_pos hn)
    (bandRadialVector hN U n (radialBaseHeight (bandFourierFrequency n)))
    (bandRadialDerivativeVector hN U n (radialBaseHeight (bandFourierFrequency n)))
  change surfaceSpectralProjection hN (Icc 0 T) measurableSet_Icc (bandRadialCoefficient hN U n hn) =
    radialCoefficient (bandLaplacian hN T) (bandLaplacian_isSelfAdjoint hN T)
      (bandFourierFrequency n) (bandFourierFrequency_pos hn)
      (surfaceSpectralProjection hN (Icc 0 T) measurableSet_Icc
        (bandRadialVector hN U n (radialBaseHeight (bandFourierFrequency n))))
      (surfaceSpectralProjection hN (Icc 0 T) measurableSet_Icc
        (bandRadialDerivativeVector hN U n (radialBaseHeight (bandFourierFrequency n)))) at hh
  simpa only [bandRadialCoefficient,
    bandRadialVector_nested hN hTU n (radialBaseHeight_pos (bandFourierFrequency_pos hn)),
    bandRadialDerivativeVector_nested hN hTU n (radialBaseHeight_pos (bandFourierFrequency_pos hn))] using hh

end

end Erdos287.KuznetsovRadial
end

-- Source: Erdos287/TauCetiPort/Smooth/OriginalRepresentative.lean (github.com/Galuisss/erdos-287-lean) ; modified
section
namespace Erdos287.TauCetiPort.Smooth

open MeasureTheory Set MaassPoincare
open scoped ContDiff

noncomputable section


lemma heightFourierCoefficient_add_height {F : UpperHalfPlane → ℂ} (hF : Continuous F)
    (φ : ℝ → ℂ) (n : ℤ) {y : ℝ} (hy : 0 < y) :
    heightFourierCoefficient (fun z => F z + φ z.im) n y =
      heightFourierCoefficient F n y + if n = 0 then φ y else 0 := by
  rw [heightFourierCoefficient_eq _ n hy, heightFourierCoefficient_eq F n hy]
  unfold fourierCoefficient
  simp only [horocyclePoint_im, add_mul]
  have h1 : IntervalIntegrable (fun x : ℝ => F (horocyclePoint x y hy) * phase (-n) x) volume 0 1 :=
    ((hF.comp (horocyclePoint_continuous hy)).mul (phase_continuous (-n))).intervalIntegrable 0 1
  have h2 : IntervalIntegrable (fun x : ℝ => φ y * phase (-n) x) volume 0 1 :=
    (continuous_const.mul (phase_continuous (-n))).intervalIntegrable 0 1
  rw [intervalIntegral.integral_add h1 h2, intervalIntegral.integral_const_mul, integral_phase]
  by_cases hn : n = 0
  · simp [hn]
  · simp [hn]

def originalEigenfunction {N : ℕ} (hN : 0 < N) (u : (surfaceLaplacian hN).domain) (r : ℝ)
    (heig : surfaceLaplacian hN u = ((1 / 4 - r ^ 2 : ℝ) : ℂ) • u.val)
    (z : UpperHalfPlane) : ℂ :=
  exceptionalFourierReconstruction hN u.val r z +
    surfaceEigenvectorSmoothFourier hN u (1 / 4 - r ^ 2) heig 0 z.im

lemma originalEigenfunction_coordinateSmooth {N : ℕ} (hN : 0 < N)
    (u : (surfaceLaplacian hN).domain) (r : ℝ)
    (heig : surfaceLaplacian hN u = ((1 / 4 - r ^ 2 : ℝ) : ℂ) • u.val) :
    CoordinateSmooth (originalEigenfunction hN u r heig) := by
  intro z
  have h0 := (surfaceEigenvectorSmoothFourier_spec hN u (1 / 4 - r ^ 2) heig 0).1
  have hheight := (h0.contDiffAt (isOpen_Ioi.mem_nhds z.im_pos)).comp (z : ℂ)
    Complex.imCLM.contDiff.contDiffAt
  apply ((exceptionalFourierReconstruction_coordinateSmooth hN u.val r z).add hheight).congr_of_eventuallyEq
  filter_upwards [(isOpen_lt continuous_const Complex.continuous_im).mem_nhds (Set.mem_setOf.mpr z.im_pos)] with w hw
  simp only [originalEigenfunction, UpperHalfPlane.ofComplex_apply_of_im_pos hw]
  rfl

lemma originalEigenfunction_periodic {N : ℕ} (hN : 0 < N)
    (u : (surfaceLaplacian hN).domain) (r : ℝ)
    (heig : surfaceLaplacian hN u = ((1 / 4 - r ^ 2 : ℝ) : ℂ) • u.val) :
    ∀ (k : ℤ) z, originalEigenfunction hN u r heig ((k : ℝ) +ᵥ z) =
      originalEigenfunction hN u r heig z := by
  intro k z
  simp only [originalEigenfunction, exceptionalFourierReconstruction_periodic, UpperHalfPlane.vadd_im]

lemma originalEigenfunction_fourier_ae {N : ℕ} (hN : 0 < N)
    (u : (surfaceLaplacian hN).domain) {r : ℝ} (hr : 0 ≤ r) (hr' : r ≤ 1)
    (heig : surfaceLaplacian hN u = ((1 / 4 - r ^ 2 : ℝ) : ℂ) • u.val) (n : ℤ) :
    ∀ᵐ y : ℝ, 0 < y → heightFourierCoefficient (surfaceL2Lift u.val) n y =
      heightFourierCoefficient (originalEigenfunction hN u r heig) n y := by
  unfold originalEigenfunction
  by_cases hn : n = 0
  · subst n
    filter_upwards [(surfaceEigenvectorSmoothFourier_spec hN u (1 / 4 - r ^ 2) heig 0).2.1]
      with y hy hypos
    rw [heightFourierCoefficient_add_height
      (exceptionalFourierReconstruction_coordinateSmooth hN u.val r).continuous _ _ hypos,
      exceptionalFourierReconstruction_fourier hN u.val r hypos]
    simpa only [exceptionalReconstructionCoefficient, exceptionalCoefficient_zero,
      mul_zero, zero_mul, ↓reduceIte, zero_add] using hy hypos
  · have he := SpectralGap.surfaceEigenvector_fourier_fullCoefficient hN u hr hr' heig hn
    have hae := (ae_restrict_iff' measurableSet_Ioi).mp he
    filter_upwards [hae] with y hy hypos
    rw [heightFourierCoefficient_add_height
      (exceptionalFourierReconstruction_coordinateSmooth hN u.val r).continuous _ _ hypos,
      exceptionalFourierReconstruction_fourier hN u.val r hypos, ite_eq_right hn, add_zero, hy hypos]
    simp only [exceptionalReconstructionCoefficient, mul_assoc]

theorem originalEigenfunction_ae_invariant {N : ℕ} (hN : 0 < N)
    (u : (surfaceLaplacian hN).domain) {r : ℝ} (hr : 0 ≤ r) (hr' : r ≤ 1)
    (heig : surfaceLaplacian hN u = ((1 / 4 - r ^ 2 : ℝ) : ℂ) • u.val) :
    (originalEigenfunction hN u r heig =ᵐ[volume] surfaceL2Lift u.val) ∧
      ∀ (g : effectiveGamma0 N) z, originalEigenfunction hN u r heig (g • z) =
        originalEigenfunction hN u r heig z :=
  SmoothBridge.ae_eq_and_invariant_of_fourier hN u.val
    (originalEigenfunction_coordinateSmooth hN u r heig).continuous
    (originalEigenfunction_periodic hN u r heig)
    (originalEigenfunction_fourier_ae hN u hr hr' heig)

def originalEigenvectorSmoothRepresentative {N : ℕ} (hN : 0 < N)
    (u : (surfaceLaplacian hN).domain) {r : ℝ} (hr : 0 ≤ r) (hr' : r ≤ 1)
    (heig : surfaceLaplacian hN u = ((1 / 4 - r ^ 2 : ℝ) : ℂ) • u.val) : smoothL2Domain N :=
  ⟨originalEigenfunction hN u r heig,
    (originalEigenfunction_ae_invariant hN u hr hr' heig).2,
    originalEigenfunction_coordinateSmooth hN u r heig,
    (surfaceL2Lift_memLp_fundamentalDomain u.val).ae_eq
      (ae_restrict_of_ae (originalEigenfunction_ae_invariant hN u hr hr' heig).1.symm)⟩

theorem originalEigenvectorSmoothRepresentative_embedding {N : ℕ} (hN : 0 < N)
    (u : (surfaceLaplacian hN).domain) {r : ℝ} (hr : 0 ≤ r) (hr' : r ≤ 1)
    (heig : surfaceLaplacian hN u = ((1 / 4 - r ^ 2 : ℝ) : ℂ) • u.val) :
    smoothL2Embedding N (originalEigenvectorSmoothRepresentative hN u hr hr' heig) = u.val := by
  apply smoothL2Embedding_eq_of_ae_surfaceL2Lift
  exact (originalEigenfunction_ae_invariant hN u hr hr' heig).1

end

end Erdos287.TauCetiPort.Smooth
end

-- Source: Erdos287/SpectralGap/Hecke/SmoothAction.lean (github.com/Galuisss/erdos-287-lean) ; modified
section
seal Real.instZero Real.instOne Real.instAdd Real.instNeg Real.instMul Real.instInv Real.instLT Real.instLE Real.instMax Real.instMin
section

namespace Erdos287.SpectralGap.Hecke

open MeasureTheory MaassPoincare CuspNormalizer TauCetiPort.Hecke

noncomputable section


set_option maxHeartbeats 600000 in
lemma smooth_realGamma0_invariant {N : ℕ} (F : smoothL2Domain N) :
    ∀ g ∈ realGamma0 N, ∀ z, F.val (g • z) = F.val z := by
  rintro _ ⟨γ, hγ, rfl⟩ z
  simpa only [realEmbedding_smul, gammaEffectiveProjection_smul] using
    F.property.1 (gammaEffectiveProjection N ⟨γ, hγ⟩) z

set_option maxHeartbeats 600000 in
lemma smoothL2Embedding_eq_of_lift_ae {N : ℕ} (F : smoothL2Domain N)
    (u : Lp ℂ 2 (quotientArea N)) (hu : surfaceL2Lift u =ᵐ[volume] F.val) :
    smoothL2Embedding N F = u := by
  apply ext_inner_left ℂ
  intro v
  rw [surface_inner_eq_lift_integral, surface_inner_eq_lift_integral]
  apply integral_congr_ae
  filter_upwards [ae_restrict_of_ae (surfaceL2Lift_smooth_ae F), ae_restrict_of_ae hu] with z hF hu
  rw [hF, hu]

set_option maxHeartbeats 600000 in
def smoothDilationPullback {N p : ℕ} (hN : 0 < N) (hp : 0 < p) (F : smoothL2Domain N) :
    smoothL2Domain (N * p) := by
  have hi := dilationFunction_invariant hp F.val (smooth_realGamma0_invariant F)
  have hsm := coordinateSmooth_realMobius F.property.2.1 (widthDilation hp)
  refine ⟨dilationFunction hp F.val, hi, hsm, ?_⟩
  have hu := surfaceL2Lift_dilationPullback_ae hN hp (smoothL2Embedding N F)
  have hF := (widthDilation_measurePreserving hp).quasiMeasurePreserving.ae (surfaceL2Lift_smooth_ae F)
  have he : surfaceL2Lift (dilationPullback hN hp (smoothL2Embedding N F)) =ᵐ[volume]
      dilationFunction hp F.val := hu.trans hF
  exact (surfaceL2Lift_memLp_fundamentalDomain _).ae_eq (ae_restrict_of_ae he)

set_option maxHeartbeats 600000 in
lemma smoothDilationPullback_embedding {N p : ℕ} (hN : 0 < N) (hp : 0 < p)
    (F : smoothL2Domain N) :
    smoothL2Embedding (N * p) (smoothDilationPullback hN hp F) =
      dilationPullback hN hp (smoothL2Embedding N F) := by
  apply smoothL2Embedding_eq_of_lift_ae
  exact (surfaceL2Lift_dilationPullback_ae hN hp (smoothL2Embedding N F)).trans
    ((widthDilation_measurePreserving hp).quasiMeasurePreserving.ae (surfaceL2Lift_smooth_ae F))

set_option maxHeartbeats 600000 in
def smoothHeckeCorrespondence {N p : ℕ} (hN : 0 < N) (hp : 0 < p) (F : smoothL2Domain N) :
    smoothL2Domain N :=
  (Real.sqrt (p : ℝ) : ℂ)⁻¹ • smoothLevelTrace (dvd_mul_right N p) (Nat.mul_pos hN hp)
    (smoothDilationPullback hN hp F)

set_option maxHeartbeats 600000 in
theorem smoothHeckeCorrespondence_embedding {N p : ℕ} (hN : 0 < N) (hp : 0 < p)
    (F : smoothL2Domain N) :
    smoothL2Embedding N (smoothHeckeCorrespondence hN hp F) =
      heckeCorrespondence hN hp (smoothL2Embedding N F) := by
  rw [smoothHeckeCorrespondence, map_smul, ← levelPullback_adjoint_smooth,
    smoothDilationPullback_embedding]
  rfl

set_option maxHeartbeats 600000 in
theorem smoothHeckeCorrespondence_val {N p : ℕ} (hN : 0 < N) (hp : p.Prime)
    (hpN : p.Coprime N) (F : smoothL2Domain N) :
    (smoothHeckeCorrespondence hN hp.pos F).val = normalisedPrimeFunction hp.pos F.val := by
  change (fun z => (Real.sqrt (p : ℝ) : ℂ)⁻¹ *
    relativeTrace N (N * p) (dilationFunction hp.pos F.val) z) = _
  rw [relativeTrace_dilationFunction_eq_primeFunction hN hp hpN F.val (smooth_realGamma0_invariant F)]
  rfl

end

end Erdos287.SpectralGap.Hecke
end
end

-- Source: Erdos287/TauCetiPort/Hecke/FourierSmooth.lean (github.com/Galuisss/erdos-287-lean) ; modified
/-
Copyright (c) 2026 The Erdős 287 contributors. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.TauCeti.
-/
section
seal Real.instZero Real.instOne Real.instAdd Real.instNeg Real.instMul Real.instInv Real.instLT Real.instLE Real.instMax Real.instMin
section

namespace Erdos287.TauCetiPort.Hecke

open MaassPoincare SpectralGap

noncomputable section

end

end Erdos287.TauCetiPort.Hecke
end
end

-- Source: Erdos287/SpectralGap/Hecke/CuspAction.lean (github.com/Galuisss/erdos-287-lean) ; modified
section
seal Real.instZero Real.instOne Real.instAdd Real.instNeg Real.instMul Real.instInv Real.instLT Real.instLE Real.instMax Real.instMin
section

namespace Erdos287.SpectralGap.Hecke

open MeasureTheory MaassPoincare CuspNormalizer TauCetiPort.Hecke
open scoped MatrixGroups

noncomputable section


set_option maxHeartbeats 600000 in
lemma upperIntegral_normalized_row {N p : ℕ} (hN : 0 < N) (hp : 0 < p)
    (U : UpperIntegral p) (x y : ℝ) (hy : 0 < y) :
    U.element hp • (widthDilation hN • horocyclePoint x y hy) =
      widthDilation hN • horocyclePoint
        ((U.affineScale : ℝ) * x + (U.affineShift : ℝ) / N)
        ((U.affineScale : ℝ) * y)
        (mul_pos (by exact_mod_cast U.affineScale_pos) hy) := by
  apply UpperHalfPlane.ext
  rw [U.coe_element_smul_affine hp, coe_widthDilation_smul, coe_widthDilation_smul]
  have hh : (horocyclePoint
      ((U.affineScale : ℝ) * x + (U.affineShift : ℝ) / N)
      ((U.affineScale : ℝ) * y) (mul_pos (by exact_mod_cast U.affineScale_pos) hy) : ℂ) =
        (U.affineScale : ℂ) * (horocyclePoint x y hy : ℂ) +
          ((U.affineShift : ℝ) / N : ℝ) := by
    apply Complex.ext <;> simp [horocyclePoint, Complex.mul_re, Complex.mul_im] <;> push_cast <;> ring
  rw [hh]
  have hNR : (N : ℂ) ≠ 0 := by exact_mod_cast hN.ne'
  push_cast
  field_simp [hNR]

set_option maxHeartbeats 600000 in
lemma prime_branch_cusp_integral_eq_zero {N p : ℕ} (hN : 0 < N) (hp : 0 < p)
    (F : smoothL2Domain N) (hc : IsAllCuspidal hN F) (γ : SL(2, ℤ))
    (i : Option (Fin p)) {y : ℝ} (hy : 0 < y) :
    (∫ x in (0 : ℝ)..(p : ℝ), F.val
      (primeReal hp i • (γ • (widthDilation hN • horocyclePoint x y hy)))) = 0 := by
  obtain ⟨δ, U, hfac⟩ := primeReal_mul_upper_factor hp i γ
  have ha : (0 : ℝ) < U.affineScale := by exact_mod_cast U.affineScale_pos
  have hk : (U.affineScale : ℝ) * (p : ℝ) = ((U.a ^ 2 : ℕ) : ℝ) := by
    exact_mod_cast U.affineScale_mul_level
  have he (x : ℝ) : F.val
      (primeReal hp i • (γ • (widthDilation hN • horocyclePoint x y hy))) =
        modularCuspChart hN F δ (horocyclePoint
          ((U.affineScale : ℝ) * x + (U.affineShift : ℝ) / N)
          ((U.affineScale : ℝ) * y) (mul_pos ha hy)) := by
    rw [← realEmbedding_smul γ, ← mul_smul, hfac, mul_smul, realEmbedding_smul,
      upperIntegral_normalized_row hN hp U]
    rfl
  simp_rw [he]
  exact allCuspidal_affine_row_integral_eq_zero hN F hc δ hy ha
    ((U.affineShift : ℝ) / N) (p : ℝ) (U.a ^ 2) hk

set_option maxHeartbeats 600000 in
lemma primeFunction_eq_sum {p : ℕ} (hp : 0 < p) (F : UpperHalfPlane → ℂ)
    (z : UpperHalfPlane) :
    primeFunction hp F z = ∑ i : Option (Fin p), F (primeReal hp i • z) := by
  simp [Fintype.sum_option, primeFunction, dilationFunction, upperSum, primeReal]

set_option maxHeartbeats 600000 in
theorem smoothHeckeCorrespondence_allCuspidal {N p : ℕ} (hN : 0 < N) (hp : p.Prime)
    (hpN : p.Coprime N) (F : smoothL2Domain N) (hc : IsAllCuspidal hN F) :
    IsAllCuspidal hN (smoothHeckeCorrespondence hN hp.pos F) := by
  intro γ y hy
  let G := smoothHeckeCorrespondence hN hp.pos F
  let row : ℝ → ℂ := fun x => modularCuspChart hN G γ (horocyclePoint x y hy)
  have hcoord (x : ℝ) : UpperHalfPlane.ofComplex (⟨x, y⟩ : ℂ) = horocyclePoint x y hy := by
    rw [UpperHalfPlane.ofComplex_apply_of_im_pos hy]
    rfl
  have hrow : Continuous row := by
    simpa only [hcoord] using ((modularCuspChart_coordinateSmooth hN G γ).horizontal y hy).continuous
  have hper : Function.Periodic row 1 := by
    intro x
    have hh := modularCuspChart_periodic hN G γ 1 (horocyclePoint x y hy)
    have he : (1 : ℝ) +ᵥ horocyclePoint x y hy = horocyclePoint (x + 1) y hy := by
      simpa only [Int.cast_one] using (horocyclePoint_add_int 1 x y hy).symm
    simpa only [Int.cast_one, he] using hh
  have hlong : (∫ x in (0 : ℝ)..(p : ℝ), row x) = 0 := by
    have he (x : ℝ) : row x = (Real.sqrt (p : ℝ) : ℂ)⁻¹ *
        ∑ i : Option (Fin p), F.val (primeReal hp.pos i •
          (γ • (widthDilation hN • horocyclePoint x y hy))) := by
      change G.val (γ • (widthDilation hN • horocyclePoint x y hy)) = _
      rw [show G.val = normalisedPrimeFunction hp.pos F.val from smoothHeckeCorrespondence_val hN hp hpN F]
      exact congrArg ((Real.sqrt (p : ℝ) : ℂ)⁻¹ * ·) (primeFunction_eq_sum hp.pos F.val _)
    simp_rw [he]
    rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_finsetSum]
    · simp only [prime_branch_cusp_integral_eq_zero hN hp.pos F hc γ, Finset.sum_const_zero, mul_zero]
    · intro i _
      have hs := (coordinateSmooth_realMobius
        ((coordinateSmooth_realMobius F.property.2.1 (primeReal hp.pos i)).mobius γ)
        (widthDilation hN)).horizontal y hy
      have hc1 : Continuous (fun x : ℝ => F.val (primeReal hp.pos i •
          (γ • (widthDilation hN • horocyclePoint x y hy)))) := by
        simpa only [hcoord] using hs.continuous
      exact hc1.intervalIntegrable 0 p
  have hz := periodic_integral_eq_zero_of_nat_multiple hrow hper hp.pos hlong
  simpa only [heightFourierCoefficient, phase, neg_zero, Int.cast_zero, zero_mul,
    Complex.exp_zero, mul_one, hcoord] using hz

end

end Erdos287.SpectralGap.Hecke
end
end

-- Source: Erdos287/SpectralGap/Hecke/PrimeCommutativity.lean (github.com/Galuisss/erdos-287-lean) ; modified
section
seal Real.instZero Real.instOne Real.instAdd Real.instNeg Real.instMul Real.instInv Real.instLT Real.instLE Real.instMax Real.instMin
section

namespace Erdos287.SpectralGap.Hecke

open MeasureTheory MaassPoincare CuspNormalizer TauCetiPort.Hecke

noncomputable section


set_option maxHeartbeats 600000 in
theorem smoothHeckeCorrespondence_comm {N p q : ℕ} (hN : 0 < N)
    (hp : p.Prime) (hq : q.Prime) (hpN : p.Coprime N) (hqN : q.Coprime N)
    (hpq : p.Coprime q) (F : smoothL2Domain N) :
    smoothHeckeCorrespondence hN hp.pos (smoothHeckeCorrespondence hN hq.pos F) =
      smoothHeckeCorrespondence hN hq.pos (smoothHeckeCorrespondence hN hp.pos F) := by
  apply Subtype.ext
  rw [smoothHeckeCorrespondence_val hN hp hpN, smoothHeckeCorrespondence_val hN hq hqN,
    smoothHeckeCorrespondence_val hN hq hqN, smoothHeckeCorrespondence_val hN hp hpN]
  apply normalisedPrimeFunction_comm hp.pos hq.pos hpq F.val
  intro t z
  simpa only [realEmbedding_smul, gammaEffectiveProjection_smul, MaassPoincare.translation] using
    F.property.1 (gammaEffectiveProjection N (translation N t)) z

set_option maxHeartbeats 600000 in
theorem heckeCorrespondence_commute {N p q : ℕ} (hN : 0 < N)
    (hp : p.Prime) (hq : q.Prime) (hpN : p.Coprime N) (hqN : q.Coprime N)
    (hpq : p.Coprime q) :
    Commute (heckeCorrespondence hN hp.pos) (heckeCorrespondence hN hq.pos) := by
  apply ContinuousLinearMap.ext
  intro u
  refine (smoothL2Embedding_denseRange hN).induction_on u ?_ ?_
  · exact isClosed_eq
      ((heckeCorrespondence hN hp.pos).continuous.comp (heckeCorrespondence hN hq.pos).continuous)
      ((heckeCorrespondence hN hq.pos).continuous.comp (heckeCorrespondence hN hp.pos).continuous)
  · intro F
    change heckeCorrespondence hN hp.pos (heckeCorrespondence hN hq.pos (smoothL2Embedding N F)) =
      heckeCorrespondence hN hq.pos (heckeCorrespondence hN hp.pos (smoothL2Embedding N F))
    rw [← smoothHeckeCorrespondence_embedding, ← smoothHeckeCorrespondence_embedding,
      ← smoothHeckeCorrespondence_embedding, ← smoothHeckeCorrespondence_embedding]
    exact congrArg (smoothL2Embedding N) (smoothHeckeCorrespondence_comm hN hp hq hpN hqN hpq F)

end

end Erdos287.SpectralGap.Hecke
end
end

-- Source: Erdos287/SpectralGap/Hecke/SelfAdjoint.lean (github.com/Galuisss/erdos-287-lean) ; modified
section
seal Real.instZero Real.instOne Real.instAdd Real.instNeg Real.instMul Real.instInv Real.instLT Real.instLE Real.instMax Real.instMin
section

namespace Erdos287.SpectralGap.Hecke

open MeasureTheory MaassPoincare CuspNormalizer TauCetiPort.Hecke

noncomputable section


set_option maxHeartbeats 600000 in
lemma surfaceL2Lift_injective_ae {N : ℕ} (u v : Lp ℂ 2 (quotientArea N))
    (h : surfaceL2Lift u =ᵐ[volume] surfaceL2Lift v) : u = v := by
  apply ext_inner_left ℂ
  intro w
  rw [surface_inner_eq_lift_integral, surface_inner_eq_lift_integral]
  apply integral_congr_ae
  filter_upwards [ae_restrict_of_ae h] with z hz
  rw [hz]

set_option maxHeartbeats 600000 in
def heckeAtkinUnitary {N p : ℕ} (hp : 0 < p) (hpN : p.Coprime N) :
    Lp ℂ 2 (quotientArea (N * p)) ≃ₗᵢ[ℂ] Lp ℂ 2 (quotientArea (N * p)) :=
  normalizerUnitary (heckeAtkinLehnerData hpN) hp (Nat.mul_comm p N)

set_option maxHeartbeats 600000 in
lemma heckeAtkinUnitary_involutive {N p : ℕ} (hp : 0 < p) (hpN : p.Coprime N) :
    Function.Involutive (heckeAtkinUnitary hp hpN) := by
  intro u
  apply surfaceL2Lift_injective_ae
  let w := heckeAtkinLehnerData hpN
  have h1 := surfaceL2Lift_normalizerUnitary_ae w hp (Nat.mul_comm p N) (heckeAtkinUnitary hp hpN u)
  have h2 := (w.measurePreserving hp).quasiMeasurePreserving.ae
    (surfaceL2Lift_normalizerUnitary_ae w hp (Nat.mul_comm p N) u)
  filter_upwards [h1, h2] with z hz1 hz2
  change surfaceL2Lift (heckeAtkinUnitary hp hpN (heckeAtkinUnitary hp hpN u)) z =
    surfaceL2Lift (heckeAtkinUnitary hp hpN u) (w.element hp • z) at hz1
  change surfaceL2Lift (heckeAtkinUnitary hp hpN u) (w.element hp • z) =
    surfaceL2Lift u (w.element hp • (w.element hp • z)) at hz2
  rw [hz1, hz2, ← mul_smul]
  change surfaceL2Lift u (((heckeAtkinLehnerData hpN).element hp *
    (heckeAtkinLehnerData hpN).element hp) • z) = _
  rw [heckeAtkinLehner_square hp hpN, realEmbedding_smul]
  exact surfaceL2Lift_invariant u
    (gammaEffectiveProjection (N * p) ⟨heckeAtkinLehnerSquare hpN, heckeAtkinLehnerSquare_mem hpN⟩) z

set_option maxHeartbeats 600000 in
lemma heckeAtkinUnitary_isSelfAdjoint {N p : ℕ} (hp : 0 < p) (hpN : p.Coprime N) :
    IsSelfAdjoint (heckeAtkinUnitary hp hpN).toContinuousLinearEquiv.toContinuousLinearMap := by
  apply ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mpr
  intro u v
  have hv : (heckeAtkinUnitary hp hpN).symm v = heckeAtkinUnitary hp hpN v := by
    apply (heckeAtkinUnitary hp hpN).injective
    rw [LinearIsometryEquiv.apply_symm_apply, heckeAtkinUnitary_involutive hp hpN v]
  exact ((heckeAtkinUnitary hp hpN).inner_map_eq_flip u v).trans
    (congrArg (fun w => inner ℂ u w) hv)

set_option maxHeartbeats 600000 in
theorem dilationPullback_eq_heckeAtkinUnitary_levelPullback {N p : ℕ} (hN : 0 < N)
    (hp : 0 < p) (hpN : p.Coprime N) (u : Lp ℂ 2 (quotientArea N)) :
    dilationPullback hN hp u = heckeAtkinUnitary hp hpN
      (levelPullback (dvd_mul_right N p) (Nat.mul_pos hN hp) u) := by
  apply surfaceL2Lift_injective_ae
  let w := heckeAtkinLehnerData hpN
  have hD := surfaceL2Lift_dilationPullback_ae hN hp u
  have hU := surfaceL2Lift_normalizerUnitary_ae w hp (Nat.mul_comm p N)
    (levelPullback (dvd_mul_right N p) (Nat.mul_pos hN hp) u)
  have hL := (w.measurePreserving hp).quasiMeasurePreserving.ae
    (surfaceL2Lift_levelPullback_ae (dvd_mul_right N p) (Nat.mul_pos hN hp) u)
  filter_upwards [hD, hU, hL] with z hzD hzU hzL
  change surfaceL2Lift (heckeAtkinUnitary hp hpN
    (levelPullback (dvd_mul_right N p) (Nat.mul_pos hN hp) u)) z =
      surfaceL2Lift (levelPullback (dvd_mul_right N p) (Nat.mul_pos hN hp) u) (w.element hp • z) at hzU
  rw [hzD, hzU, hzL]
  change surfaceL2Lift u (widthDilation hp • z) =
    surfaceL2Lift u ((heckeAtkinLehnerData hpN).element hp • z)
  rw [heckeAtkinLehner_eq_sigma_dilation hp hpN, mul_smul, realEmbedding_smul]
  exact (surfaceL2Lift_invariant u
    (gammaEffectiveProjection N ⟨heckeSigma hpN, heckeSigma_mem hpN⟩) (widthDilation hp • z)).symm

set_option maxHeartbeats 600000 in
theorem heckeCorrespondence_isSelfAdjoint {N p : ℕ} (hN : 0 < N) (hp : 0 < p)
    (hpN : p.Coprime N) : IsSelfAdjoint (heckeCorrespondence hN hp) := by
  apply ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mpr
  intro u v
  change inner ℂ ((Real.sqrt (p : ℝ) : ℂ)⁻¹ •
      (levelPullback (dvd_mul_right N p) (Nat.mul_pos hN hp)).adjoint (dilationPullback hN hp u)) v =
    inner ℂ u ((Real.sqrt (p : ℝ) : ℂ)⁻¹ •
      (levelPullback (dvd_mul_right N p) (Nat.mul_pos hN hp)).adjoint (dilationPullback hN hp v))
  rw [inner_smul_left, inner_smul_right, ContinuousLinearMap.adjoint_inner_left,
    ContinuousLinearMap.adjoint_inner_right,
    dilationPullback_eq_heckeAtkinUnitary_levelPullback hN hp hpN,
    dilationPullback_eq_heckeAtkinUnitary_levelPullback hN hp hpN]
  have hs := (heckeAtkinUnitary_isSelfAdjoint hp hpN).isSymmetric
    (levelPullback (dvd_mul_right N p) (Nat.mul_pos hN hp) u)
    (levelPullback (dvd_mul_right N p) (Nat.mul_pos hN hp) v)
  change inner ℂ (heckeAtkinUnitary hp hpN (levelPullback (dvd_mul_right N p) (Nat.mul_pos hN hp) u))
      (levelPullback (dvd_mul_right N p) (Nat.mul_pos hN hp) v) =
    inner ℂ (levelPullback (dvd_mul_right N p) (Nat.mul_pos hN hp) u)
      (heckeAtkinUnitary hp hpN (levelPullback (dvd_mul_right N p) (Nat.mul_pos hN hp) v)) at hs
  rw [hs]
  simp only [map_inv₀, Complex.conj_ofReal]

end

end Erdos287.SpectralGap.Hecke
end
end

-- Source: Erdos287/TauCetiPort/Smooth/Complementary.lean (github.com/Galuisss/erdos-287-lean) ; modified
section
namespace Erdos287.TauCetiPort.Smooth

open MeasureTheory Set MaassPoincare

noncomputable section

def complementaryOrder (lam : ℝ) : ℝ := Real.sqrt (1 / 4 - lam)

lemma complementaryOrder_nonneg (lam : ℝ) : 0 ≤ complementaryOrder lam := Real.sqrt_nonneg _

lemma complementaryOrder_le_one {lam : ℝ} (hlam : 0 ≤ lam) : complementaryOrder lam ≤ 1 := by
  unfold complementaryOrder
  apply Real.sqrt_le_iff.mpr
  constructor
  · norm_num
  · nlinarith

lemma complementaryOrder_eigenvalue {lam : ℝ} (hlam : lam ≤ 1 / 4) :
    1 / 4 - complementaryOrder lam ^ 2 = lam := by
  rw [complementaryOrder, Real.sq_sqrt (sub_nonneg.mpr hlam)]
  ring

def smallEigenvectorSmoothRepresentative {N : ℕ} (hN : 0 < N)
    (u : (surfaceLaplacian hN).domain) (lam : ℝ) (hlam0 : 0 ≤ lam) (hlam : lam ≤ 1 / 4)
    (heig : surfaceLaplacian hN u = (lam : ℂ) • u.val) : smoothL2Domain N :=
  originalEigenvectorSmoothRepresentative hN u (complementaryOrder_nonneg lam)
    (complementaryOrder_le_one hlam0) (by rwa [complementaryOrder_eigenvalue hlam])

theorem smallEigenvectorSmoothRepresentative_embedding {N : ℕ} (hN : 0 < N)
    (u : (surfaceLaplacian hN).domain) (lam : ℝ) (hlam0 : 0 ≤ lam) (hlam : lam ≤ 1 / 4)
    (heig : surfaceLaplacian hN u = (lam : ℂ) • u.val) :
    smoothL2Embedding N (smallEigenvectorSmoothRepresentative hN u lam hlam0 hlam heig) = u.val :=
  originalEigenvectorSmoothRepresentative_embedding hN u (complementaryOrder_nonneg lam)
    (complementaryOrder_le_one hlam0) (by rwa [complementaryOrder_eigenvalue hlam])

theorem surface_eigengraph_exists_smooth {N : ℕ} (hN : 0 < N)
    (u : Lp ℂ 2 (quotientArea N)) (lam : ℝ) (hlam0 : 0 ≤ lam) (hlam : lam ≤ 1 / 4)
    (heig : (u, (lam : ℂ) • u) ∈ (surfaceLaplacian hN).graph) :
    ∃ F : smoothL2Domain N, smoothL2Embedding N F = u := by
  have hd := LinearPMap.mem_domain_of_mem_graph heig
  have he : surfaceLaplacian hN ⟨u, hd⟩ = (lam : ℂ) • u :=
    ((LinearPMap.image_iff hd).mpr heig).symm
  exact ⟨smallEigenvectorSmoothRepresentative hN ⟨u, hd⟩ lam hlam0 hlam he,
    smallEigenvectorSmoothRepresentative_embedding hN ⟨u, hd⟩ lam hlam0 hlam he⟩

end

end Erdos287.TauCetiPort.Smooth
end

-- Source: Erdos287/SpectralGap/Hecke/SmallEigenspace.lean (github.com/Galuisss/erdos-287-lean) ; modified
section
namespace Erdos287.SpectralGap.Hecke

open MeasureTheory MaassPoincare

noncomputable section


set_option maxHeartbeats 600000 in
def GoodPrime (N : ℕ) := {p : ℕ // p.Prime ∧ p.Coprime N}

set_option maxHeartbeats 600000 in
theorem heckeCorrespondence_mem_allCuspLaplacianEigenSpace {N p : ℕ} (hN : 0 < N)
    (hp : p.Prime) (hpN : p.Coprime N) (lam : ℝ) (h0 : 0 ≤ lam) (hle : lam ≤ 1 / 4)
    (u : allCuspLaplacianEigenSpace hN (lam : ℂ)) :
    heckeCorrespondence hN hp.pos u.val ∈ allCuspLaplacianEigenSpace hN (lam : ℂ) := by
  have hu : (u.val, (lam : ℂ) • u.val) ∈ (surfaceLaplacian hN).graph := u.property.2
  obtain ⟨F, hF⟩ := TauCetiPort.Smooth.surface_eigengraph_exists_smooth hN u.val lam h0 hle hu
  have hc : IsAllCuspidal hN F := (smooth_mem_allCuspSurfaceSpace_iff hN F).mp (hF ▸ u.property.1)
  refine ⟨?_, ?_⟩
  · have hh := smooth_mem_allCuspSurfaceSpace hN (smoothHeckeCorrespondence hN hp.pos F)
      (smoothHeckeCorrespondence_allCuspidal hN hp hpN F hc)
    rwa [smoothHeckeCorrespondence_embedding, hF] at hh
  · have hd := LinearPMap.mem_domain_of_mem_graph hu
    have he := ((LinearPMap.image_iff hd).mpr hu).symm
    let v : (surfaceLaplacian hN).domain := ⟨u.val, hd⟩
    have ht := heckeCorrespondence_surfaceLaplacian hN hp.pos v
    have hv : heckeCorrespondence hN hp.pos u.val ∈ (surfaceLaplacian hN).domain :=
      heckeCorrespondence_mem_surfaceLaplacian_domain hN hp.pos v
    apply (LinearPMap.image_iff hv).mp
    change (lam : ℂ) • heckeCorrespondence hN hp.pos u.val = _
    exact (ht.trans (by rw [he, map_smul])).symm

set_option maxHeartbeats 600000 in
def smallEigenHecke {N : ℕ} (hN : 0 < N) (lam : ℝ) (h0 : 0 ≤ lam) (hle : lam ≤ 1 / 4)
    (p : GoodPrime N) :
    allCuspLaplacianEigenSpace hN (lam : ℂ) →L[ℂ] allCuspLaplacianEigenSpace hN (lam : ℂ) :=
  ((heckeCorrespondence hN p.property.1.pos).domRestrict
    (allCuspLaplacianEigenSpace hN (lam : ℂ))).codRestrict
      (allCuspLaplacianEigenSpace hN (lam : ℂ))
      (heckeCorrespondence_mem_allCuspLaplacianEigenSpace hN p.property.1 p.property.2 lam h0 hle)

set_option maxHeartbeats 600000 in
lemma smallEigenHecke_isSymmetric {N : ℕ} (hN : 0 < N) (lam : ℝ) (h0 : 0 ≤ lam)
    (hle : lam ≤ 1 / 4) (p : GoodPrime N) :
    (smallEigenHecke hN lam h0 hle p).toLinearMap.IsSymmetric := by
  intro u v
  exact (heckeCorrespondence_isSelfAdjoint hN p.property.1.pos p.property.2).isSymmetric u.val v.val

set_option maxHeartbeats 600000 in
lemma smallEigenHecke_pairwise_commute {N : ℕ} (hN : 0 < N) (lam : ℝ) (h0 : 0 ≤ lam)
    (hle : lam ≤ 1 / 4) :
    Pairwise (fun p q : GoodPrime N => Commute (smallEigenHecke hN lam h0 hle p).toLinearMap
      (smallEigenHecke hN lam h0 hle q).toLinearMap) := by
  intro p q hpq
  have hn : p.val ≠ q.val := fun he => hpq (Subtype.ext he)
  have hc : p.val.Coprime q.val := (Nat.coprime_primes p.property.1 q.property.1).mpr hn
  have hh := heckeCorrespondence_commute hN p.property.1 q.property.1 p.property.2 q.property.2 hc
  apply LinearMap.ext
  intro u
  apply Subtype.ext
  exact congrArg (fun A : Lp ℂ 2 (quotientArea N) →L[ℂ] Lp ℂ 2 (quotientArea N) => A u.val) hh.eq

end

end Erdos287.SpectralGap.Hecke
end

-- Source: Erdos287/SpectralGap/Hecke/JointEigenbasis.lean (github.com/Galuisss/erdos-287-lean) ; modified
section
namespace Erdos287.SpectralGap.Hecke

open MeasureTheory MaassPoincare Module.End

noncomputable section


set_option maxHeartbeats 600000 in
local instance (N : ℕ) : DecidableEq (GoodPrime N → ℂ) := Classical.decEq _

set_option maxHeartbeats 600000 in
def smallEigenJointSpace {N : ℕ} (hN : 0 < N) (lam : ℝ) (h0 : 0 ≤ lam) (hle : lam ≤ 1 / 4)
    (χ : GoodPrime N → ℂ) : Submodule ℂ (allCuspLaplacianEigenSpace hN (lam : ℂ)) :=
  ⨅ p, eigenspace (smallEigenHecke hN lam h0 hle p).toLinearMap (χ p)

set_option maxHeartbeats 600000 in
lemma smallEigenJointSpace_orthogonal {N : ℕ} (hN : 0 < N) (lam : ℝ) (h0 : 0 ≤ lam)
    (hle : lam ≤ 1 / 4) :
    OrthogonalFamily ℂ (fun χ => smallEigenJointSpace hN lam h0 hle χ)
      (fun χ => (smallEigenJointSpace hN lam h0 hle χ).subtypeₗᵢ) :=
  LinearMap.IsSymmetric.orthogonalFamily_iInf_eigenspaces
    (fun p => smallEigenHecke_isSymmetric hN lam h0 hle p)

set_option maxHeartbeats 600000 in
def SmallEigenCharacter {N : ℕ} (hN : 0 < N) (lam : ℝ) (h0 : 0 ≤ lam) (hle : lam ≤ 1 / 4) :=
  {χ : GoodPrime N → ℂ // smallEigenJointSpace hN lam h0 hle χ ≠ ⊥}

set_option maxHeartbeats 600000 in
local instance {N : ℕ} (hN : 0 < N) (lam : ℝ) (h0 : 0 ≤ lam) (hle : lam ≤ 1 / 4) :
    DecidableEq (SmallEigenCharacter hN lam h0 hle) := Classical.decEq _

set_option maxHeartbeats 600000 in
instance smallEigenCharacter_fintype {N : ℕ} (hN : 0 < N) (lam : ℝ) (h0 : 0 ≤ lam)
    (hle : lam ≤ 1 / 4) : Fintype (SmallEigenCharacter hN lam h0 hle) := by
  letI := finiteDimensional_allCuspLaplacianEigenSpace hN lam h0
  exact (smallEigenJointSpace_orthogonal hN lam h0 hle).independent.fintypeNeBotOfFiniteDimensional

end

end Erdos287.SpectralGap.Hecke
end

-- Source: Erdos287/SpectralGap/Hecke/FrickeSymmetry.lean (github.com/Galuisss/erdos-287-lean) ; modified
section
seal Real.instZero Real.instOne Real.instAdd Real.instNeg Real.instMul Real.instInv Real.instLT Real.instLE Real.instMax Real.instMin
section

namespace Erdos287.SpectralGap.Hecke

open MeasureTheory MaassPoincare

noncomputable section


set_option maxHeartbeats 600000 in
lemma fricke_smul_involutive {N : ℕ} (hN : 0 < N) (z : UpperHalfPlane) :
    (frickeData N).element hN • ((frickeData N).element hN • z) = z := by
  apply UpperHalfPlane.ext
  rw [coe_fricke_smul, coe_fricke_smul]
  have hNZ : (N : ℂ) ≠ 0 := by exact_mod_cast hN.ne'
  have hz : (z : ℂ) ≠ 0 := by
    intro he
    have hi := congrArg Complex.im he
    exact z.im_pos.ne' hi
  field_simp [hNZ, hz]

set_option maxHeartbeats 600000 in
theorem frickeUnitary_involutive {N : ℕ} (hN : 0 < N) : Function.Involutive (frickeUnitary hN) := by
  intro u
  apply surfaceL2Lift_injective_ae
  have h1 := surfaceL2Lift_frickeUnitary_ae hN (frickeUnitary hN u)
  have h2 := ((frickeData N).measurePreserving hN).quasiMeasurePreserving.ae
    (surfaceL2Lift_frickeUnitary_ae hN u)
  filter_upwards [h1, h2] with z hz1 hz2
  rw [hz1, hz2, fricke_smul_involutive hN]

set_option maxHeartbeats 600000 in
lemma normalizerUnitary_inverse {a b L : ℕ} (w : CuspNormalizer.Data a b) (ha : 0 < a)
    (hL : a * b = L) (u : Lp ℂ 2 (quotientArea L)) :
    normalizerUnitary w.inverse ha hL u = (normalizerUnitary w ha hL).symm u := by
  subst L
  exact CuspTransport.unitary_inverse_apply w ha u

set_option maxHeartbeats 600000 in
lemma inverseFrickeUnitary_eq {N : ℕ} (hN : 0 < N) (u : Lp ℂ 2 (quotientArea N)) :
    inverseFrickeUnitary hN u = frickeUnitary hN u := by
  have he := normalizerUnitary_inverse (frickeData N) hN (Nat.mul_one N) u
  change inverseFrickeUnitary hN u = (frickeUnitary hN).symm u at he
  apply (frickeUnitary hN).injective
  rw [he, LinearIsometryEquiv.apply_symm_apply, frickeUnitary_involutive hN u]

set_option maxHeartbeats 600000 in
def frickeOperator {N : ℕ} (hN : 0 < N) :
    Lp ℂ 2 (quotientArea N) →L[ℂ] Lp ℂ 2 (quotientArea N) :=
  (frickeUnitary hN).toContinuousLinearEquiv.toContinuousLinearMap

set_option maxHeartbeats 600000 in
theorem frickeOperator_isSelfAdjoint {N : ℕ} (hN : 0 < N) : IsSelfAdjoint (frickeOperator hN) := by
  apply ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mpr
  intro u v
  have hv : (frickeUnitary hN).symm v = frickeUnitary hN v := by
    apply (frickeUnitary hN).injective
    rw [LinearIsometryEquiv.apply_symm_apply, frickeUnitary_involutive hN v]
  exact ((frickeUnitary hN).inner_map_eq_flip u v).trans (congrArg (fun w => inner ℂ u w) hv)

set_option maxHeartbeats 600000 in
def heckeFrickeMiddle {N p : ℕ} (hN : 0 < N) (hp : 0 < p) :
    Lp ℂ 2 (quotientArea N) →L[ℂ] Lp ℂ 2 (quotientArea N) :=
  (Real.sqrt (p : ℝ) : ℂ)⁻¹ •
    (levelPullback (dvd_mul_right N p) (Nat.mul_pos hN hp)).adjoint.comp
      ((frickeOperator (Nat.mul_pos hN hp)).comp (levelPullback (dvd_mul_right N p) (Nat.mul_pos hN hp)))

set_option maxHeartbeats 600000 in
lemma heckeFrickeMiddle_isSelfAdjoint {N p : ℕ} (hN : 0 < N) (hp : 0 < p) :
    IsSelfAdjoint (heckeFrickeMiddle hN hp) := by
  have hS := (frickeOperator_isSelfAdjoint (Nat.mul_pos hN hp)).adjoint_conj
    (levelPullback (dvd_mul_right N p) (Nat.mul_pos hN hp))
  have hc : IsSelfAdjoint ((Real.sqrt (p : ℝ) : ℂ)⁻¹) := by
    change (starRingEnd ℂ) ((Real.sqrt (p : ℝ) : ℂ)⁻¹) = _
    simp only [map_inv₀, Complex.conj_ofReal]
  exact hc.smul hS

set_option maxHeartbeats 600000 in
lemma heckeCorrespondence_eq_middle_fricke {N p : ℕ} (hN : 0 < N) (hp : 0 < p) :
    heckeCorrespondence hN hp = heckeFrickeMiddle hN hp * frickeOperator hN := by
  apply ContinuousLinearMap.ext
  intro u
  change (Real.sqrt (p : ℝ) : ℂ)⁻¹ •
      (levelPullback (dvd_mul_right N p) (Nat.mul_pos hN hp)).adjoint
        (frickeUnitary (Nat.mul_pos hN hp)
          (levelPullback (dvd_mul_right N p) (Nat.mul_pos hN hp) (inverseFrickeUnitary hN u))) =
    (Real.sqrt (p : ℝ) : ℂ)⁻¹ •
      (levelPullback (dvd_mul_right N p) (Nat.mul_pos hN hp)).adjoint
        (frickeUnitary (Nat.mul_pos hN hp)
          (levelPullback (dvd_mul_right N p) (Nat.mul_pos hN hp) (frickeUnitary hN u)))
  rw [inverseFrickeUnitary_eq]

set_option maxHeartbeats 600000 in
theorem heckeCorrespondence_commute_fricke {N p : ℕ} (hN : 0 < N) (hp : 0 < p)
    (hpN : p.Coprime N) : Commute (heckeCorrespondence hN hp) (frickeOperator hN) := by
  have hSW : Commute (heckeFrickeMiddle hN hp) (frickeOperator hN) :=
    IsSelfAdjoint.commute_of_mul_eq_isSelfAdjoint _ _ _ (heckeFrickeMiddle_isSelfAdjoint hN hp)
      (frickeOperator_isSelfAdjoint hN) (heckeCorrespondence_isSelfAdjoint hN hp hpN)
      (heckeCorrespondence_eq_middle_fricke hN hp).symm
  show heckeCorrespondence hN hp * frickeOperator hN = frickeOperator hN * heckeCorrespondence hN hp
  rw [heckeCorrespondence_eq_middle_fricke hN hp]
  calc
    _ = (frickeOperator hN * heckeFrickeMiddle hN hp) * frickeOperator hN :=
      congrArg (fun A => A * frickeOperator hN) hSW.eq
    _ = _ := mul_assoc _ _ _

end

end Erdos287.SpectralGap.Hecke
end
end

-- Source: Erdos287/SpectralGap/Hecke/NormalizerCusp.lean (github.com/Galuisss/erdos-287-lean) ; modified
section
seal Real.instZero Real.instOne Real.instAdd Real.instNeg Real.instMul Real.instInv Real.instLT Real.instLE Real.instMax Real.instMin
section

namespace Erdos287.SpectralGap.Hecke

open MeasureTheory MaassPoincare CuspNormalizer TauCetiPort.Hecke
open scoped MatrixGroups

noncomputable section


set_option maxHeartbeats 600000 in
def normalizerSmoothPullback {a b L : ℕ} (w : Data a b) (ha : 0 < a) (hL : a * b = L)
    (F : smoothL2Domain L) : smoothL2Domain L := by
  subst L
  exact CuspTransport.smoothPullback w ha F

set_option maxHeartbeats 600000 in
lemma normalizerSmoothPullback_val {a b L : ℕ} (w : Data a b) (ha : 0 < a) (hL : a * b = L)
    (F : smoothL2Domain L) (z : UpperHalfPlane) :
    (normalizerSmoothPullback w ha hL F).val z = F.val (w.element ha • z) := by
  subst L
  rfl

set_option maxHeartbeats 600000 in
lemma normalizerSmoothPullback_embedding {a b L : ℕ} (w : Data a b) (ha : 0 < a) (hL : a * b = L)
    (F : smoothL2Domain L) :
    smoothL2Embedding L (normalizerSmoothPullback w ha hL F) =
      normalizerUnitary w ha hL (smoothL2Embedding L F) := by
  subst L
  exact CuspTransport.smoothL2Embedding_smoothPullback w ha F

set_option maxHeartbeats 600000 in
theorem normalizerSmoothPullback_allCuspidal {a b L : ℕ} (w : Data a b) (ha : 0 < a)
    (hL : a * b = L) (hLp : 0 < L) (F : smoothL2Domain L) (hc : IsAllCuspidal hLp F) :
    IsAllCuspidal hLp (normalizerSmoothPullback w ha hL F) := by
  intro γ y hy
  let G := normalizerSmoothPullback w ha hL F
  let row : ℝ → ℂ := fun x => modularCuspChart hLp G γ (horocyclePoint x y hy)
  have hcoord (x : ℝ) : UpperHalfPlane.ofComplex (⟨x, y⟩ : ℂ) = horocyclePoint x y hy := by
    rw [UpperHalfPlane.ofComplex_apply_of_im_pos hy]
    rfl
  have hrow : Continuous row := by
    simpa only [hcoord] using ((modularCuspChart_coordinateSmooth hLp G γ).horizontal y hy).continuous
  have hper : Function.Periodic row 1 := by
    intro x
    have hh := modularCuspChart_periodic hLp G γ 1 (horocyclePoint x y hy)
    have he : (1 : ℝ) +ᵥ horocyclePoint x y hy = horocyclePoint (x + 1) y hy := by
      simpa only [Int.cast_one] using (horocyclePoint_add_int 1 x y hy).symm
    simpa only [Int.cast_one, he] using hh
  obtain ⟨δ, U, hfac⟩ := integralSL_mul_upper_factor ha w.integralMatrix w.det_integralMatrix γ
  change w.element ha * realEmbedding γ = realEmbedding δ * U.element ha at hfac
  have hs : (0 : ℝ) < U.affineScale := by exact_mod_cast U.affineScale_pos
  have hk : (U.affineScale : ℝ) * (a : ℝ) = ((U.a ^ 2 : ℕ) : ℝ) := by
    exact_mod_cast U.affineScale_mul_level
  have he (x : ℝ) : row x = modularCuspChart hLp F δ (horocyclePoint
      ((U.affineScale : ℝ) * x + (U.affineShift : ℝ) / L)
      ((U.affineScale : ℝ) * y) (mul_pos hs hy)) := by
    change (normalizerSmoothPullback w ha hL F).val
      (γ • (widthDilation hLp • horocyclePoint x y hy)) = _
    rw [normalizerSmoothPullback_val, ← realEmbedding_smul γ, ← mul_smul, hfac,
      mul_smul, realEmbedding_smul, upperIntegral_normalized_row hLp ha U]
    rfl
  have hlong : (∫ x in (0 : ℝ)..(a : ℝ), row x) = 0 := by
    simp_rw [he]
    exact allCuspidal_affine_row_integral_eq_zero hLp F hc δ hy hs
      ((U.affineShift : ℝ) / L) (a : ℝ) (U.a ^ 2) hk
  have hz := periodic_integral_eq_zero_of_nat_multiple hrow hper ha hlong
  simpa only [heightFourierCoefficient, phase, neg_zero, Int.cast_zero, zero_mul,
    Complex.exp_zero, mul_one, hcoord] using hz

set_option maxHeartbeats 600000 in
def smoothFricke {N : ℕ} (hN : 0 < N) (F : smoothL2Domain N) : smoothL2Domain N :=
  normalizerSmoothPullback (frickeData N) hN (Nat.mul_one N) F

set_option maxHeartbeats 600000 in
theorem smoothFricke_embedding {N : ℕ} (hN : 0 < N) (F : smoothL2Domain N) :
    smoothL2Embedding N (smoothFricke hN F) = frickeUnitary hN (smoothL2Embedding N F) :=
  normalizerSmoothPullback_embedding (frickeData N) hN (Nat.mul_one N) F

set_option maxHeartbeats 600000 in
theorem smoothFricke_allCuspidal {N : ℕ} (hN : 0 < N) (F : smoothL2Domain N)
    (hc : IsAllCuspidal hN F) : IsAllCuspidal hN (smoothFricke hN F) :=
  normalizerSmoothPullback_allCuspidal (frickeData N) hN (Nat.mul_one N) hN F hc

end

end Erdos287.SpectralGap.Hecke
end
end

-- Source: Erdos287/SpectralGap/Hecke/NormalizerSpectral.lean (github.com/Galuisss/erdos-287-lean) ; modified
section
seal Real.instZero Real.instOne Real.instAdd Real.instNeg Real.instMul Real.instInv Real.instLT Real.instLE Real.instMax Real.instMin
section

namespace Erdos287.SpectralGap.Hecke

open MeasureTheory MaassPoincare CuspNormalizer

noncomputable section


lemma normalizerUnitary_eigengraph {a b L : ℕ} (w : Data a b) (ha : 0 < a) (hb : 0 < b)
    (hL : a * b = L) (hLp : 0 < L) (u : Lp ℂ 2 (quotientArea L)) (lam : ℂ)
    (hu : (u, lam • u) ∈ (surfaceLaplacian hLp).graph) :
    (normalizerUnitary w ha hL u, lam • normalizerUnitary w ha hL u) ∈ (surfaceLaplacian hLp).graph := by
  subst L
  have hd := LinearPMap.mem_domain_of_mem_graph hu
  have he := ((LinearPMap.image_iff hd).mpr hu).symm
  have ht := CuspTransport.surfaceEigenvector_unitary w ha hb ⟨u, hd⟩ lam he
  apply (LinearPMap.image_iff (CuspTransport.domainUnitary w ha hb ⟨u, hd⟩).property).mp
  exact ht.symm

end

end Erdos287.SpectralGap.Hecke
end
end

-- Source: Erdos287/SpectralGap/Hecke/FrickeEigenspace.lean (github.com/Galuisss/erdos-287-lean) ; modified
section
namespace Erdos287.SpectralGap.Hecke

open MeasureTheory MaassPoincare

noncomputable section


set_option maxHeartbeats 600000 in
theorem frickeUnitary_mem_allCuspLaplacianEigenSpace {N : ℕ} (hN : 0 < N)
    (lam : ℝ) (h0 : 0 ≤ lam) (hle : lam ≤ 1 / 4)
    (u : allCuspLaplacianEigenSpace hN (lam : ℂ)) :
    frickeUnitary hN u.val ∈ allCuspLaplacianEigenSpace hN (lam : ℂ) := by
  have hu : (u.val, (lam : ℂ) • u.val) ∈ (surfaceLaplacian hN).graph := u.property.2
  obtain ⟨F, hF⟩ := TauCetiPort.Smooth.surface_eigengraph_exists_smooth hN u.val lam h0 hle hu
  have hc : IsAllCuspidal hN F := (smooth_mem_allCuspSurfaceSpace_iff hN F).mp (hF ▸ u.property.1)
  refine ⟨?_, normalizerUnitary_eigengraph (frickeData N) hN zero_lt_one (Nat.mul_one N) hN _ _ hu⟩
  have hh := smooth_mem_allCuspSurfaceSpace hN (smoothFricke hN F) (smoothFricke_allCuspidal hN F hc)
  rwa [smoothFricke_embedding, hF] at hh

set_option maxHeartbeats 600000 in
def smallEigenFricke {N : ℕ} (hN : 0 < N) (lam : ℝ) (h0 : 0 ≤ lam) (hle : lam ≤ 1 / 4) :
    allCuspLaplacianEigenSpace hN (lam : ℂ) →L[ℂ] allCuspLaplacianEigenSpace hN (lam : ℂ) :=
  ((frickeOperator hN).domRestrict (allCuspLaplacianEigenSpace hN (lam : ℂ))).codRestrict
    (allCuspLaplacianEigenSpace hN (lam : ℂ))
      (frickeUnitary_mem_allCuspLaplacianEigenSpace hN lam h0 hle)

set_option maxHeartbeats 600000 in
lemma smallEigenFricke_isSymmetric {N : ℕ} (hN : 0 < N) (lam : ℝ) (h0 : 0 ≤ lam)
    (hle : lam ≤ 1 / 4) : (smallEigenFricke hN lam h0 hle).toLinearMap.IsSymmetric := by
  intro u v
  exact (frickeOperator_isSelfAdjoint hN).isSymmetric u.val v.val

set_option maxHeartbeats 600000 in
lemma smallEigenFricke_commute_Hecke {N : ℕ} (hN : 0 < N) (lam : ℝ) (h0 : 0 ≤ lam)
    (hle : lam ≤ 1 / 4) (p : GoodPrime N) :
    Commute (smallEigenFricke hN lam h0 hle).toLinearMap (smallEigenHecke hN lam h0 hle p).toLinearMap := by
  have hh := heckeCorrespondence_commute_fricke hN p.property.1.pos p.property.2
  apply LinearMap.ext
  intro u
  apply Subtype.ext
  exact congrArg (fun A : Lp ℂ 2 (quotientArea N) →L[ℂ] Lp ℂ 2 (quotientArea N) => A u.val) hh.eq.symm

end

end Erdos287.SpectralGap.Hecke
end

-- Source: Erdos287/MaassPoincare/Reflection/Hecke.lean (github.com/Galuisss/erdos-287-lean) ; modified
section
seal Real.instZero Real.instOne Real.instAdd Real.instNeg Real.instMul Real.instInv Real.instLT Real.instLE Real.instMax Real.instMin
section

namespace Erdos287.MaassPoincare.Reflection

open MeasureTheory Set SpectralGap SpectralGap.Hecke
open scoped ComplexConjugate

noncomputable section


set_option maxHeartbeats 600000 in
lemma intertwines_reflection_of_lifts {N M : ℕ}
    (T : Lp ℂ 2 (quotientArea N) →L[ℂ] Lp ℂ 2 (quotientArea M))
    (g : UpperHalfPlane → UpperHalfPlane) (hg : QuasiMeasurePreserving g volume volume)
    (hT : ∀ u, surfaceL2Lift (T u) =ᵐ[volume] fun z => surfaceL2Lift u (g z))
    (hc : ∀ z, halfPlane (g z) = g (halfPlane z)) (u : Lp ℂ 2 (quotientArea N)) :
    T (unitary N u) = unitary M (T u) := by
  apply surfaceL2Lift_injective_ae
  filter_upwards [hT (unitary N u), hg.ae (surfaceL2Lift_unitary_ae u),
    surfaceL2Lift_unitary_ae (T u), halfPlane_measurePreserving.quasiMeasurePreserving.ae (hT u)]
      with z h1 h2 h3 h4
  rw [h1, h2, h3, h4, hc]

set_option maxHeartbeats 600000 in
lemma levelPullback_reflection {N M : ℕ} (hNM : N ∣ M) (hM : 0 < M)
    (u : Lp ℂ 2 (quotientArea N)) :
    levelPullback hNM hM (unitary N u) = unitary M (levelPullback hNM hM u) :=
  intertwines_reflection_of_lifts _ id (MeasurePreserving.id volume).quasiMeasurePreserving
    (surfaceL2Lift_levelPullback_ae hNM hM) (fun _ => rfl) u

set_option maxHeartbeats 600000 in
lemma levelPullback_adjoint_reflection {N M : ℕ} (hNM : N ∣ M) (hM : 0 < M)
    (u : Lp ℂ 2 (quotientArea M)) :
    (levelPullback hNM hM).adjoint (unitary M u) = unitary N ((levelPullback hNM hM).adjoint u) := by
  apply ext_inner_right ℂ
  intro v
  calc
    _ = inner ℂ (unitary M u) (levelPullback hNM hM v) :=
      ContinuousLinearMap.adjoint_inner_left _ _ _
    _ = inner ℂ u (unitary M (levelPullback hNM hM v)) := by
      simpa only [unitary_symm] using (unitary M).inner_map_eq_flip u (levelPullback hNM hM v)
    _ = inner ℂ u (levelPullback hNM hM (unitary N v)) := by rw [levelPullback_reflection]
    _ = inner ℂ ((levelPullback hNM hM).adjoint u) (unitary N v) :=
      (ContinuousLinearMap.adjoint_inner_left _ _ _).symm
    _ = _ := by
      simpa only [unitary_symm] using ((unitary N).inner_map_eq_flip
        ((levelPullback hNM hM).adjoint u) v).symm

set_option maxHeartbeats 600000 in
lemma halfPlane_widthDilation {p : ℕ} (hp : 0 < p) (z : UpperHalfPlane) :
    halfPlane (widthDilation hp • z) = widthDilation hp • halfPlane z := by
  apply UpperHalfPlane.ext
  rw [coe_halfPlane, coe_widthDilation_smul, coe_widthDilation_smul, coe_halfPlane]
  simp

set_option maxHeartbeats 600000 in
lemma dilationPullback_reflection {N p : ℕ} (hN : 0 < N) (hp : 0 < p)
    (u : Lp ℂ 2 (quotientArea N)) :
    dilationPullback hN hp (unitary N u) = unitary (N * p) (dilationPullback hN hp u) :=
  intertwines_reflection_of_lifts _ (fun z => widthDilation hp • z)
    (widthDilation_measurePreserving hp).quasiMeasurePreserving
    (surfaceL2Lift_dilationPullback_ae hN hp) (halfPlane_widthDilation hp) u

set_option maxHeartbeats 600000 in
lemma heckeCorrespondence_reflection {N p : ℕ} (hN : 0 < N) (hp : 0 < p)
    (u : Lp ℂ 2 (quotientArea N)) :
    heckeCorrespondence hN hp (unitary N u) = unitary N (heckeCorrespondence hN hp u) := by
  change (Real.sqrt (p : ℝ) : ℂ)⁻¹ • (levelPullback (dvd_mul_right N p) (Nat.mul_pos hN hp)).adjoint
    (dilationPullback hN hp (unitary N u)) =
    unitary N ((Real.sqrt (p : ℝ) : ℂ)⁻¹ •
      (levelPullback (dvd_mul_right N p) (Nat.mul_pos hN hp)).adjoint (dilationPullback hN hp u))
  rw [dilationPullback_reflection, levelPullback_adjoint_reflection, map_smul]

set_option maxHeartbeats 600000 in
lemma heckeCorrespondence_commute_operator {N p : ℕ} (hN : 0 < N) (hp : 0 < p) :
    Commute (heckeCorrespondence hN hp) (operator N) := by
  apply ContinuousLinearMap.ext
  intro u
  exact heckeCorrespondence_reflection hN hp u

set_option maxHeartbeats 600000 in
lemma halfPlane_fricke {N : ℕ} (hN : 0 < N) (z : UpperHalfPlane) :
    halfPlane ((frickeData N).element hN • z) = (frickeData N).element hN • halfPlane z := by
  apply UpperHalfPlane.ext
  rw [coe_halfPlane, coe_fricke_smul, coe_fricke_smul, coe_halfPlane]
  simp [div_eq_mul_inv, mul_comm]

set_option maxHeartbeats 600000 in
lemma frickeUnitary_reflection {N : ℕ} (hN : 0 < N) (u : Lp ℂ 2 (quotientArea N)) :
    frickeUnitary hN (unitary N u) = unitary N (frickeUnitary hN u) :=
  intertwines_reflection_of_lifts (frickeOperator hN) (fun z => (frickeData N).element hN • z)
    ((frickeData N).measurePreserving hN).quasiMeasurePreserving
    (surfaceL2Lift_frickeUnitary_ae hN) (halfPlane_fricke hN) u

set_option maxHeartbeats 600000 in
lemma frickeOperator_commute_operator {N : ℕ} (hN : 0 < N) :
    Commute (frickeOperator hN) (operator N) := by
  apply ContinuousLinearMap.ext
  intro u
  exact frickeUnitary_reflection hN u

end

end Erdos287.MaassPoincare.Reflection
end
end

-- Source: Erdos287/MaassPoincare/Reflection.lean (github.com/Galuisss/erdos-287-lean) ; modified
section
seal Real.instZero Real.instOne Real.instAdd Real.instNeg Real.instMul Real.instInv Real.instLT Real.instLE Real.instMax Real.instMin

end

-- Source: Erdos287/SpectralGap/Hecke/ReflectionCusp.lean (github.com/Galuisss/erdos-287-lean) ; modified
section
seal Real.instZero Real.instOne Real.instAdd Real.instNeg Real.instMul Real.instInv Real.instLT Real.instLE Real.instMax Real.instMin
section

namespace Erdos287.SpectralGap.Hecke

open MeasureTheory MaassPoincare MaassPoincare.Reflection
open scoped MatrixGroups

noncomputable section


lemma halfPlane_horocycle {x y : ℝ} (hy : 0 < y) :
    halfPlane (horocyclePoint x y hy) = horocyclePoint (-x) y hy := by
  apply UpperHalfPlane.ext
  rw [coe_halfPlane]
  apply Complex.ext <;> simp [horocyclePoint]

lemma heightFourierCoefficient_reflection_zero (F : UpperHalfPlane → ℂ)
    (hper : ∀ k : ℤ, ∀ z, F ((k : ℝ) +ᵥ z) = F z) {y : ℝ} (hy : 0 < y) :
    heightFourierCoefficient (fun z => F (halfPlane z)) 0 y = heightFourierCoefficient F 0 y := by
  let f : ℝ → ℂ := fun x => F (horocyclePoint x y hy)
  have hcoord (x : ℝ) : UpperHalfPlane.ofComplex (⟨x, y⟩ : ℂ) = horocyclePoint x y hy := by
    rw [UpperHalfPlane.ofComplex_apply_of_im_pos (z := (⟨x, y⟩ : ℂ)) hy]
    rfl
  have hp : Function.Periodic f 1 := by
    intro x
    have he := hper 1 (horocyclePoint x y hy)
    simp only [Int.cast_one] at he
    rw [show (1 : ℝ) +ᵥ horocyclePoint x y hy = horocyclePoint (x + 1) y hy by
      simpa only [Int.cast_one] using (horocyclePoint_add_int 1 x y hy).symm] at he
    exact he
  simp only [heightFourierCoefficient, neg_zero, phase, Int.cast_zero, zero_mul,
    Complex.exp_zero, mul_one, hcoord, halfPlane_horocycle hy]
  change (∫ x in (0 : ℝ)..1, f (-x)) = ∫ x in (0 : ℝ)..1, f x
  rw [intervalIntegral.integral_comp_neg]
  simpa using hp.intervalIntegral_add_eq (-1) 0

lemma modularCuspChart_reflection {N : ℕ} (hN : 0 < N) (F : smoothL2Domain N)
    (g : SL(2, ℤ)) (z : UpperHalfPlane) :
    modularCuspChart hN (smoothReflection F) g z =
      modularCuspChart hN F (intConjugate g) (halfPlane z) := by
  change F.val (halfPlane (g • (widthDilation hN • z))) = _
  rw [← intConjugate_smul, halfPlane_widthDilation]
  rfl

theorem smoothReflection_allCuspidal {N : ℕ} (hN : 0 < N) (F : smoothL2Domain N)
    (hc : IsAllCuspidal hN F) : IsAllCuspidal hN (smoothReflection F) := by
  intro g y hy
  have he : modularCuspChart hN (smoothReflection F) g =
      fun z => modularCuspChart hN F (intConjugate g) (halfPlane z) :=
    funext (modularCuspChart_reflection hN F g)
  rw [he, heightFourierCoefficient_reflection_zero _ (modularCuspChart_periodic hN F (intConjugate g)) hy]
  exact hc (intConjugate g) y hy

end

end Erdos287.SpectralGap.Hecke
end
end

-- Source: Erdos287/SpectralGap/Hecke/ReflectionEigenspace.lean (github.com/Galuisss/erdos-287-lean) ; modified
section
namespace Erdos287.SpectralGap.Hecke

open MeasureTheory MaassPoincare

noncomputable section


theorem reflection_mem_allCuspLaplacianEigenSpace {N : ℕ} (hN : 0 < N)
    (lam : ℝ) (h0 : 0 ≤ lam) (hle : lam ≤ 1 / 4)
    (u : allCuspLaplacianEigenSpace hN (lam : ℂ)) :
    Reflection.unitary N u.val ∈ allCuspLaplacianEigenSpace hN (lam : ℂ) := by
  have hu : (u.val, (lam : ℂ) • u.val) ∈ (surfaceLaplacian hN).graph := u.property.2
  obtain ⟨F, hF⟩ := TauCetiPort.Smooth.surface_eigengraph_exists_smooth hN u.val lam h0 hle hu
  have hc : IsAllCuspidal hN F := (smooth_mem_allCuspSurfaceSpace_iff hN F).mp (hF ▸ u.property.1)
  refine ⟨?_, ?_⟩
  · have hh := smooth_mem_allCuspSurfaceSpace hN (Reflection.smoothReflection F)
      (smoothReflection_allCuspidal hN F hc)
    rwa [Reflection.smoothReflection_embedding, hF] at hh
  · have hd := LinearPMap.mem_domain_of_mem_graph hu
    have he := ((LinearPMap.image_iff hd).mpr hu).symm
    let v : (surfaceLaplacian hN).domain := ⟨u.val, hd⟩
    have ht := Reflection.surfaceLaplacian_reflection hN v
    have hv := Reflection.reflection_mem_surfaceLaplacian_domain hN v
    apply (LinearPMap.image_iff hv).mp
    change (lam : ℂ) • Reflection.unitary N u.val = _
    exact (ht.trans (by rw [he, map_smul])).symm

def smallEigenReflection {N : ℕ} (hN : 0 < N) (lam : ℝ) (h0 : 0 ≤ lam) (hle : lam ≤ 1 / 4) :
    allCuspLaplacianEigenSpace hN (lam : ℂ) →L[ℂ] allCuspLaplacianEigenSpace hN (lam : ℂ) :=
  ((Reflection.operator N).domRestrict (allCuspLaplacianEigenSpace hN (lam : ℂ))).codRestrict
    (allCuspLaplacianEigenSpace hN (lam : ℂ)) (reflection_mem_allCuspLaplacianEigenSpace hN lam h0 hle)

lemma smallEigenReflection_isSymmetric {N : ℕ} (hN : 0 < N) (lam : ℝ) (h0 : 0 ≤ lam)
    (hle : lam ≤ 1 / 4) : (smallEigenReflection hN lam h0 hle).toLinearMap.IsSymmetric := by
  intro u v
  exact (Reflection.operator_isSelfAdjoint N).isSymmetric u.val v.val

lemma smallEigenReflection_commute_Hecke {N : ℕ} (hN : 0 < N) (lam : ℝ) (h0 : 0 ≤ lam)
    (hle : lam ≤ 1 / 4) (p : GoodPrime N) :
    Commute (smallEigenReflection hN lam h0 hle).toLinearMap (smallEigenHecke hN lam h0 hle p).toLinearMap := by
  apply LinearMap.ext
  intro u
  apply Subtype.ext
  exact congrArg (fun A : Lp ℂ 2 (quotientArea N) →L[ℂ] Lp ℂ 2 (quotientArea N) => A u.val)
    (Reflection.heckeCorrespondence_commute_operator hN p.property.1.pos).eq.symm

lemma smallEigenReflection_commute_Fricke {N : ℕ} (hN : 0 < N) (lam : ℝ) (h0 : 0 ≤ lam)
    (hle : lam ≤ 1 / 4) :
    Commute (smallEigenReflection hN lam h0 hle).toLinearMap (smallEigenFricke hN lam h0 hle).toLinearMap := by
  apply LinearMap.ext
  intro u
  apply Subtype.ext
  exact congrArg (fun A : Lp ℂ 2 (quotientArea N) →L[ℂ] Lp ℂ 2 (quotientArea N) => A u.val)
    (Reflection.frickeOperator_commute_operator hN).eq.symm

end

end Erdos287.SpectralGap.Hecke
end

-- Source: Erdos287/TauCetiPort/Smooth/ClassicalEquation.lean (github.com/Galuisss/erdos-287-lean) ; modified
section
namespace Erdos287.TauCetiPort.Smooth

open MeasureTheory Set MaassPoincare Filter
open scoped ContDiff Topology

noncomputable section


lemma heightFourierCoefficient_const_mul (F : UpperHalfPlane → ℂ) (a : ℂ) (n : ℤ) (y : ℝ) :
    heightFourierCoefficient (fun z => a * F z) n y = a * heightFourierCoefficient F n y := by
  unfold heightFourierCoefficient
  simp_rw [mul_assoc]
  rw [intervalIntegral.integral_const_mul]

theorem originalEigenfunction_fourier_ode {N : ℕ} (hN : 0 < N)
    (u : (surfaceLaplacian hN).domain) {r : ℝ} (hr : 0 ≤ r) (hr' : r ≤ 1)
    (heig : surfaceLaplacian hN u = ((1 / 4 - r ^ 2 : ℝ) : ℂ) • u.val)
    (n : ℤ) {y : ℝ} (hy : 0 < y) :
    iteratedDeriv 2 (heightFourierCoefficient (originalEigenfunction hN u r heig) n) y =
      (((2 * Real.pi * (n : ℝ)) ^ 2 - (1 / 4 - r ^ 2) / y ^ 2 : ℝ) : ℂ) *
        heightFourierCoefficient (originalEigenfunction hN u r heig) n y := by
  have hspec := surfaceEigenvectorSmoothFourier_spec hN u (1 / 4 - r ^ 2) heig n
  have hae : heightFourierCoefficient (originalEigenfunction hN u r heig) n =ᵐ[
      volume.restrict (Ioi (0 : ℝ))]
      surfaceEigenvectorSmoothFourier hN u (1 / 4 - r ^ 2) heig n := by
    filter_upwards [ae_restrict_of_ae (originalEigenfunction_fourier_ae hN u hr hr' heig n),
      ae_restrict_of_ae hspec.2.1, ae_restrict_mem measurableSet_Ioi] with t ht hc htpos
    exact (ht htpos).symm.trans (hc htpos)
  have heq := Measure.eqOn_open_of_ae_eq hae isOpen_Ioi
    (heightFourierCoefficient_contDiffOn (originalEigenfunction_coordinateSmooth hN u r heig) n).continuousOn
    hspec.1.continuousOn
  rw [heq.iteratedDeriv_of_isOpen isOpen_Ioi 2 hy, hspec.2.2.1 y hy, ← heq hy]

lemma originalEigenfunction_laplacian_fourier {N : ℕ} (hN : 0 < N)
    (u : (surfaceLaplacian hN).domain) {r : ℝ} (hr : 0 ≤ r) (hr' : r ≤ 1)
    (heig : surfaceLaplacian hN u = ((1 / 4 - r ^ 2 : ℝ) : ℂ) • u.val)
    (n : ℤ) {y : ℝ} (hy : 0 < y) :
    heightFourierCoefficient (hyperbolicLaplacian (originalEigenfunction hN u r heig)) n y =
      ((1 / 4 - r ^ 2 : ℝ) : ℂ) *
        heightFourierCoefficient (originalEigenfunction hN u r heig) n y := by
  rw [SpectralGap.periodic_heightFourierCoefficient_laplacian
    (originalEigenfunction_coordinateSmooth hN u r heig)
    (originalEigenfunction_periodic hN u r heig) n hy,
    originalEigenfunction_fourier_ode hN u hr hr' heig n hy]
  simp only [Complex.real_smul, Complex.ofReal_sub, Complex.ofReal_div, Complex.ofReal_pow]
  field_simp [Complex.ofReal_ne_zero.mpr hy.ne']
  ring

lemma hyperbolicLaplacian_horocycle_continuous {F : UpperHalfPlane → ℂ} (hF : CoordinateSmooth F)
    {y : ℝ} (hy : 0 < y) :
    Continuous (fun x : ℝ => hyperbolicLaplacian F (horocyclePoint x y hy)) := by
  have hH := horizontalSecond_integrand_continuous hF 0 hy
  have he : (fun x : ℝ => horizontalSecond F (UpperHalfPlane.ofComplex ⟨x, y⟩) * phase 0 x) =
      fun x : ℝ => horizontalSecond F (horocyclePoint x y hy) := by
    funext x
    rw [UpperHalfPlane.ofComplex_apply_of_im_pos (z := (⟨x, y⟩ : ℂ)) hy]
    simp only [phase, Int.cast_zero, zero_mul, Complex.exp_zero, mul_one]
    rfl
  have hs : Continuous (fun x : ℝ => horizontalSecond F (horocyclePoint x y hy) +
      verticalSecond F (horocyclePoint x y hy)) :=
    (he ▸ hH).add (hF.verticalSecond_continuous.comp (horocyclePoint_continuous hy))
  change Continuous (fun x : ℝ => (-(y ^ 2) : ℝ) •
    (horizontalSecond F (horocyclePoint x y hy) + verticalSecond F (horocyclePoint x y hy)))
  exact hs.const_smul (-(y ^ 2) : ℝ)

lemma smoothL2Domain_laplacian_periodic {N : ℕ} (F : smoothL2Domain N) :
    ∀ (k : ℤ) z, hyperbolicLaplacian F.val ((k : ℝ) +ᵥ z) = hyperbolicLaplacian F.val z := by
  intro k z
  let g := translation N k
  have he : (fun w => F.val (g.val • w)) = F.val := by
    funext w
    simpa only [gammaEffectiveProjection_smul] using F.property.1 (gammaEffectiveProjection N g) w
  have hh := hyperbolicLaplacian_mobius g.val z
    ((F.property.2.1 (g.val • z)).of_le (by simp : (2 : ℕ∞ω) ≤ ∞))
  rw [he] at hh
  simpa only [g, translation, UpperHalfPlane.modular_T_zpow_smul] using hh.symm

theorem originalEigenfunction_laplacian {N : ℕ} (hN : 0 < N)
    (u : (surfaceLaplacian hN).domain) {r : ℝ} (hr : 0 ≤ r) (hr' : r ≤ 1)
    (heig : surfaceLaplacian hN u = ((1 / 4 - r ^ 2 : ℝ) : ℂ) • u.val)
    (z : UpperHalfPlane) :
    hyperbolicLaplacian (originalEigenfunction hN u r heig) z =
      ((1 / 4 - r ^ 2 : ℝ) : ℂ) * originalEigenfunction hN u r heig z := by
  have hF := originalEigenfunction_coordinateSmooth hN u r heig
  have hpF := smoothL2Domain_laplacian_periodic
    (originalEigenvectorSmoothRepresentative hN u hr hr' heig)
  have hpG : ∀ (k : ℤ) w,
      ((1 / 4 - r ^ 2 : ℝ) : ℂ) * originalEigenfunction hN u r heig ((k : ℝ) +ᵥ w) =
        ((1 / 4 - r ^ 2 : ℝ) : ℂ) * originalEigenfunction hN u r heig w := by
    intro k w
    rw [originalEigenfunction_periodic]
  have he : ∀ n : ℤ,
      heightFourierCoefficient (hyperbolicLaplacian (originalEigenfunction hN u r heig)) n z.im =
      heightFourierCoefficient (fun w => ((1 / 4 - r ^ 2 : ℝ) : ℂ) *
        originalEigenfunction hN u r heig w) n z.im := by
    intro n
    rw [heightFourierCoefficient_const_mul]
    exact originalEigenfunction_laplacian_fourier hN u hr hr' heig n z.im_pos
  have h := horocycle_eq_of_fourier_eq z.im_pos
    (hyperbolicLaplacian_horocycle_continuous hF z.im_pos)
    (show Continuous (fun x : ℝ => ((1 / 4 - r ^ 2 : ℝ) : ℂ) *
      originalEigenfunction hN u r heig (horocyclePoint x z.im z.im_pos)) from
      continuous_const.mul (hF.continuous.comp (horocyclePoint_continuous z.im_pos)))
    hpF hpG he z.re
  have hz : horocyclePoint z.re z.im z.im_pos = z := by
    apply UpperHalfPlane.ext
    exact Complex.ext rfl rfl
  rwa [hz] at h

end

end Erdos287.TauCetiPort.Smooth
end

-- Source: Erdos287/SpectralGap/Hecke/ReflectionFourier.lean (github.com/Galuisss/erdos-287-lean) ; modified
section
seal Real.instZero Real.instOne Real.instAdd Real.instNeg Real.instMul Real.instInv Real.instLT Real.instLE Real.instMax Real.instMin
section

namespace Erdos287.SpectralGap.Hecke

open MaassPoincare MaassPoincare.Reflection

noncomputable section


end

end Erdos287.SpectralGap.Hecke
end
end

-- Source: Erdos287/TauCetiPort/Smooth/FiniteBand/Basis.lean (github.com/Galuisss/erdos-287-lean) ; modified
section
namespace Erdos287.TauCetiPort.Smooth

open MeasureTheory Set MaassPoincare SpectralGap

noncomputable section


end

end Erdos287.TauCetiPort.Smooth
end

-- Source: Erdos287/TauCetiPort/Smooth/SmallCuspCoefficients.lean (github.com/Galuisss/erdos-287-lean) ; modified
section
namespace Erdos287.TauCetiPort.Smooth

open MeasureTheory Set MaassPoincare SpectralGap SpectralProbe

noncomputable section

end

end Erdos287.TauCetiPort.Smooth
end

-- Source: Erdos287/SpectralGap/OldNew/CommutingExtraction.lean (github.com/Galuisss/erdos-287-lean) ; modified
section
seal Real.instZero Real.instOne Real.instAdd Real.instNeg Real.instMul Real.instInv Real.instLT Real.instLE Real.instMax Real.instMin
section

namespace Erdos287.SpectralGap.OldNew

open Module.End

end Erdos287.SpectralGap.OldNew
end
end

-- Source: Erdos287/SpectralGap/Residual/HeckeMean.lean (github.com/Galuisss/erdos-287-lean) ; modified
section
seal Real.instZero Real.instOne Real.instAdd Real.instNeg Real.instMul Real.instInv Real.instLT Real.instLE Real.instMax Real.instMin
section

namespace Erdos287.SpectralGap.Residual

open MeasureTheory MaassPoincare CuspNormalizer TauCetiPort.Hecke
open scoped MatrixGroups

noncomputable section


lemma periodic_integral_affine {f : ℝ → ℂ} (hf : Continuous f)
    (hp : Function.Periodic f 1) {a : ℝ} (ha : a ≠ 0) (t L : ℝ) (k : ℕ)
    (hk : a * L = k) :
    (∫ x in (0 : ℝ)..L, f (a * x + t)) = (L : ℂ) * ∫ x in (0 : ℝ)..1, f x := by
  rw [intervalIntegral.integral_comp_mul_add f ha t, mul_zero, zero_add, hk]
  have he := hp.intervalIntegral_add_zsmul_eq (k : ℤ) t
    (fun u v => hf.intervalIntegrable u v)
  have hs := hp.intervalIntegral_add_eq t 0
  simp only [zero_add] at hs
  rw [hs] at he
  have ht : t + (k : ℤ) • (1 : ℝ) = (k : ℝ) + t := by simp [add_comm]
  rw [ht] at he
  rw [he]
  simp only [Complex.real_smul, zsmul_eq_mul, Int.cast_natCast]
  have hkC : (a : ℂ) * (L : ℂ) = (k : ℂ) := by exact_mod_cast hk
  rw [← hkC]
  push_cast
  field_simp [Complex.ofReal_ne_zero.mpr ha]

end

end Erdos287.SpectralGap.Residual
end
end

-- Source: Erdos287/SpectralGap/Residual/CuspPower.lean (github.com/Galuisss/erdos-287-lean) ; modified
section
namespace Erdos287.SpectralGap.Residual

open MeasureTheory Set MaassPoincare
open scoped MatrixGroups ContDiff

noncomputable section


def cuspMeanCoefficient {N : ℕ} (hN : 0 < N) (F : smoothL2Domain N) (g : SL(2, ℤ)) : ℂ :=
  heightFourierCoefficient (modularCuspChart hN F g) 0 1

lemma cuspMean_euler {N : ℕ} (hN : 0 < N) (F : smoothL2Domain N) (g : SL(2, ℤ))
    (r : ℝ) (hF : ∀ z, hyperbolicLaplacian F.val z =
      ((1 / 4 - r ^ 2 : ℝ) : ℂ) * F.val z) {y : ℝ} (hy : 0 < y) :
    iteratedDeriv 2 (heightFourierCoefficient (modularCuspChart hN F g) 0) y =
      ((((r ^ 2 - 1 / 4) / y ^ 2 : ℝ) : ℂ) *
        heightFourierCoefficient (modularCuspChart hN F g) 0 y) := by
  have he := periodic_heightFourierCoefficient_laplacian
    (modularCuspChart_coordinateSmooth hN F g) (modularCuspChart_periodic hN F g) 0 hy
  have hLap : hyperbolicLaplacian (modularCuspChart hN F g) =
      fun z => ((1 / 4 - r ^ 2 : ℝ) : ℂ) * modularCuspChart hN F g z := by
    funext z
    rw [modularCuspChart_laplacian, hF]
    rfl
  rw [hLap, TauCetiPort.Smooth.heightFourierCoefficient_const_mul] at he
  simp only [Int.cast_zero, mul_zero, zero_pow (by norm_num : 2 ≠ 0), zero_smul,
    zero_sub, Complex.real_smul, Complex.ofReal_pow] at he
  have hyC : (y : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hy.ne'
  push_cast at he
  simp only [Complex.ofReal_div, Complex.ofReal_sub, Complex.ofReal_pow,
    Complex.ofReal_one, Complex.ofReal_ofNat]
  field_simp
  linear_combination 4 * he

theorem cuspMean_eq_power {N : ℕ} (hN : 0 < N) (F : smoothL2Domain N)
    (g : SL(2, ℤ)) {r : ℝ} (hr : 0 < r)
    (hF : ∀ z, hyperbolicLaplacian F.val z =
      ((1 / 4 - r ^ 2 : ℝ) : ℂ) * F.val z) {y : ℝ} (hy : 0 < y) :
    heightFourierCoefficient (modularCuspChart hN F g) 0 y =
      cuspMeanCoefficient hN F g * ZeroMode.power (1 / 2 - r) y := by
  obtain ⟨ρ, hρ⟩ := ZeroMode.exists_decaying_power_of_contDiff hr
    ((heightFourierCoefficient_contDiffOn (modularCuspChart_coordinateSmooth hN F g) 0).of_le
      (by simp : (2 : ℕ∞ω) ≤ ∞))
    (fun y hy => cuspMean_euler hN F g r hF hy)
    (measurable_cusp_fourier_tail (modularCuspChart_coordinateSmooth hN F g).continuous.measurable
      0 zero_lt_one (normalized_cusp_square_mass_bound hN F g zero_lt_one).1).1
  have h1 : cuspMeanCoefficient hN F g = ρ := by
    simpa only [cuspMeanCoefficient, ZeroMode.power_one, mul_one] using hρ 1 zero_lt_one
  rw [h1]
  exact hρ y hy

end

end Erdos287.SpectralGap.Residual
end

-- Source: Erdos287/SpectralGap/Residual/EigenCoefficients.lean (github.com/Galuisss/erdos-287-lean) ; modified
section
namespace Erdos287.SpectralGap.Residual

open MeasureTheory Set MaassPoincare
open scoped MatrixGroups

noncomputable section

def originalEigenSpace {N : ℕ} (hN : 0 < N) (lam : ℂ) :
    Submodule ℂ (Lp ℂ 2 (quotientArea N)) :=
  (surfaceLaplacian hN).graph.comap
    ((LinearMap.id : Lp ℂ 2 (quotientArea N) →ₗ[ℂ] _).prod
      (lam • (LinearMap.id : Lp ℂ 2 (quotientArea N) →ₗ[ℂ] _)))

lemma originalEigenSpace_graph {N : ℕ} (hN : 0 < N) (lam : ℂ)
    (u : originalEigenSpace hN lam) : (u.val, lam • u.val) ∈ (surfaceLaplacian hN).graph :=
  u.property

end

end Erdos287.SpectralGap.Residual
end

-- Source: Erdos287/SpectralGap/Residual/HeckeAction.lean (github.com/Galuisss/erdos-287-lean) ; modified
section
namespace Erdos287.SpectralGap.Residual

open MeasureTheory Set MaassPoincare Hecke
open scoped MatrixGroups

noncomputable section


end

end Erdos287.SpectralGap.Residual
end

-- Source: Erdos287/SpectralGap/Residual/InfinityMean.lean (github.com/Galuisss/erdos-287-lean) ; modified
section
namespace Erdos287.SpectralGap.Residual

open MeasureTheory Set MaassPoincare Hecke
open scoped MatrixGroups

noncomputable section


lemma mean_eq_integral (F : UpperHalfPlane → ℂ) {y : ℝ} (hy : 0 < y) :
    heightFourierCoefficient F 0 y = ∫ x in (0 : ℝ)..1, F (horocyclePoint x y hy) := by
  unfold heightFourierCoefficient
  simp only [phase, neg_zero, Int.cast_zero, zero_mul, Complex.exp_zero, mul_one]
  apply intervalIntegral.integral_congr
  intro x _
  dsimp only
  rw [UpperHalfPlane.ofComplex_apply_of_im_pos (z := (⟨x, y⟩ : ℂ)) hy]
  rfl

lemma normalized_infinity_mean {N : ℕ} (hN : 0 < N) (F : smoothL2Domain N)
    {y : ℝ} (hy : 0 < y) :
    heightFourierCoefficient (modularCuspChart hN F 1) 0 y =
      heightFourierCoefficient F.val 0 ((N : ℝ) * y) := by
  have hNpos : (0 : ℝ) < N := by exact_mod_cast hN
  rw [mean_eq_integral _ hy, mean_eq_integral _ (mul_pos hNpos hy)]
  have he (x : ℝ) : modularCuspChart hN F 1 (horocyclePoint x y hy) =
      F.val (horocyclePoint ((N : ℝ) * x) ((N : ℝ) * y) (mul_pos hNpos hy)) := by
    simp only [modularCuspChart, one_smul, TauCetiPort.Hecke.dilation_horocyclePoint]
  simp_rw [he]
  have hper := TauCetiPort.Hecke.horocycleRow_periodic F.val
    (fun z => by simpa only [Int.cast_one] using smooth_horizontal_periodic F 1 z)
    (mul_pos hNpos hy)
  have hcont := F.property.2.1.continuous.comp (horocyclePoint_continuous (mul_pos hNpos hy))
  have hh := periodic_integral_affine hcont hper hNpos.ne' 0 1 N (by simp)
  simpa only [Function.comp_def, add_zero, Complex.ofReal_one, one_mul] using hh

theorem infinityMean_eq_power {N : ℕ} (hN : 0 < N) (F : smoothL2Domain N)
    {r : ℝ} (hr : 0 < r)
    (hF : ∀ z, hyperbolicLaplacian F.val z =
      ((1 / 4 - r ^ 2 : ℝ) : ℂ) * F.val z) {y : ℝ} (hy : 0 < y) :
    heightFourierCoefficient F.val 0 y = heightFourierCoefficient F.val 0 1 *
      ZeroMode.power (1 / 2 - r) y := by
  have hNpos : (0 : ℝ) < N := by exact_mod_cast hN
  have hn : (N : ℝ) ≠ 0 := hNpos.ne'
  have hcy := cuspMean_eq_power hN F 1 hr hF (div_pos hy hNpos)
  have hc1 := cuspMean_eq_power hN F 1 hr hF (div_pos zero_lt_one hNpos)
  rw [normalized_infinity_mean hN F (div_pos hy hNpos), mul_div_cancel₀ y hn] at hcy
  rw [normalized_infinity_mean hN F (div_pos zero_lt_one hNpos), mul_one_div_cancel hn] at hc1
  rw [hcy, hc1]
  have he : ZeroMode.power (1 / 2 - r) (y / (N : ℝ)) =
      ZeroMode.power (1 / 2 - r) (1 / (N : ℝ)) * ZeroMode.power (1 / 2 - r) y := by
    unfold ZeroMode.power
    rw [← Complex.ofReal_mul, ← Real.mul_rpow (by positivity : 0 ≤ 1 / (N : ℝ)) hy.le]
    congr 2
    ring
  rw [he, mul_assoc]

end

end Erdos287.SpectralGap.Residual
end

-- Source: Erdos287/KuznetsovRadial/SameSignKBoundaryAverage.lean (github.com/Galuisss/erdos-287-lean) ; modified
section
namespace Erdos287.KuznetsovRadial

noncomputable section

open MeasureTheory Set Filter BesselTransform
open scoped Topology


set_option maxHeartbeats 600000 in
lemma shifted_positive_half_mem_slitPlane (ε : ℝ) {x : ℝ} (hx : 0 < x) :
    (((ε : ℂ) + Complex.I) * (x : ℂ)) / 2 ∈ Complex.slitPlane := by
  rw [Complex.mem_slitPlane_iff]
  right
  have he : ((((ε : ℂ) + Complex.I) * (x : ℂ)) / 2).im = x / 2 := by simp [Complex.div_im]
  rw [he]
  exact ne_of_gt (by positivity)

set_option maxHeartbeats 600000 in
lemma shifted_negative_half_mem_slitPlane (ε : ℝ) {x : ℝ} (hx : 0 < x) :
    (((ε : ℂ) - Complex.I) * (x : ℂ)) / 2 ∈ Complex.slitPlane := by
  rw [Complex.mem_slitPlane_iff]
  right
  have he : ((((ε : ℂ) - Complex.I) * (x : ℂ)) / 2).im = -(x / 2) := by simp; ring
  rw [he]
  exact neg_ne_zero.mpr (ne_of_gt (by positivity))

set_option maxHeartbeats 600000 in
def nAtiveKBoundaryKernel (ν : ℂ) (p : ℝ × ℝ) : ℂ :=
  nAtiveKContinuation ν (((p.1 : ℂ) + Complex.I) * (Real.exp p.2 : ℂ)) +
    nAtiveKContinuation ν (((p.1 : ℂ) - Complex.I) * (Real.exp p.2 : ℂ))

set_option maxHeartbeats 600000 in
lemma continuous_nAtiveKBoundaryKernel (ν : ℂ) : Continuous (nAtiveKBoundaryKernel ν) := by
  apply continuous_iff_continuousAt.mpr
  intro p
  have hp := (analyticAt_nAtiveKContinuation_argument ν
    (shifted_positive_half_mem_slitPlane p.1 (Real.exp_pos p.2))).continuousAt
  have hm := (analyticAt_nAtiveKContinuation_argument ν
    (shifted_negative_half_mem_slitPlane p.1 (Real.exp_pos p.2))).continuousAt
  have hpa : ContinuousAt (fun q : ℝ × ℝ => ((q.1 : ℂ) + Complex.I) * (Real.exp q.2 : ℂ)) p := by fun_prop
  have hma : ContinuousAt (fun q : ℝ × ℝ => ((q.1 : ℂ) - Complex.I) * (Real.exp q.2 : ℂ)) p := by fun_prop
  exact (hp.comp (f := fun q : ℝ × ℝ => ((q.1 : ℂ) + Complex.I) * (Real.exp q.2 : ℂ)) (x := p) hpa).add
    (hm.comp (f := fun q : ℝ × ℝ => ((q.1 : ℂ) - Complex.I) * (Real.exp q.2 : ℂ)) (x := p) hma)

set_option maxHeartbeats 600000 in
def nAtiveKAbelAverage {Y : ℝ} (g : LogTest Y) (ν : ℂ) (ε : ℝ) : ℂ :=
  ∫ u : ℝ, nAtiveKBoundaryKernel ν (ε, u) * g.profile u

set_option maxHeartbeats 600000 in
lemma integrable_nAtiveKAbelAverage {Y : ℝ} (g : LogTest Y) (ν : ℂ) (ε : ℝ) :
    Integrable (fun u : ℝ => nAtiveKBoundaryKernel ν (ε, u) * g.profile u) := by
  have hc : Continuous (fun u : ℝ => nAtiveKBoundaryKernel ν (ε, u) * g.profile u) := by
    have hg := g.smooth.continuous
    exact ((continuous_nAtiveKBoundaryKernel ν).comp (continuous_const.prodMk continuous_id)).mul hg
  exact hc.integrable_of_hasCompactSupport g.compact.mul_left

set_option maxHeartbeats 600000 in
theorem continuousAt_nAtiveKAbelAverage_zero {Y : ℝ} (g : LogTest Y) (ν : ℂ) :
    ContinuousAt (nAtiveKAbelAverage g ν) 0 := by
  obtain ⟨C, hC⟩ := (isCompact_Icc.prod g.compact).exists_bound_of_continuousOn
    (continuous_nAtiveKBoundaryKernel ν).continuousOn
  unfold nAtiveKAbelAverage
  apply continuousAt_of_dominated (bound := fun u : ℝ => C * ‖g.profile u‖)
  · exact Eventually.of_forall (fun ε => (integrable_nAtiveKAbelAverage g ν ε).aestronglyMeasurable)
  · filter_upwards [show ∀ᶠ ε : ℝ in 𝓝 0, ε ∈ Icc (-1 : ℝ) 1 from Icc_mem_nhds (by norm_num) (by norm_num)] with ε hε
    apply Eventually.of_forall
    intro u
    by_cases hu : g.profile u = 0
    · simp only [hu, mul_zero, norm_zero, le_refl]
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_right (hC (ε, u) ⟨hε, subset_tsupport _ (by exact hu)⟩) (norm_nonneg _)
  · exact g.integrable.norm.const_mul C
  · exact Eventually.of_forall (fun u => by
      have hc : Continuous (fun ε : ℝ => nAtiveKBoundaryKernel ν (ε, u) * g.profile u) :=
        ((continuous_nAtiveKBoundaryKernel ν).comp (continuous_id.prodMk continuous_const)).mul continuous_const
      exact hc.continuousAt)

set_option maxHeartbeats 600000 in
lemma nAtiveKAbelAverage_zero {Y : ℝ} (g : LogTest Y) (ν : ℂ) :
    nAtiveKAbelAverage g ν 0 = nAtiveKRotatedTestTransform g ν := by
  unfold nAtiveKAbelAverage nAtiveKRotatedTestTransform
  apply integral_congr_ae
  exact Eventually.of_forall (fun u => by
    simp only [nAtiveKBoundaryKernel, Complex.ofReal_zero, zero_add, zero_sub])

set_option maxHeartbeats 600000 in
def complexKAbelAverage {Y : ℝ} (g : LogTest Y) (ν : ℂ) (ε : ℝ) : ℂ :=
  ∫ u : ℝ, (complexKIntegral ν (((ε : ℂ) + Complex.I) * (Real.exp u : ℂ)) +
    complexKIntegral ν (((ε : ℂ) - Complex.I) * (Real.exp u : ℂ))) * g.profile u

set_option maxHeartbeats 600000 in
theorem complexKAbelAverage_eq_nAtive {Y : ℝ} (g : LogTest Y) {ν : ℂ}
    (hν : ν ∈ BesselConnection.orderStrip) (hs : Complex.sin ((Real.pi : ℂ) * ν) ≠ 0)
    {ε : ℝ} (hε : 0 < ε) : complexKAbelAverage g ν ε = nAtiveKAbelAverage g ν ε := by
  unfold complexKAbelAverage nAtiveKAbelAverage
  apply integral_congr_ae
  apply Eventually.of_forall
  intro u
  dsimp only [nAtiveKBoundaryKernel]
  have hp : 0 < (((ε : ℂ) + Complex.I) * (Real.exp u : ℂ)).re := by
    simp only [Complex.mul_re, Complex.add_re, Complex.ofReal_re, Complex.I_re, add_zero,
      Complex.ofReal_im, Complex.add_im, Complex.I_im, zero_add, mul_zero, sub_zero]
    exact mul_pos hε (Real.exp_pos u)
  have hm : 0 < (((ε : ℂ) - Complex.I) * (Real.exp u : ℂ)).re := by
    simp only [Complex.mul_re, Complex.sub_re, Complex.ofReal_re, Complex.I_re, sub_zero,
      Complex.ofReal_im, Complex.sub_im, Complex.I_im, zero_sub, mul_zero, sub_zero]
    exact mul_pos hε (Real.exp_pos u)
  rw [complexKIntegral_eq_nAtiveKContinuation hν hs hp, complexKIntegral_eq_nAtiveKContinuation hν hs hm]

set_option maxHeartbeats 600000 in
theorem complexKAbelAverage_tendsto_sameSignTransform {Y : ℝ} (g : LogTest Y) {t : ℂ}
    (ht : t ≠ 0) (hν : 2 * Complex.I * t ∈ BesselConnection.orderStrip)
    (hs : Complex.sin ((Real.pi : ℂ) * (2 * Complex.I * t)) ≠ 0) :
    Tendsto (complexKAbelAverage g (2 * Complex.I * t)) (𝓝[>] (0 : ℝ))
      (𝓝 (-sameSignTransform g.physical t)) := by
  have hh := (continuousAt_nAtiveKAbelAverage_zero g (2 * Complex.I * t)).tendsto
  rw [nAtiveKAbelAverage_zero, nAtiveKRotatedTestTransform_eq_sameSignTransform g ht hs] at hh
  apply (hh.mono_left nhdsWithin_le_nhds).congr'
  filter_upwards [self_mem_nhdsWithin] with ε hε
  exact (complexKAbelAverage_eq_nAtive g hν hs hε).symm

end

end Erdos287.KuznetsovRadial
end

-- Source: Erdos287/ClassicalDI/Selberg/Atoms.lean (github.com/Galuisss/erdos-287-lean) ; modified
section
namespace Erdos287.ClassicalDI.Selberg
noncomputable section
open MeasureTheory Set MaassPoincare KuznetsovRadial SpectralProbe

lemma surfaceSpectralProjection_norm_sq {N : ℕ} (hN : 0 < N)
    (B : Set ℝ) (hB : MeasurableSet B) (u : Lp ℂ 2 (quotientArea N)) :
    ‖surfaceSpectralProjection hN B hB u‖^2 = (surfaceSpectralMeasure hN u).real B := by
  let P := surfaceSpectralProjection hN B hB
  have hfix : P (P u)=P u := by
    have hh := congrArg (fun A : Lp ℂ 2 (quotientArea N) →L[ℂ] Lp ℂ 2 (quotientArea N) => A u)
      (surfaceSpectralProjection_inter hN B B hB hB)
    simpa only [inter_self,mul_apply_eq_comp,P] using hh.symm
  have hh := (surfaceSpectralProjection_isStarProjection hN B hB).isSelfAdjoint.isSymmetric u (P u)
  change inner ℂ (P u) (P u)=inner ℂ u (P (P u)) at hh
  rw [hfix] at hh
  have hreal := congrArg (fun z : ℂ => RCLike.re z) hh
  rw [inner_self_eq_norm_sq,surfaceSpectralProjection_inner] at hreal
  exact hreal

lemma radial_atom_nested {N : ℕ} (hN : 0 < N) {T U lam : ℝ} (hTU : T ≤ U)
    (hlam : lam ∈ Icc 0 T) (n : ℤ) (hn : n≠0) :
    surfaceSpectralProjection hN {lam} (measurableSet_singleton lam) (bandRadialCoefficient hN U n hn) =
      surfaceSpectralProjection hN {lam} (measurableSet_singleton lam) (bandRadialCoefficient hN T n hn) := by
  have hsub : ({lam} : Set ℝ) ⊆ Icc 0 T := by intro x hx; simpa only [mem_singleton_iff.mp hx] using hlam
  have hh := congrArg (fun A : Lp ℂ 2 (quotientArea N) →L[ℂ] Lp ℂ 2 (quotientArea N) => A (bandRadialCoefficient hN U n hn))
    (surfaceSpectralProjection_inter hN {lam} (Icc 0 T) (measurableSet_singleton lam) measurableSet_Icc)
  simp only [inter_eq_left.mpr hsub,mul_apply_eq_comp,bandRadialCoefficient_nested hN hTU n hn] at hh
  exact hh

lemma radial_atom_mass_nested {N : ℕ} (hN : 0 < N) {T U lam : ℝ} (hTU : T ≤ U)
    (hlam : lam ∈ Icc 0 T) (n : ℤ) (hn : n≠0) :
    (surfaceSpectralMeasure hN (bandRadialCoefficient hN U n hn)).real {lam} =
      (surfaceSpectralMeasure hN (bandRadialCoefficient hN T n hn)).real {lam} := by
  rw [← surfaceSpectralProjection_norm_sq hN {lam} (measurableSet_singleton lam)
    (bandRadialCoefficient hN U n hn),
    ← surfaceSpectralProjection_norm_sq hN {lam} (measurableSet_singleton lam)
      (bandRadialCoefficient hN T n hn)]
  rw [radial_atom_nested hN hTU hlam n hn]

end
end Erdos287.ClassicalDI.Selberg
end

