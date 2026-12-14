import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import Conjectures.Goldbach.BlueKloostermanModulationV2.Pack04
import Conjectures.Goldbach.BlueKloostermanModulationV2.Pack20
import Conjectures.Goldbach.BlueKloostermanModulationV2.Pack22
import Conjectures.Goldbach.BlueKloostermanModulationV2.Pack30
import Conjectures.Goldbach.BlueKloostermanModulationV2.Pack31
import Conjectures.Goldbach.BlueKloostermanModulationV2.Pack35
import Conjectures.Goldbach.BlueKloostermanModulationV2.Pack37
import Conjectures.Goldbach.BlueKloostermanModulationV2.Pack40

/-
Machine-merged proof bundle for task L-goldbach-blue-kloosterman-modulation-v2 (file 41 of 64).
Contains source files adapted from the repository github.com/Galuisss/erdos-287-lean at commit 5c8d4de04cfcc78f4fe458a526186930c3f3a6ef,
licensed under the Apache License, Version 2.0. Modified: merged into one file, comments removed,
unused declarations removed, proofs repaired for toolchain v4.36.0, module-system markers removed.
The licence text is the file LICENSE at the root of this repository.
-/

-- Source: Erdos287/KuznetsovRadial/CutoffDITest.lean (github.com/Galuisss/erdos-287-lean) ; modified
section
namespace Erdos287.KuznetsovRadial

noncomputable section

open MeasureTheory Set Filter
open scoped Topology


variable {KSpace : Type*} [TopologicalSpace KSpace] [CompactSpace KSpace]

set_option maxHeartbeats 1000000 in
lemma stronglyMeasurable_kProfile (q : C(KSpace, ℝ)) : StronglyMeasurable (kProfile q) := by
  have hc : Continuous (fun p : ℝ × ℝ => kProfileIntegrand q p.1 p.2) := by
    exact ((continuous_fst.neg.mul (Real.continuous_cosh.comp continuous_snd)).rexp).smul
      ((orderCoshProfile_continuous q).comp continuous_snd)
  exact hc.stronglyMeasurable.integral_prod_right' (ν := volume.restrict (Ici (0 : ℝ)))

set_option maxHeartbeats 1000000 in
def cutoffDITestDoubleIntegrand (q : C(KSpace, ℝ)) (φ : ℝ → ℂ) (D : ℝ)
    (p : ℝ × ℝ) : C(KSpace, ℂ) :=
  watsonCutoffDensity p.2 • (klHeightDensity φ p.1 •
    complexifyProfile (inverseWatsonKernelProfile q p.1 (p.2 / D)))

set_option maxHeartbeats 1000000 in
lemma cutoffDITestDoubleIntegrand_stronglyMeasurable (q : C(KSpace, ℝ)) {φ : ℝ → ℂ}
    (hφ : Continuous φ) (D : ℝ) : StronglyMeasurable (cutoffDITestDoubleIntegrand q φ D) := by
  have hroot : Continuous (fun p : ℝ × ℝ => inverseWatsonRoot (p.2 / D)) := by
    unfold inverseWatsonRoot
    fun_prop
  have hk := (stronglyMeasurable_kProfile (doubleOrderCoordinate q)).comp_measurable
    (continuous_fst.mul hroot).measurable
  have hquot : Measurable (fun p : ℝ × ℝ => (1 / inverseWatsonRoot (p.2 / D) : ℝ)) :=
    measurable_const.div hroot.measurable
  have hG : StronglyMeasurable (fun p : ℝ × ℝ =>
      complexifyProfile (inverseWatsonKernelProfile q p.1 (p.2 / D))) :=
    complexifyProfile.continuous.comp_stronglyMeasurable (hquot.stronglyMeasurable.smul hk)
  have hden : StronglyMeasurable (fun p : ℝ × ℝ => klHeightDensity φ p.1) :=
    (measurable_const.div measurable_fst).stronglyMeasurable.smul
      (hφ.comp continuous_fst).stronglyMeasurable
  have hρ : Continuous (fun p : ℝ × ℝ => watsonCutoffDensity p.2) :=
    (continuous_angularFourierDensity watsonCutoff_integrable).comp continuous_snd
  exact hρ.stronglyMeasurable.smul (hden.smul hG)

set_option maxHeartbeats 1000000 in
theorem integrable_cutoffDITestDoubleIntegrand (q : C(KSpace, ℝ)) {φ : ℝ → ℂ}
    (hφ : Continuous φ) {l U : ℝ} (hl : 0 < l)
    (hcut : ∀ P, φ P ≠ 0 → l ≤ P ∧ P ≤ U) (D : ℝ) :
    Integrable (cutoffDITestDoubleIntegrand q φ D)
      ((volume.restrict (Ioi (0 : ℝ))).prod volume) := by
  have hmajor := (klHeightDensity_integrable hφ hl hcut).norm.mul_prod
    (watsonCutoffDensity_integrable.norm.mul_const
      (SpectralKernel.K (profileOrderBound (doubleOrderCoordinate q)) l))
  apply hmajor.mono' (cutoffDITestDoubleIntegrand_stronglyMeasurable q hφ D).aestronglyMeasurable
  have hPae := (Measure.quasiMeasurePreserving_fst
    (μ := volume.restrict (Ioi (0 : ℝ))) (ν := (volume : Measure ℝ))).ae
      (ae_restrict_mem measurableSet_Ioi)
  filter_upwards [hPae] with p hp
  dsimp only [cutoffDITestDoubleIntegrand]
  rw [norm_smul]
  calc
    _ ≤ ‖watsonCutoffDensity p.2‖ * (‖klHeightDensity φ p.1‖ *
        SpectralKernel.K (profileOrderBound (doubleOrderCoordinate q)) l) :=
      mul_le_mul_of_nonneg_left (norm_dilatedKTestIntegrand q hl hcut (p.2 / D) hp) (norm_nonneg _)
    _ = _ := by ring

set_option maxHeartbeats 1000000 in
def cutoffDITestProfile (q : C(KSpace, ℝ)) (φ : ℝ → ℂ) (D : ℝ) : C(KSpace, ℂ) :=
  (2 : ℝ) • ∫ P in Ioi (0 : ℝ), klHeightDensity φ P • cutoffWatsonProductProfile q P D

set_option maxHeartbeats 1000000 in
theorem cutoffDITestProfile_eq_dilation_average (q : C(KSpace, ℝ)) {φ : ℝ → ℂ}
    (hφ : Continuous φ) {l U D : ℝ} (hl : 0 < l)
    (hcut : ∀ P, φ P ≠ 0 → l ≤ P ∧ P ≤ U) (hD : 0 < D) :
    cutoffDITestProfile q φ D = (2 : ℝ) • ∫ s : ℝ,
      watsonCutoffDensity s • kTestProfile (doubleOrderCoordinate q) (dilateDITest φ (s / D)) := by
  have hi := integrable_cutoffDITestDoubleIntegrand q hφ hl hcut D
  unfold cutoffDITestProfile
  congr 1
  calc
    _ = ∫ P in Ioi (0 : ℝ), ∫ s : ℝ, cutoffDITestDoubleIntegrand q φ D (P, s) := by
      apply setIntegral_congr_fun measurableSet_Ioi
      intro P hP
      dsimp only
      rw [cutoffWatsonProductProfile_eq_density q hP hD, ← integral_smul]
      apply integral_congr_ae
      apply Eventually.of_forall
      intro s
      dsimp only [cutoffDITestDoubleIntegrand]
      exact smul_comm _ _ _
    _ = ∫ s : ℝ, ∫ P in Ioi (0 : ℝ), cutoffDITestDoubleIntegrand q φ D (P, s) :=
      integral_integral_swap hi
    _ = _ := by
      apply integral_congr_ae
      apply Eventually.of_forall
      intro s
      dsimp only
      rw [kTestProfile_dilate, ← integral_smul]
      rfl

set_option maxHeartbeats 1000000 in
lemma integrable_kTestProfile_dilation_average (q : C(KSpace, ℝ)) {φ : ℝ → ℂ}
    (hφ : Continuous φ) {l U : ℝ} (hl : 0 < l)
    (hcut : ∀ P, φ P ≠ 0 → l ≤ P ∧ P ≤ U) (D : ℝ) :
    Integrable (fun s : ℝ => watsonCutoffDensity s •
      kTestProfile (doubleOrderCoordinate q) (dilateDITest φ (s / D))) := by
  have hc := (continuous_kTestProfile_dilate q hφ hl hcut).comp (continuous_id.div_const D)
  apply (watsonCutoffDensity_integrable.norm.mul_const
    ((∫ P in Ioi (0 : ℝ), ‖klHeightDensity φ P‖) *
      SpectralKernel.K (profileOrderBound (doubleOrderCoordinate q)) l)).mono'
    (watsonCutoffDensity_integrable.aestronglyMeasurable.smul hc.aestronglyMeasurable)
  apply Eventually.of_forall
  intro s
  simp only [Pi.smul_apply']
  rw [norm_smul]
  exact mul_le_mul_of_nonneg_left (norm_kTestProfile_dilate q hφ hl hcut (s / D)) (norm_nonneg _)

set_option maxHeartbeats 1000000 in
theorem cutoffDITestProfile_tendsto (q : C(KSpace, ℝ)) {φ : ℝ → ℂ}
    (hφ : Continuous φ) {l U : ℝ} (hl : 0 < l)
    (hcut : ∀ P, φ P ≠ 0 → l ≤ P ∧ P ≤ U) :
    Tendsto (cutoffDITestProfile q φ) atTop (𝓝 (diTestProfile q φ)) := by
  have hc := continuous_kTestProfile_dilate q hφ hl hcut
  have hlim (s : ℝ) : Tendsto (fun D : ℝ => watsonCutoffDensity s •
      kTestProfile (doubleOrderCoordinate q) (dilateDITest φ (s / D))) atTop
      (𝓝 (watsonCutoffDensity s • kTestProfile (doubleOrderCoordinate q) φ)) := by
    have harg : Tendsto (fun D : ℝ => s / D) atTop (𝓝 0) := tendsto_const_nhds.div_atTop tendsto_id
    have h := (hc.continuousAt.tendsto.comp harg).const_smul (watsonCutoffDensity s)
    simpa only [Function.comp_apply, dilateDITest_zero] using h
  have hi := tendsto_integral_filter_of_dominated_convergence
    (fun s : ℝ => ‖watsonCutoffDensity s‖ *
      ((∫ P in Ioi (0 : ℝ), ‖klHeightDensity φ P‖) *
        SpectralKernel.K (profileOrderBound (doubleOrderCoordinate q)) l))
    (Eventually.of_forall (fun D => (integrable_kTestProfile_dilation_average q hφ hl hcut D).aestronglyMeasurable))
    (Eventually.of_forall (fun D => Eventually.of_forall (fun s => by
      rw [norm_smul]
      exact mul_le_mul_of_nonneg_left (norm_kTestProfile_dilate q hφ hl hcut (s / D)) (norm_nonneg _))))
    (watsonCutoffDensity_integrable.norm.mul_const _) (Eventually.of_forall hlim)
  rw [integral_smul_const, watsonCutoffDensity_mass, one_smul] at hi
  apply (hi.const_smul (2 : ℝ)).congr'
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with D hD
  exact (cutoffDITestProfile_eq_dilation_average q hφ hl hcut hD).symm

end

end Erdos287.KuznetsovRadial
end

-- Source: Erdos287/KuznetsovRadial/CutoffBandRestriction.lean (github.com/Galuisss/erdos-287-lean) ; modified
section
namespace Erdos287.KuznetsovRadial

noncomputable section

open MeasureTheory Set Filter MaassPoincare SpectralResolution
open scoped Topology


set_option maxHeartbeats 1600000 in
lemma kTestProfile_eq_of_coordinate {K L : Type*} [TopologicalSpace K] [CompactSpace K]
    [TopologicalSpace L] [CompactSpace L] (q : C(K, ℝ)) (p : C(L, ℝ))
    {φ : ℝ → ℂ} (hφ : Continuous φ) {l U : ℝ} (hl : 0 < l)
    (hcut : ∀ P, φ P ≠ 0 → l ≤ P ∧ P ≤ U) (r : K) (z : L) (he : q r = p z) :
    kTestProfile q φ r = kTestProfile p φ z := by
  rw [kTestProfile_apply q hφ hl hcut r, kTestProfile_apply p hφ hl hcut z, he]

set_option maxHeartbeats 1600000 in
lemma diTestProfile_eq_singleton {K : Type*} [TopologicalSpace K] [CompactSpace K]
    (q : C(K, ℝ)) {φ : ℝ → ℂ} (hφ : Continuous φ) {l U : ℝ} (hl : 0 < l)
    (hcut : ∀ P, φ P ≠ 0 → l ≤ P ∧ P ≤ U) (r : K) :
    diTestProfile q φ r = diTestProfile (ContinuousMap.const Unit (q r)) φ () := by
  rw [diTestProfile, diTestProfile, ContinuousMap.smul_apply, ContinuousMap.smul_apply]
  congr 1
  exact kTestProfile_eq_of_coordinate _ _ hφ hl hcut r () rfl

set_option maxHeartbeats 1600000 in
lemma cutoffDITestProfile_eq_singleton {K : Type*} [TopologicalSpace K] [CompactSpace K]
    (q : C(K, ℝ)) {φ : ℝ → ℂ} (hφ : Continuous φ) {l U D : ℝ} (hl : 0 < l)
    (hcut : ∀ P, φ P ≠ 0 → l ≤ P ∧ P ≤ U) (hD : 0 < D) (r : K) :
    cutoffDITestProfile q φ D r = cutoffDITestProfile (ContinuousMap.const Unit (q r)) φ D () := by
  rw [cutoffDITestProfile_eq_dilation_average q hφ hl hcut hD,
    cutoffDITestProfile_eq_dilation_average (ContinuousMap.const Unit (q r)) hφ hl hcut hD,
    ContinuousMap.smul_apply, ContinuousMap.smul_apply,
    ContinuousMap.integral_apply (integrable_kTestProfile_dilation_average q hφ hl hcut D),
    ContinuousMap.integral_apply (integrable_kTestProfile_dilation_average
      (ContinuousMap.const Unit (q r)) hφ hl hcut D)]
  congr 1
  apply integral_congr_ae
  apply Eventually.of_forall
  intro s
  simp only [ContinuousMap.smul_apply]
  congr 1
  exact kTestProfile_eq_of_coordinate _ _ (dilateDITest_continuous hφ (s / D))
    (mul_pos hl (inverseWatsonRoot_pos (s / D))) (dilateDITest_support hcut (s / D)) r () rfl

set_option maxHeartbeats 1600000 in
lemma continuous_of_compact_interval_restrictions {f : ℝ → ℂ}
    (hf : ∀ a b : ℝ, Continuous (fun r : Icc a b => f r.val)) : Continuous f := by
  apply continuous_iff_continuousAt.mpr
  intro r
  have hon : ContinuousOn f (Icc (r - 1) (r + 1)) :=
    continuousOn_iff_continuous_restrict.mpr (hf (r - 1) (r + 1))
  exact hon.continuousAt (Icc_mem_nhds (by linarith) (by linarith))

set_option maxHeartbeats 1600000 in
def globalDITestProfile {φ : ℝ → ℂ} (hφ : Continuous φ) {l U : ℝ} (hl : 0 < l)
    (hcut : ∀ P, φ P ≠ 0 → l ≤ P ∧ P ≤ U) : C(ℝ, ℂ) where
  toFun r := diTestProfile (ContinuousMap.const Unit r) φ ()
  continuous_toFun := by
    apply continuous_of_compact_interval_restrictions
    intro a b
    let q := (ContinuousMap.id ℝ).restrict (Icc a b)
    have he : (fun r : Icc a b => diTestProfile (ContinuousMap.const Unit r.val) φ ()) =
        diTestProfile q φ := by
      funext r
      exact (diTestProfile_eq_singleton q hφ hl hcut r).symm
    rw [he]
    exact (diTestProfile q φ).continuous

set_option maxHeartbeats 1600000 in
def globalCutoffDITestProfile {φ : ℝ → ℂ} (hφ : Continuous φ) {l U D : ℝ} (hl : 0 < l)
    (hcut : ∀ P, φ P ≠ 0 → l ≤ P ∧ P ≤ U) (hD : 0 < D) : C(ℝ, ℂ) where
  toFun r := cutoffDITestProfile (ContinuousMap.const Unit r) φ D ()
  continuous_toFun := by
    apply continuous_of_compact_interval_restrictions
    intro a b
    let q := (ContinuousMap.id ℝ).restrict (Icc a b)
    have he : (fun r : Icc a b => cutoffDITestProfile (ContinuousMap.const Unit r.val) φ D ()) =
        cutoffDITestProfile q φ D := by
      funext r
      exact (cutoffDITestProfile_eq_singleton q hφ hl hcut hD r).symm
    rw [he]
    exact (cutoffDITestProfile q φ D).continuous

set_option maxHeartbeats 1600000 in
lemma cutoffDITestProfile_eq_global {K : Type*} [TopologicalSpace K] [CompactSpace K]
    (q : C(K, ℝ)) {φ : ℝ → ℂ} (hφ : Continuous φ) {l U D : ℝ} (hl : 0 < l)
    (hcut : ∀ P, φ P ≠ 0 → l ≤ P ∧ P ≤ U) (hD : 0 < D) :
    cutoffDITestProfile q φ D = (globalCutoffDITestProfile hφ hl hcut hD).comp q := by
  ext r
  exact cutoffDITestProfile_eq_singleton q hφ hl hcut hD r

section GenericComplex

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

set_option maxHeartbeats 1600000 in
lemma complex_cfc_global_borel_projection (R : H →L[ℂ] H) (hR : IsSelfAdjoint R)
    (f g : BoundedBorelFunction (spectrum ℝ R)) (F : C(ℝ, ℂ))
    (s : Set (spectrum ℝ R)) (hs : MeasurableSet s) (he : ∀ r ∈ s, f r = g r) :
    spectralProjection R hR s hs *
      complexContinuousCalculus (boundedBorelCalculus R hR f) (boundedBorelCalculus_isSelfAdjoint R hR f)
        (F.restrict (spectrum ℝ (boundedBorelCalculus R hR f))) =
      complexContinuousCalculus (boundedBorelCalculus R hR g) (boundedBorelCalculus_isSelfAdjoint R hR g)
        (F.restrict (spectrum ℝ (boundedBorelCalculus R hR g))) * spectralProjection R hR s hs := by
  have hre := cfc_global_borel_projection R hR f g (continuousRealPart F) s hs he
  have him := cfc_global_borel_projection R hR f g (continuousImaginaryPart F) s hs he
  unfold complexContinuousCalculus
  change _ * (cfcHom (R := ℝ) (boundedBorelCalculus_isSelfAdjoint R hR f)
      ((continuousRealPart F).restrict (spectrum ℝ (boundedBorelCalculus R hR f))) +
      Complex.I • cfcHom (R := ℝ) (boundedBorelCalculus_isSelfAdjoint R hR f)
        ((continuousImaginaryPart F).restrict (spectrum ℝ (boundedBorelCalculus R hR f)))) =
    (cfcHom (R := ℝ) (boundedBorelCalculus_isSelfAdjoint R hR g)
      ((continuousRealPart F).restrict (spectrum ℝ (boundedBorelCalculus R hR g))) +
      Complex.I • cfcHom (R := ℝ) (boundedBorelCalculus_isSelfAdjoint R hR g)
        ((continuousImaginaryPart F).restrict (spectrum ℝ (boundedBorelCalculus R hR g)))) * _
  rw [mul_add, mul_smul_comm, add_mul, smul_mul_assoc, hre, him]

end GenericComplex

set_option maxHeartbeats 1600000 in
lemma band_complexCFC_global_nested {N : ℕ} (hN : 0 < N) {T U : ℝ} (hTU : T ≤ U)
    (F : C(ℝ, ℂ)) :
    surfaceSpectralProjection hN (Icc 0 T) measurableSet_Icc *
      complexContinuousCalculus (bandLaplacian hN U) (bandLaplacian_isSelfAdjoint hN U)
        (F.restrict (spectrum ℝ (bandLaplacian hN U))) =
      complexContinuousCalculus (bandLaplacian hN T) (bandLaplacian_isSelfAdjoint hN T)
        (F.restrict (spectrum ℝ (bandLaplacian hN T))) *
          surfaceSpectralProjection hN (Icc 0 T) measurableSet_Icc := by
  apply complex_cfc_global_borel_projection (surfaceResolvent hN) (surfaceResolvent_isSelfAdjoint hN)
    (bandMomentFunction hN U) (bandMomentFunction hN T) F
    {r | operatorParameter (r : ℝ) ∈ Icc 0 T}
    (measurableSet_Icc.preimage (operatorParameter_measurable.comp measurable_subtype_coe))
  intro r hr
  have hrt : operatorParameter (r : ℝ) ∈ Icc 0 T := hr
  have hru : operatorParameter (r : ℝ) ∈ Icc 0 U := ⟨hrt.1, hrt.2.trans hTU⟩
  simp only [bandMomentFunction, BoundedBorelFunction.restrictSpectrum, surfaceParameterFunction,
    spectralBandMoment, indicator_of_mem hrt, indicator_of_mem hru]

set_option maxHeartbeats 1600000 in
theorem cutoff_calculus_nested {N : ℕ} (hN : 0 < N) {T U : ℝ} (hTU : T ≤ U)
    {φ : ℝ → ℂ} (hφ : Continuous φ) {l b D : ℝ} (hl : 0 < l)
    (hcut : ∀ P, φ P ≠ 0 → l ≤ P ∧ P ≤ b) (hD : 0 < D) :
    surfaceSpectralProjection hN (Icc 0 T) measurableSet_Icc *
      complexContinuousCalculus (bandLaplacian hN U) (bandLaplacian_isSelfAdjoint hN U)
        (cutoffDITestProfile (operatorCoordinate (bandLaplacian hN U)) φ D) =
      complexContinuousCalculus (bandLaplacian hN T) (bandLaplacian_isSelfAdjoint hN T)
        (cutoffDITestProfile (operatorCoordinate (bandLaplacian hN T)) φ D) *
          surfaceSpectralProjection hN (Icc 0 T) measurableSet_Icc := by
  rw [cutoffDITestProfile_eq_global _ hφ hl hcut hD,
    cutoffDITestProfile_eq_global _ hφ hl hcut hD]
  exact band_complexCFC_global_nested hN hTU (globalCutoffDITestProfile hφ hl hcut hD)

set_option maxHeartbeats 1600000 in
theorem bandCoefficientVector_nested {N : ℕ} (hN : 0 < N) {T U : ℝ} (hTU : T ≤ U)
    (I : Finset ℤ) (a : ℤ → ℂ) (hn0 : ∀ n ∈ I, n ≠ 0) :
    surfaceSpectralProjection hN (Icc 0 T) measurableSet_Icc
      (SpectralProbe.bandCoefficientVector hN U I a hn0) =
        SpectralProbe.bandCoefficientVector hN T I a hn0 := by
  simp only [SpectralProbe.bandCoefficientVector, map_sum, map_smul, bandRadialCoefficient_nested hN hTU]

end

end Erdos287.KuznetsovRadial
end

-- Source: Erdos287/KuznetsovRadial/DilationBudget.lean (github.com/Galuisss/erdos-287-lean) ; modified
section
namespace Erdos287.KuznetsovRadial

noncomputable section

open MeasureTheory Set BesselTransform
open scoped Topology ContDiff BigOperators


set_option maxHeartbeats 1000000 in
def translatedLogProfile (f : ℝ → ℂ) (b : ℝ) : ℝ → ℂ := fun u => f (u - b)

set_option maxHeartbeats 1000000 in
lemma translatedLogProfile_smooth {f : ℝ → ℂ} (hf : ContDiff ℝ ∞ f) (b : ℝ) :
    ContDiff ℝ ∞ (translatedLogProfile f b) := hf.comp (contDiff_id.sub contDiff_const)

set_option maxHeartbeats 1000000 in
lemma translatedLogProfile_compact {f : ℝ → ℂ} (hf : HasCompactSupport f) (b : ℝ) :
    HasCompactSupport (translatedLogProfile f b) :=
  hf.comp_homeomorph (Homeomorph.addRight (-b))

set_option maxHeartbeats 1000000 in
lemma iteratedDeriv_translatedLogProfile (f : ℝ → ℂ) (b : ℝ) (j : ℕ) :
    iteratedDeriv j (translatedLogProfile f b) = translatedLogProfile (iteratedDeriv j f) b :=
  iteratedDeriv_comp_sub_const j f b

set_option maxHeartbeats 1000000 in
lemma integral_norm_translatedLogProfile (f : ℝ → ℂ) (b : ℝ) :
    (∫ u : ℝ, ‖translatedLogProfile f b u‖) = ∫ u : ℝ, ‖f u‖ :=
  integral_sub_right_eq_self (fun u => ‖f u‖) b

set_option maxHeartbeats 1000000 in
lemma abs_kCubicCoeff_le_power {V W : ℝ} (hV : 0 ≤ V) (hVW : V ≤ W) (hW : 1 ≤ W)
    (j : Fin 7) : |kCubicCoeff V j| ≤ 100 * W ^ 3 := by
  have hW0 : 0 ≤ W := by linarith
  have hV2 : V ^ 2 ≤ W ^ 2 := pow_le_pow_left₀ hV hVW 2
  have hV3 : V ^ 3 ≤ W ^ 3 := pow_le_pow_left₀ hV hVW 3
  have hW13 : W ≤ W ^ 3 := by
    simpa only [pow_one] using pow_le_pow_right₀ hW (by norm_num : (1 : ℕ) ≤ 3)
  have hW23 : W ^ 2 ≤ W ^ 3 := pow_le_pow_right₀ hW (by norm_num : (2 : ℕ) ≤ 3)
  have hW3 : 1 ≤ W ^ 3 := one_le_pow₀ hW
  have hV3p : 0 ≤ V ^ 3 := pow_nonneg hV _
  fin_cases j <;> simp only [kCubicCoeff] <;> apply abs_le.mpr <;> constructor <;>
    nlinarith [sq_nonneg V]

set_option maxHeartbeats 1000000 in
lemma norm_kTestOperator_cube_translated {Y c : ℝ} (g : LogTest Y) (hc : 1 ≤ c) (u : ℝ) :
    ‖kTestOperator (kTestOperator (kTestOperator (translatedLogProfile g.profile (Real.log c)))) u‖ ≤
      100 * c ^ 6 * ∑ j : Fin 7, ‖iteratedDeriv (j : ℕ) g.profile (u - Real.log c)‖ := by
  have hc0 : 0 < c := by linarith
  have hsmooth := translatedLogProfile_smooth g.smooth (Real.log c)
  rw [kTestOperator_cube_coefficients hsmooth, Finset.mul_sum]
  apply (norm_sum_le _ _).trans
  apply Finset.sum_le_sum
  intro j _
  rw [iteratedDeriv_translatedLogProfile]
  dsimp only [translatedLogProfile]
  rw [norm_mul]
  by_cases hz : iteratedDeriv (j : ℕ) g.profile (u - Real.log c) = 0
  · simp only [hz, norm_zero, mul_zero, le_refl]
  have hts := g.tsupport_iteratedDeriv_subset (j : ℕ) (subset_tsupport _ hz)
  have hexp : Real.exp u ≤ c := by
    have hs := g.small_on_tsupport hts
    have he : Real.exp u = Real.exp (u - Real.log c) * c := by
      calc
        _ = Real.exp ((u - Real.log c) + Real.log c) := by congr 1; ring
        _ = _ := by rw [Real.exp_add, Real.exp_log hc0]
    rw [he]
    calc
      _ ≤ (1 / 100 : ℝ) * c := mul_le_mul_of_nonneg_right hs hc0.le
      _ ≤ c := by linarith
  have hv := pow_le_pow_left₀ (Real.exp_pos u).le hexp 2
  have hW : 1 ≤ c ^ 2 := one_le_pow₀ hc
  have hcoeff := abs_kCubicCoeff_le_power (sq_nonneg (Real.exp u)) hv hW j
  rw [Complex.norm_real, Real.norm_eq_abs]
  have hp : (c ^ 2) ^ 3 = c ^ 6 := by ring
  rw [hp] at hcoeff
  exact mul_le_mul_of_nonneg_right hcoeff (norm_nonneg _)

set_option maxHeartbeats 1000000 in
theorem integral_norm_kTestOperator_cube_translated {Y c : ℝ} (g : LogTest Y) (hc : 1 ≤ c) :
    (∫ u : ℝ, ‖kTestOperator (kTestOperator (kTestOperator
      (translatedLogProfile g.profile (Real.log c)))) u‖) ≤
      100 * c ^ 6 * derivativeBudget g := by
  let f := translatedLogProfile g.profile (Real.log c)
  have hsmooth := kTestOperator_smooth (kTestOperator_smooth
    (kTestOperator_smooth (translatedLogProfile_smooth g.smooth (Real.log c))))
  have hcompact := kTestOperator_compact (kTestOperator_compact
    (kTestOperator_compact (translatedLogProfile_compact g.compact (Real.log c))))
  have hF : Integrable (kTestOperator (kTestOperator (kTestOperator f))) :=
    hsmooth.continuous.integrable_of_hasCompactSupport hcompact
  have hj (j : Fin 7) : Integrable (fun u : ℝ =>
      ‖iteratedDeriv (j : ℕ) g.profile (u - Real.log c)‖) :=
    ((g.iteratedDeriv_integrable (j : ℕ)).norm).comp_sub_right (Real.log c)
  have hsum := (integrable_finsetSum Finset.univ (fun j _ => hj j)).const_mul (100 * c ^ 6)
  calc
    _ ≤ ∫ u : ℝ, 100 * c ^ 6 * ∑ j : Fin 7,
        ‖iteratedDeriv (j : ℕ) g.profile (u - Real.log c)‖ :=
      integral_mono hF.norm hsum (norm_kTestOperator_cube_translated g hc)
    _ = 100 * c ^ 6 * ∑ j : Fin 7, ∫ u : ℝ, ‖iteratedDeriv (j : ℕ) g.profile u‖ := by
      rw [integral_const_mul, integral_finsetSum _ (fun j _ => hj j)]
      congr 1
      apply Finset.sum_congr rfl
      intro j _
      exact integral_sub_right_eq_self (μ := volume)
        (fun u : ℝ => ‖iteratedDeriv (j : ℕ) g.profile u‖) (Real.log c)
    _ = _ := by congr 1

end

end Erdos287.KuznetsovRadial
end

-- Source: Erdos287/KuznetsovRadial/KLAbelInversion.lean (github.com/Galuisss/erdos-287-lean) ; modified
section
namespace Erdos287.KuznetsovRadial

noncomputable section

open MeasureTheory Set Filter
open scoped Topology

end

end Erdos287.KuznetsovRadial
end

-- Source: Erdos287/KuznetsovRadial/KLHalfLine.lean (github.com/Galuisss/erdos-287-lean) ; modified
section
namespace Erdos287.KuznetsovRadial

noncomputable section

open MeasureTheory Set Filter
open scoped Topology

end

end Erdos287.KuznetsovRadial
end

-- Source: Erdos287/KuznetsovRadial/KLInversion.lean (github.com/Galuisss/erdos-287-lean) ; modified
section
namespace Erdos287.KuznetsovRadial

noncomputable section

open MeasureTheory Set Filter
open scoped Topology

end

end Erdos287.KuznetsovRadial
end

-- Source: Erdos287/KuznetsovRadial/KLDecay.lean (github.com/Galuisss/erdos-287-lean) ; modified
section
namespace Erdos287.KuznetsovRadial

noncomputable section

open MeasureTheory Set Filter BesselTransform
open scoped Topology

lemma realK_zero_le_inv {z : ℝ} (hz : 0 < z) : SpectralKernel.K 0 z ≤ 1 / z := by
  have horder : SpectralKernel.K 0 z ≤ SpectralKernel.K 1 z := by
    apply integral_mono (SpectralKernel.integrable_integrand 0 hz) (SpectralKernel.integrable_integrand 1 hz)
    intro u
    simp only [SpectralKernel.integrand, zero_mul, Real.cosh_zero, one_mul, mul_one]
    exact le_mul_of_one_le_right (Real.exp_pos _).le (Real.one_le_cosh u)
  apply horder.trans
  apply (le_div_iff₀ hz).mpr
  nlinarith [mul_K_one_le_one hz]

theorem cosh_half_mul_norm_K_imag_linear {x t : ℝ} (hx : 0 < x) (ht : 1 ≤ t) :
    Real.cosh (Real.pi * t / 2) * ‖K ((t : ℂ) * Complex.I) x‖ ≤
      (2 * Real.exp 1 / x) * (1 + t) := by
  let δ := kShiftAngle (t + 1)
  have ht0 : 0 < t := by linarith
  have ht1 : 0 < t + 1 := by linarith
  have hδ := kShiftAngle_bounds (show 2 ≤ t + 1 by linarith)
  have hcos : 0 < Real.cos δ :=
    Real.cos_pos_of_mem_Ioo ⟨by dsimp [δ]; linarith [Real.pi_pos], hδ.2⟩
  have hcl := kShiftAngle_cos_lower (show 2 ≤ t + 1 by linarith)
  have hrecip : 1 / (x * Real.cos δ) ≤ 2 * (t + 1) / x := by
    apply (div_le_iff₀ (mul_pos hx hcos)).mpr
    have hmul := mul_le_mul_of_nonneg_left hcl (show 0 ≤ 2 * (t + 1) by positivity)
    have hbase : 2 * (t + 1) * Real.cos δ ≥ 1 := by
      dsimp [δ] at *
      have hc : 2 * (t + 1) * (1 / (2 * (t + 1))) = 1 := by field_simp
      linarith
    field_simp
    nlinarith
  have hpref : Real.cosh (Real.pi * t / 2) * Real.exp (-t * δ) ≤ Real.exp 1 := by
    calc
      _ ≤ Real.exp (Real.pi * t / 2) * Real.exp (-t * δ) :=
        mul_le_mul_of_nonneg_right (SpectralKernel.cosh_le_exp_of_nonneg (by positivity)) (Real.exp_pos _).le
      _ = Real.exp (t / (t + 1)) := by
        rw [← Real.exp_add]
        congr 1
        unfold δ kShiftAngle
        field_simp
        ring
      _ ≤ _ := Real.exp_le_exp.mpr ((div_le_one ht1).mpr (by linarith))
  calc
    _ ≤ Real.cosh (Real.pi * t / 2) *
        (Real.exp (-t * δ) * SpectralKernel.K 0 (x * Real.cos δ)) :=
      mul_le_mul_of_nonneg_left (norm_K_imag_le_shift hx ht0.le hδ.1 hδ.2) (Real.cosh_pos _).le
    _ ≤ Real.cosh (Real.pi * t / 2) * (Real.exp (-t * δ) * (2 * (t + 1) / x)) := by
      gcongr
      exact (realK_zero_le_inv (mul_pos hx hcos)).trans hrecip
    _ ≤ Real.exp 1 * (2 * (t + 1) / x) := by
      convert! mul_le_mul_of_nonneg_right hpref (show 0 ≤ 2 * (t + 1) / x by positivity) using 1 <;> ring
    _ = _ := by ring

end

end Erdos287.KuznetsovRadial
end

-- Source: Erdos287/KuznetsovRadial/DilationDecay.lean (github.com/Galuisss/erdos-287-lean) ; modified
section
namespace Erdos287.KuznetsovRadial

noncomputable section

open MeasureTheory Set Filter BesselTransform
open scoped Topology ContDiff


set_option maxHeartbeats 1200000 in
def oppositeLogIntegral (f : ℝ → ℂ) (t : ℝ) : ℂ :=
  ∫ u : ℝ, oppositeSignKernel (t : ℂ) (Real.exp u) * f u

set_option maxHeartbeats 1200000 in
lemma oppositeLogIntegral_eq_kTestIntegral (f : ℝ → ℂ) (t : ℝ) :
    oppositeLogIntegral f t = (4 / Real.pi : ℂ) * Complex.cosh ((Real.pi : ℂ) * (t : ℂ)) *
      kTestIntegral (2 * t) f := by
  have hν : 2 * Complex.I * (t : ℂ) = ((2 * t : ℝ) : ℂ) * Complex.I := by push_cast; ring
  simp_rw [oppositeLogIntegral, oppositeSignKernel, hν, K_imag_eq_kCosine, mul_assoc]
  rw [integral_const_mul, integral_const_mul]
  unfold kTestIntegral kLog
  ring

set_option maxHeartbeats 1200000 in
lemma oppositeLogIntegral_six_parts {f : ℝ → ℂ} (hf : ContDiff ℝ ∞ f)
    (hc : HasCompactSupport f) {t : ℝ} (ht : t ≠ 0) :
    oppositeLogIntegral f t = (((2 * t : ℝ) : ℂ)⁻¹ ^ 6) *
      oppositeLogIntegral (kTestOperator (kTestOperator (kTestOperator f))) t := by
  rw [oppositeLogIntegral_eq_kTestIntegral,
    kTestIntegral_three_parts hf hc (mul_ne_zero (by norm_num) ht),
    oppositeLogIntegral_eq_kTestIntegral]
  ring

set_option maxHeartbeats 1200000 in
lemma oppositeSignTransform_dilate_eq_log {Y : ℝ} (g : LogTest Y) (s t : ℝ) :
    oppositeSignTransform (dilateDITest g.physical s) (t : ℂ) =
      (1 / inverseWatsonRoot s : ℝ) • oppositeLogIntegral
        (translatedLogProfile g.profile (Real.log (inverseWatsonRoot s))) t := by
  let c := inverseWatsonRoot s
  have hc : 0 < c := inverseWatsonRoot_pos s
  rw [oppositeSignTransform, ← integral_const_mul]
  calc
    _ = ∫ x in Ioi (0 : ℝ), x⁻¹ • ((1 / c : ℝ) •
        (oppositeSignKernel (t : ℂ) (Real.exp (Real.log x)) *
          translatedLogProfile g.profile (Real.log c) (Real.log x))) := by
      apply setIntegral_congr_fun measurableSet_Ioi
      intro x hx
      dsimp only [c]
      have hxc : 0 < x / inverseWatsonRoot s := div_pos hx (inverseWatsonRoot_pos s)
      simp only [dilateDITest, LogTest.physical, ite_eq_left hxc, translatedLogProfile,
        Real.log_div hx.ne' (inverseWatsonRoot_pos s).ne', Real.exp_log hx,
        oppositeSignKernel, Complex.real_smul]
      push_cast
      ring
    _ = ∫ u : ℝ, (1 / c : ℝ) • (oppositeSignKernel (t : ℂ) (Real.exp u) *
        translatedLogProfile g.profile (Real.log c) u) := by
      exact integral_comp_log_Ioi_zero (fun u : ℝ => (1 / c : ℝ) •
        (oppositeSignKernel (t : ℂ) (Real.exp u) * translatedLogProfile g.profile (Real.log c) u))
    _ = _ := by
      rw [integral_smul]
      rfl

set_option maxHeartbeats 1200000 in
lemma norm_oppositeSignKernel_low_of_lower {l x t : ℝ} (hl : 0 < l) (hlx : l ≤ x)
    (ht : |t| ≤ 1) :
    ‖oppositeSignKernel (t : ℂ) x‖ ≤ 2 * Real.cosh Real.pi * SpectralKernel.K 0 l := by
  have hν : (2 * Complex.I * (t : ℂ)).re = 0 := by simp [Complex.mul_re]
  have hK := norm_K_le_realK (2 * Complex.I * (t : ℂ)) (hl.trans_le hlx)
  rw [hν] at hK
  have hcosh : Real.cosh (Real.pi * |t|) ≤ Real.cosh Real.pi := by
    apply Real.cosh_le_cosh.mpr
    rw [abs_of_nonneg (by positivity : 0 ≤ Real.pi * |t|), abs_of_pos Real.pi_pos]
    nlinarith [Real.pi_pos]
  rw [oppositeSignKernel, norm_mul, norm_mul, norm_cosh_real_frequency]
  exact mul_le_mul (mul_le_mul norm_four_div_pi hcosh (by positivity) (by norm_num))
    (hK.trans (realK_antitone_argument 0 hl hlx)) (norm_nonneg _) (by positivity)

set_option maxHeartbeats 1200000 in
lemma translatedLogProfile_lower {Y c l : ℝ} (g : LogTest Y) (hc : 1 ≤ c)
    (hlower : ∀ u ∈ tsupport g.profile, l ≤ Real.exp u) {u : ℝ}
    (hu : u ∈ tsupport (translatedLogProfile g.profile (Real.log c))) : l ≤ Real.exp u := by
  apply closure_minimal (s := Function.support (translatedLogProfile g.profile (Real.log c)))
    _ (isClosed_le continuous_const Real.continuous_exp) hu
  intro z hz
  have hm : z - Real.log c ∈ tsupport g.profile := subset_tsupport _ hz
  exact (hlower _ hm).trans (Real.exp_le_exp.mpr (by linarith [Real.log_nonneg hc]))

end

end Erdos287.KuznetsovRadial
end

-- Source: Erdos287/KuznetsovRadial/CutoffDecay.lean (github.com/Galuisss/erdos-287-lean) ; modified
section
namespace Erdos287.KuznetsovRadial

noncomputable section

open MeasureTheory Set Filter BesselTransform
open scoped Topology


variable {KSpace : Type*} [TopologicalSpace KSpace] [CompactSpace KSpace]

set_option maxHeartbeats 1200000 in
lemma diTestProfile_regular_eq (q : C(KSpace, ℝ)) {φ : ℝ → ℂ} (hφ : Continuous φ)
    {l U : ℝ} (hl : 0 < l) (hcut : ∀ P, φ P ≠ 0 → l ≤ P ∧ P ≤ U)
    (r : KSpace) (hr : 1 / 4 ≤ q r) :
    diTestProfile q φ r = (Real.pi / (2 * Real.cosh (Real.pi * Real.sqrt (q r - 1 / 4))) : ℝ) •
      oppositeSignTransform φ ((Real.sqrt (q r - 1 / 4) : ℝ) : ℂ) := by
  rw [diTestProfile_apply q hφ hl hcut r, oppositeSignTransform, spectralOrder_of_ge hr]
  have hord : 2 * ((Real.sqrt (q r - 1 / 4) : ℂ) * Complex.I) =
      2 * Complex.I * (Real.sqrt (q r - 1 / 4) : ℂ) := by ring
  rw [hord, Complex.real_smul]
  have hcosh : Complex.cosh ((Real.pi : ℂ) * (Real.sqrt (q r - 1 / 4) : ℂ)) =
      (Real.cosh (Real.pi * Real.sqrt (q r - 1 / 4)) : ℂ) := by
    rw [← Complex.ofReal_mul, ← Complex.ofReal_cosh]
  rw [hcosh]
  simp only [Complex.ofReal_div, Complex.ofReal_mul, Complex.ofReal_ofNat]
  have hπ : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  have hc : (Real.cosh (Real.pi * Real.sqrt (q r - 1 / 4)) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.cosh_pos _).ne'
  have hscalar (a b : ℂ) (ha : a ≠ 0) (hb : b ≠ 0) :
      a / (2 * b) * ((4 / a) * b) = 2 := by field_simp; ring
  rw [← mul_assoc, hscalar _ _ hπ hc]

set_option maxHeartbeats 1200000 in
lemma inverseWatsonRoot_div_le {D : ℝ} (hD : 1 ≤ D) (s : ℝ) :
    inverseWatsonRoot (s / D) ≤ 1 + |s| := by
  have hD0 : 0 < D := by linarith
  have habs : |s / D| ≤ |s| := by
    rw [abs_div, abs_of_pos hD0]
    exact (div_le_self (abs_nonneg s) hD)
  have hsq : (s / D) ^ 2 ≤ |s| ^ 2 := by
    simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg (s / D)) habs 2
  unfold inverseWatsonRoot
  exact Real.sqrt_le_iff.mpr ⟨by positivity, by nlinarith [abs_nonneg s]⟩

end

end Erdos287.KuznetsovRadial
end

-- Source: Erdos287/KuznetsovRadial/DilationFifthDecay.lean (github.com/Galuisss/erdos-287-lean) ; modified
section
namespace Erdos287.KuznetsovRadial

noncomputable section

open MeasureTheory Set Filter BesselTransform
open scoped Topology ContDiff


set_option maxHeartbeats 1200000 in
lemma fifth_derivative_frequency_loss {a : ℝ} (ha : 1 ≤ a) :
    (2 * a)⁻¹ ^ 6 * a ≤ (1 / 2 : ℝ) * (1 + a)⁻¹ ^ 5 := by
  have hap : 0 < a := by linarith
  have hi : (2 * a)⁻¹ ^ 5 ≤ (1 + a)⁻¹ ^ 5 := by
    apply pow_le_pow_left₀ (by positivity) _ 5
    simpa only [one_div] using one_div_le_one_div_of_le
      (show 0 < 1 + a by positivity) (show 1 + a ≤ 2 * a by linarith)
  calc
    _ = (1 / 2 : ℝ) * (2 * a)⁻¹ ^ 5 := by field_simp <;> ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hi (by norm_num)

set_option maxHeartbeats 1200000 in
def dilationFifthDecayConstant {Y : ℝ} (g : LogTest Y) (l : ℝ) : ℝ :=
  (64 * Real.cosh Real.pi * SpectralKernel.K 0 l + 600 * Real.exp 1 / l) * derivativeBudget g

set_option maxHeartbeats 1200000 in
lemma dilationFifthDecayConstant_nonneg {Y l : ℝ} (g : LogTest Y) (hl : 0 < l) :
    0 ≤ dilationFifthDecayConstant g l := by
  unfold dilationFifthDecayConstant
  have hK0 := BesselTransform.realK_nonneg 0 l
  have hD := derivativeBudget_nonneg g
  positivity

set_option maxHeartbeats 1200000 in
lemma norm_oppositeSignKernel_high_linear_of_lower {l x t : ℝ} (hl : 0 < l) (hlx : l ≤ x)
    (ht : 1 ≤ |t|) :
    ‖oppositeSignKernel (t : ℂ) x‖ ≤ (12 * Real.exp 1 / l) * |t| := by
  have hx := hl.trans_le hlx
  have he : 2 * Complex.I * (t : ℂ) = ((2 * t : ℝ) : ℂ) * Complex.I := by push_cast; ring
  have hKa : K (2 * Complex.I * (t : ℂ)) x = K (((2 * |t| : ℝ) : ℂ) * Complex.I) x := by
    rw [he, ← K_imag_abs_order]
    congr 3
    simp [abs_mul]
  have hK := cosh_half_mul_norm_K_imag_linear hx (show 1 ≤ 2 * |t| by linarith)
  have hc : Real.cosh (Real.pi * (2 * |t|) / 2) = Real.cosh (Real.pi * |t|) := by congr 1; ring
  rw [hc] at hK
  have hrecip : 2 * Real.exp 1 / x ≤ 2 * Real.exp 1 / l :=
    div_le_div_of_nonneg_left (by positivity) hl hlx
  have ht2 : 1 + 2 * |t| ≤ 3 * |t| := by linarith
  rw [oppositeSignKernel, norm_mul, norm_mul, norm_cosh_real_frequency, hKa]
  calc
    _ ≤ 2 * (Real.cosh (Real.pi * |t|) * ‖K (((2 * |t| : ℝ) : ℂ) * Complex.I) x‖) := by
      have hh := mul_le_mul_of_nonneg_right norm_four_div_pi
        (show 0 ≤ Real.cosh (Real.pi * |t|) * ‖K (((2 * |t| : ℝ) : ℂ) * Complex.I) x‖ by positivity)
      nlinarith
    _ ≤ 2 * ((2 * Real.exp 1 / x) * (1 + 2 * |t|)) := by linarith
    _ ≤ 2 * ((2 * Real.exp 1 / l) * (3 * |t|)) := by gcongr
    _ = _ := by ring

set_option maxHeartbeats 1200000 in
theorem oppositeLogIntegral_translated_fifth_bound {Y c l t : ℝ} (g : LogTest Y) (hc : 1 ≤ c)
    (hl : 0 < l) (hlower : ∀ u ∈ tsupport g.profile, l ≤ Real.exp u) :
    ‖oppositeLogIntegral (translatedLogProfile g.profile (Real.log c)) t‖ ≤
      dilationFifthDecayConstant g l * c ^ 6 / (1 + |t|) ^ 5 := by
  let f := translatedLogProfile g.profile (Real.log c)
  have hf := translatedLogProfile_smooth g.smooth (Real.log c)
  have hfc := translatedLogProfile_compact g.compact (Real.log c)
  have hfi : Integrable f := hf.continuous.integrable_of_hasCompactSupport hfc
  have hc6 : 1 ≤ c ^ 6 := one_le_pow₀ hc
  have hD := derivativeBudget_nonneg g
  have hK0 := BesselTransform.realK_nonneg 0 l
  have hC0 : 0 ≤ 64 * Real.cosh Real.pi * SpectralKernel.K 0 l := by positivity
  have hC1 : 0 ≤ 600 * Real.exp 1 / l := by positivity
  rcases le_total |t| 1 with ht | ht
  · have hint : ‖oppositeLogIntegral f t‖ ≤
        (2 * Real.cosh Real.pi * SpectralKernel.K 0 l) * derivativeBudget g := by
      calc
        _ ≤ ∫ u : ℝ, (2 * Real.cosh Real.pi * SpectralKernel.K 0 l) * ‖f u‖ := by
          apply norm_integral_le_of_norm_le (hfi.norm.const_mul _)
          apply Eventually.of_forall
          intro u
          by_cases hz : f u = 0
          · simp [hz]
          rw [norm_mul]
          exact mul_le_mul_of_nonneg_right
            (norm_oppositeSignKernel_low_of_lower hl
              (translatedLogProfile_lower g hc hlower (subset_tsupport f hz)) ht) (norm_nonneg _)
        _ = (2 * Real.cosh Real.pi * SpectralKernel.K 0 l) * ∫ u : ℝ, ‖g.profile u‖ := by
          rw [integral_const_mul, integral_norm_translatedLogProfile]
        _ ≤ _ := mul_le_mul_of_nonneg_left (integral_norm_le_derivativeBudget g) (by positivity)
    have hden : (1 + |t|) ^ 5 ≤ (32 : ℝ) := by
      convert pow_le_pow_left₀ (by positivity : 0 ≤ 1 + |t|) (show 1 + |t| ≤ 2 by linarith) 5 using 1 <;> norm_num
    apply (le_div_iff₀ (by positivity : 0 < (1 + |t|) ^ 5)).mpr
    have hm := mul_le_mul hint hden (by positivity) (by positivity)
    have hgrowth := mul_le_mul_of_nonneg_left hc6
      (show 0 ≤ dilationFifthDecayConstant g l from dilationFifthDecayConstant_nonneg g hl)
    dsimp only [dilationFifthDecayConstant] at *
    nlinarith
  · let F := kTestOperator (kTestOperator (kTestOperator f))
    have hFs := kTestOperator_smooth (kTestOperator_smooth (kTestOperator_smooth hf))
    have hFc := kTestOperator_compact (kTestOperator_compact (kTestOperator_compact hfc))
    have hFi : Integrable F := hFs.continuous.integrable_of_hasCompactSupport hFc
    have hsubset : tsupport F ⊆ tsupport f :=
      (tsupport_kTestOperator_subset _).trans ((tsupport_kTestOperator_subset _).trans
        (tsupport_kTestOperator_subset _))
    have hint : ‖oppositeLogIntegral F t‖ ≤
        ((12 * Real.exp 1 / l) * |t|) * (100 * c ^ 6 * derivativeBudget g) := by
      calc
        _ ≤ ∫ u : ℝ, ((12 * Real.exp 1 / l) * |t|) * ‖F u‖ := by
          apply norm_integral_le_of_norm_le (hFi.norm.const_mul _)
          apply Eventually.of_forall
          intro u
          by_cases hz : F u = 0
          · simp [hz]
          rw [norm_mul]
          exact mul_le_mul_of_nonneg_right
            (norm_oppositeSignKernel_high_linear_of_lower hl
              (translatedLogProfile_lower g hc hlower (hsubset (subset_tsupport F hz))) ht) (norm_nonneg _)
        _ = ((12 * Real.exp 1 / l) * |t|) * ∫ u : ℝ, ‖F u‖ := integral_const_mul _ _
        _ ≤ _ := mul_le_mul_of_nonneg_left (integral_norm_kTestOperator_cube_translated g hc) (by positivity)
    have ht0 : t ≠ 0 := by intro h; subst t; norm_num at ht
    rw [oppositeLogIntegral_six_parts hf hfc ht0, norm_mul, norm_pow, norm_inv,
      Complex.norm_real, Real.norm_eq_abs, abs_mul]
    norm_num only [abs_of_pos (show (0 : ℝ) < 2 by norm_num)]
    calc
      _ ≤ (2 * |t|)⁻¹ ^ 6 * (((12 * Real.exp 1 / l) * |t|) *
          (100 * c ^ 6 * derivativeBudget g)) := mul_le_mul_of_nonneg_left hint (by positivity)
      _ = ((2 * |t|)⁻¹ ^ 6 * |t|) *
          ((1200 * Real.exp 1 / l) * c ^ 6 * derivativeBudget g) := by ring
      _ ≤ ((1 / 2 : ℝ) * (1 + |t|)⁻¹ ^ 5) *
          ((1200 * Real.exp 1 / l) * c ^ 6 * derivativeBudget g) :=
        mul_le_mul_of_nonneg_right (fifth_derivative_frequency_loss ht) (by positivity)
      _ ≤ _ := by
        have hcoef : 600 * Real.exp 1 / l ≤
            64 * Real.cosh Real.pi * SpectralKernel.K 0 l + 600 * Real.exp 1 / l := by linarith
        have hh := mul_le_mul_of_nonneg_right hcoef
          (show 0 ≤ derivativeBudget g * c ^ 6 / (1 + |t|) ^ 5 by positivity)
        convert hh using 1 <;>
          simp only [dilationFifthDecayConstant, div_eq_mul_inv, inv_pow] <;> ring

set_option maxHeartbeats 1200000 in
theorem oppositeSignTransform_dilate_fifth_bound {Y l : ℝ} (g : LogTest Y) (hl : 0 < l)
    (hlower : ∀ u ∈ tsupport g.profile, l ≤ Real.exp u) (s t : ℝ) :
    ‖oppositeSignTransform (dilateDITest g.physical s) (t : ℂ)‖ ≤
      dilationFifthDecayConstant g l * inverseWatsonRoot s ^ 6 / (1 + |t|) ^ 5 := by
  rw [oppositeSignTransform_dilate_eq_log, norm_smul, Real.norm_eq_abs,
    abs_of_pos (one_div_pos.mpr (inverseWatsonRoot_pos s))]
  have hi : 1 / inverseWatsonRoot s ≤ 1 :=
    (div_le_one (inverseWatsonRoot_pos s)).mpr (inverseWatsonRoot_ge_one s)
  exact (mul_le_mul_of_nonneg_left
    (oppositeLogIntegral_translated_fifth_bound g (inverseWatsonRoot_ge_one s) hl hlower)
    (one_div_pos.mpr (inverseWatsonRoot_pos s)).le).trans (by
      have hbound : 0 ≤ dilationFifthDecayConstant g l * inverseWatsonRoot s ^ 6 / (1 + |t|) ^ 5 :=
        by exact div_nonneg (mul_nonneg (dilationFifthDecayConstant_nonneg g hl)
          (pow_nonneg (inverseWatsonRoot_pos s).le 6)) (by positivity)
      simpa only [one_mul] using mul_le_mul_of_nonneg_right hi hbound)

end

end Erdos287.KuznetsovRadial
end

-- Source: Erdos287/DoubleHeight/WatsonSpectral.lean (github.com/Galuisss/erdos-287-lean) ; modified
section
namespace Erdos287.DoubleHeight

noncomputable section

open MeasureTheory Set KuznetsovRadial
open scoped Topology ContDiff


variable {KSpace : Type*} [TopologicalSpace KSpace] [CompactSpace KSpace]

set_option maxHeartbeats 1200000 in
lemma watsonLog_arguments (u v : ℝ) :
    watsonLeftArgument (watsonLogP (u, v)) (watsonLogD (u, v)) = Real.exp u ∧
      watsonRightArgument (watsonLogP (u, v)) (watsonLogD (u, v)) = Real.exp v := by
  have hs : watsonLogP (u, v) ^ 2 + watsonLogD (u, v) ^ 2 =
      (Real.exp u + Real.exp v) ^ 2 := by
    rw [watsonLogP_sq]
    dsimp only [watsonLogD]
    ring
  rw [watsonLeftArgument, watsonRightArgument, hs,
    Real.sqrt_sq (by positivity : 0 ≤ Real.exp u + Real.exp v)]
  dsimp only [watsonLogD]
  constructor <;> ring

set_option maxHeartbeats 1200000 in
def cutoffWatsonPhysicalKernel (q : C(KSpace, ℝ)) (φ : ℝ → ℂ) (D : ℝ) (p : ℝ × ℝ) : C(KSpace, ℂ) :=
  (2 / (Real.pi ^ 2 * p.1) : ℝ) •
    ((φ p.1 * watsonCutoff (p.2 / D)) • complexifyProfile (inverseWatsonProductProfile q p.1 p.2))

set_option maxHeartbeats 1200000 in
lemma cutoffWatsonPhysicalKernel_log (q : C(KSpace, ℝ)) (φ : ℝ → ℂ) (D : ℝ) (p : ℝ × ℝ) :
    watsonLogJacobian p • cutoffWatsonPhysicalKernel q φ D (watsonLogP p, watsonLogD p) =
      cutoffWatsonLogKernel φ D !₂[p.1, p.2] • (logKProfile q p.1 * logKProfile q p.2) := by
  obtain ⟨ha, hb⟩ := watsonLog_arguments p.1 p.2
  have hprod : complexifyProfile (inverseWatsonProductProfile q (watsonLogP p) (watsonLogD p)) =
      logKProfile q p.1 * logKProfile q p.2 := by
    ext r
    simp only [inverseWatsonProductProfile, ha, hb, complexifyProfile_apply,
      ContinuousMap.mul_apply, logKProfile, Complex.ofReal_mul]
  rw [cutoffWatsonPhysicalKernel, hprod]
  simp only [cutoffWatsonLogKernel, PiLp.toLp_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
  have hP : watsonLogP p ≠ 0 := by unfold watsonLogP; positivity
  have hscalar : watsonLogJacobian p * (2 / (Real.pi ^ 2 * watsonLogP p)) =
      (Real.exp p.1 + Real.exp p.2) / Real.pi ^ 2 := by
    unfold watsonLogJacobian
    field_simp
  rw [smul_smul, hscalar]
  simp only [RCLike.real_smul_eq_coe_smul (K := ℂ), smul_smul]
  congr 1
  change (((Real.exp p.1 + Real.exp p.2) / Real.pi ^ 2 : ℝ) : ℂ) *
      (φ (watsonLogP p) * watsonCutoff (watsonLogD p / D)) = _
  exact (mul_assoc (((Real.exp p.1 + Real.exp p.2) / Real.pi ^ 2 : ℝ) : ℂ)
    (φ (watsonLogP p)) (watsonCutoff (watsonLogD p / D))).symm

set_option maxHeartbeats 1200000 in
lemma cutoffWatsonLogKernel_pair_compact {φ : ℝ → ℂ} {l U D : ℝ} (hl : 0 < l) (hD : 0 < D)
    (hcut : ∀ P, φ P ≠ 0 → l ≤ P ∧ P ≤ U) :
    HasCompactSupport (fun p : ℝ × ℝ => cutoffWatsonLogKernel φ D !₂[p.1, p.2]) := by
  apply HasCompactSupport.of_support_subset_isCompact (isCompact_Icc.prod isCompact_Icc)
  intro p hp
  obtain ⟨ha, hb, hc, hd⟩ := cutoffWatsonLogKernel_support hl hD hcut hp
  exact ⟨⟨ha, hb⟩, ⟨hc, hd⟩⟩

set_option maxHeartbeats 1200000 in
theorem doubleLogKProfile_cutoffWatson (q : C(KSpace, ℝ)) {φ : ℝ → ℂ} (hφ : ContDiff ℝ ∞ φ)
    {l U D : ℝ} (hl : 0 < l) (hD : 0 < D) (hcut : ∀ P, φ P ≠ 0 → l ≤ P ∧ P ≤ U) :
    doubleLogKProfile q (cutoffWatsonSchwartz hφ hl hD hcut) =
      (2 / Real.pi : ℝ) • cutoffDITestProfile q φ D := by
  let f : ℝ × ℝ → C(KSpace, ℂ) := fun p =>
    cutoffWatsonLogKernel φ D !₂[p.1, p.2] • (logKProfile q p.1 * logKProfile q p.2)
  have hc : Continuous f := by
    have hb := (cutoffWatsonLogKernel_contDiff hφ D).continuous.comp
      (by fun_prop : Continuous (fun p : ℝ × ℝ => (!₂[p.1, p.2] : Plane)))
    exact hb.smul (((logKProfile_continuous q).comp continuous_fst).mul
      ((logKProfile_continuous q).comp continuous_snd))
  have hcompact : HasCompactSupport f := (cutoffWatsonLogKernel_pair_compact hl hD hcut).smul_right
  have hi : Integrable f := hc.integrable_of_hasCompactSupport hcompact
  have he := integral_watson_log_coordinates (cutoffWatsonPhysicalKernel q φ D)
    (by simpa only [cutoffWatsonPhysicalKernel_log] using hc)
    (by simpa only [cutoffWatsonPhysicalKernel_log] using hi)
  change (∫ p : ℝ × ℝ, f p) = _
  rw [show (∫ p : ℝ × ℝ, f p) =
      ∫ P in Ioi (0 : ℝ), ∫ d : ℝ, cutoffWatsonPhysicalKernel q φ D (P, d) by
    simpa only [cutoffWatsonPhysicalKernel_log] using he]
  rw [cutoffDITestProfile, ← integral_smul, ← integral_smul]
  apply setIntegral_congr_fun measurableSet_Ioi
  intro P hP
  dsimp only
  rw [cutoffWatsonProductProfile, ← integral_smul, ← integral_smul, ← integral_smul, ← integral_smul]
  apply integral_congr_ae
  apply Filter.Eventually.of_forall
  intro d
  dsimp only [cutoffWatsonPhysicalKernel, klHeightDensity]
  simp only [RCLike.real_smul_eq_coe_smul (K := ℂ), smul_smul]
  congr 1
  push_cast
  field_simp [Real.pi_ne_zero, (show P ≠ 0 from ne_of_gt hP),
    Complex.ofReal_ne_zero.mpr (show P ≠ 0 from ne_of_gt hP)]
  <;> simp [mul_assoc, mul_comm, mul_left_comm]
  left
  rw [← mul_assoc, mul_inv_cancel₀ (Complex.ofReal_ne_zero.mpr (show P ≠ 0 from ne_of_gt hP)), one_mul]

end
end Erdos287.DoubleHeight
end

-- Source: Erdos287/DoubleHeight/WatsonGeometryKernel.lean (github.com/Galuisss/erdos-287-lean) ; modified
section
namespace Erdos287.DoubleHeight

noncomputable section

open MeasureTheory Set KuznetsovRadial
open scoped Topology ContDiff


set_option maxHeartbeats 1600000 in
lemma watsonLogP_log {a b P : ℝ} (ha : 0 < a) (hb : 0 < b) (hP : 0 < P)
    (hs : P ^ 2 = 4 * a * b) : watsonLogP (Real.log a, Real.log b) = P := by
  have hh := watsonLogP_sq (Real.log a) (Real.log b)
  rw [Real.exp_log ha, Real.exp_log hb] at hh
  have hp : 0 < watsonLogP (Real.log a, Real.log b) := by unfold watsonLogP; positivity
  nlinarith

set_option maxHeartbeats 1600000 in
lemma cutoffWatsonLogKernel_physical (φ : ℝ → ℂ) (D : ℝ) {a b P : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hP : 0 < P) (hs : P ^ 2 = 4 * a * b) :
    cutoffWatsonLogKernel φ D !₂[Real.log a, Real.log b] =
      (((a + b) / Real.pi ^ 2 : ℝ) : ℂ) * φ P * watsonCutoff ((a - b) / D) := by
  simp only [cutoffWatsonLogKernel, PiLp.toLp_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    watsonLogP_log ha hb hP hs, watsonLogD, Real.exp_log ha, Real.exp_log hb]

set_option maxHeartbeats 1600000 in
def geometricWatsonP (x s : ℝ) : ℝ := x / Real.sqrt (1 + s ^ 2)
set_option maxHeartbeats 1600000 in
def geometricWatsonC (x s : ℝ) : ℝ := (geometricWatsonP x s / (4 * Real.pi)) ^ 2

set_option maxHeartbeats 1600000 in
lemma geometricWatsonP_pos {x : ℝ} (hx : 0 < x) (s : ℝ) : 0 < geometricWatsonP x s :=
  div_pos hx (Real.sqrt_pos.mpr (by positivity))

set_option maxHeartbeats 1600000 in
lemma geometricWatsonC_pos {x : ℝ} (hx : 0 < x) (s : ℝ) : 0 < geometricWatsonC x s :=
  sq_pos_of_pos (div_pos (geometricWatsonP_pos hx s) (by positivity))

set_option maxHeartbeats 1600000 in
lemma geometricWatsonC_eq (x s : ℝ) :
    geometricWatsonC x s = (x / (4 * Real.pi)) ^ 2 / (1 + s ^ 2) := by
  have hs : Real.sqrt (1 + s ^ 2) ^ 2 = 1 + s ^ 2 := Real.sq_sqrt (by positivity)
  unfold geometricWatsonC geometricWatsonP
  field_simp
  nlinarith

set_option maxHeartbeats 1600000 in
theorem doubleGeometricKernel_cutoffWatson {φ : ℝ → ℂ} (hφ : ContDiff ℝ ∞ φ)
    {l U D x r : ℝ} (hl : 0 < l) (hD : 0 < D)
    (hcut : ∀ P, φ P ≠ 0 → l ≤ P ∧ P ≤ U) (hx : 0 < x) (hr : 0 < r) (s : ℝ) :
    doubleGeometricKernel (cutoffWatsonSchwartz hφ hl hD hcut) 1 (-1) x (r, s) =
      (1 / (Real.pi ^ 2 * Real.sqrt (1 + s ^ 2)) : ℝ) •
        ((2 * Real.pi * (1 + geometricWatsonC x s / r ^ 2) : ℝ) •
          (φ (geometricWatsonP x s) *
            watsonCutoff ((2 * Real.pi * rationalDifference (geometricWatsonC x s) r) / D) *
            Complex.exp (Complex.I * (s : ℂ) * ((2 * Real.pi * rationalDifference (geometricWatsonC x s) r : ℝ) : ℂ)))) := by
  let P := geometricWatsonP x s
  let c := geometricWatsonC x s
  have hP : 0 < P := geometricWatsonP_pos hx s
  have hc : 0 < c := geometricWatsonC_pos hx s
  have ha : 0 < 2 * Real.pi * r := by positivity
  have hb : 0 < 2 * Real.pi * (c / r) := by positivity
  have hz : (x / (4 * Real.pi)) ^ 2 / (r * (1 + s ^ 2)) = c / r := by
    dsimp only [c]
    rw [geometricWatsonC_eq]
    field_simp
  have hs : P ^ 2 = 4 * (2 * Real.pi * r) * (2 * Real.pi * (c / r)) := by
    dsimp only [c, geometricWatsonC]
    dsimp only [P]
    field_simp
    <;> ring
  have hd : 2 * Real.pi * r - 2 * Real.pi * (c / r) = 2 * Real.pi * rationalDifference c r := by
    unfold rationalDifference
    ring
  rw [doubleGeometricKernel, if_pos hr, cutoffWatsonSchwartz_apply, hz,
    cutoffWatsonLogKernel_physical φ D ha hb hP hs, hd]
  have hphase : (2 * Real.pi * Complex.I) * (((s * (1 * r + -1 * (c / r)) : ℝ) : ℂ)) =
      Complex.I * (s : ℂ) * ((2 * Real.pi * rationalDifference c r : ℝ) : ℂ) := by
    unfold rationalDifference
    push_cast
    ring
  rw [hphase]
  have hscalar : 1 / (r * Real.sqrt (1 + s ^ 2)) *
      ((2 * Real.pi * r + 2 * Real.pi * (c / r)) / Real.pi ^ 2) =
      1 / (Real.pi ^ 2 * Real.sqrt (1 + s ^ 2)) * (2 * Real.pi * (1 + c / r ^ 2)) := by
    field_simp
    <;> ring
  simp only [Complex.real_smul, smul_eq_mul]
  simp only [← mul_assoc]
  rw [← Complex.ofReal_mul, hscalar, Complex.ofReal_mul]

end
end Erdos287.DoubleHeight
end

-- Source: Erdos287/DoubleHeight/WatsonGeometry.lean (github.com/Galuisss/erdos-287-lean) ; modified
section
namespace Erdos287.DoubleHeight

noncomputable section

open MeasureTheory Set Filter KuznetsovRadial
open scoped Topology ContDiff


set_option maxHeartbeats 1600000 in
theorem integral_watsonCutoff_phase {D : ℝ} (hD : 0 < D) (s : ℝ) :
    (∫ d : ℝ, watsonCutoff (d / D) * Complex.exp (Complex.I * (s : ℂ) * (d : ℂ))) =
      (2 * Real.pi * D : ℝ) • watsonCutoffDensity (-D * s) := by
  let f : ℝ → ℂ := fun d => watsonCutoff (d / D) * Complex.exp (Complex.I * (s : ℂ) * (d : ℂ))
  have hc := congrArg (fun z : ℂ => (D : ℝ) • z) (Measure.integral_comp_mul_left f D)
  rw [abs_of_pos (inv_pos.mpr hD), smul_smul, mul_inv_cancel₀ hD.ne', one_smul] at hc
  rw [watsonCutoffDensity, angularFourierDensity_eq_integral, smul_smul]
  have hs : (2 * Real.pi * D) * (1 / (2 * Real.pi)) = D := by field_simp
  rw [hs, ← hc]
  refine congrArg (HSMul.hSMul _) ?_
  apply integral_congr_ae
  apply Eventually.of_forall
  intro d
  dsimp only [f]
  rw [mul_div_cancel_left₀ d hD.ne']
  congr 2
  push_cast
  ring

set_option maxHeartbeats 1600000 in
theorem integral_doubleGeometricKernel_cutoffWatson {φ : ℝ → ℂ} (hφ : ContDiff ℝ ∞ φ)
    {l U D x : ℝ} (hl : 0 < l) (hD : 0 < D)
    (hcut : ∀ P, φ P ≠ 0 → l ≤ P ∧ P ≤ U) (hx : 0 < x) (s : ℝ) :
    (∫ r in Ioi (0 : ℝ), doubleGeometricKernel (cutoffWatsonSchwartz hφ hl hD hcut) 1 (-1) x (r, s)) =
      (2 * D / Real.pi : ℝ) •
        (watsonCutoffDensity (-D * s) * dilateDITest φ s x) := by
  calc
    _ = ∫ r in Ioi (0 : ℝ), (1 / (Real.pi ^ 2 * Real.sqrt (1 + s ^ 2)) : ℝ) •
        ((2 * Real.pi * (1 + geometricWatsonC x s / r ^ 2) : ℝ) •
          (φ (geometricWatsonP x s) *
            watsonCutoff ((2 * Real.pi * rationalDifference (geometricWatsonC x s) r) / D) *
            Complex.exp (Complex.I * (s : ℂ) * ((2 * Real.pi * rationalDifference (geometricWatsonC x s) r : ℝ) : ℂ)))) := by
      apply setIntegral_congr_fun measurableSet_Ioi
      intro r hr
      exact doubleGeometricKernel_cutoffWatson hφ hl hD hcut hx hr s
    _ = (1 / (Real.pi ^ 2 * Real.sqrt (1 + s ^ 2)) : ℝ) • ∫ d : ℝ,
        φ (geometricWatsonP x s) * watsonCutoff (d / D) * Complex.exp (Complex.I * (s : ℂ) * (d : ℂ)) := by
      rw [integral_smul, integral_scaled_rationalDifference
        (fun d => φ (geometricWatsonP x s) * watsonCutoff (d / D) * Complex.exp (Complex.I * (s : ℂ) * (d : ℂ)))
        (geometricWatsonC_pos hx s) (by positivity : 0 < 2 * Real.pi)]
    _ = _ := by
      simp_rw [mul_assoc (φ (geometricWatsonP x s))]
      rw [integral_const_mul, integral_watsonCutoff_phase hD s]
      dsimp only [dilateDITest, inverseWatsonRoot, geometricWatsonP]
      simp only [Complex.real_smul]
      have hs : 1 / (Real.pi ^ 2 * Real.sqrt (1 + s ^ 2)) * (2 * Real.pi * D) =
          (2 * D / Real.pi) * (1 / Real.sqrt (1 + s ^ 2)) := by field_simp
      calc
        _ = ((1 / (Real.pi ^ 2 * Real.sqrt (1 + s ^ 2)) * (2 * Real.pi * D) : ℝ) : ℂ) *
            (watsonCutoffDensity (-D * s) * φ (x / Real.sqrt (1 + s ^ 2))) := by push_cast; ac_rfl
        _ = _ := by rw [hs]; push_cast; ac_rfl

set_option maxHeartbeats 1600000 in
theorem doubleGeometricProfile_cutoffWatson {φ : ℝ → ℂ} (hφ : ContDiff ℝ ∞ φ)
    {l U D x : ℝ} (hl : 0 < l) (hD : 0 < D)
    (hcut : ∀ P, φ P ≠ 0 → l ≤ P ∧ P ≤ U) (hx : 0 < x) :
    doubleGeometricProfile (cutoffWatsonSchwartz hφ hl hD hcut) 1 (-1) x =
      (2 / Real.pi : ℝ) • cutoffPhysicalAverage φ D x := by
  let A := Real.log (l ^ 2 / (4 * (U + 2 * D + 1)))
  let C := Real.log (U + 2 * D + 1)
  let χ := logWindow A C
  have hc : Continuous χ := (logWindow_contDiff A C).continuous
  have hs : ∀ r, χ r ≠ 0 → -(logWindowRadius A C + 1) ≤ r ∧ r ≤ logWindowRadius A C + 1 :=
    fun _ hr => logWindow_support hr
  have hχone : ∀ u v, (cutoffWatsonSchwartz hφ hl hD hcut) !₂[u, v] ≠ 0 → χ u = 1 := by
    intro u v huv
    obtain ⟨ha, hb, _, _⟩ := cutoffWatsonLogKernel_support hl hD hcut huv
    exact logWindow_eq_one ha hb
  have hψone : ∀ u v, (cutoffWatsonSchwartz hφ hl hD hcut) !₂[u, v] ≠ 0 → χ v = 1 := by
    intro u v huv
    obtain ⟨_, _, ha, hb⟩ := cutoffWatsonLogKernel_support hl hD hcut huv
    exact logWindow_eq_one ha hb
  rw [doubleGeometricProfile_eq_swapped_positive _ hc hc hs hs hχone hψone _ _ hx]
  simp_rw [integral_doubleGeometricKernel_cutoffWatson hφ hl hD hcut hx]
  rw [integral_smul]
  have he : (∫ s : ℝ, watsonCutoffDensity (-D * s) * dilateDITest φ s x) =
      D⁻¹ • cutoffPhysicalAverage φ D x := by
    have hi := Measure.integral_comp_mul_left
      (fun s : ℝ => watsonCutoffDensity (-s) * dilateDITest φ (s / D) x) D
    rw [abs_of_pos (inv_pos.mpr hD)] at hi
    convert hi using 1
    apply integral_congr_ae
    apply Eventually.of_forall
    intro s
    dsimp only
    rw [mul_div_cancel_left₀ s hD.ne']
    congr 2
    ring
    rfl
  rw [he, smul_smul]
  congr 1
  field_simp

end
end Erdos287.DoubleHeight
end

-- Source: Erdos287/DoubleHeight/WatsonModuli.lean (github.com/Galuisss/erdos-287-lean) ; modified
section
namespace Erdos287.DoubleHeight

noncomputable section

open MeasureTheory Set KuznetsovRadial MaassPoincare
open scoped Topology


set_option maxHeartbeats 1600000 in
def physicalHeight (n : ℤ) (l : ℝ) : ℝ := l / (4 * Real.pi * (n.natAbs : ℝ))

set_option maxHeartbeats 1600000 in
lemma physicalHeight_pos {n : ℤ} (hn : n ≠ 0) {l : ℝ} (hl : 0 < l) : 0 < physicalHeight n l := by
  have hn0 : (0 : ℝ) < n.natAbs := by exact_mod_cast Int.natAbs_pos.mpr hn
  exact div_pos hl (by positivity)

set_option maxHeartbeats 1600000 in
def mixedPhysicalArgument {u v : ℕ} (n m : ℤ) (q : MixedModulus u v) : ℝ :=
  4 * Real.pi * Real.sqrt ((n.natAbs : ℝ) * (m.natAbs : ℝ)) / mixedRealModulus q

set_option maxHeartbeats 1600000 in
lemma mixedPhysicalArgument_pos {u v : ℕ} (hu : 0 < u) {n m : ℤ} (hn : n ≠ 0) (hm : m ≠ 0)
    (q : MixedModulus u v) : 0 < mixedPhysicalArgument n m q := by
  have hn0 : (0 : ℝ) < n.natAbs := by exact_mod_cast Int.natAbs_pos.mpr hn
  have hm0 : (0 : ℝ) < m.natAbs := by exact_mod_cast Int.natAbs_pos.mpr hm
  exact div_pos (mul_pos (by positivity) (Real.sqrt_pos.mpr (mul_pos hn0 hm0)))
    (lt_of_lt_of_le zero_lt_one (mixedRealModulus_one_le hu q))

set_option maxHeartbeats 1600000 in
def mixedPhysicalModuli {u v : ℕ} (hu : 0 < u) (hv : 0 < v) {n m : ℤ} (hn : n ≠ 0) (hm : m ≠ 0)
    {l : ℝ} (hl : 0 < l) : Finset (MixedModulus u v) :=
  mixedActiveModuliFinset hu hv (physicalHeight_pos hn hl) (physicalHeight_pos hm hl)

set_option maxHeartbeats 1600000 in
lemma mem_mixedPhysicalModuli_iff {u v : ℕ} (hu : 0 < u) (hv : 0 < v) {n m : ℤ}
    (hn : n ≠ 0) (hm : m ≠ 0) {l : ℝ} (hl : 0 < l) (q : MixedModulus u v) :
    q ∈ mixedPhysicalModuli hu hv hn hm hl ↔ l ≤ mixedPhysicalArgument n m q := by
  have hn0 : (0 : ℝ) < n.natAbs := by exact_mod_cast Int.natAbs_pos.mpr hn
  have hm0 : (0 : ℝ) < m.natAbs := by exact_mod_cast Int.natAbs_pos.mpr hm
  have hR : mixedRealModulus q ≠ 0 := mixedRealModulus_ne_zero hu q
  have ht : 0 < mixedPhysicalArgument n m q := mixedPhysicalArgument_pos hu hn hm q
  have hs := Real.sq_sqrt (mul_pos hn0 hm0).le
  have he : (physicalHeight n l * physicalHeight m l * mixedRealModulus q ^ 2) *
      mixedPhysicalArgument n m q ^ 2 = l ^ 2 := by
    unfold physicalHeight mixedPhysicalArgument
    field_simp
    nlinarith
  simp only [mixedPhysicalModuli, mixedActiveModuliFinset, Set.Finite.mem_toFinset,
    mixedActiveModuli, Set.mem_setOf_eq]
  rw [← (mul_le_mul_iff_left₀ (sq_pos_of_pos ht)), he, one_mul, sq_le_sq₀ hl.le ht.le]

set_option maxHeartbeats 1600000 in
lemma cutoffPhysicalAverage_zero_of_small {φ : ℝ → ℂ} {l U : ℝ} (hl : 0 < l)
    (hcut : ∀ P, φ P ≠ 0 → l ≤ P ∧ P ≤ U) (D : ℝ) {x : ℝ} (hx : x < l) :
    cutoffPhysicalAverage φ D x = 0 := by
  have hz (s : ℝ) : dilateDITest φ (s / D) x = 0 := by
    by_contra hh
    have hs := (dilateDITest_support hcut (s / D) x hh).1
    have hle : l ≤ l * inverseWatsonRoot (s / D) :=
      le_mul_of_one_le_right hl.le (inverseWatsonRoot_ge_one _)
    linarith
  simp only [cutoffPhysicalAverage, hz, mul_zero, integral_zero]

set_option maxHeartbeats 1600000 in
lemma mixedPhysicalModuli_subset_tensor {u v : ℕ} (hu : 0 < u) (hv : 0 < v) {n m : ℤ}
    (hn : n ≠ 0) (hm : m ≠ 0) {l A : ℝ} (hl : 0 < l) (hA : Real.exp A ≤ l / 2) :
    mixedPhysicalModuli hu hv hn hm hl ⊆
      mixedActiveModuliFinset hu hv (tensorHeight_pos n hn A) (tensorHeight_pos m hm A) := by
  intro q hq
  simp only [mixedActiveModuliFinset, Set.Finite.mem_toFinset, mixedActiveModuli, Set.mem_setOf_eq]
  have hq' : physicalHeight n l * physicalHeight m l * mixedRealModulus q ^ 2 ≤ 1 := by
    simpa only [mixedPhysicalModuli, mixedActiveModuliFinset, Set.Finite.mem_toFinset,
      mixedActiveModuli, Set.mem_setOf_eq] using hq
  have hn0 : (0 : ℝ) < n.natAbs := by exact_mod_cast Int.natAbs_pos.mpr hn
  have hm0 : (0 : ℝ) < m.natAbs := by exact_mod_cast Int.natAbs_pos.mpr hm
  have hbn : tensorHeight n A ≤ physicalHeight n l := by
    calc
      _ ≤ ((l / 2) / (2 * Real.pi)) / (n.natAbs : ℝ) :=
        div_le_div_of_nonneg_right (div_le_div_of_nonneg_right hA (by positivity)) hn0.le
      _ = _ := by unfold physicalHeight; field_simp; norm_num
  have hbm : tensorHeight m A ≤ physicalHeight m l := by
    calc
      _ ≤ ((l / 2) / (2 * Real.pi)) / (m.natAbs : ℝ) :=
        div_le_div_of_nonneg_right (div_le_div_of_nonneg_right hA (by positivity)) hm0.le
      _ = _ := by unfold physicalHeight; field_simp; norm_num
  exact (mul_le_mul_of_nonneg_right
    (mul_le_mul hbn hbm (tensorHeight_pos m hm A).le (physicalHeight_pos hn hl).le)
    (sq_nonneg _)).trans hq'

end
end Erdos287.DoubleHeight
end

-- Source: Erdos287/KuznetsovRadial/OrdinaryModuli.lean (github.com/Galuisss/erdos-287-lean) ; modified
section
namespace Erdos287.KuznetsovRadial

noncomputable section

open MeasureTheory Set MaassPoincare DoubleHeight
open scoped Topology


set_option maxHeartbeats 1600000 in
def ordinaryPhysicalArgument {N : ℕ} (n m : ℤ) (q : Modulus N) : ℝ :=
  4 * Real.pi * Real.sqrt ((n.natAbs : ℝ) * (m.natAbs : ℝ)) / q.val

set_option maxHeartbeats 1600000 in
lemma ordinaryPhysicalArgument_pos {N : ℕ} {n m : ℤ} (hn : n ≠ 0) (hm : m ≠ 0)
    (q : Modulus N) : 0 < ordinaryPhysicalArgument n m q := by
  have hn0 : (0 : ℝ) < n.natAbs := by exact_mod_cast Int.natAbs_pos.mpr hn
  have hm0 : (0 : ℝ) < m.natAbs := by exact_mod_cast Int.natAbs_pos.mpr hm
  exact div_pos (mul_pos (by positivity) (Real.sqrt_pos.mpr (mul_pos hn0 hm0)))
    (by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne q.val))

set_option maxHeartbeats 1600000 in
def ordinaryPhysicalModuli (N : ℕ) {n m : ℤ} (hn : n ≠ 0) (hm : m ≠ 0)
    {l : ℝ} (hl : 0 < l) : Finset (Modulus N) :=
  activeModuliFinset N (physicalHeight_pos hn hl) (physicalHeight_pos hm hl)

set_option maxHeartbeats 1600000 in
lemma mem_ordinaryPhysicalModuli_iff {N : ℕ} {n m : ℤ} (hn : n ≠ 0) (hm : m ≠ 0)
    {l : ℝ} (hl : 0 < l) (q : Modulus N) :
    q ∈ ordinaryPhysicalModuli N hn hm hl ↔ l ≤ ordinaryPhysicalArgument n m q := by
  have hn0 : (0 : ℝ) < n.natAbs := by exact_mod_cast Int.natAbs_pos.mpr hn
  have hm0 : (0 : ℝ) < m.natAbs := by exact_mod_cast Int.natAbs_pos.mpr hm
  have hq : (q.val : ℝ) ≠ 0 := by exact_mod_cast NeZero.ne q.val
  have ht := ordinaryPhysicalArgument_pos hn hm q
  have hs := Real.sq_sqrt (mul_pos hn0 hm0).le
  have he : (physicalHeight n l * physicalHeight m l * (q.val : ℝ) ^ 2) *
      ordinaryPhysicalArgument n m q ^ 2 = l ^ 2 := by
    unfold physicalHeight ordinaryPhysicalArgument
    field_simp
    nlinarith
  simp only [ordinaryPhysicalModuli, activeModuliFinset, Set.Finite.mem_toFinset, activeModuli, Set.mem_setOf_eq]
  rw [← (mul_le_mul_iff_left₀ (sq_pos_of_pos ht)), he, one_mul, sq_le_sq₀ hl.le ht.le]

set_option maxHeartbeats 1600000 in
lemma ordinaryPhysicalModuli_subset_tensor {N : ℕ} {n m : ℤ} (hn : n ≠ 0) (hm : m ≠ 0)
    {l A : ℝ} (hl : 0 < l) (hA : Real.exp A ≤ l / 2) :
    ordinaryPhysicalModuli N hn hm hl ⊆
      activeModuliFinset N (tensorHeight_pos n hn A) (tensorHeight_pos m hm A) := by
  intro q hq
  simp only [activeModuliFinset, Set.Finite.mem_toFinset, activeModuli, Set.mem_setOf_eq]
  have hq' : physicalHeight n l * physicalHeight m l * (q.val : ℝ) ^ 2 ≤ 1 := by
    simpa only [ordinaryPhysicalModuli, activeModuliFinset, Set.Finite.mem_toFinset,
      activeModuli, Set.mem_setOf_eq] using hq
  have hn0 : (0 : ℝ) < n.natAbs := by exact_mod_cast Int.natAbs_pos.mpr hn
  have hm0 : (0 : ℝ) < m.natAbs := by exact_mod_cast Int.natAbs_pos.mpr hm
  have hbn : tensorHeight n A ≤ physicalHeight n l := by
    calc
      _ ≤ ((l / 2) / (2 * Real.pi)) / (n.natAbs : ℝ) :=
        div_le_div_of_nonneg_right (div_le_div_of_nonneg_right hA (by positivity)) hn0.le
      _ = _ := by unfold physicalHeight; field_simp; norm_num
  have hbm : tensorHeight m A ≤ physicalHeight m l := by
    calc
      _ ≤ ((l / 2) / (2 * Real.pi)) / (m.natAbs : ℝ) :=
        div_le_div_of_nonneg_right (div_le_div_of_nonneg_right hA (by positivity)) hm0.le
      _ = _ := by unfold physicalHeight; field_simp; norm_num
  exact (mul_le_mul_of_nonneg_right
    (mul_le_mul hbn hbm (tensorHeight_pos m hm A).le (physicalHeight_pos hn hl).le)
    (sq_nonneg _)).trans hq'

end

end Erdos287.KuznetsovRadial
end

-- Source: Erdos287/KuznetsovRadial/WeightedKDecay.lean (github.com/Galuisss/erdos-287-lean) ; modified
section
namespace Erdos287.KuznetsovRadial

noncomputable section

open MeasureTheory Set Filter BesselTransform
open scoped Topology ContDiff


set_option maxHeartbeats 1300000 in
def weightedKTestMass (f : ℝ → ℂ) : ℝ := ∫ u : ℝ, Real.exp (-u / 2) * ‖f u‖

set_option maxHeartbeats 1300000 in
lemma weightedKTestMass_nonneg (f : ℝ → ℂ) : 0 ≤ weightedKTestMass f :=
  integral_nonneg (fun _ => mul_nonneg (Real.exp_pos _).le (norm_nonneg _))

set_option maxHeartbeats 1300000 in
lemma integrable_weightedKTest {f : ℝ → ℂ} (hf : Continuous f) (hc : HasCompactSupport f) :
    Integrable (fun u : ℝ => Real.exp (-u / 2) * ‖f u‖) := by
  have hcont : Continuous (fun u : ℝ => Real.exp (-u / 2) * ‖f u‖) := by fun_prop
  exact hcont.integrable_of_hasCompactSupport hc.norm.mul_left

set_option maxHeartbeats 1300000 in
lemma oppositeLogIntegral_weighted_bound (f : ℝ → ℂ)
    (hf : Integrable (fun u : ℝ => Real.exp (-u / 2) * ‖f u‖)) (t : ℝ) :
    ‖oppositeLogIntegral f t‖ ≤
      32 * Real.exp Real.pi * Real.sqrt (1 + |t|) * weightedKTestMass f := by
  let C : ℝ := 32 * Real.exp Real.pi * Real.sqrt (1 + |t|)
  calc
    _ ≤ ∫ u : ℝ, C * (Real.exp (-u / 2) * ‖f u‖) := by
      apply norm_integral_le_of_norm_le (hf.const_mul C)
      apply Eventually.of_forall
      intro u
      rw [norm_mul]
      calc
        _ ≤ (C / Real.sqrt (Real.exp u)) * ‖f u‖ :=
          mul_le_mul_of_nonneg_right (norm_oppositeSignKernel_global_argument (Real.exp_pos u) t) (norm_nonneg _)
        _ = _ := by
          rw [← Real.exp_half, show -u / 2 = -(u / 2) by ring, Real.exp_neg]
          ring
    _ = _ := integral_const_mul _ _

set_option maxHeartbeats 1300000 in
theorem oppositeLogIntegral_weighted_decay {f : ℝ → ℂ} (hf : ContDiff ℝ ∞ f)
    (hc : HasCompactSupport f) (t : ℝ) :
    ‖oppositeLogIntegral f t‖ ≤
      (1024 * Real.exp Real.pi * (weightedKTestMass f +
        weightedKTestMass (kTestOperator (kTestOperator (kTestOperator f))))) / (1 + |t|) ^ 4 := by
  let F := kTestOperator (kTestOperator (kTestOperator f))
  have hFs := kTestOperator_smooth (kTestOperator_smooth (kTestOperator_smooth hf))
  have hFc := kTestOperator_compact (kTestOperator_compact (kTestOperator_compact hc))
  have hB0 := weightedKTestMass_nonneg f
  have hB6 := weightedKTestMass_nonneg F
  have hC : 0 ≤ 1024 * Real.exp Real.pi * (weightedKTestMass f + weightedKTestMass F) := by positivity
  rcases le_total |t| 1 with ht | ht
  · have hs : Real.sqrt (1 + |t|) ≤ 2 := by
      apply (Real.sqrt_le_iff).mpr
      exact ⟨by norm_num, by linarith⟩
    have hb := oppositeLogIntegral_weighted_bound f (integrable_weightedKTest hf.continuous hc) t
    have hb' : ‖oppositeLogIntegral f t‖ ≤ 64 * Real.exp Real.pi * weightedKTestMass f := by
      apply hb.trans
      have hh := mul_le_mul_of_nonneg_left hs
        (show 0 ≤ 32 * Real.exp Real.pi * weightedKTestMass f by positivity)
      convert hh using 1 <;> ring
    have hden : (1 + |t|) ^ 4 ≤ (16 : ℝ) := by
      calc
        _ ≤ (2 : ℝ) ^ 4 := pow_le_pow_left₀ (by positivity) (by linarith) 4
        _ = _ := by norm_num
    apply (le_div_iff₀ (by positivity : 0 < (1 + |t|) ^ 4)).mpr
    have hh := mul_le_mul hb' hden (by positivity) (by positivity)
    dsimp only [F] at *
    nlinarith [mul_nonneg (Real.exp_pos Real.pi).le hB6]
  · have hs0 : Real.sqrt (1 + |t|) ≤ 1 + |t| :=
      (Real.sqrt_le_iff).mpr ⟨by positivity, by nlinarith [abs_nonneg t]⟩
    have hs : Real.sqrt (1 + |t|) ≤ 2 * |t| ^ 2 :=
      hs0.trans (by nlinarith [sq_nonneg (|t| - 1)])
    have hb := oppositeLogIntegral_weighted_bound F (integrable_weightedKTest hFs.continuous hFc) t
    have hb' : ‖oppositeLogIntegral F t‖ ≤
        64 * Real.exp Real.pi * |t| ^ 2 * weightedKTestMass F := by
      apply hb.trans
      have hh := mul_le_mul_of_nonneg_left hs
        (show 0 ≤ 32 * Real.exp Real.pi * weightedKTestMass F by positivity)
      convert hh using 1 <;> ring
    have ht0 : t ≠ 0 := by intro hh; subst t; norm_num at ht
    rw [oppositeLogIntegral_six_parts hf hc ht0, norm_mul, norm_pow, norm_inv,
      Complex.norm_real, Real.norm_eq_abs, abs_mul]
    norm_num only [abs_of_pos (show (0 : ℝ) < 2 by norm_num)]
    calc
      _ ≤ (2 * |t|)⁻¹ ^ 6 * (64 * Real.exp Real.pi * |t| ^ 2 * weightedKTestMass F) :=
        mul_le_mul_of_nonneg_left hb' (by positivity)
      _ = ((2 * |t|)⁻¹ ^ 6 * |t| ^ 2) * (64 * Real.exp Real.pi * weightedKTestMass F) := by ring
      _ ≤ ((1 / 4 : ℝ) * (1 + |t|)⁻¹ ^ 4) * (64 * Real.exp Real.pi * weightedKTestMass F) :=
        mul_le_mul_of_nonneg_right (six_derivative_frequency_loss ht) (by positivity)
      _ ≤ _ := by
        have hbmass : 16 * Real.exp Real.pi * weightedKTestMass F ≤
            1024 * Real.exp Real.pi * (weightedKTestMass f + weightedKTestMass F) := by
          nlinarith [Real.exp_pos Real.pi, mul_nonneg (Real.exp_pos Real.pi).le hB0,
            mul_nonneg (Real.exp_pos Real.pi).le hB6]
        have hh := div_le_div_of_nonneg_right hbmass (by positivity : 0 ≤ (1 + |t|) ^ 4)
        convert hh using 1 <;> simp only [div_eq_mul_inv, inv_pow] <;> ring

end
end Erdos287.KuznetsovRadial
end

