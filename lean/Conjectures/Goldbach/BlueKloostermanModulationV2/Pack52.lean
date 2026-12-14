import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Analysis.SpecialFunctions.Integrability.Basic
import Conjectures.Goldbach.BlueKloostermanModulationV2.Pack04
import Conjectures.Goldbach.BlueKloostermanModulationV2.Pack07
import Conjectures.Goldbach.BlueKloostermanModulationV2.Pack09
import Conjectures.Goldbach.BlueKloostermanModulationV2.Pack20
import Conjectures.Goldbach.BlueKloostermanModulationV2.Pack30
import Conjectures.Goldbach.BlueKloostermanModulationV2.Pack35
import Conjectures.Goldbach.BlueKloostermanModulationV2.Pack38
import Conjectures.Goldbach.BlueKloostermanModulationV2.Pack39
import Conjectures.Goldbach.BlueKloostermanModulationV2.Pack40
import Conjectures.Goldbach.BlueKloostermanModulationV2.Pack41
import Conjectures.Goldbach.BlueKloostermanModulationV2.Pack42
import Conjectures.Goldbach.BlueKloostermanModulationV2.Pack45
import Conjectures.Goldbach.BlueKloostermanModulationV2.Pack46
import Conjectures.Goldbach.BlueKloostermanModulationV2.Pack51

/-
Machine-merged proof bundle for task L-goldbach-blue-kloosterman-modulation-v2 (file 52 of 64).
Contains source files adapted from the repository github.com/Galuisss/erdos-287-lean at commit 5c8d4de04cfcc78f4fe458a526186930c3f3a6ef,
licensed under the Apache License, Version 2.0. Modified: merged into one file, comments removed,
unused declarations removed, proofs repaired for toolchain v4.36.0, module-system markers removed.
The licence text is the file LICENSE at the root of this repository.
-/

-- Source: Erdos287/KuznetsovRadial/SameSignKGCutoffDecomposition.lean (github.com/Galuisss/erdos-287-lean) ; modified
section
namespace Erdos287.KuznetsovRadial

noncomputable section

open MeasureTheory Set Filter DoubleHeight
open scoped Topology ContDiff


set_option maxHeartbeats 900000 in
def cosinePhysicalAverage (φ : ℝ → ℂ) (D x : ℝ) : ℂ :=
  ∫ z : ℝ, watsonCosineDensity z * dilateDITest φ (z / D) x

set_option maxHeartbeats 900000 in
lemma integrable_cosinePhysicalAverage {φ : ℝ → ℂ} (hφ : Continuous φ) {C : ℝ}
    (hbound : ∀ x, ‖φ x‖ ≤ C) (D x : ℝ) :
    Integrable (fun z : ℝ => watsonCosineDensity z * dilateDITest φ (z / D) x) := by
  have hi := integrable_watsonCosineDensity
  have hm := hi.aestronglyMeasurable.mul
    (((continuous_dilateDITest_parameter hφ x).comp (continuous_id.div_const D)).aestronglyMeasurable)
  apply (hi.norm.mul_const C).mono' hm
  apply Eventually.of_forall
  intro z
  simp only [Pi.mul_apply, Function.comp_apply, id_eq]
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_left (norm_dilateDITest_le hbound (z / D) x) (norm_nonneg _)

set_option maxHeartbeats 900000 in
theorem cosinePhysicalAverage_tendsto {φ : ℝ → ℂ} (hφ : Continuous φ)
    {l U : ℝ} (hcut : ∀ P, φ P ≠ 0 → l ≤ P ∧ P ≤ U) (x : ℝ) :
    Tendsto (fun D : ℝ => cosinePhysicalAverage φ D x) atTop (𝓝 (φ x)) := by
  have hcompact : HasCompactSupport φ :=
    HasCompactSupport.of_support_subset_isCompact isCompact_Icc (fun P hP => hcut P hP)
  obtain ⟨C, hbound⟩ := hφ.bounded_above_of_compact_support hcompact
  have hi := integrable_watsonCosineDensity
  have hlim (z : ℝ) : Tendsto (fun D : ℝ => watsonCosineDensity z * dilateDITest φ (z / D) x)
      atTop (𝓝 (watsonCosineDensity z * φ x)) := by
    have harg : Tendsto (fun D : ℝ => z / D) atTop (𝓝 0) := tendsto_const_nhds.div_atTop tendsto_id
    have hh := ((continuous_dilateDITest_parameter hφ x).continuousAt.tendsto.comp harg).const_mul
      (watsonCosineDensity z)
    simpa only [Function.comp_apply, dilateDITest_zero] using hh
  have hh := tendsto_integral_filter_of_dominated_convergence (fun z : ℝ => ‖watsonCosineDensity z‖ * C)
    (Eventually.of_forall (fun D => (integrable_cosinePhysicalAverage hφ hbound D x).aestronglyMeasurable))
    (Eventually.of_forall (fun D => Eventually.of_forall (fun z => by
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_left (norm_dilateDITest_le hbound (z / D) x) (norm_nonneg _))))
    (hi.norm.mul_const C) (Eventually.of_forall hlim)
  rw [integral_mul_const, integral_watsonCosineDensity, one_mul] at hh
  exact hh

set_option maxHeartbeats 900000 in
lemma integral_cosinePhysicalAverage_scaled {D : ℝ} (hD : 0 < D) (φ : ℝ → ℂ) (x : ℝ) :
    (∫ s : ℝ, (D : ℝ) • (watsonCosineDensity (D * s) * dilateDITest φ s x)) =
      cosinePhysicalAverage φ D x := by
  have hh := congrArg (fun z : ℂ => D • z) (Measure.integral_comp_mul_left
    (fun z : ℝ => watsonCosineDensity z * dilateDITest φ (z / D) x) D)
  rw [smul_smul, abs_of_pos (inv_pos.mpr hD), mul_inv_cancel₀ hD.ne', one_smul] at hh
  simp_rw [mul_div_cancel_left₀ _ hD.ne'] at hh
  simpa only [integral_smul, cosinePhysicalAverage] using hh

set_option maxHeartbeats 900000 in
lemma integrable_cosinePhysicalAverage_scaled {φ : ℝ → ℂ} (hφ : Continuous φ)
    {l U D : ℝ} (hD : 0 < D) (hcut : ∀ P, φ P ≠ 0 → l ≤ P ∧ P ≤ U) (x : ℝ) :
    Integrable (fun s : ℝ => (D : ℝ) • (watsonCosineDensity (D * s) * dilateDITest φ s x)) := by
  have hcompact : HasCompactSupport φ :=
    HasCompactSupport.of_support_subset_isCompact isCompact_Icc (fun P hP => hcut P hP)
  obtain ⟨C, hbound⟩ := hφ.bounded_above_of_compact_support hcompact
  have hi := ((integrable_cosinePhysicalAverage hφ hbound D x).comp_mul_left' hD.ne').smul D
  apply hi.congr
  apply Eventually.of_forall
  intro s
  change D • (watsonCosineDensity (D * s) * dilateDITest φ (D * s / D) x) = _
  rw [mul_div_cancel_left₀ _ hD.ne']

set_option maxHeartbeats 900000 in
lemma watsonCosineDensity_mul_abs (D s : ℝ) :
    watsonCosineDensity (D * |s|) = watsonCosineDensity (D * s) := by
  rcases le_total 0 s with hs | hs
  · rw [abs_of_nonneg hs]
  · rw [abs_of_nonpos hs, mul_neg, watsonCosineDensity_neg]

set_option maxHeartbeats 900000 in
lemma kgCutoffCosProfileIntegrand_eq_delta_sub_tail {D : ℝ} (hD : 0 < D)
    (φ : ℝ → ℂ) (x s : ℝ) :
    kgCutoffCosProfileIntegrand φ D x s =
      (2 / Real.pi : ℝ) • ((D : ℝ) • (watsonCosineDensity (D * s) * dilateDITest φ s x)) -
        (1 / Real.pi : ℝ) • sameSignWatsonTail φ D x s := by
  have hr : Real.sqrt (1 + s ^ 2) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
  rw [kgCutoffCosProfileIntegrand,
    kgCutoffCosKernel_eq_cosineIntervalAverage hD _ (abs_nonneg s), watsonCosineDensity_mul_abs]
  simp only [sameSignWatsonTail, dilateDITest, inverseWatsonRoot, geometricWatsonP, Complex.real_smul]
  push_cast
  field_simp [Real.pi_ne_zero, hr]

set_option maxHeartbeats 900000 in
theorem cutoffSameSignWatsonProfile_eq_physicalAverage_sub_tail {φ : ℝ → ℂ}
    (hφ : ContDiff ℝ ∞ φ) {l U D x : ℝ} (hl : 0 < l) (hD : 0 < D)
    (hcut : ∀ P, φ P ≠ 0 → l ≤ P ∧ P ≤ U) (hx : 0 < x) :
    cutoffSameSignWatsonProfile φ D x =
      (2 / Real.pi : ℝ) • cosinePhysicalAverage φ D x -
        (1 / Real.pi : ℝ) • ∫ s : ℝ, sameSignWatsonTail φ D x s := by
  rw [cutoffSameSignWatsonProfile_eq_kgCutoffCosKernel hφ hl hD hcut hx]
  change (∫ s : ℝ, kgCutoffCosProfileIntegrand φ D x s) = _
  simp_rw [kgCutoffCosProfileIntegrand_eq_delta_sub_tail hD]
  have hi : Integrable (fun s : ℝ => (2 / Real.pi : ℝ) •
      ((D : ℝ) • (watsonCosineDensity (D * s) * dilateDITest φ s x))) := by
    apply ((integrable_cosinePhysicalAverage_scaled hφ.continuous hD hcut x).smul
      (2 / Real.pi : ℝ)).congr
    exact Eventually.of_forall (fun s => rfl)
  have ht : Integrable (fun s : ℝ => (1 / Real.pi : ℝ) • sameSignWatsonTail φ D x s) := by
    apply ((integrable_sameSignWatsonTail hφ.continuous hl hD hx hcut).smul (1 / Real.pi : ℝ)).congr
    exact Eventually.of_forall (fun s => rfl)
  rw [integral_sub hi ht,
    integral_smul (2 / Real.pi : ℝ), integral_smul (1 / Real.pi : ℝ),
    integral_cosinePhysicalAverage_scaled hD]

set_option maxHeartbeats 900000 in
theorem cutoffSameSignWatsonProfile_tendsto {φ : ℝ → ℂ} (hφ : ContDiff ℝ ∞ φ)
    {l U x : ℝ} (hl : 0 < l) (hx : 0 < x)
    (hcut : ∀ P, φ P ≠ 0 → l ≤ P ∧ P ≤ U) :
    Tendsto (fun D : ℝ => cutoffSameSignWatsonProfile φ D x) atTop
      (𝓝 ((2 / Real.pi : ℝ) • φ x -
        (1 / Real.pi : ℝ) • ∫ s : ℝ, sameSignWatsonTailLimit φ x s)) := by
  have hh := ((cosinePhysicalAverage_tendsto hφ.continuous hcut x).const_smul (2 / Real.pi : ℝ)).sub
    ((integral_sameSignWatsonTail_tendsto hφ.continuous hl hx hcut).const_smul (1 / Real.pi : ℝ))
  apply hh.congr'
  filter_upwards [eventually_gt_atTop 0] with D hD
  exact (cutoffSameSignWatsonProfile_eq_physicalAverage_sub_tail hφ hl hD hcut hx).symm

end

end Erdos287.KuznetsovRadial
end

-- Source: Erdos287/DoubleHeight/SameSignVolterraProfile.lean (github.com/Galuisss/erdos-287-lean) ; modified
section
namespace Erdos287.DoubleHeight

noncomputable section

open MeasureTheory Set Filter KuznetsovRadial HolomorphicPoincare
open scoped Topology ContDiff


lemma sameSignWatsonTailLimit_series (φ : ℝ → ℂ) (x s : ℝ) :
    sameSignWatsonTailLimit φ x s =
      ((geometricWatsonP x s ^ 2 * |s| / (2 * Real.sqrt (1 + s ^ 2))) : ℝ) •
        (φ (geometricWatsonP x s) *
          besselSeries 1 ((-(x ^ 2 - geometricWatsonP x s ^ 2) / 4 : ℝ) : ℂ)) := by
  have harg : -(((geometricWatsonP x s * |s| : ℝ) : ℂ) / 2) ^ 2 =
      ((-(x ^ 2 - geometricWatsonP x s ^ 2) / 4 : ℝ) : ℂ) := by
    have hr : -((geometricWatsonP x s * |s|) / 2) ^ 2 =
        -(x ^ 2 - geometricWatsonP x s ^ 2) / 4 := by
      rw [div_pow, mul_pow, sq_abs, geometricWatsonP_tail_argument]
      norm_num
      ring
    exact_mod_cast hr
  rw [sameSignWatsonTailLimit, nAtiveJNat_eq_series, pow_one, harg]
  simp only [dilateDITest, inverseWatsonRoot, geometricWatsonP, Complex.real_smul]
  push_cast
  ring

lemma sameSignWatsonTailLimit_neg (φ : ℝ → ℂ) (x s : ℝ) :
    sameSignWatsonTailLimit φ x (-s) = sameSignWatsonTailLimit φ x s := by
  simp only [sameSignWatsonTailLimit, dilateDITest, inverseWatsonRoot, geometricWatsonP, neg_sq, abs_neg]

theorem integrable_sameSignWatsonTailLimit {φ : ℝ → ℂ} (hφ : Continuous φ)
    {l U x : ℝ} (hl : 0 < l) (hx : 0 < x)
    (hcut : ∀ P, φ P ≠ 0 → l ≤ P ∧ P ≤ U) :
    Integrable (sameSignWatsonTailLimit φ x) := by
  have hc : Continuous (sameSignWatsonTailLimit φ x) := by
    have hd := continuous_dilateDITest_parameter hφ x
    have hp := continuous_geometricWatsonP x
    unfold sameSignWatsonTailLimit
    (have hJ0 := continuous_nAtiveJNat 0; have hJ1 := continuous_nAtiveJNat 1; fun_prop)
  apply hc.integrable_of_hasCompactSupport
  apply HasCompactSupport.intro (K := Icc (-(x / l)) (x / l)) isCompact_Icc
  intro s hs
  have hz : dilateDITest φ s x = 0 := by
    by_contra hn
    exact hs (abs_le.mp (geometricWatsonP_support_bound hl hcut hn))
  simp only [sameSignWatsonTailLimit, hz, zero_mul]

private theorem pk7b8bd0_integral_even_complex (f : ℝ → ℂ) (hf : Integrable f)
    (he : ∀ s, f (-s) = f s) :
    (∫ s : ℝ, f s) = (2 : ℝ) • ∫ s in Ioi (0 : ℝ), f s := by
  have hneg := integral_comp_neg_Ioi (0 : ℝ) f
  rw [neg_zero] at hneg
  have hleft : (∫ s in Iic (0 : ℝ), f s) = ∫ s in Ioi (0 : ℝ), f s := by
    rw [← hneg]
    exact setIntegral_congr_fun measurableSet_Ioi (fun s hs ↦ he s)
  calc
    _ = (∫ s in Iic (0 : ℝ), f s) + ∫ s in Ioi (0 : ℝ), f s := by
      rw [← setIntegral_union (Iic_disjoint_Ioi le_rfl) measurableSet_Ioi
        hf.integrableOn hf.integrableOn, Iic_union_Ioi, Measure.restrict_univ]
    _ = _ := by rw [hleft, two_smul]

theorem integral_sameSignWatsonTailLimit_positive (φ : ℝ → ℂ) {x : ℝ} (hx : 0 < x) :
    (∫ s in Ioi (0 : ℝ), sameSignWatsonTailLimit φ x s) =
      (x / 2 : ℝ) • ∫ p in (0 : ℝ)..x,
        φ p * besselSeries 1 ((-(x ^ 2 - p ^ 2) / 4 : ℝ) : ℂ) := by
  let f : ℝ → ℂ := fun p ↦ φ p * besselSeries 1 ((-(x ^ 2 - p ^ 2) / 4 : ℝ) : ℂ)
  calc
    _ = ∫ s in Ioi (0 : ℝ), (1 / 2 : ℝ) •
        (((geometricWatsonP x s) ^ 2 * s / Real.sqrt (1 + s ^ 2)) • f (geometricWatsonP x s)) := by
      apply setIntegral_congr_fun measurableSet_Ioi
      intro s hs
      change 0 < s at hs
      dsimp only
      rw [sameSignWatsonTailLimit_series, abs_of_pos hs, smul_smul]
      congr 1
      ring
    _ = (1 / 2 : ℝ) • (x • ∫ p in Ioo (0 : ℝ) x, f p) := by
      rw [integral_smul, integral_geometricWatsonP f hx]
    _ = _ := by
      rw [smul_smul, intervalIntegral.integral_of_le hx.le, integral_Ioc_eq_integral_Ioo]
      congr 1
      ring

theorem integral_sameSignWatsonTailLimit_eq_volterra {φ : ℝ → ℂ} (hφ : Continuous φ)
    {l U x : ℝ} (hl : 0 < l) (hx : 0 < x)
    (hcut : ∀ P, φ P ≠ 0 → l ≤ P ∧ P ≤ U) :
    (∫ s : ℝ, sameSignWatsonTailLimit φ x s) =
      x • ∫ p in (0 : ℝ)..x, φ p * besselSeries 1 ((-(x ^ 2 - p ^ 2) / 4 : ℝ) : ℂ) := by
  rw [pk7b8bd0_integral_even_complex _ (integrable_sameSignWatsonTailLimit hφ hl hx hcut)
      (sameSignWatsonTailLimit_neg φ x), integral_sameSignWatsonTailLimit_positive φ hx, smul_smul]
  congr 1
  ring

def sameSignVolterraTransform (φ : ℝ → ℂ) (x : ℝ) : ℂ :=
  φ x - (x / 2 : ℝ) • ∫ p in (0 : ℝ)..x,
    φ p * besselSeries 1 ((-(x ^ 2 - p ^ 2) / 4 : ℝ) : ℂ)

theorem cutoffSameSignWatsonProfile_tendsto_volterra {φ : ℝ → ℂ} (hφ : ContDiff ℝ ∞ φ)
    {l U x : ℝ} (hl : 0 < l) (hx : 0 < x)
    (hcut : ∀ P, φ P ≠ 0 → l ≤ P ∧ P ≤ U) :
    Tendsto (fun D : ℝ ↦ cutoffSameSignWatsonProfile φ D x) atTop
      (𝓝 ((2 / Real.pi : ℝ) • sameSignVolterraTransform φ x)) := by
  have ht := cutoffSameSignWatsonProfile_tendsto hφ hl hx hcut
  rw [integral_sameSignWatsonTailLimit_eq_volterra hφ.continuous hl hx hcut] at ht
  have he : (2 / Real.pi : ℝ) • φ x - (1 / Real.pi : ℝ) •
      (x • ∫ p in (0 : ℝ)..x, φ p * besselSeries 1 ((-(x ^ 2 - p ^ 2) / 4 : ℝ) : ℂ)) =
      (2 / Real.pi : ℝ) • sameSignVolterraTransform φ x := by
    simp only [sameSignVolterraTransform, smul_sub, smul_smul]
    congr 1
    field_simp
  rw [he] at ht
  exact ht

end
end Erdos287.DoubleHeight
end

-- Source: Erdos287/KuznetsovRadial/SameSignMixedCutoffTrace.lean (github.com/Galuisss/erdos-287-lean) ; modified
section
namespace Erdos287.KuznetsovRadial

noncomputable section

open MeasureTheory Set Filter DoubleHeight MaassPoincare SpectralResolution
open scoped Topology ContDiff


set_option maxHeartbeats 1800000 in
set_option synthInstance.maxHeartbeats 200000 in
def normalizedCutoffSameSignWatsonProfile (φ : ℝ → ℂ) (D x : ℝ) : ℂ :=
  (Real.pi / 2 : ℝ) • cutoffSameSignWatsonProfile φ D x

set_option maxHeartbeats 1800000 in
set_option synthInstance.maxHeartbeats 200000 in
lemma normalizedCutoffSameSignWatsonProfile_zero_of_small {φ : ℝ → ℂ} {l U : ℝ}
    (hl : 0 < l) (hcut : ∀ P, φ P ≠ 0 → l ≤ P ∧ P ≤ U) (D : ℝ)
    {x : ℝ} (hx : 0 < x) (hxl : x < l) :
    normalizedCutoffSameSignWatsonProfile φ D x = 0 := by
  unfold normalizedCutoffSameSignWatsonProfile cutoffSameSignWatsonProfile
  have hz (s : ℝ) : φ (geometricWatsonP x s) = 0 := by
    by_contra hn
    have hp := geometricWatsonP_pos hx s
    have hs := geometricWatsonP_sq_le x s
    have hc := (hcut _ hn).1
    nlinarith
  simp only [hz, zero_mul, smul_zero, integral_zero]

set_option maxHeartbeats 1800000 in
set_option synthInstance.maxHeartbeats 200000 in
lemma doubleGeometricProfile_cutoffWatson_sameSign_normalized {φ : ℝ → ℂ}
    (hφ : ContDiff ℝ ∞ φ) {l U D x : ℝ} (hl : 0 < l) (hD : 0 < D)
    (hcut : ∀ P, φ P ≠ 0 → l ≤ P ∧ P ≤ U) (hx : 0 < x) :
    doubleGeometricProfile (cutoffWatsonSchwartz hφ hl hD hcut) 1 1 x =
      (2 / Real.pi : ℝ) • normalizedCutoffSameSignWatsonProfile φ D x := by
  rw [doubleGeometricProfile_cutoffWatson_sameSign hφ hl hD hcut hx,
    normalizedCutoffSameSignWatsonProfile, smul_smul]
  have hc : (2 / Real.pi : ℝ) * (Real.pi / 2) = 1 := by field_simp
  rw [hc, one_smul]

set_option maxHeartbeats 1800000 in
set_option synthInstance.maxHeartbeats 200000 in
def mixedSameSignCutoffGeometricSum {u v : ℕ} (hu : 0 < u) (hv : 0 < v) {n m : ℤ}
    (hn : n ≠ 0) (hm : m ≠ 0) {l : ℝ} (hl : 0 < l) (φ : ℝ → ℂ) (D : ℝ) : ℂ :=
  ∑ q ∈ mixedPhysicalModuli hu hv hn hm hl,
    star (mixedKloostermanSum q m n) * ((1 / mixedRealModulus q : ℝ) •
      normalizedCutoffSameSignWatsonProfile φ D (mixedPhysicalArgument n m q))

set_option maxHeartbeats 1800000 in
set_option synthInstance.maxHeartbeats 200000 in
theorem mixedSameSignCutoffGeometricSum_tendsto {u v : ℕ} (hu : 0 < u) (hv : 0 < v) {n m : ℤ}
    (hn : n ≠ 0) (hm : m ≠ 0) {φ : ℝ → ℂ} (hφ : ContDiff ℝ ∞ φ) {l U : ℝ} (hl : 0 < l)
    (hcut : ∀ P, φ P ≠ 0 → l ≤ P ∧ P ≤ U) :
    Tendsto (mixedSameSignCutoffGeometricSum hu hv hn hm hl φ) atTop
      (𝓝 (mixedPhysicalGeometricSum hu hv hn hm hl (sameSignVolterraTransform φ))) := by
  apply tendsto_finsetSum
  intro q hq
  have ht := (cutoffSameSignWatsonProfile_tendsto_volterra hφ hl
    (mixedPhysicalArgument_pos hu hn hm q) hcut).const_smul (Real.pi / 2 : ℝ)
  have hc : (Real.pi / 2 : ℝ) * (2 / Real.pi) = 1 := by field_simp
  simp only [smul_smul, hc, one_smul] at ht
  exact (ht.const_smul (1 / mixedRealModulus q : ℝ)).const_mul _

set_option maxHeartbeats 1800000 in
set_option synthInstance.maxHeartbeats 200000 in
theorem nAtiveDI_mixed_sameSign_cutoff_trace {u v : ℕ} (w : CuspNormalizer.Data u v) (hu : 1 < u) (hv : 0 < v)
    {n m : ℤ} (hn : 0 < n) (hm : 0 < m) {φ : ℝ → ℂ} (hφ : ContDiff ℝ ∞ φ)
    {l U D : ℝ} (hl : 0 < l) (hlU : l ≤ U) (hD : 0 < D)
    (hcut : ∀ P, φ P ≠ 0 → l ≤ P ∧ P ≤ U) :
    Tendsto (fun j : ℕ => inner ℂ
      (CuspTransport.unitary w (by omega : 0 < u)
        (bandRadialCoefficient (Nat.mul_pos (by omega : 0 < u) hv) (j : ℝ) m (ne_of_gt hm)))
      (complexContinuousCalculus (bandLaplacian (Nat.mul_pos (by omega : 0 < u) hv) (j : ℝ))
        (bandLaplacian_isSelfAdjoint (Nat.mul_pos (by omega : 0 < u) hv) (j : ℝ))
        (cutoffDITestProfile (operatorCoordinate (bandLaplacian (Nat.mul_pos (by omega : 0 < u) hv) (j : ℝ))) φ D)
        (bandRadialCoefficient (Nat.mul_pos (by omega : 0 < u) hv) (j : ℝ) n (ne_of_gt hn)))) atTop
      (𝓝 (mixedSameSignCutoffGeometricSum (by omega : 0 < u) hv (ne_of_gt hn) (ne_of_gt hm) hl φ D)) := by
  let hu0 : 0 < u := by omega
  let hn0 := ne_of_gt hn
  let hm0 := ne_of_gt hm
  let A := Real.log (l ^ 2 / (4 * (U + 2 * D + 1)))
  let C := Real.log (U + 2 * D + 1)
  let χ := logWindow A C
  let B := cutoffWatsonSchwartz hφ hl hD hcut
  let A₀ := -(logWindowRadius A C + 1)
  have hc : Continuous χ := (logWindow_contDiff A C).continuous
  have hs : ∀ r, χ r ≠ 0 → A₀ ≤ r ∧ r ≤ logWindowRadius A C + 1 := fun _ hr => logWindow_support hr
  have hχone : ∀ x y, B !₂[x, y] ≠ 0 → χ x = 1 := by
    intro x y hxy
    obtain ⟨ha, hb, _, _⟩ := cutoffWatsonLogKernel_support hl hD hcut hxy
    exact logWindow_eq_one ha hb
  have hψone : ∀ x y, B !₂[x, y] ≠ 0 → χ y = 1 := by
    intro x y hxy
    obtain ⟨_, _, ha, hb⟩ := cutoffWatsonLogKernel_support hl hD hcut hxy
    exact logWindow_eq_one ha hb
  have ht := nAtiveDI_mixed_double_height_trace w hu hv n m hn0 hm0 B hc hc
    (logWindow_hasCompactSupport A C) (logWindow_hasCompactSupport A C) hs hs hχone hψone
  let S := mixedActiveModuliFinset hu0 hv (tensorHeight_pos n hn0 A₀) (tensorHeight_pos m hm0 A₀)
  have hsub : mixedPhysicalModuli hu0 hv hn0 hm0 hl ⊆ S := by
    apply mixedPhysicalModuli_subset_tensor hu0 hv hn0 hm0 hl
    have he := cutoffWatson_window_exp_le hl hlU hD
    simpa only [A, C, A₀, neg_add_rev, sub_eq_add_neg, add_comm] using he
  have hnSign : (n.sign : ℝ) = 1 := by simp only [Int.sign_eq_one_of_pos hn, Int.cast_one]
  have hmSign : (m.sign : ℝ) = 1 := by simp only [Int.sign_eq_one_of_pos hm, Int.cast_one]
  have hgeom : (∑ q ∈ S, star (mixedKloostermanSum q m n) * ((1 / mixedRealModulus q : ℝ) •
      doubleGeometricProfile B (n.sign : ℝ) (m.sign : ℝ) (mixedPhysicalArgument n m q))) =
      (2 / Real.pi : ℝ) • mixedSameSignCutoffGeometricSum hu0 hv hn0 hm0 hl φ D := by
    have heq : (∑ q ∈ S, star (mixedKloostermanSum q m n) * ((1 / mixedRealModulus q : ℝ) •
        normalizedCutoffSameSignWatsonProfile φ D (mixedPhysicalArgument n m q))) = mixedSameSignCutoffGeometricSum hu0 hv hn0 hm0 hl φ D := by
      symm
      apply Finset.sum_subset hsub
      intro q hq hnq
      have hx : mixedPhysicalArgument n m q < l :=
        lt_of_not_ge (fun h => hnq ((mem_mixedPhysicalModuli_iff hu0 hv hn0 hm0 hl q).mpr h))
      rw [normalizedCutoffSameSignWatsonProfile_zero_of_small hl hcut D (mixedPhysicalArgument_pos hu0 hn0 hm0 q) hx, smul_zero, mul_zero]
    rw [← heq, Finset.smul_sum]
    apply Finset.sum_congr rfl
    intro q hq
    rw [hnSign, hmSign, doubleGeometricProfile_cutoffWatson_sameSign_normalized hφ hl hD hcut
      (mixedPhysicalArgument_pos hu0 hn0 hm0 q)]
    simp only [Complex.real_smul]
    ac_rfl
  have hspec (j : ℕ) : inner ℂ
      (CuspTransport.unitary w hu0 (bandRadialCoefficient (Nat.mul_pos hu0 hv) (j : ℝ) m hm0))
      (complexContinuousCalculus (bandLaplacian (Nat.mul_pos hu0 hv) (j : ℝ))
        (bandLaplacian_isSelfAdjoint (Nat.mul_pos hu0 hv) (j : ℝ))
        (doubleLogKProfile (operatorCoordinate (bandLaplacian (Nat.mul_pos hu0 hv) (j : ℝ))) B)
        (bandRadialCoefficient (Nat.mul_pos hu0 hv) (j : ℝ) n hn0)) =
      (2 / Real.pi : ℝ) • inner ℂ
      (CuspTransport.unitary w hu0 (bandRadialCoefficient (Nat.mul_pos hu0 hv) (j : ℝ) m hm0))
      (complexContinuousCalculus (bandLaplacian (Nat.mul_pos hu0 hv) (j : ℝ))
        (bandLaplacian_isSelfAdjoint (Nat.mul_pos hu0 hv) (j : ℝ))
        (cutoffDITestProfile (operatorCoordinate (bandLaplacian (Nat.mul_pos hu0 hv) (j : ℝ))) φ D)
        (bandRadialCoefficient (Nat.mul_pos hu0 hv) (j : ℝ) n hn0)) := by
    rw [doubleLogKProfile_cutoffWatson _ hφ hl hD hcut]
    change inner ℂ _ (((complexCFCRealMap (bandLaplacian (Nat.mul_pos hu0 hv) (j : ℝ))
      (bandLaplacian_isSelfAdjoint (Nat.mul_pos hu0 hv) (j : ℝ)))
      ((2 / Real.pi : ℝ) • cutoffDITestProfile (operatorCoordinate (bandLaplacian (Nat.mul_pos hu0 hv) (j : ℝ))) φ D)) _) = _
    rw [map_smul, ContinuousLinearMap.smul_apply]
    simp only [RCLike.real_smul_eq_coe_smul (K := ℂ), inner_smul_right, smul_eq_mul]
    rfl
  change Tendsto _ atTop (𝓝 (∑ q ∈ S, _)) at ht
  change Tendsto _ atTop (𝓝 (∑ q ∈ S, star (mixedKloostermanSum q m n) *
    ((1 / mixedRealModulus q : ℝ) • doubleGeometricProfile B (n.sign : ℝ) (m.sign : ℝ)
      (mixedPhysicalArgument n m q)))) at ht
  rw [hgeom] at ht
  simp_rw [hspec] at ht
  have hcanc : (Real.pi / 2) * (2 / Real.pi) = (1 : ℝ) := by field_simp
  have hr := ht.const_smul (Real.pi / 2 : ℝ)
  simpa only [smul_smul, hcanc, one_smul] using hr

end

end Erdos287.KuznetsovRadial
end

-- Source: Erdos287/KuznetsovRadial/SameSignMixedLinearArithmetic.lean (github.com/Galuisss/erdos-287-lean) ; modified
section
namespace Erdos287.KuznetsovRadial

noncomputable section

open MeasureTheory Set Filter DoubleHeight MaassPoincare HolomorphicPoincare BesselTransform
open scoped Topology


set_option maxHeartbeats 1200000 in
def mixedLinearGeometricTerm {u v : ℕ} (n m : ℕ) (φ : ℝ → ℂ) (q : MixedModulus u v) : ℂ :=
  star (mixedKloostermanSum q m n) * ((1 / mixedRealModulus q : ℝ) •
    φ (mixedPhysicalArgument n m q))

set_option maxHeartbeats 1200000 in
def mixedLinearGeometricMajorant {u v : ℕ} (n m : ℕ) (C : ℝ) (q : MixedModulus u v) : ℝ :=
  (C * (4 * Real.pi * Real.sqrt ((n : ℝ) * m))) *
    ((Real.sqrt m) * ((v * q.val).divisors.card : ℝ) *
      ((v * q.val : ℕ) : ℝ) ^ (-1 - (1 / 2 : ℝ)))

set_option maxHeartbeats 1200000 in
theorem summable_mixedLinearGeometricMajorant {u v : ℕ} (hv : 0 < v) (n m : ℕ) (C : ℝ) :
    Summable (mixedLinearGeometricMajorant (u := u) (v := v) n m C) := by
  have hinj : Function.Injective (fun q : MixedModulus u v => v * q.val) := by
    intro q r h
    exact Subtype.ext (Nat.eq_of_mul_eq_mul_left hv h)
  have hs := ((SinglePrimeMoment.divisor_rpow_summable (by norm_num : (0 : ℝ) < 1 / 2)).comp_injective hinj).mul_left (Real.sqrt m)
  have hs' : Summable (fun q : MixedModulus u v => (Real.sqrt m) * ((v * q.val).divisors.card : ℝ) *
      ((v * q.val : ℕ) : ℝ) ^ (-1 - (1 / 2 : ℝ))) := by
    convert hs using 1
    funext q
    dsimp only [Function.comp_apply]
    ring
  exact hs'.mul_left _

set_option maxHeartbeats 1200000 in
theorem norm_mixedLinearGeometricTerm_le {u v : ℕ} (hu : 0 < u)
    {n m : ℕ} (hn : 0 < n) (hm : 0 < m) {φ : ℝ → ℂ} {C : ℝ} (hC : 0 ≤ C)
    (hφ : ∀ x, 0 < x → x ≤ 4 * Real.pi * Real.sqrt ((n : ℝ) * m) → ‖φ x‖ ≤ C * x)
    (q : MixedModulus u v) :
    ‖mixedLinearGeometricTerm n m φ q‖ ≤ mixedLinearGeometricMajorant n m C q := by
  let X := 4 * Real.pi * Real.sqrt ((n : ℝ) * m)
  have hX : 0 < X := by dsimp only [X]; positivity
  have hR := mixedRealModulus_one_le hu q
  have hR0 : 0 < mixedRealModulus q := zero_lt_one.trans_le hR
  have hc : (0 : ℝ) < (v * q.val : ℕ) := by exact_mod_cast q.property.1
  have hcR := mixedRealModulus_ge_arithmetic hu q
  have hx : mixedPhysicalArgument (n : ℤ) (m : ℤ) q = X / mixedRealModulus q := by
    simp only [mixedPhysicalArgument, Int.natAbs_natCast, X]
  have harg : 0 < mixedPhysicalArgument (n : ℤ) (m : ℤ) q :=
    mixedPhysicalArgument_pos hu (by exact_mod_cast hn.ne') (by exact_mod_cast hm.ne') q
  have hargX : mixedPhysicalArgument (n : ℤ) (m : ℤ) q ≤ X := by
    rw [hx]
    exact div_le_self hX.le hR
  have hφb := hφ _ harg hargX
  have hK := norm_mixedKloostermanSum_le_seed q n m hm
  rw [mixedLinearGeometricTerm, norm_mul, norm_star, norm_smul, Real.norm_eq_abs,
    abs_of_pos (one_div_pos.mpr hR0)]
  calc
    _ ≤ (((v * q.val).divisors.card : ℝ) * Real.sqrt m * Real.sqrt (v * q.val : ℕ)) *
        ((1 / mixedRealModulus q) * (C * (X / mixedRealModulus q))) := by
      rw [← hx]
      exact mul_le_mul hK (mul_le_mul_of_nonneg_left hφb (by positivity)) (by positivity) (by positivity)
    _ = (C * X) * (((v * q.val).divisors.card : ℝ) * Real.sqrt m *
        Real.sqrt (v * q.val : ℕ) / mixedRealModulus q ^ 2) := by ring
    _ ≤ (C * X) * (((v * q.val).divisors.card : ℝ) * Real.sqrt m *
        Real.sqrt (v * q.val : ℕ) / ((v * q.val : ℕ) : ℝ) ^ 2) := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      exact div_le_div_of_nonneg_left (by positivity) (by positivity)
        (pow_le_pow_left₀ hc.le hcR 2)
    _ = _ := by
      have he : Real.sqrt (v * q.val : ℕ) / ((v * q.val : ℕ) : ℝ) ^ 2 =
          ((v * q.val : ℕ) : ℝ) ^ (-1 - (1 / 2 : ℝ)) := by
        rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_sub hc]
        norm_num
      unfold mixedLinearGeometricMajorant
      dsimp only [X]
      rw [show (((v * q.val).divisors.card : ℝ) * Real.sqrt m * Real.sqrt (v * q.val : ℕ) /
          ((v * q.val : ℕ) : ℝ) ^ 2) =
          (Real.sqrt m * ((v * q.val).divisors.card : ℝ)) *
            (Real.sqrt (v * q.val : ℕ) / ((v * q.val : ℕ) : ℝ) ^ 2) by ring, he]

end

end Erdos287.KuznetsovRadial
end

-- Source: Erdos287/KuznetsovRadial/SameSignVolterraSource.lean (github.com/Galuisss/erdos-287-lean) ; modified
section
namespace Erdos287.KuznetsovRadial

noncomputable section

open MeasureTheory Set Filter BesselTransform HolomorphicPoincare DoubleHeight
open scoped Topology FourierTransform ContDiff


set_option maxHeartbeats 900000 in
def shiftedHankelSource {Y : ℝ} (g : LogTest Y) (q : ℝ) : ℂ :=
  hankelSourceTransform g (hankelShiftRadius q)

set_option maxHeartbeats 900000 in
lemma continuous_shiftedHankelSource {Y : ℝ} (g : LogTest Y) (hY : 0 < Y) :
    Continuous (shiftedHankelSource g) :=
  (continuous_hankelSourceTransform g hY).comp (by unfold hankelShiftRadius; fun_prop)

set_option maxHeartbeats 900000 in
lemma integrable_shiftedHankelSource_weight {Y : ℝ} (g : LogTest Y) (hY : 0 < Y) :
    IntegrableOn (fun q : ℝ => (q : ℂ) * shiftedHankelSource g q) (Ioi 0) := by
  have hi := (integrable_realAxisSchwartz_mul (shiftedHankelFrequency g hY)).integrableOn
    (s := Ioi (0 : ℝ))
  have he : (fun r : ℝ => (r : ℂ) * shiftedHankelFrequency g hY r) =
      fun r : ℝ => (((2 * Real.pi * r : ℝ) : ℂ) * shiftedHankelSource g (2 * Real.pi * r)) := by
    funext r
    rw [shiftedHankelFrequency_real]
    simp only [shiftedHankelSource, hankelShiftRadius]
    push_cast
    ring
  rw [he] at hi
  have hh := (integrableOn_Ioi_comp_mul_left_iff
    (fun q : ℝ => (q : ℂ) * shiftedHankelSource g q) 0
      (by positivity : 0 < 2 * Real.pi)).mp hi
  simpa only [mul_zero] using hh

set_option maxHeartbeats 900000 in
def sameSignVolterraSource {Y : ℝ} (g : LogTest Y) (hY : 0 < Y) (x : ℝ) : ℂ :=
  (x : ℂ) * (𝓕⁻ (shiftedHankelFrequency g hY) : SchwartzMap ℂ ℂ) x

set_option maxHeartbeats 900000 in
lemma sameSignVolterraSource_contDiff {Y : ℝ} (g : LogTest Y) (hY : 0 < Y) :
    ContDiff ℝ ∞ (sameSignVolterraSource g hY) := by
  exact Complex.ofRealCLM.contDiff.mul
    (((𝓕⁻ (shiftedHankelFrequency g hY) : SchwartzMap ℂ ℂ).smooth ⊤).comp Complex.ofRealCLM.contDiff)

set_option maxHeartbeats 900000 in
lemma sameSignVolterraSource_eq_radialInverseSource {Y : ℝ} (g : LogTest Y) (hY : 0 < Y) (x : ℝ) :
    sameSignVolterraSource g hY x = radialInverseSource (shiftedHankelSource g) x := by
  have hh := radialSchwartz_inverse_real (shiftedHankelFrequency g hY)
    (shiftedHankelFrequency_norm g hY) x
  unfold sameSignVolterraSource
  rw [hh]
  simp_rw [shiftedHankelFrequency_real]
  let K : ℝ → ℂ := fun q => nAtiveJNat 0 (((x * q : ℝ) : ℂ)) * ((q : ℂ) * shiftedHankelSource g q)
  have he : (∫ r : ℝ in Ioi 0, nAtiveJNat 0 (((2 * Real.pi * x * r : ℝ) : ℂ)) *
      ((r : ℂ) * ((2 * Real.pi : ℂ) * hankelSourceTransform g (Real.sqrt (1 + (2 * Real.pi * r) ^ 2))))) =
        ∫ r : ℝ in Ioi 0, K (2 * Real.pi * r) := by
    apply setIntegral_congr_fun measurableSet_Ioi
    intro r _
    dsimp only [K, shiftedHankelSource, hankelShiftRadius]
    rw [show x * (2 * Real.pi * r) = 2 * Real.pi * x * r by ring]
    push_cast
    ring
  rw [he]
  have hs := integral_comp_mul_left_Ioi' K 0 (by positivity : 0 < 2 * Real.pi)
  rw [mul_zero] at hs
  have hk : radialInverseSource (shiftedHankelSource g) x = (x : ℂ) * ∫ q : ℝ in Ioi 0, K q := by
    unfold radialInverseSource
    refine congrArg (HMul.hMul _) ?_
    apply setIntegral_congr_fun measurableSet_Ioi
    intro q _
    dsimp only [K]
    rw [mul_comm q x]
  rw [hk, ← hs]
  simp only [Complex.real_smul, Complex.ofReal_mul, Complex.ofReal_ofNat]

set_option maxHeartbeats 900000 in
lemma radialShiftedSource_shiftedHankelSource {Y : ℝ} (g : LogTest Y) (x : ℝ) :
    radialShiftedSource (shiftedHankelSource g) x = hankelContinuousComplement g x := by
  have hh := integral_hankelShiftRadius (fun t : ℝ =>
    nAtiveJNat 0 (((x * t : ℝ) : ℂ)) * hankelSourceTransform g t)
  unfold radialShiftedSource hankelContinuousComplement
  refine congrArg (HMul.hMul _) ?_
  calc
    _ = ∫ q : ℝ in Ioi 0, q •
        (nAtiveJNat 0 (((x * hankelShiftRadius q : ℝ) : ℂ)) * hankelSourceTransform g (hankelShiftRadius q)) := by
      apply setIntegral_congr_fun measurableSet_Ioi
      intro q _
      simp only [shiftedHankelSource, hankelShiftRadius, Complex.real_smul]
      rw [add_comm (q ^ 2) 1, mul_comm x]
      ring
    _ = ∫ t : ℝ in Ioi 1, t •
        (nAtiveJNat 0 (((x * t : ℝ) : ℂ)) * hankelSourceTransform g t) := hh
    _ = _ := by
      apply setIntegral_congr_fun measurableSet_Ioi
      intro t _
      simp only [Complex.real_smul]
      ring

set_option maxHeartbeats 900000 in
theorem sameSignVolterraTransform_source {Y : ℝ} (g : LogTest Y) (hY : 0 < Y) {x : ℝ} (hx : 0 < x) :
    sameSignVolterraTransform (sameSignVolterraSource g hY) x = g.physical x - neumannProjection g x := by
  have hh := radialShiftedSource_eq_sonine (continuous_shiftedHankelSource g hY)
    (integrable_shiftedHankelSource_weight g hY) hx.le
  simp_rw [← sameSignVolterraSource_eq_radialInverseSource g hY] at hh
  rw [radialShiftedSource_shiftedHankelSource,
    hankelContinuousComplement_eq_physical_sub_neumannProjection g hY hx] at hh
  simpa only [sameSignVolterraTransform, Complex.real_smul, Complex.ofReal_div, Complex.ofReal_ofNat] using hh.symm

end

end Erdos287.KuznetsovRadial
end

-- Source: Erdos287/KuznetsovRadial/SameSignVolterraSourceBounds.lean (github.com/Galuisss/erdos-287-lean) ; modified
section
namespace Erdos287.KuznetsovRadial

noncomputable section

open MeasureTheory Set Filter BesselTransform
open scoped Topology FourierTransform


set_option maxHeartbeats 700000 in
def sameSignVolterraQuotientSchwartz {Y : ℝ} (g : LogTest Y) (hY : 0 < Y) : SchwartzMap ℝ ℂ :=
  realAxisSchwartz (𝓕⁻ (shiftedHankelFrequency g hY))

set_option maxHeartbeats 700000 in
def sameSignVolterraSourceSchwartz {Y : ℝ} (g : LogTest Y) (hY : 0 < Y) : SchwartzMap ℝ ℂ :=
  SchwartzMap.smulLeftCLM ℂ (fun x : ℝ => (x : ℂ)) (sameSignVolterraQuotientSchwartz g hY)

set_option maxHeartbeats 700000 in
lemma sameSignVolterraSourceSchwartz_apply {Y : ℝ} (g : LogTest Y) (hY : 0 < Y) (x : ℝ) :
    sameSignVolterraSourceSchwartz g hY x = sameSignVolterraSource g hY x := by
  have hh : Function.HasTemperateGrowth (fun x : ℝ => (x : ℂ)) := Complex.ofRealCLM.hasTemperateGrowth
  rw [sameSignVolterraSourceSchwartz,
    SchwartzMap.smulLeftCLM_apply hh]
  rfl

set_option maxHeartbeats 700000 in
lemma sameSignVolterraSource_eq_mul_quotient {Y : ℝ} (g : LogTest Y) (hY : 0 < Y) (x : ℝ) :
    sameSignVolterraSource g hY x = (x : ℂ) * sameSignVolterraQuotientSchwartz g hY x := rfl

set_option maxHeartbeats 700000 in
theorem norm_sameSignVolterraSource_le_linear {Y : ℝ} (g : LogTest Y) (hY : 0 < Y) (x : ℝ) :
    ‖sameSignVolterraSource g hY x‖ ≤
      |x| * SchwartzMap.seminorm ℂ 0 0 (sameSignVolterraQuotientSchwartz g hY) := by
  rw [sameSignVolterraSource_eq_mul_quotient, norm_mul, Complex.norm_real, Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_left
    (SchwartzMap.norm_le_seminorm ℂ (sameSignVolterraQuotientSchwartz g hY) x) (abs_nonneg x)

set_option maxHeartbeats 700000 in
theorem norm_pow_mul_sameSignVolterraSource_le {Y : ℝ} (g : LogTest Y) (hY : 0 < Y)
    (k : ℕ) (x : ℝ) :
    |x| ^ k * ‖sameSignVolterraSource g hY x‖ ≤
      SchwartzMap.seminorm ℂ k 0 (sameSignVolterraSourceSchwartz g hY) := by
  simpa only [Real.norm_eq_abs, sameSignVolterraSourceSchwartz_apply] using
    SchwartzMap.norm_pow_mul_le_seminorm ℂ (sameSignVolterraSourceSchwartz g hY) k x

set_option maxHeartbeats 700000 in
theorem integrable_sameSignVolterraSource {Y : ℝ} (g : LogTest Y) (hY : 0 < Y) :
    Integrable (sameSignVolterraSource g hY) := by
  have hi : Integrable (sameSignVolterraSourceSchwartz g hY) (volume : Measure ℝ) :=
    (sameSignVolterraSourceSchwartz g hY).integrable
  change Integrable (fun x : ℝ => sameSignVolterraSourceSchwartz g hY x) at hi
  simpa only [sameSignVolterraSourceSchwartz_apply] using hi

set_option maxHeartbeats 700000 in
theorem integrable_sameSignVolterraSource_div {Y : ℝ} (g : LogTest Y) (hY : 0 < Y) :
    IntegrableOn (fun x : ℝ => sameSignVolterraSource g hY x / (x : ℂ)) (Ioi 0) := by
  apply (sameSignVolterraQuotientSchwartz g hY).integrable.integrableOn.congr
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
  rw [sameSignVolterraSource_eq_mul_quotient, mul_div_cancel_left₀ _ (Complex.ofReal_ne_zero.mpr hx.ne')]

end

end Erdos287.KuznetsovRadial
end

-- Source: Erdos287/KuznetsovRadial/SameSignVolterraWeighted.lean (github.com/Galuisss/erdos-287-lean) ; modified
section
namespace Erdos287.KuznetsovRadial

noncomputable section

open MeasureTheory Set Filter BesselTransform
open scoped Topology


set_option maxHeartbeats 700000 in
theorem integrable_sameSignVolterraQuotient_rpow {Y : ℝ} (g : LogTest Y) (hY : 0 < Y)
    {β : ℝ} (hβ0 : 0 ≤ β) (hβ : β < 1) :
    IntegrableOn (fun x : ℝ => ‖sameSignVolterraQuotientSchwartz g hY x‖ * x ^ (-β)) (Ioi 0) := by
  let F := sameSignVolterraQuotientSchwartz g hY
  have hm : AEStronglyMeasurable (fun x : ℝ => ‖F x‖ * x ^ (-β)) :=
    (F.continuous.norm.measurable.mul (measurable_id.pow_const (-β))).aestronglyMeasurable
  have hi0 : IntegrableOn (fun x : ℝ => ‖F x‖ * x ^ (-β)) (Ioo 0 1) := by
    have hp : IntegrableOn (fun x : ℝ => x ^ (-β)) (Ioo 0 1) :=
      (intervalIntegral.integrableOn_Ioo_rpow_iff (by norm_num : (0 : ℝ) < 1)).mpr (by linarith)
    apply (hp.const_mul (SchwartzMap.seminorm ℂ 0 0 F)).mono' hm.restrict
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (norm_nonneg _) (Real.rpow_nonneg hx.1.le _))]
    exact mul_le_mul_of_nonneg_right (SchwartzMap.norm_le_seminorm ℂ F x) (Real.rpow_nonneg hx.1.le _)
  have hi1 : IntegrableOn (fun x : ℝ => ‖F x‖ * x ^ (-β)) (Ici 1) := by
    have hF : Integrable (fun x : ℝ => ‖F x‖) (volume : Measure ℝ) := F.integrable.norm
    apply hF.integrableOn.mono' hm.restrict
    filter_upwards [ae_restrict_mem measurableSet_Ici] with x hx
    change 1 ≤ x at hx
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (norm_nonneg _) (Real.rpow_nonneg (by linarith) _))]
    exact mul_le_of_le_one_right (norm_nonneg _) (Real.rpow_le_one_of_one_le_of_nonpos hx (by linarith))
  have hs : Ioo (0 : ℝ) 1 ∪ Ici 1 = Ioi 0 := by
    ext x
    constructor
    · rintro (hx | hx)
      · exact hx.1
      · exact lt_of_lt_of_le zero_lt_one (show 1 ≤ x from hx)
    · intro hx
      rcases lt_or_ge x 1 with h | h
      · exact Or.inl ⟨hx, h⟩
      · exact Or.inr h
  rw [← hs]
  exact hi0.union hi1

set_option maxHeartbeats 700000 in
theorem integrable_sameSignVolterraSource_div_rpow {Y : ℝ} (g : LogTest Y) (hY : 0 < Y)
    {β : ℝ} (hβ0 : 0 ≤ β) (hβ : β < 1) :
    IntegrableOn (fun x : ℝ => ‖sameSignVolterraSource g hY x / (x : ℂ)‖ * x ^ (-β)) (Ioi 0) := by
  apply (integrable_sameSignVolterraQuotient_rpow g hY hβ0 hβ).congr
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
  rw [sameSignVolterraSource_eq_mul_quotient, mul_div_cancel_left₀ _ (Complex.ofReal_ne_zero.mpr hx.ne')]

end

end Erdos287.KuznetsovRadial
end

-- Source: Erdos287/KuznetsovRadial/SameSignPhysicalCutoff.lean (github.com/Galuisss/erdos-287-lean) ; modified
section
namespace Erdos287.KuznetsovRadial

noncomputable section

open MeasureTheory Set Filter BesselTransform
open scoped Topology ContDiff


set_option maxHeartbeats 700000 in
def physicalLogCutoff (R x : ℝ) : ℂ :=
  if 0 < x then watsonCutoff (Real.log x / R) else 0

set_option maxHeartbeats 700000 in
lemma norm_physicalLogCutoff_le_one (R x : ℝ) : ‖physicalLogCutoff R x‖ ≤ 1 := by
  by_cases hx : 0 < x
  · simp only [physicalLogCutoff, if_pos hx]
    exact watsonCutoff_norm_le_one _
  · simp only [physicalLogCutoff, if_neg hx, norm_zero]
    norm_num

set_option maxHeartbeats 700000 in
lemma physicalLogCutoff_support {R x : ℝ} (hR : 0 < R) (hx : physicalLogCutoff R x ≠ 0) :
    Real.exp (-2 * R) ≤ x ∧ x ≤ Real.exp (2 * R) := by
  have hxp : 0 < x := by
    by_contra hn
    exact hx (by simp only [physicalLogCutoff, if_neg hn])
  have hχ : watsonCutoff (Real.log x / R) ≠ 0 := by
    simpa only [physicalLogCutoff, if_pos hxp] using hx
  have hs := watsonCutoff_support hχ
  have hl : -2 * R ≤ Real.log x := (le_div_iff₀ hR).mp hs.1
  have hu : Real.log x ≤ 2 * R := (div_le_iff₀ hR).mp hs.2
  constructor
  · exact (Real.exp_le_exp.mpr hl).trans_eq (Real.exp_log hxp)
  · rw [← Real.exp_log hxp]
    exact Real.exp_le_exp.mpr hu

set_option maxHeartbeats 700000 in
theorem physicalLogCutoff_contDiff {R : ℝ} (hR : 0 < R) : ContDiff ℝ ∞ (physicalLogCutoff R) := by
  apply contDiff_iff_contDiffAt.mpr
  intro x
  by_cases hx : 0 < x
  · have he : physicalLogCutoff R =ᶠ[𝓝 x] fun y : ℝ => watsonCutoff (Real.log y / R) := by
      filter_upwards [isOpen_Ioi.mem_nhds (Set.mem_Ioi.mpr hx)] with y hy
      exact if_pos hy
    exact (watsonCutoff_contDiff.contDiffAt.comp x
      ((Real.contDiffAt_log.mpr hx.ne').div_const R)).congr_of_eventuallyEq he
  · have hxl : x < Real.exp (-2 * R) := (not_lt.mp hx).trans_lt (Real.exp_pos _)
    have he : physicalLogCutoff R =ᶠ[𝓝 x] 0 := by
      filter_upwards [isOpen_Iio.mem_nhds (Set.mem_Iio.mpr hxl)] with y hy
      change physicalLogCutoff R y = 0
      by_contra hn
      exact not_le_of_gt hy (physicalLogCutoff_support hR hn).1
    exact contDiffAt_const.congr_of_eventuallyEq he

set_option maxHeartbeats 700000 in
theorem physicalLogCutoff_tendsto {x : ℝ} (hx : 0 < x) :
    Tendsto (fun R : ℝ => physicalLogCutoff R x) atTop (𝓝 1) := by
  have harg : Tendsto (fun R : ℝ => Real.log x / R) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_id
  have hh := watsonCutoff_contDiff.continuous.continuousAt.tendsto.comp harg
  simpa only [physicalLogCutoff, if_pos hx, watsonCutoff_zero, Function.comp_def] using hh

set_option maxHeartbeats 700000 in
def cutoffVolterraSource {Y : ℝ} (g : LogTest Y) (hY : 0 < Y) (R x : ℝ) : ℂ :=
  physicalLogCutoff R x * sameSignVolterraSource g hY x

set_option maxHeartbeats 700000 in
theorem cutoffVolterraSource_contDiff {Y : ℝ} (g : LogTest Y) (hY : 0 < Y)
    {R : ℝ} (hR : 0 < R) : ContDiff ℝ ∞ (cutoffVolterraSource g hY R) :=
  (physicalLogCutoff_contDiff hR).mul (sameSignVolterraSource_contDiff g hY)

set_option maxHeartbeats 700000 in
lemma cutoffVolterraSource_support {Y : ℝ} (g : LogTest Y) (hY : 0 < Y)
    {R x : ℝ} (hR : 0 < R) (hx : cutoffVolterraSource g hY R x ≠ 0) :
    Real.exp (-2 * R) ≤ x ∧ x ≤ Real.exp (2 * R) :=
  physicalLogCutoff_support hR (mul_ne_zero_iff.mp hx).1

set_option maxHeartbeats 700000 in
lemma norm_cutoffVolterraSource_le {Y : ℝ} (g : LogTest Y) (hY : 0 < Y) (R x : ℝ) :
    ‖cutoffVolterraSource g hY R x‖ ≤ ‖sameSignVolterraSource g hY x‖ := by
  rw [cutoffVolterraSource, norm_mul]
  exact mul_le_of_le_one_left (norm_nonneg _) (norm_physicalLogCutoff_le_one R x)

set_option maxHeartbeats 700000 in
theorem cutoffVolterraSource_tendsto {Y : ℝ} (g : LogTest Y) (hY : 0 < Y)
    {x : ℝ} (hx : 0 < x) :
    Tendsto (fun R : ℝ => cutoffVolterraSource g hY R x) atTop (𝓝 (sameSignVolterraSource g hY x)) := by
  simpa only [one_mul, cutoffVolterraSource] using
    (physicalLogCutoff_tendsto hx).mul_const (sameSignVolterraSource g hY x)

set_option maxHeartbeats 700000 in
theorem integral_cutoffVolterraSource_div_rpow_tendsto {Y : ℝ} (g : LogTest Y) (hY : 0 < Y)
    {β : ℝ} (hβ0 : 0 ≤ β) (hβ : β < 1) :
    Tendsto (fun R : ℝ => ∫ x : ℝ in Ioi 0,
      ‖cutoffVolterraSource g hY R x / (x : ℂ)‖ * x ^ (-β)) atTop
        (𝓝 (∫ x : ℝ in Ioi 0, ‖sameSignVolterraSource g hY x / (x : ℂ)‖ * x ^ (-β))) := by
  have hi := integrable_sameSignVolterraSource_div_rpow g hY hβ0 hβ
  have hm (R : ℝ) : AEStronglyMeasurable
      (fun x : ℝ => ‖cutoffVolterraSource g hY R x / (x : ℂ)‖ * x ^ (-β)) (volume.restrict (Ioi 0)) := by
    have hχ : Measurable (physicalLogCutoff R) := by
      unfold physicalLogCutoff
      exact Measurable.ite measurableSet_Ioi
        (watsonCutoff_contDiff.continuous.measurable.comp (Real.measurable_log.div_const R)) measurable_const
    exact ((hχ.mul (sameSignVolterraSource_contDiff g hY).continuous.measurable).div
      Complex.continuous_ofReal.measurable).norm.mul (measurable_id.pow_const (-β)) |>.aestronglyMeasurable
  apply tendsto_integral_filter_of_dominated_convergence
    (fun x : ℝ => ‖sameSignVolterraSource g hY x / (x : ℂ)‖ * x ^ (-β))
    (Eventually.of_forall hm) _ hi _
  · apply Eventually.of_forall
    intro R
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (norm_nonneg _) (Real.rpow_nonneg hx.le _)),
      norm_div, norm_div]
    exact mul_le_mul_of_nonneg_right
      (div_le_div_of_nonneg_right (norm_cutoffVolterraSource_le g hY R x) (norm_nonneg _))
      (Real.rpow_nonneg hx.le _)
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
    exact (((cutoffVolterraSource_tendsto g hY hx).div_const (x : ℂ)).norm).mul_const _

end

end Erdos287.KuznetsovRadial
end

-- Source: Erdos287/KuznetsovRadial/SameSignVolterraCutoffBounds.lean (github.com/Galuisss/erdos-287-lean) ; modified
section
namespace Erdos287.KuznetsovRadial

noncomputable section

open MeasureTheory Set Filter BesselTransform HolomorphicPoincare DoubleHeight
open scoped Topology


set_option maxHeartbeats 700000 in
lemma norm_volterraBesselKernel_le {x X p : ℝ} (hx : 0 ≤ x) (hxX : x ≤ X)
    (hp : p ∈ Icc 0 x) :
    ‖besselSeries 1 ((-(x ^ 2 - p ^ 2) / 4 : ℝ) : ℂ)‖ ≤ Real.exp (X ^ 2 / 4) := by
  apply (norm_besselSeries_le_exp 1 _).trans
  apply Real.exp_le_exp.mpr
  rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonpos (by nlinarith [hp.1, hp.2])]
  nlinarith [sq_nonneg p]

set_option maxHeartbeats 700000 in
lemma norm_cutoffVolterraSource_bessel_le {Y : ℝ} (g : LogTest Y) (hY : 0 < Y)
    (R : ℝ) {x X p : ℝ} (hx : 0 ≤ x) (hxX : x ≤ X) (hp : p ∈ Icc 0 x) :
    ‖cutoffVolterraSource g hY R p * besselSeries 1 ((-(x ^ 2 - p ^ 2) / 4 : ℝ) : ℂ)‖ ≤
      x * SchwartzMap.seminorm ℂ 0 0 (sameSignVolterraQuotientSchwartz g hY) *
        Real.exp (X ^ 2 / 4) := by
  let C := SchwartzMap.seminorm ℂ 0 0 (sameSignVolterraQuotientSchwartz g hY)
  have hC : 0 ≤ C := apply_nonneg _ _
  have hs : ‖cutoffVolterraSource g hY R p‖ ≤ p * C := by
    simpa only [abs_of_nonneg hp.1] using
      (norm_cutoffVolterraSource_le g hY R p).trans
        (norm_sameSignVolterraSource_le_linear g hY p)
  rw [norm_mul]
  exact (mul_le_mul hs (norm_volterraBesselKernel_le hx hxX hp) (norm_nonneg _)
    (mul_nonneg hp.1 hC)).trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hp.2 hC) (Real.exp_pos _).le)

set_option maxHeartbeats 700000 in
theorem norm_sameSignVolterraTransform_cutoffVolterraSource_le {Y : ℝ}
    (g : LogTest Y) (hY : 0 < Y) (R : ℝ) {x X : ℝ} (hx : 0 < x) (hxX : x ≤ X) :
    ‖sameSignVolterraTransform (cutoffVolterraSource g hY R) x‖ ≤
      SchwartzMap.seminorm ℂ 0 0 (sameSignVolterraQuotientSchwartz g hY) * x *
        (1 + X ^ 2 * Real.exp (X ^ 2 / 4)) := by
  let C := SchwartzMap.seminorm ℂ 0 0 (sameSignVolterraQuotientSchwartz g hY)
  let E := Real.exp (X ^ 2 / 4)
  have hC : 0 ≤ C := apply_nonneg _ _
  have hE : 0 ≤ E := (Real.exp_pos _).le
  have hs : ‖cutoffVolterraSource g hY R x‖ ≤ x * C := by
    simpa only [abs_of_pos hx] using
      (norm_cutoffVolterraSource_le g hY R x).trans
        (norm_sameSignVolterraSource_le_linear g hY x)
  have hi : ‖∫ p in (0 : ℝ)..x, cutoffVolterraSource g hY R p *
      besselSeries 1 ((-(x ^ 2 - p ^ 2) / 4 : ℝ) : ℂ)‖ ≤ (x * C * E) * x := by
    have hb := intervalIntegral.norm_integral_le_of_norm_le_const
      (a := (0 : ℝ)) (b := x) (C := x * C * E) (fun p hp =>
        norm_cutoffVolterraSource_bessel_le g hY R hx.le hxX
          (by rw [uIoc_of_le hx.le] at hp; exact ⟨hp.1.le, hp.2⟩))
    simpa only [sub_zero, abs_of_pos hx] using hb
  have hsq : x ^ 2 ≤ X ^ 2 := by nlinarith [hx.le.trans hxX]
  unfold sameSignVolterraTransform
  calc
    _ ≤ ‖cutoffVolterraSource g hY R x‖ +
        ‖(x / 2 : ℝ) • ∫ p in (0 : ℝ)..x, cutoffVolterraSource g hY R p *
          besselSeries 1 ((-(x ^ 2 - p ^ 2) / 4 : ℝ) : ℂ)‖ := norm_sub_le _ _
    _ ≤ x * C + (x / 2) * ((x * C * E) * x) := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
      exact add_le_add hs (mul_le_mul_of_nonneg_left hi (by positivity))
    _ ≤ x * C + x * ((x * C * E) * x) := by
      exact add_le_add le_rfl (mul_le_mul_of_nonneg_right (by linarith : x / 2 ≤ x)
        (mul_nonneg (mul_nonneg (mul_nonneg hx.le hC) hE) hx.le))
    _ = C * x * (1 + x ^ 2 * E) := by ring
    _ ≤ C * x * (1 + X ^ 2 * E) :=
      mul_le_mul_of_nonneg_left
        (add_le_add le_rfl (mul_le_mul_of_nonneg_right hsq hE)) (mul_nonneg hC hx.le)

set_option maxHeartbeats 700000 in
theorem sameSignVolterraTransform_cutoffVolterraSource_tendsto {Y : ℝ}
    (g : LogTest Y) (hY : 0 < Y) {x : ℝ} (hx : 0 < x) :
    Tendsto (fun R : ℝ => sameSignVolterraTransform (cutoffVolterraSource g hY R) x) atTop
      (𝓝 (g.physical x - neumannProjection g x)) := by
  have hB : Continuous (fun p : ℝ =>
      besselSeries 1 ((-(x ^ 2 - p ^ 2) / 4 : ℝ) : ℂ)) := by
    have hF : Continuous (besselSeries 1) :=
      (show Differentiable ℂ (besselSeries 1) from
        fun z => (hasDerivAt_besselSeries 1 z).differentiableAt).continuous
    exact hF.comp (by fun_prop)
  have hi : Tendsto (fun R : ℝ => ∫ p in (0 : ℝ)..x,
      cutoffVolterraSource g hY R p * besselSeries 1 ((-(x ^ 2 - p ^ 2) / 4 : ℝ) : ℂ)) atTop
      (𝓝 (∫ p in (0 : ℝ)..x, sameSignVolterraSource g hY p *
        besselSeries 1 ((-(x ^ 2 - p ^ 2) / 4 : ℝ) : ℂ))) := by
    simp only [intervalIntegral.integral_of_le hx.le]
    apply tendsto_integral_filter_of_dominated_convergence
      (fun _ : ℝ => x * SchwartzMap.seminorm ℂ 0 0 (sameSignVolterraQuotientSchwartz g hY) *
        Real.exp (x ^ 2 / 4))
    · filter_upwards [eventually_gt_atTop 0] with R hR
      exact ((cutoffVolterraSource_contDiff g hY hR).continuous.mul hB).aestronglyMeasurable
    · apply Eventually.of_forall
      intro R
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with p hp
      exact norm_cutoffVolterraSource_bessel_le g hY R hx.le le_rfl ⟨hp.1.le, hp.2⟩
    · exact integrableOn_const (by simp)
    · filter_upwards [ae_restrict_mem measurableSet_Ioc] with p hp
      exact (cutoffVolterraSource_tendsto g hY hp.1).mul_const _
  have ht := (cutoffVolterraSource_tendsto g hY hx).sub (hi.const_smul (x / 2))
  change Tendsto (fun R : ℝ => sameSignVolterraTransform (cutoffVolterraSource g hY R) x) atTop
    (𝓝 (sameSignVolterraTransform (sameSignVolterraSource g hY) x)) at ht
  rwa [sameSignVolterraTransform_source g hY hx] at ht

end

end Erdos287.KuznetsovRadial
end

-- Source: Erdos287/KuznetsovRadial/SameSignMixedSourceGeometry.lean (github.com/Galuisss/erdos-287-lean) ; modified
section
namespace Erdos287.KuznetsovRadial

noncomputable section

open MeasureTheory Set Filter DoubleHeight MaassPoincare HolomorphicPoincare BesselTransform
open scoped Topology


set_option maxHeartbeats 1400000 in
lemma sameSignVolterraTransform_zero_of_small {φ : ℝ → ℂ} {l U x : ℝ}
    (hcut : ∀ P, φ P ≠ 0 → l ≤ P ∧ P ≤ U) (hx : 0 < x) (hxl : x < l) :
    sameSignVolterraTransform φ x = 0 := by
  have hz (p : ℝ) (hp : p ≤ x) : φ p = 0 := by
    by_contra hn
    exact (not_le_of_gt hxl) ((hcut p hn).1.trans hp)
  have hi : (∫ p in (0 : ℝ)..x, φ p *
      besselSeries 1 ((-(x ^ 2 - p ^ 2) / 4 : ℝ) : ℂ)) = 0 := by
    rw [intervalIntegral.integral_of_le hx.le]
    apply setIntegral_eq_zero_of_forall_eq_zero
    intro p hp
    rw [hz p hp.2, zero_mul]
  rw [sameSignVolterraTransform, hz x le_rfl, hi, smul_zero, sub_zero]

set_option maxHeartbeats 1400000 in
lemma mixedPhysicalGeometricSum_eq_tsum_of_zero {u v : ℕ} (hu : 0 < u) (hv : 0 < v)
    {n m : ℕ} (hn : 0 < n) (hm : 0 < m) {l : ℝ} (hl : 0 < l) (φ : ℝ → ℂ)
    (hzero : ∀ x, 0 < x → x < l → φ x = 0) :
    mixedPhysicalGeometricSum (n := (n : ℤ)) (m := (m : ℤ)) hu hv
      (by exact_mod_cast hn.ne') (by exact_mod_cast hm.ne') hl φ =
      ∑' q : MixedModulus u v, mixedLinearGeometricTerm n m φ q := by
  classical
  symm
  apply tsum_eq_sum
  intro q hq
  have hx : mixedPhysicalArgument (n : ℤ) (m : ℤ) q < l := by
    exact lt_of_not_ge (fun h => hq ((mem_mixedPhysicalModuli_iff hu hv _ _ hl q).mpr h))
  have hz := hzero _ (mixedPhysicalArgument_pos hu (by exact_mod_cast hn.ne') (by exact_mod_cast hm.ne') q) hx
  simp only [mixedLinearGeometricTerm, hz, smul_zero, mul_zero]

set_option maxHeartbeats 1400000 in
def sameSignVolterraLinearBudget {Y : ℝ} (g : LogTest Y) (hY : 0 < Y) (X : ℝ) : ℝ :=
  SchwartzMap.seminorm ℂ 0 0 (sameSignVolterraQuotientSchwartz g hY) *
    (1 + X ^ 2 * Real.exp (X ^ 2 / 4))

set_option maxHeartbeats 1400000 in
lemma sameSignVolterraLinearBudget_nonneg {Y : ℝ} (g : LogTest Y) (hY : 0 < Y) (X : ℝ) :
    0 ≤ sameSignVolterraLinearBudget g hY X := by
  unfold sameSignVolterraLinearBudget
  have hh := apply_nonneg (SchwartzMap.seminorm ℂ 0 0) (sameSignVolterraQuotientSchwartz g hY)
  positivity

set_option maxHeartbeats 1400000 in
theorem mixed_source_geometry_tendsto {u v : ℕ} (hu : 0 < u) (hv : 0 < v)
    {n m : ℕ} (hn : 0 < n) (hm : 0 < m) {Y : ℝ} (g : LogTest Y) (hY : 0 < Y) :
    Tendsto (fun R : ℝ => mixedPhysicalGeometricSum (n := (n : ℤ)) (m := (m : ℤ)) hu hv
      (by exact_mod_cast hn.ne') (by exact_mod_cast hm.ne') (Real.exp_pos (-2 * R))
        (sameSignVolterraTransform (cutoffVolterraSource g hY R))) atTop
      (𝓝 (∑' q : MixedModulus u v, mixedLinearGeometricTerm n m
        (fun x => g.physical x - neumannProjection g x) q)) := by
  let X := 4 * Real.pi * Real.sqrt ((n : ℝ) * m)
  let C := sameSignVolterraLinearBudget g hY X
  have hC : 0 ≤ C := sameSignVolterraLinearBudget_nonneg g hY X
  have hlim : Tendsto (fun R : ℝ => ∑' q : MixedModulus u v,
      mixedLinearGeometricTerm n m (sameSignVolterraTransform (cutoffVolterraSource g hY R)) q) atTop
      (𝓝 (∑' q : MixedModulus u v, mixedLinearGeometricTerm n m
        (fun x => g.physical x - neumannProjection g x) q)) := by
    apply tendsto_tsum_of_dominated_convergence (summable_mixedLinearGeometricMajorant hv n m C)
    · intro q
      exact ((sameSignVolterraTransform_cutoffVolterraSource_tendsto g hY
        (mixedPhysicalArgument_pos hu (by exact_mod_cast hn.ne') (by exact_mod_cast hm.ne') q)).const_smul
          (1 / mixedRealModulus q : ℝ)).const_mul _
    · apply Eventually.of_forall
      intro R q
      apply norm_mixedLinearGeometricTerm_le hu hn hm hC
      intro x hx hxX
      convert norm_sameSignVolterraTransform_cutoffVolterraSource_le g hY R hx hxX using 1
      dsimp only [C, sameSignVolterraLinearBudget]
      ring
  apply hlim.congr'
  filter_upwards [eventually_gt_atTop 0] with R hR
  symm
  apply mixedPhysicalGeometricSum_eq_tsum_of_zero hu hv hn hm (Real.exp_pos (-2 * R))
  intro x hx hxl
  exact sameSignVolterraTransform_zero_of_small
    (fun p hp => cutoffVolterraSource_support g hY hR hp) hx hxl

end

end Erdos287.KuznetsovRadial
end

-- Source: Erdos287/KuznetsovRadial/SameSignOrdinarySourceGeometry.lean (github.com/Galuisss/erdos-287-lean) ; modified
section
namespace Erdos287.KuznetsovRadial

noncomputable section

open MeasureTheory Set Filter DoubleHeight MaassPoincare HolomorphicPoincare BesselTransform
open scoped Topology


set_option maxHeartbeats 1200000 in
lemma ordinaryPhysicalGeometricSum_eq_tsum_of_zero {N : ℕ}
    {n m : ℕ} (hn : 0 < n) (hm : 0 < m) {l : ℝ} (hl : 0 < l) (φ : ℝ → ℂ)
    (hzero : ∀ x, 0 < x → x < l → φ x = 0) :
    ordinaryPhysicalGeometricSum (n := (n : ℤ)) (m := (m : ℤ)) N
      (by exact_mod_cast hn.ne') (by exact_mod_cast hm.ne') hl φ =
      ∑' q : Modulus N, ordinaryLinearGeometricTerm n m φ q := by
  classical
  symm
  apply tsum_eq_sum
  intro q hq
  have hx : ordinaryPhysicalArgument (n : ℤ) (m : ℤ) q < l := by
    exact lt_of_not_ge (fun h => hq ((mem_ordinaryPhysicalModuli_iff _ _ hl q).mpr h))
  have hz := hzero _ (ordinaryPhysicalArgument_pos (by exact_mod_cast hn.ne') (by exact_mod_cast hm.ne') q) hx
  simp only [ordinaryLinearGeometricTerm, hz, smul_zero, mul_zero]

set_option maxHeartbeats 1200000 in
theorem ordinary_source_geometry_tendsto {N : ℕ}
    {n m : ℕ} (hn : 0 < n) (hm : 0 < m) {Y : ℝ} (g : LogTest Y) (hY : 0 < Y) :
    Tendsto (fun R : ℝ => ordinaryPhysicalGeometricSum (n := (n : ℤ)) (m := (m : ℤ)) N
      (by exact_mod_cast hn.ne') (by exact_mod_cast hm.ne') (Real.exp_pos (-2 * R))
        (sameSignVolterraTransform (cutoffVolterraSource g hY R))) atTop
      (𝓝 (∑' q : Modulus N, ordinaryLinearGeometricTerm n m
        (fun x => g.physical x - neumannProjection g x) q)) := by
  let X := 4 * Real.pi * Real.sqrt ((n : ℝ) * m)
  let C := sameSignVolterraLinearBudget g hY X
  have hC : 0 ≤ C := sameSignVolterraLinearBudget_nonneg g hY X
  have hlim : Tendsto (fun R : ℝ => ∑' q : Modulus N,
      ordinaryLinearGeometricTerm n m (sameSignVolterraTransform (cutoffVolterraSource g hY R)) q) atTop
      (𝓝 (∑' q : Modulus N, ordinaryLinearGeometricTerm n m
        (fun x => g.physical x - neumannProjection g x) q)) := by
    apply tendsto_tsum_of_dominated_convergence (summable_ordinaryLinearGeometricMajorant n m C)
    · intro q
      exact ((sameSignVolterraTransform_cutoffVolterraSource_tendsto g hY
        (ordinaryPhysicalArgument_pos (by exact_mod_cast hn.ne') (by exact_mod_cast hm.ne') q)).const_smul
          (1 / (q.val : ℝ) : ℝ)).const_mul _
    · apply Eventually.of_forall
      intro R q
      apply norm_ordinaryLinearGeometricTerm_le hn hm hC
      intro x hx hxX
      convert norm_sameSignVolterraTransform_cutoffVolterraSource_le g hY R hx hxX using 1
      dsimp only [C, sameSignVolterraLinearBudget]
      ring
  apply hlim.congr'
  filter_upwards [eventually_gt_atTop 0] with R hR
  symm
  apply ordinaryPhysicalGeometricSum_eq_tsum_of_zero hn hm (Real.exp_pos (-2 * R))
  intro x hx hxl
  exact sameSignVolterraTransform_zero_of_small
    (fun p hp => cutoffVolterraSource_support g hY hR hp) hx hxl

end

end Erdos287.KuznetsovRadial
end

-- Source: Erdos287/KuznetsovRadial/SameSignOrdinaryCutoffTrace.lean (github.com/Galuisss/erdos-287-lean) ; modified
section
namespace Erdos287.KuznetsovRadial

noncomputable section

open MeasureTheory Set Filter DoubleHeight MaassPoincare SpectralResolution
open scoped Topology ContDiff ComplexConjugate


set_option maxHeartbeats 1800000 in
set_option synthInstance.maxHeartbeats 200000 in
def ordinarySameSignCutoffDiagonal (φ : ℝ → ℂ) : ℂ :=
  (1 / (2 * Real.pi) : ℝ) • ∫ P in Ioi (0 : ℝ), φ P

set_option maxHeartbeats 1800000 in
set_option synthInstance.maxHeartbeats 200000 in
def ordinarySameSignCutoffGeometricSum (N : ℕ) {n m : ℤ}
    (hn : n ≠ 0) (hm : m ≠ 0) {l : ℝ} (hl : 0 < l) (φ : ℝ → ℂ) (D : ℝ) : ℂ :=
  ∑ q ∈ ordinaryPhysicalModuli N hn hm hl,
    conj (Kloosterman.sum q.val (n : ZMod q.val) (m : ZMod q.val)) * ((1 / (q.val : ℝ) : ℝ) •
      normalizedCutoffSameSignWatsonProfile φ D (ordinaryPhysicalArgument n m q))

set_option maxHeartbeats 1800000 in
set_option synthInstance.maxHeartbeats 200000 in
theorem ordinarySameSignCutoffGeometricSum_tendsto (N : ℕ) {n m : ℤ}
    (hn : n ≠ 0) (hm : m ≠ 0) {φ : ℝ → ℂ} (hφ : ContDiff ℝ ∞ φ) {l U : ℝ} (hl : 0 < l)
    (hcut : ∀ P, φ P ≠ 0 → l ≤ P ∧ P ≤ U) :
    Tendsto (ordinarySameSignCutoffGeometricSum N hn hm hl φ) atTop
      (𝓝 (ordinaryPhysicalGeometricSum N hn hm hl (sameSignVolterraTransform φ))) := by
  apply tendsto_finsetSum
  intro q hq
  have ht := (cutoffSameSignWatsonProfile_tendsto_volterra hφ hl
    (ordinaryPhysicalArgument_pos hn hm q) hcut).const_smul (Real.pi / 2 : ℝ)
  have hc : (Real.pi / 2 : ℝ) * (2 / Real.pi) = 1 := by field_simp
  simp only [smul_smul, hc, one_smul] at ht
  exact (ht.const_smul (1 / (q.val : ℝ) : ℝ)).const_mul _

set_option maxHeartbeats 1800000 in
set_option synthInstance.maxHeartbeats 200000 in
theorem nAtiveDI_ordinary_sameSign_cutoff_trace {N : ℕ} (hN : 0 < N)
    {n m : ℤ} (hn : 0 < n) (hm : 0 < m) {φ : ℝ → ℂ} (hφ : ContDiff ℝ ∞ φ)
    {l U D : ℝ} (hl : 0 < l) (hlU : l ≤ U) (hD : 0 < D)
    (hcut : ∀ P, φ P ≠ 0 → l ≤ P ∧ P ≤ U) :
    Tendsto (fun j : ℕ => inner ℂ
      (bandRadialCoefficient hN (j : ℝ) m (ne_of_gt hm))
      (complexContinuousCalculus (bandLaplacian hN (j : ℝ))
        (bandLaplacian_isSelfAdjoint hN (j : ℝ))
        (cutoffDITestProfile (operatorCoordinate (bandLaplacian hN (j : ℝ))) φ D)
        (bandRadialCoefficient hN (j : ℝ) n (ne_of_gt hn)))) atTop
      (𝓝 ((if n = m then ordinarySameSignCutoffDiagonal φ else 0) +
        ordinarySameSignCutoffGeometricSum N (ne_of_gt hn) (ne_of_gt hm) hl φ D)) := by
  let hn0 := ne_of_gt hn
  let hm0 := ne_of_gt hm
  let A := Real.log (l ^ 2 / (4 * (U + 2 * D + 1)))
  let C := Real.log (U + 2 * D + 1)
  let χ := logWindow A C
  let B := cutoffWatsonSchwartz hφ hl hD hcut
  let A₀ := -(logWindowRadius A C + 1)
  have hc : Continuous χ := (logWindow_contDiff A C).continuous
  have hs : ∀ r, χ r ≠ 0 → A₀ ≤ r ∧ r ≤ logWindowRadius A C + 1 := fun _ hr => logWindow_support hr
  have hχone : ∀ x y, B !₂[x, y] ≠ 0 → χ x = 1 := by
    intro x y hxy
    obtain ⟨ha, hb, _, _⟩ := cutoffWatsonLogKernel_support hl hD hcut hxy
    exact logWindow_eq_one ha hb
  have hψone : ∀ x y, B !₂[x, y] ≠ 0 → χ y = 1 := by
    intro x y hxy
    obtain ⟨_, _, ha, hb⟩ := cutoffWatsonLogKernel_support hl hD hcut hxy
    exact logWindow_eq_one ha hb
  have ht := nAtiveDI_ordinary_double_height_trace hN n m hn0 hm0 B hc hc
    (logWindow_hasCompactSupport A C) (logWindow_hasCompactSupport A C) hs hs hχone hψone
  let S := activeModuliFinset N (tensorHeight_pos n hn0 A₀) (tensorHeight_pos m hm0 A₀)
  have hsub : ordinaryPhysicalModuli N hn0 hm0 hl ⊆ S := by
    apply ordinaryPhysicalModuli_subset_tensor hn0 hm0 hl
    have he := cutoffWatson_window_exp_le hl hlU hD
    simpa only [A, C, A₀, neg_add_rev, sub_eq_add_neg, add_comm] using he
  have hnSign : (n.sign : ℝ) = 1 := by simp only [Int.sign_eq_one_of_pos hn, Int.cast_one]
  have hmSign : (m.sign : ℝ) = 1 := by simp only [Int.sign_eq_one_of_pos hm, Int.cast_one]
  have hgeom : (∑ q ∈ S, conj (Kloosterman.sum q.val (n : ZMod q.val) (m : ZMod q.val)) * ((1 / (q.val : ℝ) : ℝ) •
      doubleGeometricProfile B (n.sign : ℝ) (m.sign : ℝ) (ordinaryPhysicalArgument n m q))) =
      (2 / Real.pi : ℝ) • ordinarySameSignCutoffGeometricSum N hn0 hm0 hl φ D := by
    have heq : (∑ q ∈ S, conj (Kloosterman.sum q.val (n : ZMod q.val) (m : ZMod q.val)) * ((1 / (q.val : ℝ) : ℝ) •
        normalizedCutoffSameSignWatsonProfile φ D (ordinaryPhysicalArgument n m q))) = ordinarySameSignCutoffGeometricSum N hn0 hm0 hl φ D := by
      symm
      apply Finset.sum_subset hsub
      intro q hq hnq
      have hx : ordinaryPhysicalArgument n m q < l :=
        lt_of_not_ge (fun h => hnq ((mem_ordinaryPhysicalModuli_iff hn0 hm0 hl q).mpr h))
      rw [normalizedCutoffSameSignWatsonProfile_zero_of_small hl hcut D (ordinaryPhysicalArgument_pos hn0 hm0 q) hx, smul_zero, mul_zero]
    rw [← heq, Finset.smul_sum]
    apply Finset.sum_congr rfl
    intro q hq
    rw [hnSign, hmSign, doubleGeometricProfile_cutoffWatson_sameSign_normalized hφ hl hD hcut
      (ordinaryPhysicalArgument_pos hn0 hm0 q)]
    simp only [Complex.real_smul]
    ac_rfl
  have hspec (j : ℕ) : inner ℂ
      (bandRadialCoefficient hN (j : ℝ) m hm0)
      (complexContinuousCalculus (bandLaplacian hN (j : ℝ))
        (bandLaplacian_isSelfAdjoint hN (j : ℝ))
        (doubleLogKProfile (operatorCoordinate (bandLaplacian hN (j : ℝ))) B)
        (bandRadialCoefficient hN (j : ℝ) n hn0)) =
      (2 / Real.pi : ℝ) • inner ℂ
      (bandRadialCoefficient hN (j : ℝ) m hm0)
      (complexContinuousCalculus (bandLaplacian hN (j : ℝ))
        (bandLaplacian_isSelfAdjoint hN (j : ℝ))
        (cutoffDITestProfile (operatorCoordinate (bandLaplacian hN (j : ℝ))) φ D)
        (bandRadialCoefficient hN (j : ℝ) n hn0)) := by
    rw [doubleLogKProfile_cutoffWatson _ hφ hl hD hcut]
    change inner ℂ _ (((complexCFCRealMap (bandLaplacian hN (j : ℝ))
      (bandLaplacian_isSelfAdjoint hN (j : ℝ)))
      ((2 / Real.pi : ℝ) • cutoffDITestProfile (operatorCoordinate (bandLaplacian hN (j : ℝ))) φ D)) _) = _
    rw [map_smul, ContinuousLinearMap.smul_apply]
    simp only [RCLike.real_smul_eq_coe_smul (K := ℂ), inner_smul_right, smul_eq_mul]
    rfl
  change Tendsto _ atTop (𝓝 ((if n = m then doubleDiagonal B else 0) + ∑ q ∈ S, _)) at ht
  change Tendsto _ atTop (𝓝 ((if n = m then doubleDiagonal B else 0) + ∑ q ∈ S, conj (Kloosterman.sum q.val (n : ZMod q.val) (m : ZMod q.val)) *
    ((1 / (q.val : ℝ) : ℝ) • doubleGeometricProfile B (n.sign : ℝ) (m.sign : ℝ)
      (ordinaryPhysicalArgument n m q)))) at ht
  have hdiag : doubleDiagonal B = (2 / Real.pi : ℝ) • ordinarySameSignCutoffDiagonal φ := by
    rw [doubleDiagonal_cutoffWatson hφ hl hD hcut]
    unfold ordinarySameSignCutoffDiagonal
    rw [smul_smul]
    congr 1
    field_simp
  rw [hgeom, hdiag] at ht
  simp_rw [hspec] at ht
  have hcanc : (Real.pi / 2) * (2 / Real.pi) = (1 : ℝ) := by field_simp
  have hr := ht.const_smul (Real.pi / 2 : ℝ)
  simpa only [smul_add, smul_ite, smul_zero, smul_smul, hcanc, one_smul] using hr

end
end Erdos287.KuznetsovRadial
end

-- Source: Erdos287/KuznetsovRadial/SameSignCutoffEulerBudget.lean (github.com/Galuisss/erdos-287-lean) ; modified
section
namespace Erdos287.KuznetsovRadial

noncomputable section

open MeasureTheory Set Filter BesselTransform
open scoped Topology ContDiff BigOperators


set_option maxHeartbeats 900000 in
lemma abs_kCubicCoeff_global {V : ℝ} (hV : 0 ≤ V) (j : Fin 7) :
    |kCubicCoeff V j| ≤ 100 * (1 + V ^ 3) := by
  have h₃ : 0 ≤ V ^ 3 := pow_nonneg hV _
  have h₁ : V ≤ 1 + V ^ 3 := by
    rcases le_or_gt V 1 with h | h
    · linarith
    · have hh := pow_le_pow_right₀ h.le (by norm_num : (1 : ℕ) ≤ 3)
      simp only [pow_one] at hh
      linarith
  have h₂ : V ^ 2 ≤ 1 + V ^ 3 := by
    rcases le_or_gt V 1 with h | h
    · have hh : V ^ 2 ≤ 1 := by simpa using pow_le_pow_left₀ hV h 2
      linarith
    · have hh := pow_le_pow_right₀ h.le (by norm_num : (2 : ℕ) ≤ 3)
      linarith
  fin_cases j <;> simp only [kCubicCoeff] <;> apply abs_le.mpr <;> constructor <;>
    nlinarith [sq_nonneg V]

set_option maxHeartbeats 900000 in
def cutoffCubicMajorant (F : SchwartzMap ℝ ℂ) (u : ℝ) : ℝ :=
  100 * (1 + Real.exp (6 * u)) * ∑ j : Fin 7, cutoffMellinMajorant F (j : ℕ) u

set_option maxHeartbeats 900000 in
lemma cutoffCubicMajorant_nonneg (F : SchwartzMap ℝ ℂ) (u : ℝ) : 0 ≤ cutoffCubicMajorant F u := by
  apply mul_nonneg (by positivity)
  exact Finset.sum_nonneg (fun j _ => cutoffMellinMajorant_nonneg F j u)

set_option maxHeartbeats 900000 in
theorem norm_kTestOperator_cube_cutoffMellinSource_le (F : SchwartzMap ℝ ℂ) {R : ℝ}
    (hR : 1 ≤ R) (u : ℝ) :
    ‖kTestOperator (kTestOperator (kTestOperator (cutoffMellinSource F R))) u‖ ≤ cutoffCubicMajorant F u := by
  rw [kTestOperator_cube_coefficients (cutoffMellinSource_contDiff F R)]
  have hv : (Real.exp u ^ 2) ^ 3 = Real.exp (6 * u) := by
    rw [← pow_mul, ← Real.exp_nat_mul]
    congr 1
  calc
    _ ≤ ∑ j : Fin 7, ‖(kCubicCoeff (Real.exp u ^ 2) j : ℂ) *
        iteratedDeriv (j : ℕ) (cutoffMellinSource F R) u‖ := norm_sum_le _ _
    _ ≤ ∑ j : Fin 7, (100 * (1 + Real.exp (6 * u))) * cutoffMellinMajorant F j u := by
      apply Finset.sum_le_sum
      intro j _
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
      have hb := abs_kCubicCoeff_global (sq_nonneg (Real.exp u)) j
      rw [hv] at hb
      exact mul_le_mul hb (norm_iteratedDeriv_cutoffMellinSource_le F hR j u) (norm_nonneg _) (by positivity)
    _ = _ := by rw [← Finset.mul_sum]; rfl

set_option maxHeartbeats 900000 in
theorem integrable_weighted_cutoffCubicMajorant (F : SchwartzMap ℝ ℂ) :
    Integrable (fun u : ℝ => Real.exp (-u / 2) * cutoffCubicMajorant F u) := by
  have he (u : ℝ) : Real.exp (-u / 2) * cutoffCubicMajorant F u =
      100 * ((∑ j : Fin 7, Real.exp (((0 : ℝ) - 1 / 2) * u) * cutoffMellinMajorant F j u) +
        ∑ j : Fin 7, Real.exp (((6 : ℝ) - 1 / 2) * u) * cutoffMellinMajorant F j u) := by
    simp only [cutoffCubicMajorant, ← Finset.mul_sum]
    rw [show ((0 : ℝ) - 1 / 2) * u = -u / 2 by ring,
      show ((6 : ℝ) - 1 / 2) * u = -u / 2 + 6 * u by ring, Real.exp_add]
    ring
  simp_rw [he]
  have hi := ((integrable_finsetSum (Finset.univ : Finset (Fin 7))
    (fun j _ => integrable_weighted_cutoffMellinMajorant F 0 j)).add
    (integrable_finsetSum (Finset.univ : Finset (Fin 7))
      (fun j _ => integrable_weighted_cutoffMellinMajorant F 6 j))).const_mul 100
  simpa only [Pi.add_apply, Nat.cast_zero, Nat.cast_ofNat] using hi

set_option maxHeartbeats 900000 in
def cutoffWeightedKBudget (F : SchwartzMap ℝ ℂ) : ℝ :=
  (∫ u : ℝ, Real.exp (-u / 2) * cutoffMellinMajorant F 0 u) +
    ∫ u : ℝ, Real.exp (-u / 2) * cutoffCubicMajorant F u

set_option maxHeartbeats 900000 in
theorem cutoff_weighted_K_budget (F : SchwartzMap ℝ ℂ) {R : ℝ} (hR : 1 ≤ R) :
    weightedKTestMass (cutoffMellinSource F R) +
      weightedKTestMass (kTestOperator (kTestOperator (kTestOperator (cutoffMellinSource F R)))) ≤
        cutoffWeightedKBudget F := by
  have hi0 : Integrable (fun u : ℝ => Real.exp (-u / 2) * cutoffMellinMajorant F 0 u) := by
    simpa only [Nat.cast_zero, zero_sub, neg_mul, one_div_mul_eq_div, neg_div] using
      integrable_weighted_cutoffMellinMajorant F 0 0
  have hi3 := integrable_weighted_cutoffCubicMajorant F
  have hpoint0 (u : ℝ) : Real.exp (-u / 2) * ‖cutoffMellinSource F R u‖ ≤
      Real.exp (-u / 2) * cutoffMellinMajorant F 0 u := by
    exact mul_le_mul_of_nonneg_left (norm_iteratedDeriv_cutoffMellinSource_le F hR 0 u) (Real.exp_pos _).le
  have hpoint3 (u : ℝ) : Real.exp (-u / 2) *
      ‖kTestOperator (kTestOperator (kTestOperator (cutoffMellinSource F R))) u‖ ≤
        Real.exp (-u / 2) * cutoffCubicMajorant F u :=
    mul_le_mul_of_nonneg_left (norm_kTestOperator_cube_cutoffMellinSource_le F hR u) (Real.exp_pos _).le
  have hc0 : Continuous (fun u : ℝ => Real.exp (-u / 2) * ‖cutoffMellinSource F R u‖) :=
    (by fun_prop : Continuous (fun u : ℝ => Real.exp (-u / 2))).mul (cutoffMellinSource_contDiff F R).continuous.norm
  have hc3 : Continuous (fun u : ℝ => Real.exp (-u / 2) *
      ‖kTestOperator (kTestOperator (kTestOperator (cutoffMellinSource F R))) u‖) :=
    (by fun_prop : Continuous (fun u : ℝ => Real.exp (-u / 2))).mul
      (kTestOperator_smooth (kTestOperator_smooth (kTestOperator_smooth (cutoffMellinSource_contDiff F R)))).continuous.norm
  have hf0 := hi0.mono' hc0.aestronglyMeasurable (Eventually.of_forall (fun u => by
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    exact hpoint0 u))
  have hf3 := hi3.mono' hc3.aestronglyMeasurable (Eventually.of_forall (fun u => by
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    exact hpoint3 u))
  exact add_le_add (integral_mono hf0 hi0 hpoint0) (integral_mono hf3 hi3 hpoint3)

set_option maxHeartbeats 900000 in
lemma cutoffVolterraSource_exp_eq_mellin {Y : ℝ} (g : LogTest Y) (hY : 0 < Y) (R u : ℝ) :
    cutoffVolterraSource g hY R (Real.exp u) =
      cutoffMellinSource (sameSignVolterraQuotientSchwartz g hY) R u := by
  simp only [cutoffVolterraSource, physicalLogCutoff, if_pos (Real.exp_pos u), Real.log_exp,
    sameSignVolterraSource_eq_mul_quotient, cutoffMellinSource, mellinLogSource]

end

end Erdos287.KuznetsovRadial
end

-- Source: Erdos287/KuznetsovRadial/SameSignCutoffRegularDecay.lean (github.com/Galuisss/erdos-287-lean) ; modified
section
namespace Erdos287.KuznetsovRadial

noncomputable section

open MeasureTheory Set Filter BesselTransform
open scoped Topology


set_option maxHeartbeats 700000 in
theorem norm_oppositeLogIntegral_cutoffMellinSource_le (F : SchwartzMap ℝ ℂ) {R : ℝ}
    (hR : 1 ≤ R) (t : ℝ) :
    ‖oppositeLogIntegral (cutoffMellinSource F R) t‖ ≤
      (1024 * Real.exp Real.pi * cutoffWeightedKBudget F) / (1 + |t|) ^ 4 := by
  apply (oppositeLogIntegral_weighted_decay (cutoffMellinSource_contDiff F R)
    (cutoffMellinSource_hasCompactSupport F (zero_lt_one.trans_le hR).ne') t).trans
  apply div_le_div_of_nonneg_right _ (by positivity)
  exact mul_le_mul_of_nonneg_left (cutoff_weighted_K_budget F hR) (by positivity)

set_option maxHeartbeats 700000 in
lemma oppositeSignTransform_cutoffVolterraSource_eq_log {Y : ℝ} (g : LogTest Y) (hY : 0 < Y)
    (R t : ℝ) :
    oppositeSignTransform (cutoffVolterraSource g hY R) (t : ℂ) =
      oppositeLogIntegral (cutoffMellinSource (sameSignVolterraQuotientSchwartz g hY) R) t := by
  have hs := integral_comp_exp (fun x : ℝ => BesselTransform.K (2 * Complex.I * (t : ℂ)) x *
    (cutoffVolterraSource g hY R x / (x : ℂ)))
  rw [oppositeSignTransform, ← hs, ← integral_const_mul]
  unfold oppositeLogIntegral
  apply integral_congr_ae
  apply Eventually.of_forall
  intro u
  dsimp only
  rw [cutoffVolterraSource_exp_eq_mellin]
  simp only [oppositeSignKernel, Complex.real_smul]
  field_simp [Complex.ofReal_ne_zero.mpr (Real.exp_pos u).ne']
  <;> ring

set_option maxHeartbeats 700000 in
theorem norm_oppositeSignTransform_cutoffVolterraSource_le {Y : ℝ} (g : LogTest Y) (hY : 0 < Y)
    {R : ℝ} (hR : 1 ≤ R) (t : ℝ) :
    ‖oppositeSignTransform (cutoffVolterraSource g hY R) (t : ℂ)‖ ≤
      (1024 * Real.exp Real.pi * cutoffWeightedKBudget (sameSignVolterraQuotientSchwartz g hY)) /
        (1 + |t|) ^ 4 := by
  rw [oppositeSignTransform_cutoffVolterraSource_eq_log]
  exact norm_oppositeLogIntegral_cutoffMellinSource_le _ hR t

end

end Erdos287.KuznetsovRadial
end

-- Source: Erdos287/KuznetsovRadial/SameSignWeightedKFifth.lean (github.com/Galuisss/erdos-287-lean) ; modified
section
namespace Erdos287.KuznetsovRadial

noncomputable section

open MeasureTheory Set Filter BesselTransform
open scoped Topology ContDiff


set_option maxHeartbeats 700000 in
lemma fifth_from_six_frequency_loss {s : ℝ} (hs : 1 ≤ s) :
    (2 * s)⁻¹ ^ 6 * s ≤ (1 / 2 : ℝ) / (1 + s) ^ 5 := by
  have hp : 0 < s := zero_lt_one.trans_le hs
  apply (le_div_iff₀ (by positivity : 0 < (1 + s) ^ 5)).mpr
  calc
    _ ≤ ((2 * s)⁻¹ ^ 6 * s) * (2 * s) ^ 5 :=
      mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (by positivity : 0 ≤ 1 + s) (by linarith : 1 + s ≤ 2 * s) 5) (by positivity)
    _ = _ := by field_simp
      <;> ring

set_option maxHeartbeats 700000 in
theorem oppositeLogIntegral_weighted_fifth_decay {f : ℝ → ℂ} (hf : ContDiff ℝ ∞ f)
    (hc : HasCompactSupport f) (t : ℝ) :
    ‖oppositeLogIntegral f t‖ ≤
      (2048 * Real.exp Real.pi * (weightedKTestMass f +
        weightedKTestMass (kTestOperator (kTestOperator (kTestOperator f))))) / (1 + |t|) ^ 5 := by
  let F := kTestOperator (kTestOperator (kTestOperator f))
  have hFs := kTestOperator_smooth (kTestOperator_smooth (kTestOperator_smooth hf))
  have hFc := kTestOperator_compact (kTestOperator_compact (kTestOperator_compact hc))
  have hB0 := weightedKTestMass_nonneg f
  have hB6 := weightedKTestMass_nonneg F
  rcases le_total |t| 1 with ht | ht
  · have hs : Real.sqrt (1 + |t|) ≤ 2 := (Real.sqrt_le_iff).mpr ⟨by norm_num, by linarith⟩
    have hb := oppositeLogIntegral_weighted_bound f (integrable_weightedKTest hf.continuous hc) t
    have hb' : ‖oppositeLogIntegral f t‖ ≤ 64 * Real.exp Real.pi * weightedKTestMass f := by
      apply hb.trans
      have hh := mul_le_mul_of_nonneg_left hs
        (show 0 ≤ 32 * Real.exp Real.pi * weightedKTestMass f by positivity)
      convert hh using 1 <;> ring
    have hden : (1 + |t|) ^ 5 ≤ (32 : ℝ) := by
      calc
        _ ≤ (2 : ℝ) ^ 5 := pow_le_pow_left₀ (by positivity) (by linarith) 5
        _ = _ := by norm_num
    apply (le_div_iff₀ (by positivity : 0 < (1 + |t|) ^ 5)).mpr
    have hh := mul_le_mul hb' hden (by positivity) (by positivity)
    dsimp only [F] at *
    nlinarith [mul_nonneg (Real.exp_pos Real.pi).le hB6]
  · have hs : Real.sqrt (1 + |t|) ≤ 2 * |t| := by
      apply (Real.sqrt_le_iff).mpr
      constructor
      · positivity
      · nlinarith [sq_nonneg (|t| - 1)]
    have hb := oppositeLogIntegral_weighted_bound F (integrable_weightedKTest hFs.continuous hFc) t
    have hb' : ‖oppositeLogIntegral F t‖ ≤ 64 * Real.exp Real.pi * |t| * weightedKTestMass F := by
      apply hb.trans
      have hh := mul_le_mul_of_nonneg_left hs
        (show 0 ≤ 32 * Real.exp Real.pi * weightedKTestMass F by positivity)
      convert hh using 1 <;> ring
    have ht0 : t ≠ 0 := by intro hh; subst t; norm_num at ht
    rw [oppositeLogIntegral_six_parts hf hc ht0, norm_mul, norm_pow, norm_inv,
      Complex.norm_real, Real.norm_eq_abs, abs_mul]
    norm_num only [abs_of_pos (show (0 : ℝ) < 2 by norm_num)]
    calc
      _ ≤ (2 * |t|)⁻¹ ^ 6 * (64 * Real.exp Real.pi * |t| * weightedKTestMass F) :=
        mul_le_mul_of_nonneg_left hb' (by positivity)
      _ = (64 * Real.exp Real.pi * weightedKTestMass F) * ((2 * |t|)⁻¹ ^ 6 * |t|) := by ring
      _ ≤ (64 * Real.exp Real.pi * weightedKTestMass F) * ((1 / 2 : ℝ) / (1 + |t|) ^ 5) :=
        mul_le_mul_of_nonneg_left (fifth_from_six_frequency_loss ht) (by positivity)
      _ = (32 * Real.exp Real.pi * weightedKTestMass F) / (1 + |t|) ^ 5 := by ring
      _ ≤ _ := by
        apply div_le_div_of_nonneg_right _ (by positivity)
        dsimp only [F] at *
        nlinarith [mul_nonneg (Real.exp_pos Real.pi).le hB0,
          mul_nonneg (Real.exp_pos Real.pi).le hB6]

set_option maxHeartbeats 700000 in
theorem norm_oppositeSignTransform_cutoffVolterraSource_fifth {Y : ℝ} (g : LogTest Y) (hY : 0 < Y)
    {R : ℝ} (hR : 1 ≤ R) (t : ℝ) :
    ‖oppositeSignTransform (cutoffVolterraSource g hY R) (t : ℂ)‖ ≤
      (2048 * Real.exp Real.pi * cutoffWeightedKBudget (sameSignVolterraQuotientSchwartz g hY)) /
        (1 + |t|) ^ 5 := by
  rw [oppositeSignTransform_cutoffVolterraSource_eq_log]
  apply (oppositeLogIntegral_weighted_fifth_decay (cutoffMellinSource_contDiff _ R)
    (cutoffMellinSource_hasCompactSupport _ (zero_lt_one.trans_le hR).ne') t).trans
  apply div_le_div_of_nonneg_right _ (by positivity)
  exact mul_le_mul_of_nonneg_left (cutoff_weighted_K_budget _ hR) (by positivity)

end

end Erdos287.KuznetsovRadial
end

-- Source: Erdos287/KuznetsovRadial/SameSignDilatedFifth.lean (github.com/Galuisss/erdos-287-lean) ; modified
section
namespace Erdos287.KuznetsovRadial

noncomputable section

open MeasureTheory Set Filter BesselTransform
open scoped Topology ContDiff BigOperators


set_option maxHeartbeats 1000000 in
lemma weighted_translate_eq (H : ℝ → ℝ) (b : ℝ) :
    (∫ u : ℝ, Real.exp (-u / 2) * H (u - b)) =
      Real.exp (-b / 2) * ∫ u : ℝ, Real.exp (-u / 2) * H u := by
  have he (u : ℝ) : Real.exp (-u / 2) * H (u - b) =
      Real.exp (-b / 2) * (Real.exp (-(u - b) / 2) * H (u - b)) := by
    rw [← mul_assoc, ← Real.exp_add]
    congr 2
    ring
  simp_rw [he]
  rw [integral_const_mul]
  congr 1
  exact integral_sub_right_eq_self (fun u : ℝ => Real.exp (-u / 2) * H u) b

set_option maxHeartbeats 1000000 in
lemma integrable_weighted_translate {H : ℝ → ℝ}
    (hH : Integrable (fun u : ℝ => Real.exp (-u / 2) * H u)) (b : ℝ) :
    Integrable (fun u : ℝ => Real.exp (-u / 2) * H (u - b)) := by
  convert (hH.comp_sub_right b).const_mul (Real.exp (-b / 2)) using 1
  funext u
  rw [← mul_assoc, ← Real.exp_add]
  congr 2
  ring

set_option maxHeartbeats 1000000 in
lemma weighted_translate_le {H : ℝ → ℝ} (hH : ∀ u, 0 ≤ H u) {b : ℝ} (hb : 0 ≤ b) :
    (∫ u : ℝ, Real.exp (-u / 2) * H (u - b)) ≤
      ∫ u : ℝ, Real.exp (-u / 2) * H u := by
  rw [weighted_translate_eq]
  exact mul_le_of_le_one_left (integral_nonneg (fun u => mul_nonneg (Real.exp_pos _).le (hH u)))
    (Real.exp_le_one_iff.mpr (by linarith))

set_option maxHeartbeats 1000000 in
lemma norm_kTestOperator_cube_translated_cutoffMellinSource_le
    (F : SchwartzMap ℝ ℂ) {R c : ℝ} (hR : 1 ≤ R) (hc : 1 ≤ c) (u : ℝ) :
    ‖kTestOperator (kTestOperator (kTestOperator
      (translatedLogProfile (cutoffMellinSource F R) (Real.log c)))) u‖ ≤
      c ^ 6 * cutoffCubicMajorant F (u - Real.log c) := by
  have hc0 : 0 < c := zero_lt_one.trans_le hc
  have hc6 : 1 ≤ c ^ 6 := one_le_pow₀ hc
  have he : Real.exp u = c * Real.exp (u - Real.log c) := by
    rw [Real.exp_sub, Real.exp_log hc0]
    field_simp
  have hv : (Real.exp u ^ 2) ^ 3 = c ^ 6 * Real.exp (6 * (u - Real.log c)) := by
    rw [← pow_mul, he, mul_pow]
    congr 1
    rw [← Real.exp_nat_mul]
    congr 1
  rw [kTestOperator_cube_coefficients
    (translatedLogProfile_smooth (cutoffMellinSource_contDiff F R) (Real.log c))]
  calc
    _ ≤ ∑ j : Fin 7, ‖(kCubicCoeff (Real.exp u ^ 2) j : ℂ) *
        iteratedDeriv (j : ℕ) (translatedLogProfile (cutoffMellinSource F R) (Real.log c)) u‖ :=
      norm_sum_le _ _
    _ ≤ ∑ j : Fin 7, (c ^ 6 * (100 * (1 + Real.exp (6 * (u - Real.log c))))) *
        cutoffMellinMajorant F j (u - Real.log c) := by
      apply Finset.sum_le_sum
      intro j _
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, iteratedDeriv_translatedLogProfile]
      have hb := abs_kCubicCoeff_global (sq_nonneg (Real.exp u)) j
      rw [hv] at hb
      have hcoeff : |kCubicCoeff (Real.exp u ^ 2) j| ≤
          c ^ 6 * (100 * (1 + Real.exp (6 * (u - Real.log c)))) := by nlinarith
      exact mul_le_mul hcoeff (norm_iteratedDeriv_cutoffMellinSource_le F hR j _)
        (norm_nonneg _) (by positivity)
    _ = _ := by rw [← Finset.mul_sum]; unfold cutoffCubicMajorant; ring

set_option maxHeartbeats 1000000 in
theorem translated_cutoff_weighted_K_budget (F : SchwartzMap ℝ ℂ) {R c : ℝ}
    (hR : 1 ≤ R) (hc : 1 ≤ c) :
    weightedKTestMass (translatedLogProfile (cutoffMellinSource F R) (Real.log c)) +
      weightedKTestMass (kTestOperator (kTestOperator (kTestOperator
        (translatedLogProfile (cutoffMellinSource F R) (Real.log c))))) ≤
      c ^ 6 * cutoffWeightedKBudget F := by
  let f := translatedLogProfile (cutoffMellinSource F R) (Real.log c)
  have hb : 0 ≤ Real.log c := Real.log_nonneg hc
  have hc6 : 1 ≤ c ^ 6 := one_le_pow₀ hc
  have hi0 : Integrable (fun u : ℝ => Real.exp (-u / 2) * cutoffMellinMajorant F 0 u) := by
    simpa only [Nat.cast_zero, zero_sub, neg_mul, one_div_mul_eq_div, neg_div] using
      integrable_weighted_cutoffMellinMajorant F 0 0
  have hi3 := integrable_weighted_cutoffCubicMajorant F
  have hf := translatedLogProfile_smooth (cutoffMellinSource_contDiff F R) (Real.log c)
  have hfcomp := translatedLogProfile_compact (cutoffMellinSource_hasCompactSupport F
    (zero_lt_one.trans_le hR).ne') (Real.log c)
  have hmass0 : weightedKTestMass f ≤ ∫ u : ℝ, Real.exp (-u / 2) * cutoffMellinMajorant F 0 u := by
    apply (integral_mono (integrable_weightedKTest hf.continuous hfcomp)
      (integrable_weighted_translate hi0 (Real.log c)) (fun u => ?_)).trans
      (weighted_translate_le (cutoffMellinMajorant_nonneg F 0) hb)
    exact mul_le_mul_of_nonneg_left (norm_iteratedDeriv_cutoffMellinSource_le F hR 0 _)
      (Real.exp_pos _).le
  have hmass3 : weightedKTestMass (kTestOperator (kTestOperator (kTestOperator f))) ≤
      c ^ 6 * ∫ u : ℝ, Real.exp (-u / 2) * cutoffCubicMajorant F u := by
    calc
      _ ≤ ∫ u : ℝ, c ^ 6 * (Real.exp (-u / 2) * cutoffCubicMajorant F (u - Real.log c)) := by
        apply integral_mono
          (integrable_weightedKTest
            (kTestOperator_smooth (kTestOperator_smooth (kTestOperator_smooth hf))).continuous
            (kTestOperator_compact (kTestOperator_compact (kTestOperator_compact hfcomp))))
          ((integrable_weighted_translate hi3 (Real.log c)).const_mul (c ^ 6))
        intro u
        have hh := mul_le_mul_of_nonneg_left
          (norm_kTestOperator_cube_translated_cutoffMellinSource_le F hR hc u) (Real.exp_pos (-u / 2)).le
        convert hh using 1 <;> ring
      _ = c ^ 6 * ∫ u : ℝ, Real.exp (-u / 2) * cutoffCubicMajorant F (u - Real.log c) :=
        integral_const_mul _ _
      _ ≤ _ := mul_le_mul_of_nonneg_left
        (weighted_translate_le (cutoffCubicMajorant_nonneg F) hb) (by positivity)
  have hI0 : 0 ≤ ∫ u : ℝ, Real.exp (-u / 2) * cutoffMellinMajorant F 0 u :=
    integral_nonneg (fun u => mul_nonneg (Real.exp_pos _).le (cutoffMellinMajorant_nonneg F 0 u))
  exact (add_le_add (hmass0.trans (le_mul_of_one_le_left hI0 hc6)) hmass3).trans_eq (by
    dsimp only [cutoffWeightedKBudget]
    ring)

set_option maxHeartbeats 1000000 in
lemma oppositeSignTransform_dilate_eq_logProfile (φ : ℝ → ℂ) (s t : ℝ) :
    oppositeSignTransform (dilateDITest φ s) (t : ℂ) =
      (1 / inverseWatsonRoot s : ℝ) • oppositeLogIntegral
        (translatedLogProfile (fun u => φ (Real.exp u)) (Real.log (inverseWatsonRoot s))) t := by
  let c := inverseWatsonRoot s
  have hc : 0 < c := inverseWatsonRoot_pos s
  rw [oppositeSignTransform, ← integral_const_mul]
  calc
    _ = ∫ x in Ioi (0 : ℝ), x⁻¹ • ((1 / c : ℝ) •
        (oppositeSignKernel (t : ℂ) (Real.exp (Real.log x)) *
          translatedLogProfile (fun u => φ (Real.exp u)) (Real.log c) (Real.log x))) := by
      apply setIntegral_congr_fun measurableSet_Ioi
      intro x hx
      simp only [dilateDITest, translatedLogProfile, Real.exp_sub, Real.exp_log hx,
        Real.exp_log hc, oppositeSignKernel, Complex.real_smul]
      dsimp only [c]
      push_cast
      field_simp
      <;> ring
    _ = ∫ u : ℝ, (1 / c : ℝ) • (oppositeSignKernel (t : ℂ) (Real.exp u) *
        translatedLogProfile (fun u => φ (Real.exp u)) (Real.log c) u) := by
      exact integral_comp_log_Ioi_zero (fun u : ℝ => (1 / c : ℝ) •
        (oppositeSignKernel (t : ℂ) (Real.exp u) *
          translatedLogProfile (fun u => φ (Real.exp u)) (Real.log c) u))
    _ = _ := by rw [integral_smul]; rfl

set_option maxHeartbeats 1000000 in
def sameSignDilationFifthBudget {Y : ℝ} (g : LogTest Y) (hY : 0 < Y) : ℝ :=
  2048 * Real.exp Real.pi * cutoffWeightedKBudget (sameSignVolterraQuotientSchwartz g hY)

set_option maxHeartbeats 1000000 in
lemma sameSignDilationFifthBudget_nonneg {Y : ℝ} (g : LogTest Y) (hY : 0 < Y) :
    0 ≤ sameSignDilationFifthBudget g hY := by
  have hh := cutoff_weighted_K_budget (sameSignVolterraQuotientSchwartz g hY) (R := 1) (le_refl _)
  have h0 := weightedKTestMass_nonneg (cutoffMellinSource (sameSignVolterraQuotientSchwartz g hY) 1)
  have h3 := weightedKTestMass_nonneg (kTestOperator (kTestOperator (kTestOperator
    (cutoffMellinSource (sameSignVolterraQuotientSchwartz g hY) 1))))
  unfold sameSignDilationFifthBudget
  have : 0 ≤ cutoffWeightedKBudget (sameSignVolterraQuotientSchwartz g hY) := by linarith
  positivity

set_option maxHeartbeats 1000000 in
theorem norm_oppositeSignTransform_dilate_cutoffVolterraSource_fifth
    {Y : ℝ} (g : LogTest Y) (hY : 0 < Y) {R : ℝ} (hR : 1 ≤ R) (s t : ℝ) :
    ‖oppositeSignTransform (dilateDITest (cutoffVolterraSource g hY R) s) (t : ℂ)‖ ≤
      sameSignDilationFifthBudget g hY * inverseWatsonRoot s ^ 6 / (1 + |t|) ^ 5 := by
  rw [oppositeSignTransform_dilate_eq_logProfile]
  simp_rw [cutoffVolterraSource_exp_eq_mellin]
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos (one_div_pos.mpr (inverseWatsonRoot_pos s))]
  have hc := inverseWatsonRoot_ge_one s
  have hf := translatedLogProfile_smooth
    (cutoffMellinSource_contDiff (sameSignVolterraQuotientSchwartz g hY) R)
    (Real.log (inverseWatsonRoot s))
  have hcomp := translatedLogProfile_compact
    (cutoffMellinSource_hasCompactSupport (sameSignVolterraQuotientSchwartz g hY)
      (zero_lt_one.trans_le hR).ne') (Real.log (inverseWatsonRoot s))
  have hh := (oppositeLogIntegral_weighted_fifth_decay hf hcomp t).trans
    (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
      (translated_cutoff_weighted_K_budget (sameSignVolterraQuotientSchwartz g hY) hR hc)
      (by positivity : 0 ≤ 2048 * Real.exp Real.pi)) (by positivity))
  have hinv : 1 / inverseWatsonRoot s ≤ 1 := (div_le_one (inverseWatsonRoot_pos s)).mpr hc
  calc
    _ ≤ ‖oppositeLogIntegral (translatedLogProfile
        (cutoffMellinSource (sameSignVolterraQuotientSchwartz g hY) R)
        (Real.log (inverseWatsonRoot s))) t‖ := mul_le_of_le_one_left (norm_nonneg _) hinv
    _ ≤ _ := by convert hh using 1 <;> dsimp only [sameSignDilationFifthBudget] <;> ring

variable {KSpace : Type*} [TopologicalSpace KSpace] [CompactSpace KSpace]

set_option maxHeartbeats 1000000 in
theorem diTestProfile_dilate_cutoffVolterraSource_regular_fifth_bound
    (q : C(KSpace, ℝ)) {Y : ℝ} (g : LogTest Y) (hY : 0 < Y)
    {R : ℝ} (hR : 1 ≤ R) (s : ℝ) (r : KSpace) (hr : 1 / 4 ≤ q r) :
    ‖diTestProfile q (dilateDITest (cutoffVolterraSource g hY R) s) r‖ ≤
      (Real.pi / 2 * sameSignDilationFifthBudget g hY) * inverseWatsonRoot s ^ 6 *
        fifthRegularSurfaceWeight (q r) := by
  have hR0 : 0 < R := zero_lt_one.trans_le hR
  have hφ := (cutoffVolterraSource_contDiff g hY hR0).continuous
  have hcut : ∀ P, cutoffVolterraSource g hY R P ≠ 0 →
      Real.exp (-2 * R) ≤ P ∧ P ≤ Real.exp (2 * R) :=
    fun P hP => cutoffVolterraSource_support g hY hR0 hP
  have hroot := inverseWatsonRoot_pos s
  rw [diTestProfile_regular_eq q (dilateDITest_continuous hφ s)
    (mul_pos (Real.exp_pos _) hroot) (dilateDITest_support hcut s) r hr, norm_smul,
    Real.norm_eq_abs, abs_of_pos (div_pos Real.pi_pos (mul_pos (by norm_num) (Real.cosh_pos _)))]
  have hh := mul_le_mul_of_nonneg_left
    (norm_oppositeSignTransform_dilate_cutoffVolterraSource_fifth g hY hR s
      (Real.sqrt (q r - 1 / 4)))
    (show 0 ≤ Real.pi / (2 * Real.cosh (Real.pi * Real.sqrt (q r - 1 / 4))) by positivity)
  rw [abs_of_nonneg (Real.sqrt_nonneg _)] at hh
  convert hh using 1 <;>
    simp only [fifthRegularSurfaceWeight, SpectralProbe.regularSurfaceWeight, div_eq_mul_inv] <;> ring

end

end Erdos287.KuznetsovRadial
end

-- Source: Erdos287/KuznetsovRadial/SameSignCutoffFifth.lean (github.com/Galuisss/erdos-287-lean) ; modified
section
namespace Erdos287.KuznetsovRadial

noncomputable section

open MeasureTheory Set Filter BesselTransform
open scoped Topology


variable {KSpace : Type*} [TopologicalSpace KSpace] [CompactSpace KSpace]

set_option maxHeartbeats 1000000 in
def sameSignCutoffFifthBudget {Y : ℝ} (g : LogTest Y) (hY : 0 < Y) : ℝ :=
  (Real.pi / 2 * sameSignDilationFifthBudget g hY) *
    ∫ s : ℝ, (1 + |s|) ^ 6 * ‖watsonCutoffDensity s‖

set_option maxHeartbeats 1000000 in
lemma sameSignCutoffFifthBudget_nonneg {Y : ℝ} (g : LogTest Y) (hY : 0 < Y) :
    0 ≤ sameSignCutoffFifthBudget g hY := by
  exact mul_nonneg (mul_nonneg (by positivity) (sameSignDilationFifthBudget_nonneg g hY))
    (integral_nonneg (fun s => mul_nonneg (by positivity) (norm_nonneg _)))

set_option maxHeartbeats 1000000 in
theorem sameSignCutoffDITestProfile_regular_fifth_bound (q : C(KSpace, ℝ)) {Y R D : ℝ} (g : LogTest Y)
    (hY : 0 < Y) (hR : 1 ≤ R)
    (hD : 1 ≤ D) (r : KSpace) (hr : 1 / 4 ≤ q r) :
    ‖cutoffDITestProfile q (cutoffVolterraSource g hY R) D r‖ ≤
      sameSignCutoffFifthBudget g hY * fifthRegularSurfaceWeight (q r) := by
  have hR0 : 0 < R := zero_lt_one.trans_le hR
  have hφ := (cutoffVolterraSource_contDiff g hY hR0).continuous
  have hlφ := Real.exp_pos (-2 * R)
  have hcut : ∀ P, (cutoffVolterraSource g hY R) P ≠ 0 → Real.exp (-2 * R) ≤ P ∧ P ≤ Real.exp (2 * R) :=
    fun P hP => cutoffVolterraSource_support g hY hR0 hP
  have hi := integrable_kTestProfile_dilation_average q hφ hlφ hcut D
  rw [cutoffDITestProfile_eq_dilation_average q hφ hlφ hcut (by linarith), ← integral_smul]
  have htwo : (fun s : ℝ => (2 : ℝ) • (watsonCutoffDensity s •
      kTestProfile (doubleOrderCoordinate q) (dilateDITest (cutoffVolterraSource g hY R) (s / D)))) =
      fun s : ℝ => watsonCutoffDensity s • diTestProfile q (dilateDITest (cutoffVolterraSource g hY R) (s / D)) := by
    funext s
    exact smul_comm _ _ _
  have hi2 := hi.smul (2 : ℝ)
  change Integrable (fun s : ℝ => (2 : ℝ) • (watsonCutoffDensity s •
    kTestProfile (doubleOrderCoordinate q) (dilateDITest (cutoffVolterraSource g hY R) (s / D)))) at hi2
  rw [htwo] at hi2
  rw [htwo, ContinuousMap.integral_apply hi2]
  let C := (Real.pi / 2 * sameSignDilationFifthBudget g hY) * fifthRegularSurfaceWeight (q r)
  have hC : 0 ≤ C := mul_nonneg (mul_nonneg (by positivity) (sameSignDilationFifthBudget_nonneg g hY))
    (fifthRegularSurfaceWeight_nonneg _)
  calc
    _ ≤ ∫ s : ℝ, ((1 + |s|) ^ 6 * ‖watsonCutoffDensity s‖) * C := by
      apply norm_integral_le_of_norm_le ((watsonCutoffDensity_polynomial_integrable 6).mul_const C)
      apply Eventually.of_forall
      intro s
      simp only [ContinuousMap.smul_apply, norm_mul, smul_eq_mul]
      have hb := diTestProfile_dilate_cutoffVolterraSource_regular_fifth_bound q g hY hR (s / D) r hr
      have hp := pow_le_pow_left₀ (inverseWatsonRoot_pos (s / D)).le (inverseWatsonRoot_div_le hD s) 6
      calc
        _ ≤ ‖watsonCutoffDensity s‖ * (C * inverseWatsonRoot (s / D) ^ 6) := by
          apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
          simpa only [C, mul_assoc, mul_left_comm, mul_comm] using hb
        _ ≤ ‖watsonCutoffDensity s‖ * (C * (1 + |s|) ^ 6) := by gcongr
        _ = _ := by ring
    _ = _ := by rw [integral_mul_const]; dsimp only [C, sameSignCutoffFifthBudget]; ring

end

end Erdos287.KuznetsovRadial
end

-- Source: Erdos287/KuznetsovRadial/SameSignSourceCutoffTail.lean (github.com/Galuisss/erdos-287-lean) ; modified
section
namespace Erdos287.KuznetsovRadial

noncomputable section

open MeasureTheory Set Filter MaassPoincare SpectralResolution SpectralProbe BesselTransform
open scoped Topology ComplexConjugate


set_option maxHeartbeats 1800000 in
theorem sameSignSource_cutoff_regular_tail_integral_bound {N : ℕ} (hN : 0 < N) (U : ℝ)
    {Y R V D : ℝ} (g : LogTest Y) (hY : 0 < Y) (hR : 1 ≤ R) (hD : 1 ≤ D) (hV : 1 / 4 ≤ V)
    (B : Set ℝ) (hB : MeasurableSet B) (hBU : B ⊆ Icc V U)
    (I : Finset ℤ) (a : ℤ → ℂ) {P : ℝ} (hP : 0 < P)
    (hn0 : ∀ n ∈ I, n ≠ 0) (hnP : ∀ n ∈ I, (n.natAbs : ℝ) ≤ 2 * P) :
    (∫ r, ‖cutoffDITestProfile (operatorCoordinate (bandLaplacian hN U)) (cutoffVolterraSource g hY R) D r‖
      ∂scalarMeasure (bandLaplacian hN U) (bandLaplacian_isSelfAdjoint hN U)
        (subbandCoefficientVector hN U B hB I a hn0)) ≤
      (sameSignCutoffFifthBudget g hY / (1 + Real.sqrt (V - 1 / 4))) *
        Real.exp 301000 * (1 + P / N) * ∑ n ∈ I, ‖a n‖ ^ 2 := by
  have hC := sameSignCutoffFifthBudget_nonneg g hY
  apply subband_regular_profile_integral_bound hN U B hB
    (fun r hr => ⟨hV.trans (hBU hr).1, (hBU hr).2⟩) I a hP hn0 hnP _ (div_nonneg hC (by positivity))
  intro r hr
  apply (sameSignCutoffDITestProfile_regular_fifth_bound (operatorCoordinate (bandLaplacian hN U))
    g hY hR hD r (hV.trans (hBU hr).1)).trans
  have hh := mul_le_mul_of_nonneg_left (fifthRegularSurfaceWeight_tail (hBU hr).1) hC
  calc _ = sameSignCutoffFifthBudget g hY * fifthRegularSurfaceWeight r.val := rfl
    _ ≤ _ := hh
    _ = _ := by ring

variable {u v : ℕ} (w : CuspNormalizer.Data u v) (hu : 0 < u) (hv : 0 < v)

set_option maxHeartbeats 1800000 in
theorem sameSignSource_mixed_cutoff_regular_tail_bilinear_bound (U : ℝ)
    {Y R V D : ℝ} (g : LogTest Y) (hY : 0 < Y) (hR : 1 ≤ R) (hD : 1 ≤ D) (hV : 1 / 4 ≤ V)
    (B : Set ℝ) (hB : MeasurableSet B) (hBU : B ⊆ Icc V U)
    (I J : Finset ℤ) (a b : ℤ → ℂ) {P Q : ℝ} (hP : 0 < P) (hQ : 0 < Q)
    (hn0 : ∀ n ∈ I, n ≠ 0) (hm0 : ∀ m ∈ J, m ≠ 0)
    (hnP : ∀ n ∈ I, (n.natAbs : ℝ) ≤ 2 * P) (hmQ : ∀ m ∈ J, (m.natAbs : ℝ) ≤ 2 * Q) :
    ‖inner ℂ (CuspTransport.unitary w hu
      (subbandCoefficientVector (Nat.mul_pos hu hv) U B hB I a hn0))
      (complexContinuousCalculus (bandLaplacian (Nat.mul_pos hu hv) U) (bandLaplacian_isSelfAdjoint (Nat.mul_pos hu hv) U)
        (cutoffDITestProfile (operatorCoordinate (bandLaplacian (Nat.mul_pos hu hv) U)) (cutoffVolterraSource g hY R) D)
          (subbandCoefficientVector (Nat.mul_pos hu hv) U B hB J b hm0))‖ ^ 2 ≤
      ((sameSignCutoffFifthBudget g hY / (1 + Real.sqrt (V - 1 / 4))) * Real.exp 301000) ^ 2 *
        ((1 + P / (u * v : ℕ)) * ∑ n ∈ I, ‖a n‖ ^ 2) * ((1 + Q / (u * v : ℕ)) * ∑ m ∈ J, ‖b m‖ ^ 2) := by
  let hN := Nat.mul_pos hu hv
  let f := cutoffDITestProfile (operatorCoordinate (bandLaplacian hN U)) (cutoffVolterraSource g hY R) D
  let z := subbandCoefficientVector hN U B hB I a hn0
  let z' := subbandCoefficientVector hN U B hB J b hm0
  have hB0 : B ⊆ Icc (0 : ℝ) U := fun r hr => ⟨by linarith [(hBU hr).1], (hBU hr).2⟩
  have hz := surfaceSubband_fixed_band hN U B hB hB0 (bandCoefficientVector hN U I (fun n => conj (a n)) hn0)
  have hmeasure := band_scalarMeasure_unitary w hu hv U (bandLaplacian_isSelfAdjoint hN U) z hz
  change scalarMeasure (bandLaplacian hN U) (bandLaplacian_isSelfAdjoint hN U) (CuspTransport.unitary w hu z) =
    scalarMeasure (bandLaplacian hN U) (bandLaplacian_isSelfAdjoint hN U) z at hmeasure
  have ha := sameSignSource_cutoff_regular_tail_integral_bound hN U g hY hR hD hV B hB hBU I a hP hn0 hnP
  have hb := sameSignSource_cutoff_regular_tail_integral_bound hN U g hY hR hD hV B hB hBU J b hQ hm0 hmQ
  have ha' : (∫ r, ‖f r‖ ∂scalarMeasure (bandLaplacian hN U) (bandLaplacian_isSelfAdjoint hN U)
      (CuspTransport.unitary w hu z)) ≤
      (sameSignCutoffFifthBudget g hY / (1 + Real.sqrt (V - 1 / 4))) * Real.exp 301000 *
        (1 + P / (u * v : ℕ)) * ∑ n ∈ I, ‖a n‖ ^ 2 := by rw [hmeasure]; exact ha
  have hN0 : (0 : ℝ) < u * v := by exact_mod_cast hN
  have hC := sameSignCutoffFifthBudget_nonneg g hY
  have hmul := mul_le_mul ha' hb (integral_nonneg (fun r => norm_nonneg _)) (by positivity)
  apply (complexContinuousCalculus_cauchy_schwarz (bandLaplacian hN U)
    (bandLaplacian_isSelfAdjoint hN U) f (CuspTransport.unitary w hu z) z').trans
  convert hmul using 1 <;> ring

set_option maxHeartbeats 1800000 in
theorem sameSignSource_mixedCutoffBandPairing_uniform_tail {T U : ℝ} (hT : 1 / 4 ≤ T) (hTU : T ≤ U)
    {Y R D : ℝ} (g : LogTest Y) (hY : 0 < Y) (hR : 1 ≤ R) (hD : 1 ≤ D)
    (I J : Finset ℤ) (a b : ℤ → ℂ) {P Q : ℝ} (hP : 0 < P) (hQ : 0 < Q)
    (hn0 : ∀ n ∈ I, n ≠ 0) (hm0 : ∀ m ∈ J, m ≠ 0)
    (hnP : ∀ n ∈ I, (n.natAbs : ℝ) ≤ 2 * P) (hmQ : ∀ m ∈ J, (m.natAbs : ℝ) ≤ 2 * Q) :
    ‖mixedCutoffBandPairing w hu hv U I J a b hn0 hm0 (cutoffVolterraSource g hY R) D -
      mixedCutoffBandPairing w hu hv T I J a b hn0 hm0 (cutoffVolterraSource g hY R) D‖ ^ 2 ≤
      ((sameSignCutoffFifthBudget g hY / (1 + Real.sqrt (T - 1 / 4))) * Real.exp 301000) ^ 2 *
        ((1 + P / (u * v : ℕ)) * ∑ n ∈ I, ‖a n‖ ^ 2) * ((1 + Q / (u * v : ℕ)) * ∑ m ∈ J, ‖b m‖ ^ 2) := by
  have hR0 : 0 < R := zero_lt_one.trans_le hR
  have hφ := (cutoffVolterraSource_contDiff g hY hR0).continuous
  have hcut : ∀ x, (cutoffVolterraSource g hY R) x ≠ 0 → Real.exp (-2 * R) ≤ x ∧ x ≤ Real.exp (2 * R) :=
    fun x hx => cutoffVolterraSource_support g hY hR0 hx
  rw [mixedCutoffBandPairing_sub_eq_tail w hu hv (by linarith) hTU I J a b hn0 hm0 hφ
    (Real.exp_pos _) hcut (by linarith)]
  exact sameSignSource_mixed_cutoff_regular_tail_bilinear_bound w hu hv U g hY hR hD hT (Ioc T U) measurableSet_Ioc
    (fun _ hr => ⟨hr.1.le, hr.2⟩) I J a b hP hQ hn0 hm0 hnP hmQ

end

end Erdos287.KuznetsovRadial
end

-- Source: Erdos287/KuznetsovRadial/SameSignSourceOrdinaryTail.lean (github.com/Galuisss/erdos-287-lean) ; modified
section
namespace Erdos287.KuznetsovRadial

noncomputable section

open MeasureTheory Set Filter MaassPoincare SpectralResolution SpectralProbe BesselTransform
open scoped Topology ComplexConjugate


set_option maxHeartbeats 1400000 in
theorem sameSignSource_cutoff_regular_tail_bilinear_bound {N : ℕ} (hN : 0 < N) (U : ℝ)
    {Y R V D : ℝ} (g : LogTest Y) (hY : 0 < Y) (hR : 1 ≤ R) (hD : 1 ≤ D) (hV : 1 / 4 ≤ V)
    (B : Set ℝ) (hB : MeasurableSet B) (hBU : B ⊆ Icc V U)
    (I J : Finset ℤ) (a b : ℤ → ℂ) {P Q : ℝ} (hP : 0 < P) (hQ : 0 < Q)
    (hn0 : ∀ n ∈ I, n ≠ 0) (hm0 : ∀ m ∈ J, m ≠ 0)
    (hnP : ∀ n ∈ I, (n.natAbs : ℝ) ≤ 2 * P) (hmQ : ∀ m ∈ J, (m.natAbs : ℝ) ≤ 2 * Q) :
    ‖inner ℂ (subbandCoefficientVector hN U B hB I a hn0)
      (complexContinuousCalculus (bandLaplacian hN U) (bandLaplacian_isSelfAdjoint hN U)
        (cutoffDITestProfile (operatorCoordinate (bandLaplacian hN U)) (cutoffVolterraSource g hY R) D)
          (subbandCoefficientVector hN U B hB J b hm0))‖ ^ 2 ≤
      ((sameSignCutoffFifthBudget g hY / (1 + Real.sqrt (V - 1 / 4))) * Real.exp 301000) ^ 2 *
        ((1 + P / N) * ∑ n ∈ I, ‖a n‖ ^ 2) * ((1 + Q / N) * ∑ m ∈ J, ‖b m‖ ^ 2) := by
  have hN0 : (0 : ℝ) < N := by exact_mod_cast hN
  have ha := sameSignSource_cutoff_regular_tail_integral_bound hN U g hY hR hD hV B hB hBU I a hP hn0 hnP
  have hb := sameSignSource_cutoff_regular_tail_integral_bound hN U g hY hR hD hV B hB hBU J b hQ hm0 hmQ
  have hC := sameSignCutoffFifthBudget_nonneg g hY
  have hmul := mul_le_mul ha hb (integral_nonneg (fun r => norm_nonneg _)) (by positivity)
  apply (complexContinuousCalculus_cauchy_schwarz (bandLaplacian hN U)
    (bandLaplacian_isSelfAdjoint hN U) _ _ _).trans
  convert hmul using 1 <;> ring

set_option maxHeartbeats 1400000 in
theorem sameSignSource_cutoffBandPairing_uniform_tail {N : ℕ} (hN : 0 < N) {T U : ℝ} (hT : 1 / 4 ≤ T) (hTU : T ≤ U)
    {Y R D : ℝ} (g : LogTest Y) (hY : 0 < Y) (hR : 1 ≤ R) (hD : 1 ≤ D)
    (I J : Finset ℤ) (a b : ℤ → ℂ) {P Q : ℝ} (hP : 0 < P) (hQ : 0 < Q)
    (hn0 : ∀ n ∈ I, n ≠ 0) (hm0 : ∀ m ∈ J, m ≠ 0)
    (hnP : ∀ n ∈ I, (n.natAbs : ℝ) ≤ 2 * P) (hmQ : ∀ m ∈ J, (m.natAbs : ℝ) ≤ 2 * Q) :
    ‖cutoffBandPairing hN U I J a b hn0 hm0 (cutoffVolterraSource g hY R) D -
      cutoffBandPairing hN T I J a b hn0 hm0 (cutoffVolterraSource g hY R) D‖ ^ 2 ≤
      ((sameSignCutoffFifthBudget g hY / (1 + Real.sqrt (T - 1 / 4))) * Real.exp 301000) ^ 2 *
        ((1 + P / N) * ∑ n ∈ I, ‖a n‖ ^ 2) * ((1 + Q / N) * ∑ m ∈ J, ‖b m‖ ^ 2) := by
  have hR0 : 0 < R := zero_lt_one.trans_le hR
  have hφ := (cutoffVolterraSource_contDiff g hY hR0).continuous
  have hcut : ∀ x, (cutoffVolterraSource g hY R) x ≠ 0 → Real.exp (-2 * R) ≤ x ∧ x ≤ Real.exp (2 * R) :=
    fun x hx => cutoffVolterraSource_support g hY hR0 hx
  rw [cutoffBandPairing_sub_eq_tail hN (by linarith) hTU I J a b hn0 hm0 hφ
    (Real.exp_pos _) hcut (by linarith)]
  exact sameSignSource_cutoff_regular_tail_bilinear_bound hN U g hY hR hD hT (Ioc T U) measurableSet_Ioc
    (fun _ hr => ⟨hr.1.le, hr.2⟩) I J a b hP hQ hn0 hm0 hnP hmQ

end

end Erdos287.KuznetsovRadial
end

-- Source: Erdos287/KuznetsovRadial/SameSignVolterraLaplace.lean (github.com/Galuisss/erdos-287-lean) ; modified
section
namespace Erdos287.KuznetsovRadial

noncomputable section

open MeasureTheory Set Filter BesselTransform
open scoped Topology


set_option maxHeartbeats 700000 in
def hankelLaplaceJoint (H : ℝ → ℂ) (a : ℝ) (qp : ℝ × ℝ) : ℂ :=
  ((Real.exp (-a * qp.2) : ℂ) * nAtiveJNat 0 (((qp.1 * qp.2 : ℝ) : ℂ))) * ((qp.1 : ℂ) * H qp.1)

set_option maxHeartbeats 700000 in
lemma integrable_hankelLaplaceJoint {H : ℝ → ℂ} (hH : Continuous H)
    (hi : IntegrableOn (fun q : ℝ => (q : ℂ) * H q) (Ioi 0)) {a : ℝ} (ha : 0 < a) :
    Integrable (hankelLaplaceJoint H a)
      ((volume.restrict (Ioi (0 : ℝ))).prod (volume.restrict (Ioi (0 : ℝ)))) := by
  have hc : Continuous (hankelLaplaceJoint H a) := by unfold hankelLaplaceJoint; exact ((Complex.continuous_ofReal.comp (Real.continuous_exp.comp (continuous_const.mul continuous_snd))).mul ((continuous_nAtiveJNat 0).comp (Complex.continuous_ofReal.comp (continuous_fst.mul continuous_snd)))).mul ((Complex.continuous_ofReal.comp continuous_fst).mul (hH.comp continuous_fst))
  have he := integrableOn_exp_mul_Ioi (neg_neg_of_pos ha) 0
  apply (hi.norm.mul_prod he).mono' hc.aestronglyMeasurable
  exact Eventually.of_forall (fun qp => by
    change ‖hankelLaplaceJoint H a qp‖ ≤ ‖(qp.1 : ℂ) * H qp.1‖ * Real.exp (-a * qp.2)
    rw [hankelLaplaceJoint, norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (Real.exp_pos _)]
    exact (mul_le_mul_of_nonneg_right
      (mul_le_of_le_one_right (Real.exp_pos _).le (norm_nAtiveJNat_zero_real_le_one (qp.1 * qp.2)))
        (norm_nonneg _)).trans_eq (mul_comm _ _))

set_option maxHeartbeats 700000 in
theorem integral_radialInverseSource_laplace {H : ℝ → ℂ} (hH : Continuous H)
    (hi : IntegrableOn (fun q : ℝ => (q : ℂ) * H q) (Ioi 0)) {a : ℝ} (ha : 0 < a) :
    (∫ p : ℝ in Ioi 0, (Real.exp (-a * p) : ℂ) * (radialInverseSource H p / (p : ℂ))) =
      ∫ q : ℝ in Ioi 0, ((1 / Real.sqrt (a ^ 2 + q ^ 2) : ℝ) : ℂ) * ((q : ℂ) * H q) := by
  have hj := integrable_hankelLaplaceJoint hH hi ha
  calc
    _ = ∫ p : ℝ in Ioi 0, ∫ q : ℝ in Ioi 0, hankelLaplaceJoint H a (q, p) := by
      apply setIntegral_congr_fun measurableSet_Ioi
      intro p hp
      dsimp only [radialInverseSource]
      rw [mul_div_cancel_left₀ _ (Complex.ofReal_ne_zero.mpr hp.ne')]
      simp only [hankelLaplaceJoint, mul_assoc]
      rw [integral_const_mul]
    _ = ∫ q : ℝ in Ioi 0, ∫ p : ℝ in Ioi 0, hankelLaplaceJoint H a (q, p) :=
      integral_integral_swap (f := fun p q : ℝ => hankelLaplaceJoint H a (q, p)) hj.swap
    _ = _ := by
      apply setIntegral_congr_fun measurableSet_Ioi
      intro q _
      dsimp only [hankelLaplaceJoint]
      rw [integral_mul_const, integral_laplace_nAtiveJNat_zero ha q]

set_option maxHeartbeats 700000 in
def sameSignVolterraLaplace {Y : ℝ} (g : LogTest Y) (hY : 0 < Y) (a : ℝ) : ℂ :=
  ∫ p : ℝ in Ioi 0, (Real.exp (-a * p) : ℂ) * (sameSignVolterraSource g hY p / (p : ℂ))

set_option maxHeartbeats 700000 in
theorem sameSignVolterraLaplace_eq_hankelKernel {Y : ℝ} (g : LogTest Y) (hY : 0 < Y)
    {a : ℝ} (ha : 0 < a) :
    sameSignVolterraLaplace g hY a = ∫ q : ℝ in Ioi 0,
      ((1 / Real.sqrt (a ^ 2 + q ^ 2) : ℝ) : ℂ) * ((q : ℂ) * shiftedHankelSource g q) := by
  simp only [sameSignVolterraLaplace, sameSignVolterraSource_eq_radialInverseSource]
  exact integral_radialInverseSource_laplace (continuous_shiftedHankelSource g hY)
    (integrable_shiftedHankelSource_weight g hY) ha

end

end Erdos287.KuznetsovRadial
end

-- Source: Erdos287/KuznetsovRadial/SameSignVolterraDiagonal.lean (github.com/Galuisss/erdos-287-lean) ; modified
section
namespace Erdos287.KuznetsovRadial

noncomputable section

open MeasureTheory Set Filter BesselTransform FourierTransform
open scoped Topology FourierTransform


set_option maxHeartbeats 700000 in
lemma radialSchwartz_fourierInv_norm (G : SchwartzMap ℂ ℂ)
    (hG : ∀ z : ℂ, G z = G (‖z‖ : ℝ)) (z : ℂ) :
    (𝓕⁻ G : SchwartzMap ℂ ℂ) z = (𝓕⁻ G : SchwartzMap ℂ ℂ) (‖z‖ : ℝ) := by
  have h₁ := radialSchwartz_fourier_norm G hG (-z)
  have h₂ := radialSchwartz_fourier_norm G hG (-((‖z‖ : ℝ) : ℂ))
  simp only [norm_neg, Complex.norm_of_nonneg (norm_nonneg z)] at h₁ h₂
  simpa only [SchwartzMap.fourierInv_coe, Real.fourierInv_eq_fourier_neg, SchwartzMap.fourier_coe] using
    h₁.trans h₂.symm

set_option maxHeartbeats 700000 in
theorem integral_sameSignVolterraSource {Y : ℝ} (g : LogTest Y) (hY : 0 < Y) :
    (∫ p : ℝ in Ioi 0, sameSignVolterraSource g hY p) = hankelSourceTransform g 1 := by
  have hF := radialSchwartz_fourierInv_norm (shiftedHankelFrequency g hY)
    (shiftedHankelFrequency_norm g hY)
  have hh := radialSchwartz_fourier_real (𝓕⁻ (shiftedHankelFrequency g hY)) hF (0 : ℝ)
  rw [fourier_fourierInv_eq, shiftedHankelFrequency_real] at hh
  have hJ : nAtiveJNat 0 (0 : ℂ) = 1 := by simp [nAtiveJNat, Complex.besselJ_zero]
  simp only [mul_zero, zero_pow (by decide : 2 ≠ 0), add_zero, Real.sqrt_one,
    Complex.ofReal_zero, zero_mul, hJ, one_mul] at hh
  apply mul_left_cancel₀ (by exact_mod_cast (show (2 * Real.pi : ℝ) ≠ 0 by positivity) : (2 * Real.pi : ℂ) ≠ 0)
  simpa only [sameSignVolterraSource, Complex.ofReal_mul, Complex.ofReal_ofNat] using hh.symm

set_option maxHeartbeats 700000 in
theorem integral_cutoffVolterraSource_tendsto {Y : ℝ} (g : LogTest Y) (hY : 0 < Y) :
    Tendsto (fun R : ℝ => ∫ p : ℝ in Ioi 0, cutoffVolterraSource g hY R p) atTop
      (𝓝 (hankelSourceTransform g 1)) := by
  rw [← integral_sameSignVolterraSource g hY]
  apply tendsto_integral_filter_of_dominated_convergence
    (fun p : ℝ => ‖sameSignVolterraSource g hY p‖)
  · filter_upwards [eventually_gt_atTop 0] with R hR
    exact (cutoffVolterraSource_contDiff g hY hR).continuous.aestronglyMeasurable
  · exact Eventually.of_forall (fun R => Eventually.of_forall (norm_cutoffVolterraSource_le g hY R))
  · exact (integrable_sameSignVolterraSource g hY).norm.integrableOn
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with p hp
    exact cutoffVolterraSource_tendsto g hY hp

end

end Erdos287.KuznetsovRadial
end

-- Source: Erdos287/KuznetsovRadial/SameSignSourceMixedTwoLimits.lean (github.com/Galuisss/erdos-287-lean) ; modified
section
namespace Erdos287.KuznetsovRadial

noncomputable section

open MeasureTheory Set Filter MaassPoincare SpectralResolution SpectralProbe BesselTransform
open scoped Topology ComplexConjugate


variable {u v : ℕ} (w : CuspNormalizer.Data u v) (hu : 0 < u) (hv : 0 < v)

set_option maxHeartbeats 1800000 in
theorem sameSignSource_mixedDiBandPairing_tendsto_of_cutoff_trace
    {Y sourceR : ℝ} (g : LogTest Y) (hY : 0 < Y) (hR : 1 ≤ sourceR)
    (I J : Finset ℤ) (a b : ℤ → ℂ) {P Q : ℝ} (hP : 0 < P) (hQ : 0 < Q)
    (hn0 : ∀ n ∈ I, n ≠ 0) (hm0 : ∀ m ∈ J, m ≠ 0)
    (hnP : ∀ n ∈ I, (n.natAbs : ℝ) ≤ 2 * P) (hmQ : ∀ m ∈ J, (m.natAbs : ℝ) ≤ 2 * Q)
    (G : ℝ → ℂ) (L : ℂ)
    (hG : ∀ D, 1 ≤ D → Tendsto (fun j : ℕ => mixedCutoffBandPairing w hu hv (j : ℝ) I J a b hn0 hm0 (cutoffVolterraSource g hY sourceR) D)
      atTop (𝓝 (G D))) (hL : Tendsto G atTop (𝓝 L)) :
    Tendsto (fun j : ℕ => mixedDiBandPairing w hu hv (j : ℝ) I J a b hn0 hm0 (cutoffVolterraSource g hY sourceR)) atTop (𝓝 L) := by
  let E₁ := (1 + P / (u * v : ℕ)) * ∑ n ∈ I, ‖a n‖ ^ 2
  let E₂ := (1 + Q / (u * v : ℕ)) * ∑ m ∈ J, ‖b m‖ ^ 2
  let R : ℕ → ℝ := fun j =>
    ((sameSignCutoffFifthBudget g hY / (1 + Real.sqrt ((j : ℝ) - 1 / 4))) * Real.exp 301000) ^ 2 * E₁ * E₂
  have hR0 : 0 < sourceR := zero_lt_one.trans_le hR
  have hφ := (cutoffVolterraSource_contDiff g hY hR0).continuous
  have hcut : ∀ x, (cutoffVolterraSource g hY sourceR) x ≠ 0 → Real.exp (-2 * sourceR) ≤ x ∧ x ≤ Real.exp (2 * sourceR) :=
    fun x hx => cutoffVolterraSource_support g hY hR0 hx
  apply tendsto_of_uniform_band_sq_tail
    (fun j : ℕ => mixedCutoffBandPairing w hu hv (j : ℝ) I J a b hn0 hm0 (cutoffVolterraSource g hY sourceR))
    (fun j : ℕ => mixedDiBandPairing w hu hv (j : ℝ) I J a b hn0 hm0 (cutoffVolterraSource g hY sourceR)) G L R 1
  · intro j
    exact mixedCutoffBandPairing_tendsto w hu hv (j : ℝ) I J a b hn0 hm0 hφ
      (Real.exp_pos _) hcut
  · exact hG
  · exact hL
  · have hnat : Tendsto (fun j : ℕ => (j : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
    have harg : Tendsto (fun j : ℕ => (j : ℝ) - 1 / 4) atTop atTop := by
      simpa only [sub_eq_add_neg] using tendsto_atTop_add_const_right atTop (-(1 / 4 : ℝ)) hnat
    have hden : Tendsto (fun j : ℕ => 1 + Real.sqrt ((j : ℝ) - 1 / 4)) atTop atTop :=
      tendsto_atTop_add_const_left atTop 1 (Real.tendsto_sqrt_atTop.comp harg)
    have hh := (((tendsto_const_nhds (x := sameSignCutoffFifthBudget g hY)).div_atTop hden).mul_const
      (Real.exp 301000)).pow 2 |>.mul_const E₁ |>.mul_const E₂
    simpa only [R, zero_mul, zero_pow (by decide : (2 : ℕ) ≠ 0)] using hh
  · intro j hj k hjk D hD
    have hj1 : (1 : ℝ) ≤ j := by exact_mod_cast hj
    exact sameSignSource_mixedCutoffBandPairing_uniform_tail w hu hv (by linarith : (1 / 4 : ℝ) ≤ j)
      (by exact_mod_cast hjk : (j : ℝ) ≤ k) g hY hR hD I J a b hP hQ hn0 hm0 hnP hmQ

set_option maxHeartbeats 1800000 in
theorem sameSignSource_mixed_singleton_di_tendsto_of_cutoff_trace {u v : ℕ} (w : CuspNormalizer.Data u v)
    (hu : 0 < u) (hv : 0 < v) (n m : ℤ) (hn : n ≠ 0) (hm : m ≠ 0)
    {Y sourceR : ℝ} (g : LogTest Y) (hY : 0 < Y) (hR : 1 ≤ sourceR) (G : ℝ → ℂ) (L : ℂ)
    (hG : ∀ D, 1 ≤ D → Tendsto (fun j : ℕ => inner ℂ
      (CuspTransport.unitary w hu (bandRadialCoefficient (Nat.mul_pos hu hv) (j : ℝ) m hm))
      (complexContinuousCalculus (bandLaplacian (Nat.mul_pos hu hv) (j : ℝ))
        (bandLaplacian_isSelfAdjoint (Nat.mul_pos hu hv) (j : ℝ))
        (cutoffDITestProfile (operatorCoordinate (bandLaplacian (Nat.mul_pos hu hv) (j : ℝ))) (cutoffVolterraSource g hY sourceR) D)
        (bandRadialCoefficient (Nat.mul_pos hu hv) (j : ℝ) n hn))) atTop (𝓝 (G D)))
    (hL : Tendsto G atTop (𝓝 L)) :
    Tendsto (fun j : ℕ => inner ℂ
      (CuspTransport.unitary w hu (bandRadialCoefficient (Nat.mul_pos hu hv) (j : ℝ) m hm))
      (complexContinuousCalculus (bandLaplacian (Nat.mul_pos hu hv) (j : ℝ))
        (bandLaplacian_isSelfAdjoint (Nat.mul_pos hu hv) (j : ℝ))
        (diTestProfile (operatorCoordinate (bandLaplacian (Nat.mul_pos hu hv) (j : ℝ))) (cutoffVolterraSource g hY sourceR))
        (bandRadialCoefficient (Nat.mul_pos hu hv) (j : ℝ) n hn))) atTop (𝓝 L) := by
  classical
  have hnI : ∀ k ∈ ({n} : Finset ℤ), k ≠ 0 := by intro k hk; rcases Finset.mem_singleton.mp hk with rfl; exact hn
  have hmI : ∀ k ∈ ({m} : Finset ℤ), k ≠ 0 := by intro k hk; rcases Finset.mem_singleton.mp hk with rfl; exact hm
  have hnP : (0 : ℝ) < n.natAbs := by exact_mod_cast Int.natAbs_pos.mpr hn
  have hmP : (0 : ℝ) < m.natAbs := by exact_mod_cast Int.natAbs_pos.mpr hm
  have hboundn : ∀ k ∈ ({n} : Finset ℤ), (k.natAbs : ℝ) ≤ 2 * n.natAbs := by
    intro k hk
    rcases Finset.mem_singleton.mp hk with rfl
    linarith
  have hboundm : ∀ k ∈ ({m} : Finset ℤ), (k.natAbs : ℝ) ≤ 2 * m.natAbs := by
    intro k hk
    rcases Finset.mem_singleton.mp hk with rfl
    linarith
  have hh := sameSignSource_mixedDiBandPairing_tendsto_of_cutoff_trace w hu hv g hY hR {m} {n}
    (fun _ => 1) (fun _ => 1) hmP hnP hmI hnI hboundm hboundn G L
    (fun D hD => by
      simpa only [mixedCutoffBandPairing, map_one,
        bandCoefficientVector_singleton _ _ m hm hmI,
        bandCoefficientVector_singleton _ _ n hn hnI] using hG D hD) hL
  simpa only [mixedDiBandPairing, map_one,
    bandCoefficientVector_singleton _ _ m hm hmI,
    bandCoefficientVector_singleton _ _ n hn hnI] using hh

end

end Erdos287.KuznetsovRadial
end

-- Source: Erdos287/KuznetsovRadial/SameSignMixedNeumannSplit.lean (github.com/Galuisss/erdos-287-lean) ; modified
section
namespace Erdos287.KuznetsovRadial

noncomputable section

open MeasureTheory Set Filter DoubleHeight MaassPoincare HolomorphicPoincare SpectralProbe BesselTransform
open scoped Topology


set_option maxHeartbeats 1800000 in
lemma mixedLinearGeometricTerm_neumann_eq {u v : ℕ} (hu : 0 < u) {Y : ℝ}
    (g : LogTest Y) (n m : ℕ) (q : MixedModulus u v) :
    mixedLinearGeometricTerm n m (fun x => neumannProjection g x) q =
      ∑' k : ℕ, mixedNeumannArithmeticTerm g n m k q := by
  rw [mixedLinearGeometricTerm, star_mixedKloostermanSum]
  have harg : (mixedPhysicalArgument (n : ℤ) (m : ℤ) q : ℂ) =
      ((((4 * Real.pi * Real.sqrt ((n : ℝ) * m)) : ℝ) : ℂ) / (mixedRealModulus q : ℂ)) := by
    simp only [mixedPhysicalArgument, Int.natAbs_natCast, Complex.ofReal_div]
  rw [harg, neumannProjection]
  simp_rw [mixedNeumannArithmeticTerm]
  rw [tsum_mul_left]
  simp only [Complex.real_smul, Complex.ofReal_div, Complex.ofReal_one]
  ring

set_option maxHeartbeats 1800000 in
theorem summable_mixedLinearGeometricTerm_neumann {u v : ℕ} (hu : 0 < u) (hv : 0 < v)
    {Y : ℝ} (g : LogTest Y) (n m : ℕ) (hm : 0 < m) :
    Summable (fun q : MixedModulus u v => mixedLinearGeometricTerm n m (fun x => neumannProjection g x) q) := by
  have hs := (summable_norm_mixedNeumannArithmeticTerm hu hv g n m hm).of_norm
  simpa only [Prod.swap, ← mixedLinearGeometricTerm_neumann_eq hu g n m] using hs.prod_symm.prod

set_option maxHeartbeats 1800000 in
lemma summable_mixedLinearGeometricTerm_physical {u v : ℕ} (hu : 0 < u) (hv : 0 < v)
    {Y : ℝ} (g : LogTest Y) (hY : 0 < Y) {n m : ℕ} (hn : 0 < n) (hm : 0 < m) :
    Summable (fun q : MixedModulus u v => mixedLinearGeometricTerm n m g.physical q) := by
  classical
  let hn0 : (n : ℤ) ≠ 0 := by exact_mod_cast hn.ne'
  let hm0 : (m : ℤ) ≠ 0 := by exact_mod_cast hm.ne'
  let hl := div_pos (Real.exp_pos (-10)) hY
  apply summable_of_ne_finset_zero (s := mixedPhysicalModuli hu hv hn0 hm0 hl)
  intro q hq
  have hx : mixedPhysicalArgument (n : ℤ) (m : ℤ) q < Real.exp (-10) / Y :=
    lt_of_not_ge (fun h => hq ((mem_mixedPhysicalModuli_iff hu hv hn0 hm0 hl q).mpr h))
  have hz : g.physical (mixedPhysicalArgument (n : ℤ) (m : ℤ) q) = 0 := by
    by_contra h
    exact (not_le_of_gt hx) (logTest_physical_support g hY h).1
  simp only [mixedLinearGeometricTerm, hz, smul_zero, mul_zero]

set_option maxHeartbeats 1800000 in
theorem mixed_neumann_complement_geometry_eq {u v : ℕ} [NeZero (u * v)]
    (w : CuspNormalizer.Data u v) (hu : 1 < u) (hv : 0 < v) {Y : ℝ}
    (g : LogTest Y) (hY : 0 < Y) {n m : ℕ} (hn : 0 < n) (hm : 0 < m) :
    (∑' q : MixedModulus u v, mixedLinearGeometricTerm n m
      (fun x => g.physical x - neumannProjection g x) q) =
      mixedPhysicalGeometricSum (n := (n : ℤ)) (m := (m : ℤ)) (by omega : 0 < u) hv
        (by exact_mod_cast hn.ne') (by exact_mod_cast hm.ne')
          (div_pos (Real.exp_pos (-10)) hY) g.physical -
        mixedNeumannHolomorphicSpectrum w (by omega : 0 < u) g n m := by
  let hu0 : 0 < u := by omega
  have hG := summable_mixedLinearGeometricTerm_physical hu0 hv g hY hn hm
  have hN := summable_mixedLinearGeometricTerm_neumann hu0 hv g n m hm
  have he (q : MixedModulus u v) : mixedLinearGeometricTerm n m
      (fun x => g.physical x - neumannProjection g x) q =
      mixedLinearGeometricTerm n m g.physical q -
        mixedLinearGeometricTerm n m (fun x => neumannProjection g x) q := by
    simp only [mixedLinearGeometricTerm, smul_sub, mul_sub]
  simp_rw [he]
  rw [hG.tsum_sub hN, mixedNeumannHolomorphicSpectrum_eq w hu hv g hn hm]
  congr 1
  · symm
    apply mixedPhysicalGeometricSum_eq_tsum_of_zero hu0 hv hn hm (div_pos (Real.exp_pos _) hY)
    intro x hx hxl
    by_contra hn
    exact (not_le_of_gt hxl) (logTest_physical_support g hY hn).1
  · apply tsum_congr
    intro q
    rw [mixedLinearGeometricTerm, star_mixedKloostermanSum]
    simp only [mixedPhysicalArgument, Int.natAbs_natCast, Complex.real_smul,
      Complex.ofReal_div, Complex.ofReal_one]
    ring

end

end Erdos287.KuznetsovRadial
end

