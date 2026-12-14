import Conjectures.Goldbach.SelbergSharpLargeSieve
import Mathlib
import Mathlib.Algebra.Group.ForwardDiff
import Conjectures.Goldbach.BlueKloostermanModulationV2.Pack09
import Conjectures.Goldbach.BlueKloostermanModulationV2.Pack11
import Conjectures.Goldbach.BlueKloostermanModulationV2.Pack15
import Conjectures.Goldbach.BlueKloostermanModulationV2.Pack18
import Conjectures.Goldbach.BlueKloostermanModulationV2.Pack22

/-
Machine-merged proof bundle for task L-goldbach-blue-kloosterman-modulation-v2 (file 25 of 64).
Contains source files adapted from the repository github.com/Galuisss/erdos-287-lean at commit 5c8d4de04cfcc78f4fe458a526186930c3f3a6ef,
licensed under the Apache License, Version 2.0. Modified: merged into one file, comments removed,
unused declarations removed, proofs repaired for toolchain v4.36.0, module-system markers removed.
The licence text is the file LICENSE at the root of this repository.
-/

-- Source: Erdos287/SpectralGap/HorizontalUnfolding.lean (github.com/Galuisss/erdos-287-lean) ; modified
section
seal Real.instZero Real.instOne Real.instAdd Real.instNeg Real.instMul Real.instInv Real.instLT Real.instLE Real.instMax Real.instMin
section

namespace Erdos287.SpectralGap

open MeasureTheory Set MaassPoincare
open scoped ContDiff ComplexConjugate

noncomputable section

theorem integral_horizontalPeriodization {F : UpperHalfPlane → ℂ} (hF : Integrable F) :
    (∫ z in standardStrip, horizontalPeriodization F z) = ∫ z, F z := by
  have hmeas (h : effectiveInfinity 1) : AEStronglyMeasurable (fun z => F (h • z))
      (volume.restrict standardStrip) :=
    (hF.aestronglyMeasurable.comp_measurePreserving (measurePreserving_smul h volume)).restrict
  have he := (isFundamentalDomain_standardStrip 1).lintegral_eq_tsum'' (fun z => ‖F z‖ₑ)
  have hfinite : (∑' h : effectiveInfinity 1, ∫⁻ z in standardStrip, ‖F (h • z)‖ₑ) ≠ ⊤ := by
    rw [← he]
    exact hF.2.ne
  have hsum (z : UpperHalfPlane) : horizontalPeriodization F z =
      ∑' h : effectiveInfinity 1, F (h • z) := by
    have hh := (infinityIntegerEquiv 1).tsum_eq (fun h : effectiveInfinity 1 => F (h • z))
    change (∑' k : ℤ, F (infinityTranslation 1 k • z)) = _ at hh
    simpa only [horizontalPeriodization, infinityTranslation_smul] using hh
  simp_rw [hsum]
  rw [integral_tsum hmeas hfinite]
  exact ((isFundamentalDomain_standardStrip 1).integral_eq_tsum'' F hF).symm

def windowHeightSeed (φ : ℝ → ℂ) (z : UpperHalfPlane) : ℂ :=
  horizontalPartition z * seed 0 φ z

lemma windowHeightSeed_coordinateSmooth {φ : ℝ → ℂ} (hφ : ContDiff ℝ ∞ φ) :
    CoordinateSmooth (windowHeightSeed φ) :=
  fun z => (horizontalPartition_coordinateSmooth z).mul (seed_coordinate_contDiffAt 0 hφ z)

lemma windowHeightSeed_horizontalSupport (φ : ℝ → ℂ) (z : UpperHalfPlane)
    (hz : windowHeightSeed φ z ≠ 0) : |z.re| ≤ 2 :=
  horizontalPartition_support z (left_ne_zero_of_mul hz)

lemma windowHeightSeed_heightSupport {φ : ℝ → ℂ} {a A : ℝ}
    (hcut : ∀ y, φ y ≠ 0 → a ≤ y ∧ y ≤ A) (z : UpperHalfPlane)
    (hz : windowHeightSeed φ z ≠ 0) : a ≤ z.im ∧ z.im ≤ A := by
  apply hcut z.im
  intro hφ0
  apply hz
  simp only [windowHeightSeed, seed, hφ0, zero_mul, mul_zero]

lemma horizontalPeriodization_windowHeightSeed (φ : ℝ → ℂ) (z : UpperHalfPlane) :
    horizontalPeriodization (windowHeightSeed φ) z = seed 0 φ z := by
  unfold horizontalPeriodization windowHeightSeed
  simp_rw [seed_translate]
  rw [tsum_mul_right, horizontalPartition_sum, one_mul]

theorem integral_windowHeightSeed_pairing {φ : ℝ → ℂ} (hφ : ContDiff ℝ ∞ φ)
    {a A : ℝ} (ha : 0 < a) (hcut : ∀ y, φ y ≠ 0 → a ≤ y ∧ y ≤ A)
    {G : UpperHalfPlane → ℂ} (hG : Continuous G)
    (hper : ∀ k : ℤ, ∀ z, G ((k : ℝ) +ᵥ z) = G z) :
    (∫ z, windowHeightSeed φ z * conj (G z)) =
      ∫ y in Ioi (0 : ℝ), (1 / y ^ 2 : ℝ) •
        (φ y * conj (heightFourierCoefficient G 0 y)) := by
  have hc := hasCompactSupport_of_coordinateBox ha (windowHeightSeed_horizontalSupport φ)
    (windowHeightSeed_heightSupport hcut)
  have hI : Integrable (fun z => windowHeightSeed φ z * conj (G z)) :=
    ((windowHeightSeed_coordinateSmooth hφ).continuous.mul
      (Complex.continuous_conj.comp hG)).integrable_of_hasCompactSupport hc.mul_right
  rw [← integral_horizontalPeriodization hI]
  have he (z : UpperHalfPlane) :
      horizontalPeriodization (fun w => windowHeightSeed φ w * conj (G w)) z =
        seed 0 φ z * conj (G z) := by
    unfold horizontalPeriodization
    simp_rw [hper]
    rw [tsum_mul_right]
    rw [← horizontalPeriodization, horizontalPeriodization_windowHeightSeed]
  simp_rw [he]
  exact integral_seed_pairing_eq_height 0 hφ.continuous ha hcut hG

end

end Erdos287.SpectralGap
end
end

-- Source: Erdos287/KuznetsovRadial/BandResolution.lean (github.com/Galuisss/erdos-287-lean) ; modified
section
seal Real.instZero Real.instOne Real.instAdd Real.instNeg Real.instMul Real.instInv Real.instLT Real.instLE Real.instMax Real.instMin
section

noncomputable section

open MeasureTheory Set Filter
open scoped Topology

namespace Erdos287.KuznetsovRadial

open MaassPoincare SpectralResolution

lemma surfaceBorelCalculus_indicator {N : ℕ} (hN : 0 < N) (B : Set ℝ) (hB : MeasurableSet B) :
    surfaceBorelCalculus hN (.indicator B hB) = surfaceSpectralProjection hN B hB := rfl

lemma surface_projection_add_compl {N : ℕ} (hN : 0 < N) (B : Set ℝ) (hB : MeasurableSet B) :
    surfaceSpectralProjection hN B hB + surfaceSpectralProjection hN Bᶜ hB.compl = 1 := by
  let R := surfaceResolvent hN
  let s : Set (spectrum ℝ R) := Subtype.val ⁻¹' (operatorParameter ⁻¹' B)
  have hs : MeasurableSet s := (hB.preimage operatorParameter_measurable).preimage measurable_subtype_coe
  have hh := spectralProjection_disjoint_union R (surfaceResolvent_isSelfAdjoint hN) s sᶜ hs hs.compl
    disjoint_compl_right
  have hU : spectralProjection R (surfaceResolvent_isSelfAdjoint hN) (s ∪ sᶜ) (hs.union hs.compl) = 1 := by
    have harg : (⟨s ∪ sᶜ, hs.union hs.compl⟩ : {t : Set (spectrum ℝ R) // MeasurableSet t}) =
        ⟨univ, MeasurableSet.univ⟩ := Subtype.ext (Set.union_compl_self s)
    have he := congrArg (fun q : {t : Set (spectrum ℝ R) // MeasurableSet t} =>
      spectralProjection R (surfaceResolvent_isSelfAdjoint hN) q.val q.prop) harg
    exact he.trans (spectralProjection_univ R (surfaceResolvent_isSelfAdjoint hN))
  exact hh.symm.trans hU

lemma surface_projection_compl_apply {N : ℕ} (hN : 0 < N) (B : Set ℝ) (hB : MeasurableSet B)
    (u : Lp ℂ 2 (quotientArea N)) :
    surfaceSpectralProjection hN Bᶜ hB.compl u = u - surfaceSpectralProjection hN B hB u := by
  have hh := congrArg (fun S : Lp ℂ 2 (quotientArea N) →L[ℂ] Lp ℂ 2 (quotientArea N) => S u)
    (surface_projection_add_compl hN B hB)
  simp only [add_apply, one_apply_eq_self] at hh
  exact eq_sub_iff_add_eq.mpr (by simpa only [add_comm] using hh)

lemma surfaceSpectralMeasure_ae_nonnegative {N : ℕ} (hN : 0 < N)
    (u : Lp ℂ 2 (quotientArea N)) : ∀ᵐ r ∂surfaceSpectralMeasure hN u, 0 ≤ r := by
  have he : {r : ℝ | ¬0 ≤ r} = Iio (0 : ℝ) := by ext r; simp
  rw [ae_iff, he]
  exact surfaceSpectralMeasure_nonnegative_support hN u

theorem surface_band_tendsto {N : ℕ} (hN : 0 < N) (u : Lp ℂ 2 (quotientArea N)) :
    Tendsto (fun j : ℕ => surfaceSpectralProjection hN (Icc 0 (j : ℝ)) measurableSet_Icc u)
      atTop (𝓝 u) := by
  let f (j : ℕ) : BoundedBorelFunction ℝ :=
    .indicator (Icc 0 (j : ℝ))ᶜ measurableSet_Icc.compl
  have hf (j : ℕ) : AEStronglyMeasurable (f j) (surfaceSpectralMeasure hN u) :=
    (f j).measurable.aestronglyMeasurable
  have hbound (j : ℕ) : ∀ᵐ r ∂surfaceSpectralMeasure hN u, ‖f j r‖ ≤ (1 : ℝ) :=
    Eventually.of_forall (f j).norm_le
  have hlim : ∀ᵐ r ∂surfaceSpectralMeasure hN u,
      Tendsto (fun j : ℕ => f j r) atTop (𝓝 (0 : ℝ)) := by
    filter_upwards [surfaceSpectralMeasure_ae_nonnegative hN u] with r hr
    have he : (fun j : ℕ => f j r) =ᶠ[atTop] (fun _ => 0) := by
      filter_upwards [(tendsto_natCast_atTop_atTop : Tendsto (fun j : ℕ => (j : ℝ)) atTop atTop)
        (eventually_ge_atTop r)] with j hj
      have hmem : r ∈ Icc 0 (j : ℝ) := ⟨hr, hj⟩
      simp only [f, BoundedBorelFunction.indicator, Set.indicator_of_notMem (show r ∉ (Icc 0 (j : ℝ))ᶜ from fun h => h hmem)]
    exact tendsto_const_nhds.congr' he.symm
  have hi := tendsto_integral_of_dominated_convergence (μ := surfaceSpectralMeasure hN u)
    (fun _ : ℝ => (1 : ℝ)) hf (integrable_const 1) hbound hlim
  simp only [integral_zero] at hi
  have hnorm (j : ℕ) :
      ‖u - surfaceSpectralProjection hN (Icc 0 (j : ℝ)) measurableSet_Icc u‖ ^ 2 =
        ∫ r, f j r ∂surfaceSpectralMeasure hN u := by
    rw [← surface_projection_compl_apply hN (Icc 0 (j : ℝ)) measurableSet_Icc u,
      ← surfaceBorelCalculus_indicator, SpectralProbe.surfaceBorelCalculus_norm_sq]
    apply integral_congr_ae
    filter_upwards [] with r
    by_cases hr : r ∈ (Icc 0 (j : ℝ))ᶜ <;>
      simp only [f, BoundedBorelFunction.indicator, Set.indicator, hr, ↓reduceIte, one_pow, zero_pow (by norm_num : 2 ≠ 0)]
  have hsquare : Tendsto
      (fun j : ℕ => ‖u - surfaceSpectralProjection hN (Icc 0 (j : ℝ)) measurableSet_Icc u‖ ^ 2)
      atTop (𝓝 0) := by simpa only [hnorm] using hi
  have hnorm0 := (Real.continuous_sqrt.tendsto (0 : ℝ)).comp hsquare
  change Tendsto
    (fun j : ℕ => Real.sqrt (‖u - surfaceSpectralProjection hN (Icc 0 (j : ℝ)) measurableSet_Icc u‖ ^ 2))
    atTop (𝓝 (Real.sqrt 0)) at hnorm0
  simp only [Real.sqrt_sq_eq_abs, abs_of_nonneg (norm_nonneg _), Real.sqrt_zero] at hnorm0
  have hd : Tendsto (fun j : ℕ => u - surfaceSpectralProjection hN (Icc 0 (j : ℝ)) measurableSet_Icc u)
      atTop (𝓝 0) := tendsto_zero_iff_norm_tendsto_zero.mpr hnorm0
  have hh : Tendsto (fun j : ℕ => u - (u - surfaceSpectralProjection hN (Icc 0 (j : ℝ)) measurableSet_Icc u))
      atTop (𝓝 (u - 0)) := tendsto_const_nhds.sub hd
  simpa only [sub_sub_cancel, sub_zero] using hh

end Erdos287.KuznetsovRadial
end
end
end

-- Source: Erdos287/SpectralProbe/CuspBandCalculus.lean (github.com/Galuisss/erdos-287-lean) ; modified
section
seal Real.instZero Real.instOne Real.instAdd Real.instNeg Real.instMul Real.instInv Real.instLT Real.instLE Real.instMax Real.instMin
section

namespace Erdos287.SpectralProbe

noncomputable section

open MeasureTheory MaassPoincare KuznetsovRadial SpectralResolution


set_option maxHeartbeats 1600000 in
lemma band_complexContinuousCalculus_unitary {u v : ℕ} (w : CuspNormalizer.Data u v) (hu : 0 < u) (hv : 0 < v)
    (T : ℝ) (hM : IsSelfAdjoint (surfaceBorelCalculus (Nat.mul_pos hu hv) (spectralBandMoment T)))
    (f : C(spectrum ℝ (surfaceBorelCalculus (Nat.mul_pos hu hv) (spectralBandMoment T)), ℂ))
    (z : Lp ℂ 2 (quotientArea (u * v))) :
    complexContinuousCalculus (surfaceBorelCalculus (Nat.mul_pos hu hv) (spectralBandMoment T)) hM f
      (CuspTransport.unitary w hu z) =
    CuspTransport.unitary w hu
      (complexContinuousCalculus (surfaceBorelCalculus (Nat.mul_pos hu hv) (spectralBandMoment T)) hM f z) := by
  let M := surfaceBorelCalculus (Nat.mul_pos hu hv) (spectralBandMoment T)
  let V := CuspTransport.unitaryOperator w hu
  have hc : Commute M V := by
    change M * V = V * M
    apply ContinuousLinearMap.ext
    intro z
    change surfaceBorelCalculus (Nat.mul_pos hu hv) (spectralBandMoment T) (CuspTransport.unitary w hu z) =
      CuspTransport.unitary w hu (surfaceBorelCalculus (Nat.mul_pos hu hv) (spectralBandMoment T) z)
    exact CuspTransport.surfaceBorelCalculus_unitary w hu hv (spectralBandMoment T) z
  have hf : Commute (complexContinuousCalculus M hM f) V := complexContinuousCalculus_commute M hM V hc f
  have hh := congrArg (fun A : Lp ℂ 2 (quotientArea (u * v)) →L[ℂ] Lp ℂ 2 (quotientArea (u * v)) => A z) hf.eq
  exact hh

end
end Erdos287.SpectralProbe
end
end

-- Source: Conjectures/Goldbach/BlueKloostermanModulation/FixedIndex/SieveMaass.lean (this project)
section
namespace BlueMod.FI.Sieve

open MeasureTheory Set BlueMod.FI

lemma sechW_nonneg (r : ℝ) : 0 ≤ sechW r := by
  unfold sechW; exact div_nonneg zero_le_one (Real.cosh_pos _).le

lemma sechW_le_one (r : ℝ) : sechW r ≤ 1 := by
  unfold sechW; rw [div_le_one (Real.cosh_pos _)]; exact Real.one_le_cosh _

lemma continuous_sechW : Continuous sechW := by
  unfold sechW tpar
  exact continuous_const.div
    (Real.continuous_cosh.comp (continuous_const.mul
      (Real.continuous_sqrt.comp (continuous_id.sub continuous_const))))
    (fun r => (Real.cosh_pos _).ne')

lemma integrable_sechW (μ : Measure ℝ) [IsFiniteMeasure μ] : Integrable sechW μ :=
  Integrable.of_bound continuous_sechW.aestronglyMeasurable 1
    (ae_of_all _ fun r => by
      rw [Real.norm_eq_abs, abs_of_nonneg (sechW_nonneg r)]; exact sechW_le_one r)

lemma setIntegral_Iic_split (μ : Measure ℝ) [IsFiniteMeasure μ] {x y : ℝ} (h : x ≤ y) :
    ∫ r in Iic y, sechW r ∂μ = ∫ r in Iic x, sechW r ∂μ + ∫ r in Ioc x y, sechW r ∂μ := by
  rw [← Set.Iic_union_Ioc_eq_Iic h, setIntegral_union (Set.Iic_disjoint_Ioc le_rfl) measurableSet_Ioc
    (integrable_sechW μ).integrableOn (integrable_sechW μ).integrableOn]

lemma setIntegral_Iic_mono (μ : Measure ℝ) [IsFiniteMeasure μ] {x y : ℝ} (h : x ≤ y) :
    ∫ r in Iic x, sechW r ∂μ ≤ ∫ r in Iic y, sechW r ∂μ := by
  rw [setIntegral_Iic_split μ h]
  have : 0 ≤ ∫ r in Ioc x y, sechW r ∂μ := setIntegral_nonneg measurableSet_Ioc (fun r _ => sechW_nonneg r)
  linarith

lemma setIntegral_Ioc_le_Iic (μ : Measure ℝ) [IsFiniteMeasure μ] (x y : ℝ) :
    ∫ r in Ioc x y, sechW r ∂μ ≤ ∫ r in Iic y, sechW r ∂μ :=
  setIntegral_mono_set (integrable_sechW μ).integrableOn (ae_of_all _ fun r => sechW_nonneg r)
    (Filter.Eventually.of_forall fun x hx => Set.Ioc_subset_Iic_self hx)

lemma setIntegral_le_of_raise {μ ν : Measure ℝ} [IsFiniteMeasure ν] {d : ℝ} (hd : 0 ≤ d)
    (h : μ ≤ ENNReal.ofReal d • ν) (s : Set ℝ) :
    ∫ r in s, sechW r ∂μ ≤ d * ∫ r in s, sechW r ∂ν := by
  have h1 : μ.restrict s ≤ (ENNReal.ofReal d • ν).restrict s := Measure.restrict_mono subset_rfl h
  rw [Measure.restrict_smul] at h1
  have hint : Integrable sechW (ENNReal.ofReal d • ν.restrict s) :=
    ((integrable_sechW ν).integrableOn : Integrable sechW (ν.restrict s)).smul_measure
      ENNReal.ofReal_ne_top
  calc ∫ r in s, sechW r ∂μ ≤ ∫ r, sechW r ∂(ENNReal.ofReal d • ν.restrict s) :=
        integral_mono_measure h1 (ae_of_all _ sechW_nonneg) hint
    _ = d * ∫ r in s, sechW r ∂ν := by
        rw [integral_smul_measure, ENNReal.toReal_ofReal hd, smul_eq_mul]

lemma setIntegral_dyadic (μ : Measure ℝ) [IsFiniteMeasure μ] (J : ℕ) :
    ∫ r in Iic (1 / 4 + (2 * (2 : ℝ) ^ J) ^ 2), sechW r ∂μ =
      ∫ r in Iic (1 / 4 + ((2 : ℝ) ^ 0) ^ 2), sechW r ∂μ +
        ∑ j ∈ Finset.range (J + 1),
          ∫ r in Ioc (1 / 4 + ((2 : ℝ) ^ j) ^ 2) (1 / 4 + (2 * (2 : ℝ) ^ j) ^ 2), sechW r ∂μ := by
  have hstep : ∀ j : ℕ, 1 / 4 + ((2 : ℝ) ^ j) ^ 2 ≤ 1 / 4 + (2 * (2 : ℝ) ^ j) ^ 2 := by
    intro j
    have h0 : (0 : ℝ) ≤ 2 ^ j := by positivity
    nlinarith
  induction J with
  | zero =>
    rw [Finset.sum_range_one]
    exact setIntegral_Iic_split μ (hstep 0)
  | succ J ih =>
    rw [setIntegral_Iic_split μ (hstep (J + 1)), Finset.sum_range_succ, ← add_assoc]
    congr 1
    rw [show (2 : ℝ) ^ (J + 1) = 2 * 2 ^ J by rw [pow_succ, mul_comm]]
    exact ih

def MaassBlock (Mo : SpecModel) : Prop :=
  ∀ δ : ℝ, 0 < δ → ∃ C : ℝ, 0 < C ∧ ∀ (R : ℕ) (P T U : ℝ) (I : Finset ℤ) (a : ℤ → ℂ),
    0 < R → 0 < P → 1 ≤ T → MaassIdx P I →
    ∫ r in Ioc (1 / 4 + T ^ 2) (1 / 4 + (2 * T) ^ 2), sechW r ∂(Mo.μ R I a U) ≤
      C * (T ^ 2 + P / R) * ((P + 1) * T) ^ δ * l2 I a

lemma raise_arith {T P R δ' C₁ l : ℝ} {L : ℕ} (hT : 1 ≤ T) (hP : 0 < P) (hR : 1 ≤ R)
    (hδ'0 : 0 < δ') (hδ'1 : δ' ≤ 1 / 2) (hL1 : 1 ≤ L)
    (hLx : (L : ℝ) ≤ 1 + 8 * Real.pi * P / (R * T ^ (2 - δ'))) (hC₁ : 0 < C₁) (hl : 0 ≤ l) :
    degB L * (C₁ * T ^ 2 * ((P + 1) * T) ^ δ' * l) ≤
      C₁ * (1 + 1 / δ') * 676 * (T ^ 2 + P / R) * ((P + 1) * T) ^ (2 * δ') * l := by
  have hTpos : 0 < T := by linarith
  have hP1 : (1 : ℝ) ≤ P + 1 := by linarith
  have hT2d : 1 ≤ T ^ (2 - δ') := Real.one_le_rpow hT (by linarith)
  have hden : 0 < R * T ^ (2 - δ') := by positivity
  set x : ℝ := 8 * Real.pi * P / (R * T ^ (2 - δ')) with hxdef
  have hLr : (1 : ℝ) ≤ L := by exact_mod_cast hL1
  have hxle : x ≤ 8 * Real.pi * P := by
    rw [hxdef, div_le_iff₀ hden]
    have : 1 ≤ R * T ^ (2 - δ') := one_le_mul_of_one_le_of_one_le hR hT2d
    have h8 : 0 ≤ 8 * Real.pi * P := by positivity
    calc 8 * Real.pi * P = 8 * Real.pi * P * 1 := by ring
      _ ≤ 8 * Real.pi * P * (R * T ^ (2 - δ')) := mul_le_mul_of_nonneg_left this h8
  have hpi : Real.pi < 3.15 := Real.pi_lt_d2
  have h826 : 8 * Real.pi ≤ 26 := by linarith
  have hLy : (L : ℝ) ≤ 26 * (P + 1) := by
    have : 8 * Real.pi * P ≤ 26 * P := mul_le_mul_of_nonneg_right h826 hP.le
    linarith
  have hlog := one_add_log_le hL1 hLy hδ'0
  have h26 : (26 * (P + 1)) ^ δ' ≤ 26 * (P + 1) ^ δ' := by
    rw [Real.mul_rpow (by norm_num) (by linarith)]
    have h1 : (26 : ℝ) ^ δ' ≤ 26 := by
      calc (26 : ℝ) ^ δ' ≤ 26 ^ (1 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
        _ = 26 := Real.rpow_one 26
    exact mul_le_mul_of_nonneg_right h1 (by positivity)
  have hTd1 : 1 ≤ T ^ δ' := Real.one_le_rpow hT hδ'0.le
  have hLT : (L : ℝ) * T ^ 2 ≤ 26 * T ^ δ' * (T ^ 2 + P / R) := by
    have hsplit := rpow_mul_rpow_two_sub (δ := δ') hTpos
    have hxT : x * T ^ 2 = 8 * Real.pi * P * T ^ δ' / R := by
      rw [hxdef, ← hsplit]; field_simp
    have h1 : (L : ℝ) * T ^ 2 ≤ T ^ 2 + 8 * Real.pi * P * T ^ δ' / R := by
      have := mul_le_mul_of_nonneg_right hLx (by positivity : (0 : ℝ) ≤ T ^ 2)
      rw [add_mul, one_mul, hxT] at this; exact this
    have h2 : 8 * Real.pi * P * T ^ δ' / R ≤ 26 * T ^ δ' * (P / R) := by
      rw [mul_div_assoc', div_le_div_iff_of_pos_right (by positivity)]
      have h0 : 0 ≤ P * T ^ δ' := by positivity
      calc 8 * Real.pi * P * T ^ δ' = (8 * Real.pi) * (P * T ^ δ') := by ring
        _ ≤ 26 * (P * T ^ δ') := mul_le_mul_of_nonneg_right h826 h0
        _ = 26 * T ^ δ' * P := by ring
    have h3 : T ^ 2 ≤ 26 * T ^ δ' * T ^ 2 := le_mul_of_one_le_left (by positivity) (by linarith)
    calc (L : ℝ) * T ^ 2 ≤ T ^ 2 + 8 * Real.pi * P * T ^ δ' / R := h1
      _ ≤ 26 * T ^ δ' * T ^ 2 + 26 * T ^ δ' * (P / R) := add_le_add h3 h2
      _ = 26 * T ^ δ' * (T ^ 2 + P / R) := by ring
  have hslack : (P + 1) ^ δ' * T ^ δ' * ((P + 1) * T) ^ δ' = ((P + 1) * T) ^ (2 * δ') := by
    have hx : 0 < (P + 1) * T := by positivity
    rw [← Real.mul_rpow (by linarith) hTpos.le, ← Real.rpow_add hx]; congr 1; ring
  have hl0 : 0 ≤ 1 + Real.log L := by have := Real.log_nonneg hLr; linarith
  have hdeg : degB L * T ^ 2 ≤ (1 + 1 / δ') * 26 * (P + 1) ^ δ' * (26 * T ^ δ' * (T ^ 2 + P / R)) := by
    unfold degB
    calc (L : ℝ) * (1 + Real.log L) * T ^ 2 = (1 + Real.log L) * ((L : ℝ) * T ^ 2) := by ring
      _ ≤ ((1 + 1 / δ') * (26 * (P + 1)) ^ δ') * (26 * T ^ δ' * (T ^ 2 + P / R)) :=
          mul_le_mul hlog hLT (by positivity) (by positivity)
      _ ≤ ((1 + 1 / δ') * (26 * (P + 1) ^ δ')) * (26 * T ^ δ' * (T ^ 2 + P / R)) := by gcongr
      _ = (1 + 1 / δ') * 26 * (P + 1) ^ δ' * (26 * T ^ δ' * (T ^ 2 + P / R)) := by ring
  have hA : 0 ≤ C₁ * l * ((P + 1) * T) ^ δ' := by positivity
  calc degB L * (C₁ * T ^ 2 * ((P + 1) * T) ^ δ' * l)
      = C₁ * l * ((P + 1) * T) ^ δ' * (degB L * T ^ 2) := by ring
    _ ≤ C₁ * l * ((P + 1) * T) ^ δ' *
          ((1 + 1 / δ') * 26 * (P + 1) ^ δ' * (26 * T ^ δ' * (T ^ 2 + P / R))) :=
        mul_le_mul_of_nonneg_left hdeg hA
    _ = C₁ * (1 + 1 / δ') * 676 * (T ^ 2 + P / R) * l *
          ((P + 1) ^ δ' * T ^ δ' * ((P + 1) * T) ^ δ') := by ring
    _ = C₁ * (1 + 1 / δ') * 676 * (T ^ 2 + P / R) * ((P + 1) * T) ^ (2 * δ') * l := by
        rw [hslack]; ring

set_option maxHeartbeats 800000 in
theorem maassBlock_of_parts (Mo : SpecModel) (hW : MaassProduct Mo) (hR : MaassLevelRaise Mo)
    (hC : MaassClean Mo) : MaassBlock Mo := by
  intro δ hδ
  set δ' : ℝ := min δ 1 / 2 with hδ'def
  have hm0 : 0 < min δ 1 := lt_min hδ one_pos
  have hδ'0 : 0 < δ' := by positivity
  have hδ'1 : δ' ≤ 1 / 2 := by have := min_le_right δ 1; rw [hδ'def]; linarith
  have hδ'δ : 2 * δ' ≤ δ := by have := min_le_left δ 1; rw [hδ'def]; linarith
  obtain ⟨C₀, hC₀, hW'⟩ := hW
  obtain ⟨C₁, T₀, hC₁, hC'⟩ := hC δ' hδ'0
  set m : ℝ := max (T₀ ^ 2) 1 with hmdef
  have hm1 : 1 ≤ m := le_max_right _ _
  refine ⟨9 * C₀ * m + C₁ * (1 + 1 / δ') * 676, by positivity, ?_⟩
  intro R P T U I a hR0 hP hT hI
  have := Mo.finite R I a U
  have hl2 := l2_nonneg I a
  have hRr : (1 : ℝ) ≤ R := by exact_mod_cast hR0
  have hTpos : (0 : ℝ) < T := by linarith
  have hP1 : (1 : ℝ) ≤ P + 1 := by linarith
  have hPT1 : 1 ≤ (P + 1) * T := one_le_mul_of_one_le_of_one_le hP1 hT
  set B : ℝ := ((P + 1) * T) ^ δ with hBdef
  have hB1 : 1 ≤ B := Real.one_le_rpow hPT1 hδ.le
  have hPR : 0 ≤ P / R := by positivity
  set Q : ℝ := T ^ 2 + P / R with hQdef
  have hQ0 : 0 ≤ Q := by positivity
  by_cases h : T₀ ≤ T ∧ (P + 1) ^ δ' ≤ T
  · obtain ⟨hT₀, hTP⟩ := h
    have hT2d : 1 ≤ T ^ (2 - δ') := Real.one_le_rpow hT (by linarith)
    have hden : 0 < (R : ℝ) * T ^ (2 - δ') := by positivity
    set x : ℝ := 8 * Real.pi * P / (R * T ^ (2 - δ')) with hxdef
    have hx0 : 0 ≤ x := by positivity
    obtain ⟨L, hL1, hxL, hLx⟩ := exists_level x hx0
    have hclean : 8 * Real.pi * P ≤ ((R * L : ℕ) : ℝ) * T ^ (2 - δ') := by
      have e : 8 * Real.pi * P = x * (R * T ^ (2 - δ')) := by rw [hxdef]; field_simp
      push_cast
      calc 8 * Real.pi * P = x * (R * T ^ (2 - δ')) := e
        _ ≤ (L : ℝ) * (R * T ^ (2 - δ')) := mul_le_mul_of_nonneg_right hxL hden.le
        _ = (R : ℝ) * L * T ^ (2 - δ') := by ring
    have hRL : 0 < R * L := Nat.mul_pos hR0 (by omega)
    have := Mo.finite (R * L) I a U
    have hcoh := hC' (R * L) P T U I a hRL hP hT₀ hTP hclean hI
    have hraise := setIntegral_le_of_raise (degB_nonneg hL1) (hR R L I a U hR0 (by omega))
      (Ioc (1 / 4 + T ^ 2) (1 / 4 + (2 * T) ^ 2))
    have harith := raise_arith hT hP hRr hδ'0 hδ'1 hL1 hLx hC₁ hl2
    have hsl : ((P + 1) * T) ^ (2 * δ') ≤ B := Real.rpow_le_rpow_of_exponent_le hPT1 hδ'δ
    calc ∫ r in Ioc (1 / 4 + T ^ 2) (1 / 4 + (2 * T) ^ 2), sechW r ∂(Mo.μ R I a U)
        ≤ degB L * ∫ r in Ioc (1 / 4 + T ^ 2) (1 / 4 + (2 * T) ^ 2), sechW r ∂(Mo.μ (R * L) I a U) :=
          hraise
      _ ≤ degB L * (C₁ * T ^ 2 * ((P + 1) * T) ^ δ' * l2 I a) :=
          mul_le_mul_of_nonneg_left hcoh (degB_nonneg hL1)
      _ ≤ C₁ * (1 + 1 / δ') * 676 * Q * ((P + 1) * T) ^ (2 * δ') * l2 I a := harith
      _ ≤ C₁ * (1 + 1 / δ') * 676 * Q * B * l2 I a := by gcongr
      _ ≤ (9 * C₀ * m + C₁ * (1 + 1 / δ') * 676) * Q * B * l2 I a := by
          have : 0 ≤ 9 * C₀ * m * Q * B * l2 I a := by positivity
          have e : (9 * C₀ * m + C₁ * (1 + 1 / δ') * 676) * Q * B * l2 I a =
              9 * C₀ * m * Q * B * l2 I a + C₁ * (1 + 1 / δ') * 676 * Q * B * l2 I a := by ring
          rw [e]; linarith
  · have hsmall : T ^ 2 ≤ m * B := by
      have hPd : (P + 1) ^ (2 * δ') ≤ B := by
        calc (P + 1) ^ (2 * δ') ≤ (P + 1) ^ δ := Real.rpow_le_rpow_of_exponent_le hP1 hδ'δ
          _ ≤ ((P + 1) * T) ^ δ := by
              apply Real.rpow_le_rpow (by linarith) _ hδ.le
              exact le_mul_of_one_le_right (by linarith) hT
      have hmB : m ≤ m * B := le_mul_of_one_le_right (by linarith) hB1
      have hBmB : B ≤ m * B := le_mul_of_one_le_left (by linarith) hm1
      rcases not_and_or.mp h with h1 | h1
      · push Not at h1
        have hK2 : T ^ 2 ≤ T₀ ^ 2 := pow_le_pow_left₀ hTpos.le h1.le 2
        have hmK : T₀ ^ 2 ≤ m := le_max_left _ _
        linarith
      · push Not at h1
        have hK2 : T ^ 2 ≤ (P + 1) ^ (2 * δ') := by
          rw [show 2 * δ' = δ' + δ' by ring, Real.rpow_add (by linarith), ← sq]
          exact pow_le_pow_left₀ hTpos.le h1.le 2
        linarith
    have hprod := hW' R P (2 * T) U I a hR0 hP (by linarith) hI
    have hsub := setIntegral_Ioc_le_Iic (Mo.μ R I a U) (1 / 4 + T ^ 2) (1 / 4 + (2 * T) ^ 2)
    have h9 : (1 + 2 * T) ^ 2 ≤ 9 * T ^ 2 := by nlinarith
    calc ∫ r in Ioc (1 / 4 + T ^ 2) (1 / 4 + (2 * T) ^ 2), sechW r ∂(Mo.μ R I a U)
        ≤ C₀ * (1 + 2 * T) ^ 2 * (1 + P / R) * l2 I a := hsub.trans hprod
      _ ≤ C₀ * (9 * T ^ 2) * (1 + P / R) * l2 I a := by gcongr
      _ = 9 * C₀ * l2 I a * (T ^ 2 + T ^ 2 * (P / R)) := by ring
      _ ≤ 9 * C₀ * l2 I a * (m * B * Q) := by
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          rw [hQdef]
          have h1 : T ^ 2 ≤ m * B * T ^ 2 :=
            le_mul_of_one_le_left (by positivity) (one_le_mul_of_one_le_of_one_le hm1 hB1)
          have h2 : T ^ 2 * (P / R) ≤ m * B * (P / R) := mul_le_mul_of_nonneg_right hsmall hPR
          calc T ^ 2 + T ^ 2 * (P / R) ≤ m * B * T ^ 2 + m * B * (P / R) := add_le_add h1 h2
            _ = m * B * (T ^ 2 + P / R) := by ring
      _ ≤ (9 * C₀ * m + C₁ * (1 + 1 / δ') * 676) * Q * B * l2 I a := by
          have : 0 ≤ C₁ * (1 + 1 / δ') * 676 * Q * B * l2 I a := by positivity
          have e : (9 * C₀ * m + C₁ * (1 + 1 / δ') * 676) * Q * B * l2 I a =
              9 * C₀ * l2 I a * (m * B * Q) + C₁ * (1 + 1 / δ') * 676 * Q * B * l2 I a := by ring
          rw [e]; linarith

lemma dyadic_close {b : ℕ → ℝ} {low C₀ Cb ε T P R l : ℝ} {J : ℕ} (hε : 0 < ε) (hC₀ : 0 < C₀)
    (hCb : 0 < Cb) (hT : 1 ≤ T) (hP : 0 < P) (hR : 1 ≤ R) (hl : 0 ≤ l) (hJT : (2 : ℝ) ^ J ≤ T)
    (hlow : low ≤ C₀ * (1 + P / R) * l)
    (hb : ∀ j ∈ Finset.range (J + 1),
      b j ≤ Cb * (((2 : ℝ) ^ j) ^ 2 + P / R) * ((P + 1) * (2 : ℝ) ^ j) ^ (ε / 2) * l) :
    low + ∑ j ∈ Finset.range (J + 1), b j ≤
      (C₀ + Cb * (2 + 2 / (ε / 2))) * (T ^ 2 + P / R) * (R * (P + 1) * T) ^ ε * l := by
  set δ : ℝ := ε / 2 with hδdef
  have hδ : 0 < δ := by positivity
  have hP1 : (1 : ℝ) ≤ P + 1 := by linarith
  have hPR : 0 ≤ P / R := div_nonneg hP.le (by linarith)
  set E : ℝ := ((P + 1) * T) ^ δ with hEdef
  have hPT1 : 1 ≤ (P + 1) * T := one_le_mul_of_one_le_of_one_le hP1 hT
  have hE1 : 1 ≤ E := Real.one_le_rpow hPT1 hδ.le
  have hblock : ∀ j ∈ Finset.range (J + 1), b j ≤ Cb * E * l * ((4 : ℝ) ^ j + P / R) := by
    intro j hj
    have hjJ : j ≤ J := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    have h := hb j hj
    have h2j : (2 : ℝ) ^ j ≤ T := (pow_le_pow_right₀ (by norm_num) hjJ).trans hJT
    have hEj : ((P + 1) * (2 : ℝ) ^ j) ^ δ ≤ E := by
      apply Real.rpow_le_rpow (by positivity) _ hδ.le
      exact mul_le_mul_of_nonneg_left h2j (by linarith)
    have h4 : ((2 : ℝ) ^ j) ^ 2 = (4 : ℝ) ^ j := by rw [← pow_mul, mul_comm, pow_mul]; norm_num
    rw [h4] at h
    refine h.trans ?_
    have : 0 ≤ Cb * ((4 : ℝ) ^ j + P / R) := by positivity
    calc Cb * ((4 : ℝ) ^ j + P / R) * ((P + 1) * (2 : ℝ) ^ j) ^ δ * l
        ≤ Cb * ((4 : ℝ) ^ j + P / R) * E * l := by gcongr
      _ = Cb * E * l * ((4 : ℝ) ^ j + P / R) := by ring
  have hJcount : ((J : ℝ) + 1) ≤ (1 + 2 / δ) * T ^ δ := by
    have hlog2 : (1 : ℝ) / 2 < Real.log 2 := by
      have := Real.log_two_gt_d9; linarith
    have h1 : (J : ℝ) * Real.log 2 ≤ T ^ δ / δ := by
      have := Real.log_le_rpow_div (x := (2 : ℝ) ^ J) (by positivity) hδ
      rw [Real.log_pow] at this
      refine this.trans ?_
      apply div_le_div_of_nonneg_right _ hδ.le
      exact Real.rpow_le_rpow (by positivity) hJT hδ.le
    have hT1 : 1 ≤ T ^ δ := Real.one_le_rpow hT hδ.le
    have hJ0 : (0 : ℝ) ≤ J := by positivity
    have h2 : (J : ℝ) ≤ 2 * (T ^ δ / δ) := by
      have : (J : ℝ) * (1 / 2) ≤ (J : ℝ) * Real.log 2 := mul_le_mul_of_nonneg_left hlog2.le hJ0
      linarith
    have : 2 * (T ^ δ / δ) = 2 / δ * T ^ δ := by ring
    have h3 : (1 : ℝ) ≤ 1 * T ^ δ := by linarith
    linarith
  have hgeom : ∑ j ∈ Finset.range (J + 1), ((4 : ℝ) ^ j + P / R) ≤
      2 * T ^ 2 + (1 + 2 / δ) * T ^ δ * (P / R) := by
    rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    have h1 := geom_four_le (J + 1)
    have h2 : (4 : ℝ) ^ (J + 1) / 3 ≤ 2 * T ^ 2 := by
      have : (4 : ℝ) ^ (J + 1) = 4 * ((2 : ℝ) ^ J) ^ 2 := by
        rw [pow_succ, ← pow_mul, mul_comm J 2, pow_mul]; norm_num; ring
      rw [this]
      have : ((2 : ℝ) ^ J) ^ 2 ≤ T ^ 2 := pow_le_pow_left₀ (by positivity) hJT 2
      have : (0 : ℝ) ≤ T ^ 2 := by positivity
      linarith
    have h3 : ((J + 1 : ℕ) : ℝ) * (P / R) ≤ (1 + 2 / δ) * T ^ δ * (P / R) := by
      push_cast; exact mul_le_mul_of_nonneg_right hJcount hPR
    linarith
  have hTd1 : 1 ≤ T ^ δ := Real.one_le_rpow hT hδ.le
  have hfinal_slack : E * T ^ δ ≤ (R * (P + 1) * T) ^ ε := by
    have hT0 : (0 : ℝ) ≤ T := by linarith
    calc E * T ^ δ ≤ E * ((P + 1) * T) ^ δ := by
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          apply Real.rpow_le_rpow hT0 _ hδ.le
          exact le_mul_of_one_le_left hT0 hP1
      _ = ((P + 1) * T) ^ ε := by
          rw [hEdef, ← Real.rpow_add (by positivity)]; congr 1; rw [hδdef]; ring
      _ ≤ (R * (P + 1) * T) ^ ε := by
          apply Real.rpow_le_rpow (by positivity) _ hε.le
          rw [mul_assoc]
          exact le_mul_of_one_le_left (by positivity) hR
  have hS1 : 1 ≤ (R * (P + 1) * T) ^ ε := by
    have : 1 ≤ R * (P + 1) * T := by
      have := one_le_mul_of_one_le_of_one_le hR hP1
      exact one_le_mul_of_one_le_of_one_le this hT
    exact Real.one_le_rpow this hε.le
  calc low + ∑ j ∈ Finset.range (J + 1), b j
      ≤ C₀ * (1 + P / R) * l + ∑ j ∈ Finset.range (J + 1), Cb * E * l * ((4 : ℝ) ^ j + P / R) :=
        (add_le_add) hlow (Finset.sum_le_sum hblock)
    _ = C₀ * (1 + P / R) * l + Cb * E * l * ∑ j ∈ Finset.range (J + 1), ((4 : ℝ) ^ j + P / R) := by
        rw [← Finset.mul_sum]
    _ ≤ C₀ * (1 + P / R) * l + Cb * E * l * (2 * T ^ 2 + (1 + 2 / δ) * T ^ δ * (P / R)) := by
        gcongr
    _ ≤ (C₀ + Cb * (2 + 2 / δ)) * (T ^ 2 + P / R) * (R * (P + 1) * T) ^ ε * l :=
        final_arith hC₀ hCb hδ hT hPR hl hE1 hTd1 hS1 hfinal_slack

set_option maxHeartbeats 800000 in
theorem sieveSum_of_block (Mo : SpecModel) (hW : MaassProduct Mo) (hB : MaassBlock Mo) :
    SieveSum Mo := by
  intro ε hε
  obtain ⟨C₀, hC₀, hW'⟩ := hW
  obtain ⟨Cb, hCb, hB'⟩ := hB (ε / 2) (by positivity)
  refine ⟨4 * C₀ + Cb * (2 + 2 / (ε / 2)), by positivity, ?_⟩
  intro R P T U I a hR0 hP hT hI
  have hI' : MaassIdx P I := hI
  have := Mo.finite R I a U
  have hl2 := l2_nonneg I a
  have hRr : (1 : ℝ) ≤ R := by exact_mod_cast hR0
  set N := ⌊T⌋₊ with hNdef
  have hN1 : 1 ≤ N := Nat.le_floor (by exact_mod_cast hT)
  have hNT : (N : ℝ) ≤ T := Nat.floor_le (by linarith)
  set J := Nat.log 2 N with hJdef
  have hNlt : N < 2 ^ (J + 1) := Nat.lt_pow_succ_log_self (by norm_num) N
  have hJN : 2 ^ J ≤ N := Nat.pow_log_le_self 2 (by omega)
  have hJT : (2 : ℝ) ^ J ≤ T := by
    calc (2 : ℝ) ^ J = ((2 ^ J : ℕ) : ℝ) := by push_cast; ring
      _ ≤ N := by exact_mod_cast hJN
      _ ≤ T := hNT
  have hTtop : T ≤ 2 * (2 : ℝ) ^ J := by
    have h1 : T < (N : ℝ) + 1 := Nat.lt_floor_add_one T
    have h2 : (N : ℝ) + 1 ≤ ((2 ^ (J + 1) : ℕ) : ℝ) := by exact_mod_cast hNlt
    have h3 : ((2 ^ (J + 1) : ℕ) : ℝ) = 2 * (2 : ℝ) ^ J := by push_cast; ring
    linarith
  have hmono : ∫ r in Iic (1 / 4 + T ^ 2), sechW r ∂(Mo.μ R I a U) ≤
      ∫ r in Iic (1 / 4 + (2 * (2 : ℝ) ^ J) ^ 2), sechW r ∂(Mo.μ R I a U) := by
    apply setIntegral_Iic_mono
    have : T ^ 2 ≤ (2 * (2 : ℝ) ^ J) ^ 2 := pow_le_pow_left₀ (by linarith) hTtop 2
    linarith
  have hlow : ∫ r in Iic (1 / 4 + ((2 : ℝ) ^ 0) ^ 2), sechW r ∂(Mo.μ R I a U) ≤
      (4 * C₀) * (1 + P / R) * l2 I a := by
    have h := hW' R P 1 U I a hR0 hP le_rfl hI'
    rw [pow_zero]
    calc ∫ r in Iic (1 / 4 + (1 : ℝ) ^ 2), sechW r ∂(Mo.μ R I a U)
        ≤ C₀ * (1 + 1) ^ 2 * (1 + P / R) * l2 I a := h
      _ = (4 * C₀) * (1 + P / R) * l2 I a := by ring
  have hblocks : ∀ j ∈ Finset.range (J + 1),
      ∫ r in Ioc (1 / 4 + ((2 : ℝ) ^ j) ^ 2) (1 / 4 + (2 * (2 : ℝ) ^ j) ^ 2), sechW r ∂(Mo.μ R I a U) ≤
        Cb * (((2 : ℝ) ^ j) ^ 2 + P / R) * ((P + 1) * (2 : ℝ) ^ j) ^ (ε / 2) * l2 I a :=
    fun j _ => hB' R P ((2 : ℝ) ^ j) U I a hR0 hP (one_le_pow₀ (by norm_num)) hI'
  calc ∫ r in Iic (1 / 4 + T ^ 2), 1 / Real.cosh (Real.pi * tpar r) ∂(Mo.μ R I a U)
      = ∫ r in Iic (1 / 4 + T ^ 2), sechW r ∂(Mo.μ R I a U) := rfl
    _ ≤ ∫ r in Iic (1 / 4 + (2 * (2 : ℝ) ^ J) ^ 2), sechW r ∂(Mo.μ R I a U) := hmono
    _ = _ := setIntegral_dyadic (Mo.μ R I a U) J
    _ ≤ (4 * C₀ + Cb * (2 + 2 / (ε / 2))) * (T ^ 2 + P / R) * (R * (P + 1) * T) ^ ε * l2 I a :=
        dyadic_close hε (by positivity) hCb hT hP hRr hl2 hJT hlow hblocks
    _ = (4 * C₀ + Cb * (2 + 2 / (ε / 2))) * (T ^ 2 + P / R) * (R * (P + 1) * T) ^ ε *
          ∑ n ∈ I, ‖a n‖ ^ 2 := rfl

theorem sieveSum_of_parts (Mo : SpecModel) (hW : MaassProduct Mo) (hR : MaassLevelRaise Mo)
    (hC : MaassClean Mo) : SieveSum Mo :=
  sieveSum_of_block Mo hW (maassBlock_of_parts Mo hW hR hC)

end BlueMod.FI.Sieve
end

-- Source: Conjectures/Goldbach/BlueKloostermanModulation/FixedIndex/SieveKernel.lean (this project)
section
namespace BlueMod.FI.Sieve

open MeasureTheory Set BlueMod.FI
open scoped ContDiff

noncomputable def klS (m n : ℤ) (c : ℕ) : ℂ :=
  if h : c = 0 then 0 else @S c ⟨h⟩ (m : ZMod c) (n : ZMod c)

noncomputable def psiK (w : ℝ → ℝ) (K : ℕ) (x : ℝ) : ℂ :=
  ∑ k ∈ Finset.range (3 * K + 1),
    if Even k ∧ 2 ≤ k then
      ((k - 1 : ℕ) : ℂ) * ((w ((k : ℝ) / K) : ℝ) : ℂ) * Complex.I ^ k *
        Complex.besselJ ((k - 1 : ℕ) : ℂ) (x : ℂ)
    else 0

end BlueMod.FI.Sieve
end

-- Source: Conjectures/Goldbach/BlueKloostermanModulation/FixedIndex/SievePsiLarge.lean (this project)
section
namespace BlueMod.FI.Sieve

open MeasureTheory Set
open scoped ContDiff

lemma norm_cexp_I_mul_ofReal' (a : ℝ) : ‖Complex.exp (Complex.I * (a : ℂ))‖ = 1 := by
  rw [mul_comm]; exact Complex.norm_exp_ofReal_mul_I a

lemma fdt_tail {φ1 φ2 : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hφ1 : ∀ t ∈ Icc a b, HasDerivAt φ1 (φ2 t) t) (hφ2 : ContinuousOn φ2 (Icc a b))
    (hne : ∀ t ∈ Icc a b, φ1 t ≠ 0)
    (hsgn : (∀ t ∈ Icc a b, 0 ≤ φ2 t) ∨ (∀ t ∈ Icc a b, φ2 t ≤ 0))
    {f : ℝ → ℂ} (hf : ∀ t ∈ Icc a b, ‖f t‖ = |φ2 t / φ1 t ^ 2|) :
    ‖∫ t in a..b, f t‖ ≤ |(φ1 b)⁻¹ - (φ1 a)⁻¹| := by
  have huIcc : uIcc a b = Icc a b := uIcc_of_le hab
  have hφ1c : ContinuousOn φ1 (Icc a b) := fun t ht => (hφ1 t ht).continuousAt.continuousWithinAt
  have hGc : ContinuousOn (fun t => -φ2 t / φ1 t ^ 2) (Icc a b) :=
    hφ2.neg.div (hφ1c.pow 2) (fun t ht => pow_ne_zero 2 (hne t ht))
  have hGi : IntervalIntegrable (fun t => -φ2 t / φ1 t ^ 2) volume a b :=
    (huIcc ▸ hGc).intervalIntegrable
  have hFTC : ∫ t in a..b, -φ2 t / φ1 t ^ 2 = (φ1 b)⁻¹ - (φ1 a)⁻¹ := by
    apply intervalIntegral.integral_eq_sub_of_hasDerivAt _ hGi
    intro t ht
    rw [huIcc] at ht
    exact (hφ1 t ht).inv (hne t ht)
  have hIoc : ∀ t ∈ Ioc a b, t ∈ Icc a b := fun t ht => ⟨ht.1.le, ht.2⟩
  rcases hsgn with h | h
  · have hb : ‖∫ t in a..b, f t‖ ≤ ∫ t in a..b, -(-φ2 t / φ1 t ^ 2) := by
      apply intervalIntegral.norm_integral_le_of_norm_le hab
      · refine Filter.Eventually.of_forall (fun t ht => ?_)
        have ht' := hIoc t ht
        rw [hf t ht', abs_of_nonneg (div_nonneg (h t ht') (sq_nonneg _))]
        ring_nf; exact le_rfl
      · exact hGi.neg
    rw [intervalIntegral.integral_neg, hFTC] at hb
    exact hb.trans (neg_le_abs _)
  · have hb : ‖∫ t in a..b, f t‖ ≤ ∫ t in a..b, -φ2 t / φ1 t ^ 2 := by
      apply intervalIntegral.norm_integral_le_of_norm_le hab
      · refine Filter.Eventually.of_forall (fun t ht => ?_)
        have ht' := hIoc t ht
        rw [hf t ht', abs_of_nonpos (div_nonpos_of_nonpos_of_nonneg (h t ht') (sq_nonneg _))]
        ring_nf; exact le_rfl
      · exact hGi
    rw [hFTC] at hb
    exact hb.trans (le_abs_self _)

theorem fdt_norm_integral_le {φ φ1 φ2 : ℝ → ℝ} {a b μ : ℝ} (hab : a ≤ b) (hμ : 0 < μ)
    (hφ : ∀ t ∈ Icc a b, HasDerivAt φ (φ1 t) t)
    (hφ1 : ∀ t ∈ Icc a b, HasDerivAt φ1 (φ2 t) t)
    (hφ2 : ContinuousOn φ2 (Icc a b))
    (hsgn : (∀ t ∈ Icc a b, 0 ≤ φ2 t) ∨ (∀ t ∈ Icc a b, φ2 t ≤ 0))
    (hlow : (∀ t ∈ Icc a b, μ ≤ φ1 t) ∨ (∀ t ∈ Icc a b, φ1 t ≤ -μ)) :
    ‖∫ t in a..b, Complex.exp (Complex.I * (φ t : ℂ))‖ ≤ 3 / μ := by
  have huIcc : uIcc a b = Icc a b := uIcc_of_le hab
  have hne : ∀ t ∈ Icc a b, φ1 t ≠ 0 := by
    intro t ht h0
    rcases hlow with h1 | h1
    · have := h1 t ht; linarith
    · have := h1 t ht; linarith

  have hinv_le : ∀ t ∈ Icc a b, |(φ1 t)⁻¹| ≤ μ⁻¹ := by
    intro t ht
    rw [abs_inv]
    apply inv_anti₀ hμ
    rcases hlow with h1 | h1
    · have := h1 t ht; rw [abs_of_pos (by linarith)]; exact this
    · have := h1 t ht; rw [abs_of_neg (by linarith)]; linarith
  have hdiff : |(φ1 b)⁻¹ - (φ1 a)⁻¹| ≤ μ⁻¹ := by
    have ha : a ∈ Icc a b := ⟨le_rfl, hab⟩
    have hb : b ∈ Icc a b := ⟨hab, le_rfl⟩
    have h1 := abs_le.mp (hinv_le a ha)
    have h2 := abs_le.mp (hinv_le b hb)
    rw [abs_le]
    rcases hlow with hl | hl
    · have pa : 0 < (φ1 a)⁻¹ := inv_pos.mpr (by linarith [hl a ha])
      have pb : 0 < (φ1 b)⁻¹ := inv_pos.mpr (by linarith [hl b hb])
      constructor <;> linarith
    · have pa : (φ1 a)⁻¹ < 0 := inv_lt_zero.mpr (by linarith [hl a ha])
      have pb : (φ1 b)⁻¹ < 0 := inv_lt_zero.mpr (by linarith [hl b hb])
      constructor <;> linarith
  set u : ℝ → ℂ := fun t => -Complex.I * (((φ1 t)⁻¹ : ℝ) : ℂ) with hu
  set u' : ℝ → ℂ := fun t => -Complex.I * ((-φ2 t / φ1 t ^ 2 : ℝ) : ℂ) with hu'
  set v : ℝ → ℂ := fun t => Complex.exp (Complex.I * (φ t : ℂ)) with hv
  set v' : ℝ → ℂ := fun t => Complex.exp (Complex.I * (φ t : ℂ)) * (Complex.I * (φ1 t : ℂ))
    with hv'
  have hφ1c : ContinuousOn φ1 (Icc a b) := fun t ht => (hφ1 t ht).continuousAt.continuousWithinAt
  have hφc : ContinuousOn φ (Icc a b) := fun t ht => (hφ t ht).continuousAt.continuousWithinAt
  have hderu : ∀ t ∈ uIcc a b, HasDerivAt u (u' t) t := by
    intro t ht
    rw [huIcc] at ht
    exact ((hφ1 t ht).inv (hne t ht)).ofReal_comp.const_mul (-Complex.I)
  have hderv : ∀ t ∈ uIcc a b, HasDerivAt v (v' t) t := by
    intro t ht
    rw [huIcc] at ht
    exact (((hφ t ht).ofReal_comp).const_mul Complex.I).cexp
  have hu'c : ContinuousOn u' (Icc a b) := by
    apply ContinuousOn.mul continuousOn_const
    apply Complex.continuous_ofReal.comp_continuousOn
    exact hφ2.neg.div (hφ1c.pow 2) (fun t ht => pow_ne_zero 2 (hne t ht))
  have hv'c : ContinuousOn v' (Icc a b) := by
    apply ContinuousOn.mul
    · exact Complex.continuous_exp.comp_continuousOn
        (continuousOn_const.mul (Complex.continuous_ofReal.comp_continuousOn hφc))
    · exact continuousOn_const.mul (Complex.continuous_ofReal.comp_continuousOn hφ1c)
  have hibp := intervalIntegral.integral_mul_deriv_eq_deriv_mul hderu hderv
    ((huIcc ▸ hu'c).intervalIntegrable) ((huIcc ▸ hv'c).intervalIntegrable)
  have hcongr : ∫ t in a..b, Complex.exp (Complex.I * (φ t : ℂ)) = ∫ t in a..b, u t * v' t := by
    apply intervalIntegral.integral_congr
    intro t ht
    rw [huIcc] at ht
    have h0 : (φ1 t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (hne t ht)
    simp only [u, v']
    push_cast
    field_simp
    ring_nf
    rw [Complex.I_sq]
    ring
  have hnuv : ∀ t, ‖u t * v t‖ = |(φ1 t)⁻¹| := by
    intro t
    simp only [u, v]
    rw [norm_mul, norm_cexp_I_mul_ofReal', mul_one, norm_mul, norm_neg, Complex.norm_I, one_mul,
      Complex.norm_real, Real.norm_eq_abs]
  have htail : ‖∫ t in a..b, u' t * v t‖ ≤ |(φ1 b)⁻¹ - (φ1 a)⁻¹| := by
    apply fdt_tail hab hφ1 hφ2 hne hsgn
    intro t _
    simp only [u', v]
    rw [norm_mul, norm_cexp_I_mul_ofReal', mul_one, norm_mul, norm_neg, Complex.norm_I, one_mul,
      Complex.norm_real, Real.norm_eq_abs, neg_div, abs_neg]
  rw [hcongr, hibp]
  have ha : a ∈ Icc a b := ⟨le_rfl, hab⟩
  have hb : b ∈ Icc a b := ⟨hab, le_rfl⟩
  calc ‖u b * v b - u a * v a - ∫ t in a..b, u' t * v t‖
      ≤ ‖u b * v b‖ + ‖u a * v a‖ + ‖∫ t in a..b, u' t * v t‖ := by
        refine (norm_sub_le _ _).trans ?_
        gcongr
        exact norm_sub_le _ _
    _ ≤ μ⁻¹ + μ⁻¹ + μ⁻¹ := by
        rw [hnuv, hnuv]
        gcongr
        · exact hinv_le b hb
        · exact hinv_le a ha
        · exact htail.trans hdiff
    _ = 3 / μ := by ring

noncomputable def bInt (x n θ : ℝ) : ℂ :=
  Complex.exp (Complex.I * ((x * Real.sin θ - n * θ : ℝ) : ℂ))

lemma continuous_bInt (x n : ℝ) : Continuous (bInt x n) := by
  unfold bInt; fun_prop

lemma norm_bInt (x n θ : ℝ) : ‖bInt x n θ‖ = 1 := norm_cexp_I_mul_ofReal' _

lemma bInt_neg (x n θ : ℝ) : bInt x n (-θ) = (starRingEnd ℂ) (bInt x n θ) := by
  unfold bInt
  rw [← Complex.exp_conj, map_mul, Complex.conj_I, Complex.conj_ofReal]
  apply congrArg Complex.exp
  rw [Real.sin_neg]
  push_cast
  ring

lemma bphase_hasDerivAt (x n t : ℝ) :
    HasDerivAt (fun θ => x * Real.sin θ - n * θ) (x * Real.cos t - n) t := by
  have h1 : HasDerivAt (fun θ => x * Real.sin θ) (x * Real.cos t) t :=
    (Real.hasDerivAt_sin t).const_mul x
  have h2 : HasDerivAt (fun θ : ℝ => n * θ) n t := by
    convert (hasDerivAt_id' t).const_mul n using 1; ring
  exact h1.sub h2

lemma bphase1_hasDerivAt (x n t : ℝ) :
    HasDerivAt (fun θ => x * Real.cos θ - n) (-(x * Real.sin t)) t := by
  have h := ((Real.hasDerivAt_cos t).const_mul x).sub_const n
  simpa using h

lemma sin_ge_third {z : ℝ} (h1 : -9 / 8 ≤ z - Real.pi / 2) (h2 : z - Real.pi / 2 ≤ 1) :
    1 / 3 ≤ Real.sin z := by
  rw [← Real.cos_sub_pi_div_two]
  have := Real.one_sub_sq_div_two_le_cos (x := z - Real.pi / 2)
  nlinarith [mul_nonneg (sub_nonneg.mpr h1) (sub_nonneg.mpr h2)]

lemma cos_gap {y d : ℝ} (hy1 : 1 ≤ y) (hy2 : y ≤ Real.pi / 2) (hd0 : 0 ≤ d) (hd1 : d ≤ 1 / 4) :
    d / 6 ≤ Real.cos (y - d) - Real.cos y ∧ d / 6 ≤ Real.cos y - Real.cos (y + d) := by
  have hpi4 := Real.pi_le_four
  have hpi2 := Real.two_le_pi
  have hs : d / 4 ≤ Real.sin (d / 2) := by
    have h := Real.mul_le_sin (x := d / 2) (by linarith) (by linarith)
    have : d / 4 ≤ 2 / Real.pi * (d / 2) := by
      rw [show 2 / Real.pi * (d / 2) = d / Real.pi by ring]
      exact div_le_div_of_nonneg_left hd0 Real.pi_pos hpi4
    linarith
  have hA : 1 / 3 ≤ Real.sin (y - d / 2) := sin_ge_third (by linarith) (by linarith)
  have hB : 1 / 3 ≤ Real.sin (y + d / 2) := sin_ge_third (by linarith) (by linarith)
  have e1 : Real.cos (y - d) - Real.cos y = 2 * Real.sin (y - d / 2) * Real.sin (d / 2) := by
    rw [Real.cos_sub_cos, show (y - d + y) / 2 = y - d / 2 by ring,
      show (y - d - y) / 2 = -(d / 2) by ring, Real.sin_neg]
    ring
  have e2 : Real.cos y - Real.cos (y + d) = 2 * Real.sin (y + d / 2) * Real.sin (d / 2) := by
    rw [Real.cos_sub_cos, show (y + (y + d)) / 2 = y + d / 2 by ring,
      show (y - (y + d)) / 2 = -(d / 2) by ring, Real.sin_neg]
    ring
  rw [e1, e2]
  constructor <;> nlinarith

theorem half_integral_bound {x n : ℝ} (hx : 16 ≤ x) (hn : 0 ≤ n) (hnx : 2 * n ≤ x) :
    ‖∫ θ in (0 : ℝ)..Real.pi, bInt x n θ‖ ≤ 38 / Real.sqrt x := by
  have hpi4 := Real.pi_le_four
  have hpi2 := Real.two_le_pi
  have hx0 : 0 < x := by linarith
  set c := n / x with hc
  have hc0 : 0 ≤ c := div_nonneg hn hx0.le
  have hc1 : c ≤ 1 / 2 := by rw [hc, div_le_iff₀ hx0]; linarith
  have hnc : n = x * c := by rw [hc]; field_simp
  set θ₀ := Real.arccos c with hθ₀
  have hcos : Real.cos θ₀ = c := Real.cos_arccos (by linarith) (by linarith)
  have hθ₀le : θ₀ ≤ Real.pi / 2 := Real.arccos_le_pi_div_two.mpr hc0
  have hθ₀0 : 0 ≤ θ₀ := Real.arccos_nonneg c
  have hθ₀ge : 1 ≤ θ₀ := by
    by_contra h
    push Not at h
    have h1 := Real.one_sub_sq_div_two_le_cos (x := θ₀)
    rw [hcos] at h1
    nlinarith
  set s := Real.sqrt x with hs
  have hs0' : 0 ≤ s := Real.sqrt_nonneg x
  have hss : s * s = x := Real.mul_self_sqrt hx0.le
  have hs4 : 4 ≤ s := by nlinarith
  have hs0 : 0 < s := by linarith
  set δ := s⁻¹ with hδ
  have hδ0 : 0 < δ := inv_pos.mpr hs0
  have hδs : δ * s = 1 := inv_mul_cancel₀ hs0.ne'
  have hδ1 : δ ≤ 1 / 4 := by nlinarith
  have hxδ : x * δ = s := by linear_combination (-δ) * hss + s * hδs
  obtain ⟨hg1, hg2⟩ := cos_gap hθ₀ge hθ₀le hδ0.le hδ1
  rw [hcos] at hg1 hg2
  have hμ : 0 < s / 6 := by positivity
  have hcont := continuous_bInt x n

  have hp1 : ‖∫ θ in (0 : ℝ)..θ₀ - δ, bInt x n θ‖ ≤ 18 / s := by
    have h := fdt_norm_integral_le (φ := fun θ => x * Real.sin θ - n * θ)
      (φ1 := fun θ => x * Real.cos θ - n) (φ2 := fun θ => -(x * Real.sin θ))
      (a := 0) (b := θ₀ - δ) (by linarith) hμ
      (fun t _ => bphase_hasDerivAt x n t) (fun t _ => bphase1_hasDerivAt x n t)
      (by fun_prop) ?_ ?_
    · refine h.trans (le_of_eq ?_)
      field_simp
      ring
    · right
      intro t ht
      have := Real.sin_nonneg_of_nonneg_of_le_pi ht.1 (by linarith [ht.2])
      show -(x * Real.sin t) ≤ 0
      nlinarith
    · left
      intro t ht
      have hct : Real.cos (θ₀ - δ) ≤ Real.cos t :=
        Real.cos_le_cos_of_nonneg_of_le_pi ht.1 (by linarith) ht.2
      show s / 6 ≤ x * Real.cos t - n
      nlinarith [mul_le_mul_of_nonneg_left hct hx0.le, mul_le_mul_of_nonneg_left hg1 hx0.le]

  have hp3 : ‖∫ θ in θ₀ + δ..Real.pi, bInt x n θ‖ ≤ 18 / s := by
    have h := fdt_norm_integral_le (φ := fun θ => x * Real.sin θ - n * θ)
      (φ1 := fun θ => x * Real.cos θ - n) (φ2 := fun θ => -(x * Real.sin θ))
      (a := θ₀ + δ) (b := Real.pi) (by linarith) hμ
      (fun t _ => bphase_hasDerivAt x n t) (fun t _ => bphase1_hasDerivAt x n t)
      (by fun_prop) ?_ ?_
    · refine h.trans (le_of_eq ?_)
      field_simp
      ring
    · right
      intro t ht
      have := Real.sin_nonneg_of_nonneg_of_le_pi (by linarith [ht.1]) ht.2
      show -(x * Real.sin t) ≤ 0
      nlinarith
    · right
      intro t ht
      have hct : Real.cos t ≤ Real.cos (θ₀ + δ) :=
        Real.cos_le_cos_of_nonneg_of_le_pi (by linarith) ht.2 ht.1
      show x * Real.cos t - n ≤ -(s / 6)
      nlinarith [mul_le_mul_of_nonneg_left hct hx0.le, mul_le_mul_of_nonneg_left hg2 hx0.le]

  have hp2 : ‖∫ θ in θ₀ - δ..θ₀ + δ, bInt x n θ‖ ≤ 2 / s := by
    have h := intervalIntegral.norm_integral_le_of_norm_le_const (a := θ₀ - δ) (b := θ₀ + δ)
      (C := 1) (f := bInt x n) (fun t _ => (norm_bInt x n t).le)
    rw [show θ₀ + δ - (θ₀ - δ) = 2 * δ by ring, abs_of_pos (by positivity)] at h
    refine h.trans (le_of_eq ?_)
    rw [hδ]
    field_simp
  have hi : ∀ a b : ℝ, IntervalIntegrable (bInt x n) volume a b :=
    fun a b => hcont.intervalIntegrable a b
  rw [← intervalIntegral.integral_add_adjacent_intervals (hi 0 (θ₀ - δ)) (hi (θ₀ - δ) Real.pi),
    ← intervalIntegral.integral_add_adjacent_intervals (hi (θ₀ - δ) (θ₀ + δ)) (hi (θ₀ + δ) Real.pi)]
  calc _ ≤ ‖∫ θ in (0 : ℝ)..θ₀ - δ, bInt x n θ‖ +
        (‖∫ θ in θ₀ - δ..θ₀ + δ, bInt x n θ‖ + ‖∫ θ in θ₀ + δ..Real.pi, bInt x n θ‖) := by
        refine (norm_add_le _ _).trans ?_
        gcongr
        exact norm_add_le _ _
    _ ≤ 18 / s + (2 / s + 18 / s) := add_le_add hp1 (add_le_add hp2 hp3)
    _ = 38 / s := by ring

lemma norm_integral_bInt_full (x n : ℝ) :
    ‖∫ θ in (-Real.pi)..Real.pi, bInt x n θ‖ ≤ 2 * ‖∫ θ in (0 : ℝ)..Real.pi, bInt x n θ‖ := by
  have hi : ∀ a b : ℝ, IntervalIntegrable (bInt x n) volume a b :=
    fun a b => (continuous_bInt x n).intervalIntegrable a b
  rw [← intervalIntegral.integral_add_adjacent_intervals (hi (-Real.pi) 0) (hi 0 Real.pi)]
  have hneg : ∫ θ in (-Real.pi)..0, bInt x n θ =
      (starRingEnd ℂ) (∫ θ in (0 : ℝ)..Real.pi, bInt x n θ) := by
    rw [← intervalIntegral.intervalIntegral_conj]
    have := intervalIntegral.integral_comp_neg (a := 0) (b := Real.pi) (f := bInt x n)
    rw [neg_zero] at this
    rw [← this]
    apply intervalIntegral.integral_congr
    intro t _
    exact bInt_neg x n t
  rw [hneg]
  refine (norm_add_le _ _).trans (le_of_eq ?_)
  rw [Complex.norm_conj]
  ring

lemma besselJ_eq_bInt (n : ℕ) (x : ℝ) :
    Complex.besselJ (n : ℂ) (x : ℂ) =
      (2 * (Real.pi : ℂ))⁻¹ * ∫ θ in (-Real.pi)..Real.pi, bInt x n θ := by
  rw [show ((n : ℕ) : ℂ) = ((n : ℤ) : ℂ) by simp, PLBessel.besselJ_int_eq_integral]
  apply congrArg (fun z => (2 * (Real.pi : ℂ))⁻¹ * z)
  apply intervalIntegral.integral_congr
  intro t _
  simp only [bInt]
  push_cast
  ring_nf

lemma besselJ_norm_le_half (n : ℕ) (x : ℝ) :
    ‖Complex.besselJ (n : ℂ) (x : ℂ)‖ ≤ Real.pi⁻¹ * ‖∫ θ in (0 : ℝ)..Real.pi, bInt x n θ‖ := by
  have hpi := Real.pi_pos
  rw [besselJ_eq_bInt, norm_mul, norm_inv, norm_mul, Complex.norm_real,
    Real.norm_of_nonneg hpi.le, Complex.norm_ofNat]
  calc (2 * Real.pi)⁻¹ * ‖∫ θ in (-Real.pi)..Real.pi, bInt x n θ‖
      ≤ (2 * Real.pi)⁻¹ * (2 * ‖∫ θ in (0 : ℝ)..Real.pi, bInt x n θ‖) :=
        mul_le_mul_of_nonneg_left (norm_integral_bInt_full x n) (by positivity)
    _ = Real.pi⁻¹ * ‖∫ θ in (0 : ℝ)..Real.pi, bInt x n θ‖ := by
        field_simp

theorem besselJ_norm_le_one (n : ℕ) (x : ℝ) : ‖Complex.besselJ (n : ℂ) (x : ℂ)‖ ≤ 1 := by
  have hpi := Real.pi_pos
  refine (besselJ_norm_le_half n x).trans ?_
  have h := intervalIntegral.norm_integral_le_of_norm_le_const (a := 0) (b := Real.pi)
    (C := 1) (f := bInt x n) (fun t _ => (norm_bInt x n t).le)
  rw [sub_zero, abs_of_pos hpi, one_mul] at h
  calc Real.pi⁻¹ * ‖∫ θ in (0 : ℝ)..Real.pi, bInt x n θ‖ ≤ Real.pi⁻¹ * Real.pi :=
        mul_le_mul_of_nonneg_left h (by positivity)
    _ = 1 := inv_mul_cancel₀ hpi.ne'

theorem besselJ_sqrt_bound : ∃ C : ℝ, 0 < C ∧ ∀ (n : ℕ) (x : ℝ), 0 < x → 2 * (n : ℝ) ≤ x →
    ‖Complex.besselJ (n : ℂ) (x : ℂ)‖ ≤ C / Real.sqrt x := by
  refine ⟨38, by norm_num, fun n x hx hnx => ?_⟩
  have hs0 : 0 < Real.sqrt x := Real.sqrt_pos.mpr hx
  have hss : Real.sqrt x * Real.sqrt x = x := Real.mul_self_sqrt hx.le
  rcases lt_or_ge x 16 with h16 | h16
  · have hs4 : Real.sqrt x < 4 := by nlinarith
    refine (besselJ_norm_le_one n x).trans ?_
    rw [le_div_iff₀ hs0]
    linarith
  · refine (besselJ_norm_le_half n x).trans ?_
    have hb := half_integral_bound h16 (Nat.cast_nonneg n) hnx
    have hpi : Real.pi⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by linarith [Real.two_le_pi])
    calc Real.pi⁻¹ * ‖∫ θ in (0 : ℝ)..Real.pi, bInt x n θ‖ ≤ 1 * (38 / Real.sqrt x) :=
          mul_le_mul hpi hb (norm_nonneg _) zero_le_one
      _ = 38 / Real.sqrt x := one_mul _

lemma norm_psiK_le (w : ℝ → ℝ) (K : ℕ) (x : ℝ) {W B : ℝ} (hW : ∀ t, ‖w t‖ ≤ W) (hB0 : 0 ≤ B)
    (hB : ∀ k : ℕ, 2 ≤ k → k ≤ 3 * K → ‖Complex.besselJ ((k - 1 : ℕ) : ℂ) (x : ℂ)‖ ≤ B) :
    ‖psiK w K x‖ ≤ ((3 * K + 1 : ℕ) : ℝ) * ((3 * K : ℝ) * W * B) := by
  have hW0 : 0 ≤ W := (norm_nonneg _).trans (hW 0)
  unfold psiK
  refine (norm_sum_le _ _).trans ?_
  refine (Finset.sum_le_card_nsmul _ _ ((3 * K : ℝ) * W * B) ?_).trans ?_
  · intro k hk
    have hk' : k ≤ 3 * K := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    split_ifs with h
    · rw [norm_mul, norm_mul, norm_mul, norm_pow, Complex.norm_I, one_pow, mul_one,
        Complex.norm_natCast, Complex.norm_real]
      have h1 : ((k - 1 : ℕ) : ℝ) ≤ 3 * K := by
        have : k - 1 ≤ 3 * K := by omega
        exact_mod_cast this
      exact mul_le_mul (mul_le_mul h1 (hW _) (norm_nonneg _) (by positivity)) (hB k h.2 hk')
        (norm_nonneg _) (mul_nonneg (by positivity) hW0)
    · rw [norm_zero]
      exact mul_nonneg (mul_nonneg (by positivity) hW0) hB0
  · rw [Finset.card_range, nsmul_eq_mul]

theorem psiK_large_of_small (w : ℝ → ℝ) (hw : ContDiff ℝ ∞ w)
    (hsupp : Function.support w ⊆ Icc (1 / 2) (5 / 2))
    (hsmall : ∃ C₁ : ℝ, 0 < C₁ ∧ ∀ K : ℕ, 16 ≤ K → ∀ x : ℝ, 0 < x →
      ‖psiK w K x‖ ≤ C₁ * (K : ℝ) ^ 2 * (x / (K : ℝ) ^ 2) ^ 1) :
    ∃ C : ℝ, 0 < C ∧ ∀ K : ℕ, 5 ≤ K → ∀ x : ℝ, 0 < x →
      ‖psiK w K x‖ ≤ C * (K : ℝ) ^ 2 / Real.sqrt x := by
  obtain ⟨CJ, hCJ, hJ⟩ := besselJ_sqrt_bound
  obtain ⟨C₁, hC₁, hsm⟩ := hsmall
  have hcs : HasCompactSupport w := by
    refine HasCompactSupport.intro (isCompact_Icc (a := (1 : ℝ) / 2) (b := 5 / 2)) (fun t ht => ?_)
    by_contra h
    exact ht (hsupp h)
  obtain ⟨W, hW⟩ := hw.continuous.bounded_above_of_compact_support hcs
  have hW0 : 0 ≤ W := (norm_nonneg _).trans (hW 0)
  refine ⟨12 * W * CJ + 36 * C₁ + 120 * W + 1, by positivity, ?_⟩
  intro K hK x hx
  have hK1 : (1 : ℝ) ≤ K := by exact_mod_cast (show 1 ≤ K by omega)
  have hK2 : 0 ≤ (K : ℝ) ^ 2 := sq_nonneg _
  have hsx : 0 < Real.sqrt x := Real.sqrt_pos.mpr hx
  have hss : Real.sqrt x * Real.sqrt x = x := Real.mul_self_sqrt hx.le
  have hcount : ((3 * K + 1 : ℕ) : ℝ) * (3 * K) ≤ 12 * (K : ℝ) ^ 2 := by push_cast; nlinarith
  have hC1K : 0 ≤ C₁ * (K : ℝ) ^ 2 := mul_nonneg hC₁.le hK2
  have hWK : 0 ≤ W * (K : ℝ) ^ 2 := mul_nonneg hW0 hK2
  have hWCK : 0 ≤ W * CJ * (K : ℝ) ^ 2 := mul_nonneg (mul_nonneg hW0 hCJ.le) hK2
  rw [le_div_iff₀ hsx]
  rcases le_or_gt (6 * (K : ℝ)) x with h6 | h6
  ·
    have hb := norm_psiK_le w K x hW (div_nonneg hCJ.le hsx.le) (fun k hk2 hk3 => by
      apply hJ (k - 1) x hx
      have : ((k - 1 : ℕ) : ℝ) ≤ 3 * K := by exact_mod_cast (show k - 1 ≤ 3 * K by omega)
      linarith)
    calc ‖psiK w K x‖ * Real.sqrt x
        ≤ ((3 * K + 1 : ℕ) : ℝ) * ((3 * K : ℝ) * W * (CJ / Real.sqrt x)) * Real.sqrt x :=
          mul_le_mul_of_nonneg_right hb hsx.le
      _ = ((3 * K + 1 : ℕ) : ℝ) * (3 * K) * (W * (CJ / Real.sqrt x * Real.sqrt x)) := by ring
      _ = ((3 * K + 1 : ℕ) : ℝ) * (3 * K) * (W * CJ) := by rw [div_mul_cancel₀ _ hsx.ne']
      _ ≤ 12 * (K : ℝ) ^ 2 * (W * CJ) :=
          mul_le_mul_of_nonneg_right hcount (mul_nonneg hW0 hCJ.le)
      _ ≤ (12 * W * CJ + 36 * C₁ + 120 * W + 1) * (K : ℝ) ^ 2 := by nlinarith
  · rcases le_or_gt 16 K with h16 | h16
    ·
      have hb := hsm K h16 x hx
      have hKne : (K : ℝ) ^ 2 ≠ 0 := by positivity
      have hb' : ‖psiK w K x‖ ≤ C₁ * x := by
        refine hb.trans (le_of_eq ?_)
        rw [pow_one]
        field_simp
      have hsq : Real.sqrt x ≤ 6 * K := by
        have : x ≤ (6 * (K : ℝ)) ^ 2 := by nlinarith
        calc Real.sqrt x ≤ Real.sqrt ((6 * (K : ℝ)) ^ 2) := Real.sqrt_le_sqrt this
          _ = 6 * K := Real.sqrt_sq (by positivity)
      calc ‖psiK w K x‖ * Real.sqrt x ≤ C₁ * x * Real.sqrt x :=
            mul_le_mul_of_nonneg_right hb' hsx.le
        _ = C₁ * (x * Real.sqrt x) := by ring
        _ ≤ C₁ * ((6 * K) * (6 * K)) :=
            mul_le_mul_of_nonneg_left (mul_le_mul h6.le hsq hsx.le (by positivity)) hC₁.le
        _ ≤ (12 * W * CJ + 36 * C₁ + 120 * W + 1) * (K : ℝ) ^ 2 := by nlinarith
    ·
      have hb := norm_psiK_le w K x hW zero_le_one (fun k _ _ => besselJ_norm_le_one (k - 1) x)
      have hK16 : (K : ℝ) < 16 := by exact_mod_cast h16
      have hsq : Real.sqrt x ≤ 10 := by
        have : x ≤ (10 : ℝ) ^ 2 := by nlinarith
        calc Real.sqrt x ≤ Real.sqrt ((10 : ℝ) ^ 2) := Real.sqrt_le_sqrt this
          _ = 10 := Real.sqrt_sq (by norm_num)
      have hN : 0 ≤ ((3 * K + 1 : ℕ) : ℝ) * ((3 * K : ℝ) * W * 1) :=
        mul_nonneg (Nat.cast_nonneg _) (mul_nonneg (mul_nonneg (by positivity) hW0) zero_le_one)
      calc ‖psiK w K x‖ * Real.sqrt x
          ≤ ((3 * K + 1 : ℕ) : ℝ) * ((3 * K : ℝ) * W * 1) * 10 := mul_le_mul hb hsq hsx.le hN
        _ = ((3 * K + 1 : ℕ) : ℝ) * (3 * K) * W * 10 := by ring
        _ ≤ 12 * (K : ℝ) ^ 2 * W * 10 :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hcount hW0) (by norm_num)
        _ ≤ (12 * W * CJ + 36 * C₁ + 120 * W + 1) * (K : ℝ) ^ 2 := by nlinarith

end BlueMod.FI.Sieve
end

-- Source: Conjectures/Goldbach/BlueKloostermanModulation/FixedIndex/SievePsiSmall.lean (this project)
section
namespace BlueMod.FI.Sieve

open Set
open scoped ContDiff fwdDiff

noncomputable section

theorem norm_besselJ_real_le_one (n : ℕ) (x : ℝ) : ‖Complex.besselJ (n : ℂ) (x : ℂ)‖ ≤ 1 := by
  have h := BlueMod.FI.PLBessel.besselJ_int_eq_integral (n : ℤ) (x : ℂ)
  rw [Int.cast_natCast] at h
  have h2 : ‖(2 * (Real.pi : ℂ))⁻¹‖ = (2 * Real.pi)⁻¹ := by
    rw [norm_inv, norm_mul, Complex.norm_ofNat, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos Real.pi_pos]
  have hpi : |Real.pi - (-Real.pi)| = 2 * Real.pi := by
    rw [sub_neg_eq_add, ← two_mul, abs_of_pos (by positivity)]
  rw [h, norm_mul, h2]
  refine le_trans (mul_le_mul_of_nonneg_left
    (intervalIntegral.norm_integral_le_of_norm_le_const (C := 1) ?_) (by positivity)) ?_
  · intro θ _
    rw [show Complex.I * ((x : ℂ) * (Real.sin θ : ℂ) - (n : ℂ) * (θ : ℂ)) =
        ((x * Real.sin θ - n * θ : ℝ) : ℂ) * Complex.I by push_cast; ring,
      Complex.norm_exp_ofReal_mul_I]
  · rw [hpi, one_mul, inv_mul_cancel₀ (by positivity)]

theorem sum_besselJ_step (x : ℂ) (N : ℕ) (c : ℕ → ℂ) (h0 : c 0 = 0)
    (hN : ∀ n, N ≤ n + 1 → c n = 0) :
    ∑ n ∈ Finset.range N, c n * Complex.besselJ (n : ℂ) x =
      x / 2 * ∑ m ∈ Finset.range N,
        (c (m + 1) / ((m + 1 : ℕ) : ℂ) + c (m - 1) / ((m - 1 : ℕ) : ℂ)) *
          Complex.besselJ (m : ℂ) x := by
  have key : ∀ n : ℕ, c n * Complex.besselJ (n : ℂ) x = x / 2 *
      (c n / (n : ℂ) * Complex.besselJ ((n - 1 : ℕ) : ℂ) x +
        c n / (n : ℂ) * Complex.besselJ ((n + 1 : ℕ) : ℂ) x) := by
    intro n
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp [h0]
    · have hn' : (n : ℂ) ≠ 0 := by exact_mod_cast hn.ne'
      have hr := Complex.two_mul_self_mul_besselJ (n : ℂ) x
      have e1 : ((n - 1 : ℕ) : ℂ) = (n : ℂ) - 1 := by rw [Nat.cast_sub hn, Nat.cast_one]
      have e2 : ((n + 1 : ℕ) : ℂ) = (n : ℂ) + 1 := by push_cast; ring
      rw [e1, e2]
      calc c n * Complex.besselJ (n : ℂ) x
          = c n / n * (2 * n * Complex.besselJ (n : ℂ) x) / 2 := by field_simp
        _ = c n / n * (x * Complex.besselJ ((n : ℂ) - 1) x +
              x * Complex.besselJ ((n : ℂ) + 1) x) / 2 := by rw [hr]
        _ = _ := by ring
  have hA : ∑ n ∈ Finset.range N, c n / (n : ℂ) * Complex.besselJ ((n - 1 : ℕ) : ℂ) x =
      ∑ m ∈ Finset.range N, c (m + 1) / ((m + 1 : ℕ) : ℂ) * Complex.besselJ (m : ℂ) x := by
    rcases N with _ | M
    · simp
    rw [Finset.sum_range_succ', Finset.sum_range_succ, hN (M + 1) (by omega)]
    simp
  have hB : ∑ n ∈ Finset.range N, c n / (n : ℂ) * Complex.besselJ ((n + 1 : ℕ) : ℂ) x =
      ∑ m ∈ Finset.range N, c (m - 1) / ((m - 1 : ℕ) : ℂ) * Complex.besselJ (m : ℂ) x := by
    have hcN : c (N - 1) = 0 := by
      rcases N with _ | M
      · simpa using h0
      · exact hN _ (by omega)
    have e := Finset.sum_range_succ' (fun m => c (m - 1) / ((m - 1 : ℕ) : ℂ) *
      Complex.besselJ (m : ℂ) x) N
    rw [Finset.sum_range_succ, hcN] at e
    simp only [zero_div, zero_mul, add_zero, Nat.add_sub_cancel, Nat.zero_sub, Nat.cast_zero,
      div_zero] at e
    rw [e]
  rw [Finset.sum_congr rfl (fun n _ => key n), ← Finset.mul_sum, Finset.sum_add_distrib, hA, hB,
    ← Finset.sum_add_distrib]
  refine congrArg _ (Finset.sum_congr rfl (fun m _ => ?_))
  ring

def rr (w : ℝ → ℝ) (K : ℕ) : ℕ → ℤ → ℝ
  | 0, n => if Odd n then (n : ℝ) * w (((n : ℝ) + 1) / K) else 0
  | j + 1, n => rr w K j (n + 1) / ((n : ℝ) + 1) - rr w K j (n - 1) / ((n : ℝ) - 1)

theorem sum_phase_step (x : ℝ) (N j : ℕ) (r r' : ℤ → ℝ)
    (h0 : ∀ n : ℤ, n ≤ 0 → r n = 0) (hN : ∀ n : ℕ, N ≤ n + 1 → r n = 0)
    (hr' : ∀ n : ℤ, r' n = r (n + 1) / ((n : ℝ) + 1) - r (n - 1) / ((n : ℝ) - 1)) :
    ∑ n ∈ Finset.range N, Complex.I ^ (n + j + 1) * ((x : ℂ) / 2) ^ j * (r n : ℂ) *
        Complex.besselJ (n : ℂ) (x : ℂ) =
      ∑ n ∈ Finset.range N, Complex.I ^ (n + (j + 1) + 1) * ((x : ℂ) / 2) ^ (j + 1) *
        (r' n : ℂ) * Complex.besselJ (n : ℂ) (x : ℂ) := by
  have hstep := sum_besselJ_step (x : ℂ) N
    (fun n => Complex.I ^ (n + j + 1) * ((x : ℂ) / 2) ^ j * (r n : ℂ))
    (by simp [h0 0 le_rfl]) (fun n hn => by simp [hN n hn])
  rw [hstep, Finset.mul_sum]
  refine Finset.sum_congr rfl (fun m _ => ?_)
  rw [hr']
  rcases m with _ | m
  · have hm1 : r (-1) = 0 := h0 _ (by norm_num)
    simp only [Nat.cast_zero, zero_add, zero_sub, Nat.zero_sub, div_zero, add_zero, hm1,
      Int.cast_zero, Nat.cast_one, div_one, zero_div, sub_zero]
    ring
  · have hI : Complex.I ^ (m + j + 1) = - Complex.I ^ (m + 1 + (j + 1) + 1) := by
      rw [show m + 1 + (j + 1) + 1 = (m + j + 1) + 2 by ring, pow_add _ (m + j + 1) 2, Complex.I_sq]
      ring
    have ha : ((m + 1 : ℕ) : ℤ) - 1 = (m : ℤ) := by push_cast; ring
    have hb : ((m + 1 + 1 : ℕ) : ℤ) = ((m + 1 : ℕ) : ℤ) + 1 := by push_cast; ring
    simp only [Nat.add_sub_cancel]
    rw [hI, ha, hb]
    push_cast
    ring

theorem rr_supp (w : ℝ → ℝ) (hsupp : Function.support w ⊆ Icc (1 / 2) (5 / 2)) (K : ℕ)
    (hK : 0 < K) : ∀ (j : ℕ) (n : ℤ), rr w K j n ≠ 0 →
      (K : ℝ) ≤ 2 * ((n : ℝ) + 1 + j) ∧ 2 * ((n : ℝ) + 1) ≤ 5 * K + 2 * j := by
  have hK' : (0 : ℝ) < K := by exact_mod_cast hK
  intro j
  induction j with
  | zero =>
    intro n hn
    simp only [rr] at hn
    split_ifs at hn with ho
    · have hw : w (((n : ℝ) + 1) / K) ≠ 0 := right_ne_zero_of_mul hn
      have hmem := hsupp hw
      rw [mem_Icc, le_div_iff₀ hK', div_le_iff₀ hK'] at hmem
      push_cast
      constructor <;> linarith [hmem.1, hmem.2]
    · exact absurd rfl hn
  | succ j ih =>
    intro n hn
    simp only [rr] at hn
    by_cases h1 : rr w K j (n + 1) = 0
    · by_cases h2 : rr w K j (n - 1) = 0
      · exact absurd (by rw [h1, h2]; simp) hn
      · have := ih _ h2
        push_cast at this ⊢
        constructor <;> linarith [this.1, this.2]
    · have := ih _ h1
      push_cast at this ⊢
      constructor <;> linarith [this.1, this.2]

theorem rr_eq_zero_of_lt (w : ℝ → ℝ) (hsupp : Function.support w ⊆ Icc (1 / 2) (5 / 2))
    (A K : ℕ) (hK : 8 * A + 8 ≤ K) (j : ℕ) (hj : j ≤ A) (n : ℤ) (hn : (n : ℝ) < 3 * K / 8) :
    rr w K j n = 0 := by
  by_contra h
  have := (rr_supp w hsupp K (by omega) j n h).1
  have hKr : (8 * A + 8 : ℝ) ≤ K := by exact_mod_cast hK
  have hjr : (j : ℝ) ≤ A := by exact_mod_cast hj
  linarith

theorem rr_eq_zero_of_ge (w : ℝ → ℝ) (hsupp : Function.support w ⊆ Icc (1 / 2) (5 / 2))
    (A K : ℕ) (hK : 8 * A + 8 ≤ K) (j : ℕ) (hj : j ≤ A) (n : ℤ) (hn : 3 * (K : ℝ) ≤ n + 1) :
    rr w K j n = 0 := by
  by_contra h
  have := (rr_supp w hsupp K (by omega) j n h).2
  have hKr : (8 * A + 8 : ℝ) ≤ K := by exact_mod_cast hK
  have hjr : (j : ℝ) ≤ A := by exact_mod_cast hj
  linarith

theorem psiK_eq_rr0 (w : ℝ → ℝ) (K : ℕ) (x : ℝ) :
    psiK w K x = ∑ n ∈ Finset.range (3 * K), Complex.I ^ (n + 0 + 1) * ((x : ℂ) / 2) ^ 0 *
      (rr w K 0 n : ℂ) * Complex.besselJ (n : ℂ) (x : ℂ) := by
  unfold psiK
  rw [Finset.sum_range_succ']
  simp only [show ¬ (Even 0 ∧ 2 ≤ 0) by omega, ite_false, add_zero]
  refine Finset.sum_congr rfl (fun n _ => ?_)
  by_cases hn : Odd n
  · have h1 : Even (n + 1) ∧ 2 ≤ n + 1 := ⟨hn.add_one, by have := hn.pos; omega⟩
    have h2 : Odd (n : ℤ) := by exact_mod_cast hn
    simp only [h1, h2, and_self, ite_true, rr, Nat.add_sub_cancel]
    push_cast
    ring
  · have h1 : ¬ (Even (n + 1) ∧ 2 ≤ n + 1) := fun h =>
      hn (Nat.not_even_iff_odd.mp (Nat.even_add_one.mp h.1))
    have h2 : ¬ Odd (n : ℤ) := by rwa [Int.odd_natCast]
    simp only [h1, ite_false]
    simp [h2, rr]

theorem psiK_eq_rr (w : ℝ → ℝ) (hsupp : Function.support w ⊆ Icc (1 / 2) (5 / 2))
    (A K : ℕ) (hK : 8 * A + 8 ≤ K) (x : ℝ) : ∀ j ≤ A,
    psiK w K x = ∑ n ∈ Finset.range (3 * K), Complex.I ^ (n + j + 1) * ((x : ℂ) / 2) ^ j *
      (rr w K j n : ℂ) * Complex.besselJ (n : ℂ) (x : ℂ) := by
  intro j
  induction j with
  | zero => intro _; exact psiK_eq_rr0 w K x
  | succ j ih =>
    intro hj
    rw [ih (by omega)]
    apply sum_phase_step x (3 * K) j (rr w K j) (rr w K (j + 1))
    · intro n hn
      apply rr_eq_zero_of_lt w hsupp A K hK j (by omega) n
      have : (n : ℝ) ≤ 0 := by exact_mod_cast hn
      have hKr : (8 : ℝ) ≤ K := by exact_mod_cast (show 8 ≤ K by omega)
      linarith
    · intro n hn
      apply rr_eq_zero_of_ge w hsupp A K hK j (by omega) n
      have : ((3 * K : ℕ) : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by exact_mod_cast hn
      push_cast at this ⊢
      linarith
    · intro n
      rfl

theorem fd_apply {M G : Type*} [AddCommMonoid M] [AddCommGroup G] (h : M) (f : M → G) (n : M) :
    fwdDiff h f n = f (n + h) - f n := rfl

theorem hasCompactSupport_iteratedDeriv (φ : ℝ → ℝ) (hc : HasCompactSupport φ) :
    ∀ m : ℕ, HasCompactSupport (iteratedDeriv m φ)
  | 0 => by simpa using hc
  | m + 1 => by
    rw [iteratedDeriv_succ]
    exact (hasCompactSupport_iteratedDeriv φ hc m).deriv

theorem exists_bound_iteratedDeriv (φ : ℝ → ℝ) (hφ : ContDiff ℝ ∞ φ) (hc : HasCompactSupport φ)
    (A : ℕ) : ∃ M : ℝ, 0 ≤ M ∧ ∀ m ≤ A, ∀ t, |iteratedDeriv m φ t| ≤ M := by
  have hb : ∀ m : ℕ, ∃ M : ℝ, ∀ t, |iteratedDeriv m φ t| ≤ M := by
    intro m
    obtain ⟨M, hM⟩ := (hφ.continuous_iteratedDeriv m (by exact_mod_cast le_top)).bounded_above_of_compact_support
      (hasCompactSupport_iteratedDeriv φ hc m)
    exact ⟨M, fun t => by simpa [Real.norm_eq_abs] using hM t⟩
  induction A with
  | zero =>
    obtain ⟨M, hM⟩ := hb 0
    refine ⟨max M 0, le_max_right _ _, fun m hm t => ?_⟩
    obtain rfl : m = 0 := by omega
    exact (hM t).trans (le_max_left _ _)
  | succ A ih =>
    obtain ⟨M, hM0, hM⟩ := ih
    obtain ⟨M', hM'⟩ := hb (A + 1)
    refine ⟨max M M', le_max_of_le_left hM0, fun m hm t => ?_⟩
    rcases Nat.lt_or_ge m (A + 1) with h | h
    · exact (hM m (by omega) t).trans (le_max_left _ _)
    · obtain rfl : m = A + 1 := by omega
      exact (hM' t).trans (le_max_right _ _)

theorem abs_fwdDiff_iter_le (h : ℝ) (hh : 0 ≤ h) :
    ∀ (m : ℕ) (φ : ℝ → ℝ) (M : ℝ), ContDiff ℝ ∞ φ → (∀ t, |iteratedDeriv m φ t| ≤ M) →
      ∀ u, |(fwdDiff h)^[m] φ u| ≤ h ^ m * M := by
  intro m
  induction m with
  | zero => intro φ M _ hM u; simpa using hM u
  | succ m ih =>
    intro φ M hφ hM u
    rw [Function.iterate_succ_apply]
    have hsh : ContDiff ℝ ∞ (fun z => φ (z + h)) := hφ.comp (contDiff_id.add contDiff_const)
    have hψ : ContDiff ℝ ∞ (fwdDiff h φ) := hsh.sub hφ
    have hD : ∀ t, |iteratedDeriv m (fwdDiff h φ) t| ≤ h * M := by
      intro t
      have hle : ((m : ℕ) : ℕ∞ω) ≤ ∞ := by exact_mod_cast le_top
      have e : iteratedDeriv m (fwdDiff h φ) t =
          iteratedDeriv m φ (t + h) - iteratedDeriv m φ t := by
        have hfd : fwdDiff h φ = (fun z => φ (z + h)) - φ := rfl
        rw [hfd, iteratedDeriv_sub ((hsh.of_le hle).contDiffAt) ((hφ.of_le hle).contDiffAt),
          iteratedDeriv_comp_add_const]
      rw [e]
      have hdiff : Differentiable ℝ (iteratedDeriv m φ) :=
        hφ.differentiable_iteratedDeriv m (by exact_mod_cast ENat.natCast_lt_top m)
      have hmv := Convex.norm_image_sub_le_of_norm_deriv_le (s := univ) (f := iteratedDeriv m φ)
        (C := M) (fun z _ => hdiff z) (fun z _ => by
          rw [← iteratedDeriv_succ, Real.norm_eq_abs]; exact hM z)
        convex_univ (mem_univ t) (mem_univ (t + h))
      rw [Real.norm_eq_abs, Real.norm_eq_abs, add_sub_cancel_left, abs_of_nonneg hh] at hmv
      linarith
    calc |(fwdDiff h)^[m] (fwdDiff h φ) u| ≤ h ^ m * (h * M) := ih _ _ hψ hD u
      _ = h ^ (m + 1) * M := by ring

theorem fwdDiff_iter_odd (φ : ℝ → ℝ) (K : ℝ) (m : ℕ) : ∀ n : ℤ,
    (fwdDiff (2 : ℤ))^[m] (fun k : ℤ => if Odd k then φ (((k : ℝ) + 1) / K) else 0) n =
      if Odd n then (fwdDiff (2 / K))^[m] φ (((n : ℝ) + 1) / K) else 0 := by
  induction m with
  | zero => intro n; rfl
  | succ m ih =>
    intro n
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', fd_apply, fd_apply, ih, ih]
    have hpar : Odd (n + 2) ↔ Odd n :=
      ⟨fun h => by simpa using h.sub_even even_two, fun h => h.add_even even_two⟩
    have harg : (((n + 2 : ℤ) : ℝ) + 1) / K = ((n : ℝ) + 1) / K + 2 / K := by push_cast; ring
    by_cases ho : Odd n
    · simp only [hpar, ho, ite_true, harg]
    · simp only [hpar, ho, ite_false, sub_zero]

theorem fwdDiff_iter_inv (m : ℕ) : ∀ n : ℤ, 0 < n →
    (fwdDiff (2 : ℤ))^[m] (fun k : ℤ => ((k : ℝ))⁻¹) n =
      (-2) ^ m * (m.factorial : ℝ) / ∏ k ∈ Finset.range (m + 1), ((n : ℝ) + 2 * k) := by
  induction m with
  | zero => intro n hn; simp
  | succ m ih =>
    intro n hn
    rw [Function.iterate_succ_apply', fd_apply, ih (n + 2) (by omega), ih n hn]
    have hn' : (0 : ℝ) < n := by exact_mod_cast hn
    obtain ⟨P, hPdef⟩ : ∃ P : ℝ, P = ∏ k ∈ Finset.range m, ((n : ℝ) + 2 + 2 * k) := ⟨_, rfl⟩
    have hP : 0 < P := by
      rw [hPdef]
      exact Finset.prod_pos (fun k _ => by have : (0 : ℝ) ≤ k := k.cast_nonneg; linarith)
    have e1 : ∏ k ∈ Finset.range (m + 1), (((n + 2 : ℤ) : ℝ) + 2 * k) =
        P * ((n : ℝ) + 2 + 2 * m) := by
      rw [Finset.prod_range_succ, hPdef]
      push_cast
      ring
    have e2 : ∏ k ∈ Finset.range (m + 1), ((n : ℝ) + 2 * k) = P * n := by
      rw [Finset.prod_range_succ', hPdef]
      push_cast
      simp only [mul_zero, add_zero]
      congr 1
      exact Finset.prod_congr rfl (fun k _ => by ring)
    have e3 : ∏ k ∈ Finset.range (m + 1 + 1), ((n : ℝ) + 2 * k) =
        P * ((n : ℝ) + 2 + 2 * m) * n := by
      rw [Finset.prod_range_succ, e2]
      push_cast
      ring
    rw [e1, e2, e3, Nat.factorial_succ]
    have h1 : (n : ℝ) + 2 + 2 * m ≠ 0 := by
      have : (0 : ℝ) ≤ m := m.cast_nonneg; linarith
    have h2 : (n : ℝ) ≠ 0 := hn'.ne'
    have h3 : P ≠ 0 := hP.ne'
    push_cast
    field_simp
    ring

theorem abs_fwdDiff_iter_inv_le (m : ℕ) (n : ℤ) (L : ℝ) (hL : 0 < L) (hn : L ≤ n) :
    |(fwdDiff (2 : ℤ))^[m] (fun k : ℤ => ((k : ℝ))⁻¹) n| ≤
      (m.factorial : ℝ) * 2 ^ m / L ^ (m + 1) := by
  have hn0 : 0 < n := by exact_mod_cast hL.trans_le hn
  have hprod : L ^ (m + 1) ≤ ∏ k ∈ Finset.range (m + 1), ((n : ℝ) + 2 * k) := by
    calc L ^ (m + 1) = ∏ k ∈ Finset.range (m + 1), L := by simp
      _ ≤ _ := Finset.prod_le_prod₀ (fun _ _ => hL.le) (fun k _ => by
          have : (0 : ℝ) ≤ k := k.cast_nonneg; linarith)
  have hpos : 0 < ∏ k ∈ Finset.range (m + 1), ((n : ℝ) + 2 * k) :=
    lt_of_lt_of_le (pow_pos hL _) hprod
  rw [fwdDiff_iter_inv m n hn0, abs_div, abs_mul, abs_pow, abs_neg, abs_two, Nat.abs_cast,
    abs_of_pos hpos, mul_comm ((2 : ℝ) ^ m)]
  exact div_le_div_of_nonneg_left (by positivity) (pow_pos hL _) hprod

theorem abs_fwdDiff_iter_mul_le : ∀ (i : ℕ) (a b : ℤ → ℝ) (L α β ε : ℝ), 0 ≤ α → 0 ≤ β → 0 ≤ ε →
    (∀ n : ℤ, (n : ℝ) < L → a n = 0) →
    (∀ m ≤ i, ∀ n, |(fwdDiff (2 : ℤ))^[m] a n| ≤ α * ε ^ m) →
    (∀ m ≤ i, ∀ n : ℤ, L ≤ n → |(fwdDiff (2 : ℤ))^[m] b n| ≤ β * ε ^ m) →
    ∀ n, |(fwdDiff (2 : ℤ))^[i] (a * b) n| ≤ 2 ^ i * α * β * ε ^ i := by
  intro i
  induction i with
  | zero =>
    intro a b L α β ε hα hβ hε ha hA hB n
    simp only [Function.iterate_zero, id_eq, Pi.mul_apply, pow_zero, one_mul, mul_one]
    by_cases hn : (n : ℝ) < L
    · rw [ha n hn, zero_mul, abs_zero]; exact mul_nonneg hα hβ
    · have h1 := hA 0 le_rfl n
      have h2 := hB 0 le_rfl n (not_lt.mp hn)
      simp only [Function.iterate_zero, id_eq, pow_zero, mul_one] at h1 h2
      rw [abs_mul]
      exact mul_le_mul h1 h2 (abs_nonneg _) hα
  | succ i ih =>
    intro a b L α β ε hα hβ hε ha hA hB n
    have hsplit : fwdDiff (2 : ℤ) (a * b) =
        fwdDiff (2 : ℤ) a * (fun k => b (k + 2)) + a * fwdDiff (2 : ℤ) b := by
      funext k; simp only [fd_apply, Pi.mul_apply, Pi.add_apply]; ring
    rw [Function.iterate_succ_apply, hsplit, fwdDiff_iter_add, Pi.add_apply]
    have h1 := ih (fwdDiff (2 : ℤ) a) (fun k => b (k + 2)) (L - 2) (α * ε) β ε
      (mul_nonneg hα hε) hβ hε
      (fun k hk => by
        rw [fd_apply, ha k (by linarith), ha (k + 2) (by push_cast; linarith), sub_zero])
      (fun m hm k => by
        rw [← Function.iterate_succ_apply]
        calc _ ≤ α * ε ^ (m + 1) := hA (m + 1) (by omega) k
          _ = α * ε * ε ^ m := by ring)
      (fun m hm k hk => by
        rw [fwdDiff_iter_comp_add]
        exact hB m (by omega) (k + 2) (by push_cast; linarith)) n
    have h2 := ih a (fwdDiff (2 : ℤ) b) L α (β * ε) ε hα (mul_nonneg hβ hε) hε ha
      (fun m hm k => hA m (by omega) k)
      (fun m hm k hk => by
        rw [← Function.iterate_succ_apply]
        calc _ ≤ β * ε ^ (m + 1) := hB (m + 1) (by omega) k hk
          _ = β * ε * ε ^ m := by ring) n
    calc _ ≤ |(fwdDiff (2 : ℤ))^[i] (fwdDiff (2 : ℤ) a * fun k => b (k + 2)) n| +
          |(fwdDiff (2 : ℤ))^[i] (a * fwdDiff (2 : ℤ) b) n| := abs_add_le _ _
      _ ≤ 2 ^ i * (α * ε) * β * ε ^ i + 2 ^ i * α * (β * ε) * ε ^ i := add_le_add h1 h2
      _ = 2 ^ (i + 1) * α * β * ε ^ (i + 1) := by ring

def lamA (A : ℕ) : ℝ := 2 ^ A * 18 * (A.factorial : ℝ)

theorem lamA_nonneg (A : ℕ) : 0 ≤ lamA A := by unfold lamA; positivity

theorem rr_diff_bound (w : ℝ → ℝ) (hw : ContDiff ℝ ∞ w)
    (hsupp : Function.support w ⊆ Icc (1 / 2) (5 / 2)) (A : ℕ) :
    ∃ C0 : ℝ, 0 ≤ C0 ∧ ∀ K : ℕ, 8 * A + 8 ≤ K → ∀ j ≤ A, ∀ i ≤ A - j, ∀ n : ℤ,
      |(fwdDiff (2 : ℤ))^[i] (rr w K j) n| ≤
        C0 * lamA A ^ j * K / (K : ℝ) ^ (2 * j) * (6 / K) ^ i := by
  have hcw : HasCompactSupport w :=
    HasCompactSupport.of_support_subset_isCompact isCompact_Icc hsupp
  obtain ⟨g, hg⟩ : ∃ g : ℝ → ℝ, g = fun u => u * w u := ⟨_, rfl⟩
  have hgs : ContDiff ℝ ∞ g := by rw [hg]; exact contDiff_id.mul hw
  have hcg : HasCompactSupport g := by rw [hg]; exact (hcw.mul_left (f := id) : _)
  obtain ⟨Mw, hMw0, hMw⟩ := exists_bound_iteratedDeriv w hw hcw A
  obtain ⟨Mg, hMg0, hMg⟩ := exists_bound_iteratedDeriv g hgs hcg A
  have hC0 : 0 ≤ Mw + Mg := add_nonneg hMw0 hMg0
  refine ⟨Mw + Mg, hC0, fun K hK => ?_⟩
  have hK1 : (1 : ℝ) ≤ K := by exact_mod_cast (show 1 ≤ K by omega)
  have hKpos : (0 : ℝ) < K := by linarith
  have hK0 : (K : ℝ) ≠ 0 := hKpos.ne'
  have hε : (0 : ℝ) ≤ 6 / K := by positivity
  have hlam := lamA_nonneg A
  intro j
  induction j with
  | zero =>
    intro _ i hi n
    obtain ⟨φ, hφ⟩ : ∃ φ : ℝ → ℝ, φ = fun u => (K : ℝ) * g u - w u := ⟨_, rfl⟩
    have hφs : ContDiff ℝ ∞ φ := by rw [hφ]; exact (contDiff_const.mul hgs).sub hw
    have hr0 : rr w K 0 = fun k : ℤ => if Odd k then φ (((k : ℝ) + 1) / K) else 0 := by
      funext k
      simp only [rr, hφ, hg]
      split_ifs
      · rw [← mul_assoc, show (K : ℝ) * (((k : ℝ) + 1) / K) = (k : ℝ) + 1 by field_simp]
        ring
      · rfl
    have hle : ((i : ℕ) : ℕ∞ω) ≤ ∞ := by exact_mod_cast le_top
    have hφb : ∀ t, |iteratedDeriv i φ t| ≤ K * Mg + Mw := by
      intro t
      have e : iteratedDeriv i φ t = K * iteratedDeriv i g t - iteratedDeriv i w t := by
        rw [hφ, iteratedDeriv_fun_sub ((contDiff_const.mul hgs).of_le hle).contDiffAt
          ((hw.of_le hle).contDiffAt), iteratedDeriv_const_mul_field]
      rw [e]
      calc |K * iteratedDeriv i g t - iteratedDeriv i w t|
          ≤ |K * iteratedDeriv i g t| + |iteratedDeriv i w t| := abs_sub _ _
        _ ≤ K * Mg + Mw := by
          rw [abs_mul, abs_of_pos hKpos]
          gcongr
          · exact hMg i (by omega) t
          · exact hMw i (by omega) t
    rw [hr0, fwdDiff_iter_odd φ K i n]
    split_ifs
    · calc |(fwdDiff (2 / (K : ℝ)))^[i] φ (((n : ℝ) + 1) / K)| ≤ (2 / K) ^ i * (K * Mg + Mw) :=
            abs_fwdDiff_iter_le (2 / K) (by positivity) i φ _ hφs hφb _
        _ ≤ (6 / K) ^ i * ((Mw + Mg) * K) := by
            have hMw1 : Mw * 1 ≤ Mw * K := mul_le_mul_of_nonneg_left hK1 hMw0
            gcongr
            · norm_num
            · linarith
        _ = (Mw + Mg) * lamA A ^ 0 * K / (K : ℝ) ^ (2 * 0) * (6 / K) ^ i := by
            rw [pow_zero, mul_zero, pow_zero, div_one, mul_one]; ring
    · rw [abs_zero]
      exact mul_nonneg (div_nonneg (mul_nonneg (mul_nonneg hC0 (pow_nonneg hlam _)) hKpos.le)
        (by positivity)) (by positivity)
  | succ j ih =>
    intro hj i hi n
    have hrj : rr w K (j + 1) =
        fun k => fwdDiff (2 : ℤ) (rr w K j * fun k : ℤ => ((k : ℝ))⁻¹) (k + -1) := by
      funext k
      simp only [rr, fd_apply, Pi.mul_apply]
      rw [show k + -1 + 2 = k + 1 by ring, show k + -1 = k - 1 by ring]
      push_cast
      ring
    rw [hrj, fwdDiff_iter_comp_add, ← Function.iterate_succ_apply]
    have hα0 : 0 ≤ (Mw + Mg) * lamA A ^ j * K / (K : ℝ) ^ (2 * j) :=
      div_nonneg (mul_nonneg (mul_nonneg hC0 (pow_nonneg hlam _)) hKpos.le) (by positivity)
    have hqb : ∀ m ≤ i + 1, ∀ k : ℤ, 3 * (K : ℝ) / 8 ≤ k →
        |(fwdDiff (2 : ℤ))^[m] (fun k : ℤ => ((k : ℝ))⁻¹) k| ≤
          (A.factorial : ℝ) * 3 / K * (6 / K) ^ m := by
      intro m hm k hk
      have hm' : m ≤ A := by omega
      have hL : (0 : ℝ) < K / 3 := by positivity
      have hk' : (K : ℝ) / 3 ≤ k := by linarith
      have e1 : (6 / (K : ℝ)) ^ m = 2 ^ m * (3 / K) ^ m := by
        rw [← mul_pow]; congr 1; ring
      have e2 : ((K : ℝ) / 3) ^ (m + 1) = ((3 / (K : ℝ)) ^ (m + 1))⁻¹ := by
        rw [← inv_pow, inv_div]
      calc _ ≤ (m.factorial : ℝ) * 2 ^ m / ((K : ℝ) / 3) ^ (m + 1) :=
            abs_fwdDiff_iter_inv_le m k (K / 3) hL hk'
        _ = (m.factorial : ℝ) * (3 / K) * (6 / K) ^ m := by
            rw [e1, e2, div_inv_eq_mul, pow_succ]; ring
        _ ≤ (A.factorial : ℝ) * (3 / K) * (6 / K) ^ m := by
            have hf : (m.factorial : ℝ) ≤ A.factorial := by exact_mod_cast Nat.factorial_le hm'
            gcongr
        _ = (A.factorial : ℝ) * 3 / K * (6 / K) ^ m := by ring
    have hb := abs_fwdDiff_iter_mul_le (i + 1) (rr w K j) (fun k : ℤ => ((k : ℝ))⁻¹)
      (3 * K / 8) ((Mw + Mg) * lamA A ^ j * K / (K : ℝ) ^ (2 * j))
      ((A.factorial : ℝ) * 3 / K) (6 / K) hα0 (by positivity) hε
      (fun k hk => rr_eq_zero_of_lt w hsupp A K hK j (by omega) k hk)
      (fun m hm k => ih (by omega) m (by omega) k) hqb (n + -1)
    calc _ ≤ 2 ^ (i + 1) * ((Mw + Mg) * lamA A ^ j * K / (K : ℝ) ^ (2 * j)) *
          ((A.factorial : ℝ) * 3 / K) * (6 / K) ^ (i + 1) := hb
      _ ≤ 2 ^ A * ((Mw + Mg) * lamA A ^ j * K / (K : ℝ) ^ (2 * j)) *
          ((A.factorial : ℝ) * 3 / K) * (6 / K) ^ (i + 1) := by
          gcongr
          · norm_num
          · omega
      _ = (Mw + Mg) * lamA A ^ (j + 1) * K / (K : ℝ) ^ (2 * (j + 1)) * (6 / K) ^ i := by
          rw [pow_succ (6 / (K : ℝ)) i]
          generalize (6 / (K : ℝ)) ^ i = E
          unfold lamA
          field_simp
          ring

theorem psiK_bound (w : ℝ → ℝ) (hw : ContDiff ℝ ∞ w)
    (hsupp : Function.support w ⊆ Icc (1 / 2) (5 / 2)) (A : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ K : ℕ, 8 * A + 8 ≤ K → ∀ x : ℝ, 0 < x →
      ‖psiK w K x‖ ≤ C * (K : ℝ) ^ 2 * (x / (K : ℝ) ^ 2) ^ A := by
  obtain ⟨C0, hC0, hb⟩ := rr_diff_bound w hw hsupp A
  have hB0 : 0 ≤ C0 * lamA A ^ A := mul_nonneg hC0 (pow_nonneg (lamA_nonneg A) A)
  refine ⟨3 * (C0 * lamA A ^ A) + 1, by linarith, fun K hK x hx => ?_⟩
  have hKpos : (0 : ℝ) < K := by exact_mod_cast (show 0 < K by omega)
  rw [psiK_eq_rr w hsupp A K hK x A le_rfl]
  have hterm : ∀ n ∈ Finset.range (3 * K), ‖Complex.I ^ (n + A + 1) * ((x : ℂ) / 2) ^ A *
      (rr w K A n : ℂ) * Complex.besselJ (n : ℂ) (x : ℂ)‖ ≤
        (x / 2) ^ A * (C0 * lamA A ^ A * K / (K : ℝ) ^ (2 * A)) := by
    intro n _
    have h1 := hb K hK A le_rfl 0 (by omega) n
    simp only [Function.iterate_zero, id_eq, pow_zero, mul_one] at h1
    have hx2 : ‖(x : ℂ) / 2‖ = x / 2 := by
      rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hx, Complex.norm_ofNat]
    rw [norm_mul, norm_mul, norm_mul, norm_pow, Complex.norm_I, one_pow, one_mul, norm_pow, hx2,
      Complex.norm_real, Real.norm_eq_abs]
    calc (x / 2) ^ A * |rr w K A n| * ‖Complex.besselJ (n : ℂ) (x : ℂ)‖
        ≤ (x / 2) ^ A * (C0 * lamA A ^ A * K / (K : ℝ) ^ (2 * A)) * 1 := by
          gcongr
          exact norm_besselJ_real_le_one n x
      _ = _ := mul_one _
  calc _ ≤ ∑ n ∈ Finset.range (3 * K), ‖Complex.I ^ (n + A + 1) * ((x : ℂ) / 2) ^ A *
        (rr w K A n : ℂ) * Complex.besselJ (n : ℂ) (x : ℂ)‖ := norm_sum_le _ _
    _ ≤ ∑ n ∈ Finset.range (3 * K), (x / 2) ^ A * (C0 * lamA A ^ A * K / (K : ℝ) ^ (2 * A)) :=
        Finset.sum_le_sum hterm
    _ = 3 * K * ((x / 2) ^ A * (C0 * lamA A ^ A * K / (K : ℝ) ^ (2 * A))) := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; push_cast; ring
    _ ≤ (3 * (C0 * lamA A ^ A) + 1) * (K : ℝ) ^ 2 * (x / (K : ℝ) ^ 2) ^ A := by
        have hx2 : (x / 2) ^ A ≤ x ^ A := pow_le_pow_left₀ (by positivity) (by linarith) A
        rw [div_pow x ((K : ℝ) ^ 2) A, ← pow_mul]
        calc 3 * (K : ℝ) * ((x / 2) ^ A * (C0 * lamA A ^ A * K / (K : ℝ) ^ (2 * A)))
            = 3 * (C0 * lamA A ^ A) * (K : ℝ) ^ 2 * (x / 2) ^ A / (K : ℝ) ^ (2 * A) := by ring
          _ ≤ 3 * (C0 * lamA A ^ A) * (K : ℝ) ^ 2 * x ^ A / (K : ℝ) ^ (2 * A) := by gcongr
          _ ≤ (3 * (C0 * lamA A ^ A) + 1) * (K : ℝ) ^ 2 * x ^ A / (K : ℝ) ^ (2 * A) := by
              gcongr; linarith
          _ = _ := by ring

end

end BlueMod.FI.Sieve
end

-- Source: Conjectures/Goldbach/BlueKloostermanModulation/FixedIndex/InverseBridge.lean (this project)
section
namespace BlueMod.FI

noncomputable section

open MeasureTheory Set
open Erdos287.BesselTransform (holomorphicTransform)

end

end BlueMod.FI
end

/-
Adapted from Conjectures.Goldbach.SpectralLargeSieveAndDeshouillersIwaniec.ClassicalSieves at commit 54f5dc76914fde67eeab760a5ba6ef00f31636ff; modified
-/
-- Adapted from Conjectures.Goldbach.SpectralLargeSieveAndDeshouillersIwaniec.ClassicalSieves at commit 54f5dc76914fde67eeab760a5ba6ef00f31636ff; modified
section
namespace DISoft

open Finset
open Conjectures.Goldbach.SelbergSharpLargeSieve_aux.GoldbachBDHSharp.OAI.Ostmann

theorem farey_sep {Q q q' a b : ℕ} (hq1 : 1 ≤ q) (hqQ : q ≤ Q) (hq1' : 1 ≤ q') (hqQ' : q' ≤ Q)
    (ha : a < q) (hb : b < q') (hne : (a : ℝ) / q ≠ (b : ℝ) / q') (m : ℤ) {δ : ℝ} (hδ : 0 < δ)
    (hδQ : δ * ((Q : ℝ) * ((Q : ℝ) - 1)) ≤ 1) :
    δ ≤ |(a : ℝ) / q - (b : ℝ) / q' - m| := by
  have hq : (0 : ℝ) < q := by exact_mod_cast hq1
  have hq' : (0 : ℝ) < q' := by exact_mod_cast hq1'
  have key : ∀ (j : ℤ) (D : ℝ), 0 < D → j ≠ 0 → 1 / D ≤ |(j : ℝ) / D| := by
    intro j D hD hj
    rw [abs_div, abs_of_pos hD]
    apply div_le_div_of_nonneg_right _ hD.le
    have := Int.one_le_abs hj
    have h2 : ((|j| : ℤ) : ℝ) = |(j : ℝ)| := Int.cast_abs
    rw [← h2]; exact_mod_cast this

  have hx0 : 0 ≤ (a : ℝ) / q := by positivity
  have hx1 : (a : ℝ) / q < 1 := (div_lt_one hq).mpr (by exact_mod_cast ha)
  have hy0 : 0 ≤ (b : ℝ) / q' := by positivity
  have hy1 : (b : ℝ) / q' < 1 := (div_lt_one hq').mpr (by exact_mod_cast hb)
  have hnz : (a : ℝ) / q - (b : ℝ) / q' - m ≠ 0 := by
    intro h
    have hlo : (-1 : ℝ) < m := by linarith
    have hhi : (m : ℝ) < 1 := by linarith
    have h1 : (-1 : ℤ) < m := by exact_mod_cast hlo
    have h2 : m < 1 := by exact_mod_cast hhi
    have hm : m = 0 := by omega
    subst hm
    apply hne; simp at h; linarith
  have hQ1 : (1 : ℝ) ≤ Q := by exact_mod_cast hq1.trans hqQ
  have hqQr : (q : ℝ) ≤ Q := by exact_mod_cast hqQ
  have hqQr' : (q' : ℝ) ≤ Q := by exact_mod_cast hqQ'
  by_cases hqq : q = q'
  · subst hqq
    set j : ℤ := (a : ℤ) - b - m * q with hj
    have hx : (a : ℝ) / q - (b : ℝ) / q - m = (j : ℝ) / q := by
      rw [hj]; push_cast; field_simp
    have hj0 : j ≠ 0 := by
      intro h0; apply hnz; rw [hx, h0]; simp
    have hab : a ≠ b := by intro h; apply hne; rw [h]
    have hq2 : (2 : ℝ) ≤ q := by
      have : 2 ≤ q := by omega
      exact_mod_cast this
    have hQ2 : (2 : ℝ) ≤ Q := hq2.trans hqQr
    have hδq : δ ≤ 1 / (q : ℝ) := by
      rw [le_div_iff₀ hq]
      have k1 : δ * q ≤ δ * Q := mul_le_mul_of_nonneg_left hqQr hδ.le
      have k2 : δ * Q ≤ δ * ((Q : ℝ) * ((Q : ℝ) - 1)) :=
        mul_le_mul_of_nonneg_left (by nlinarith) hδ.le
      linarith
    rw [hx]; exact hδq.trans (key j q hq hj0)
  · set j : ℤ := (a : ℤ) * q' - b * q - m * q * q' with hj
    have hD : (0 : ℝ) < q * q' := mul_pos hq hq'
    have hx : (a : ℝ) / q - (b : ℝ) / q' - m = (j : ℝ) / (q * q') := by
      rw [hj]; push_cast; field_simp
    have hj0 : j ≠ 0 := by
      intro h0; apply hnz; rw [hx, h0]; simp
    have hprod : (q : ℝ) * q' ≤ Q * (Q - 1) := by
      rcases Nat.lt_or_gt_of_ne hqq with h | h
      · have h' : (q : ℝ) + 1 ≤ q' := by exact_mod_cast h
        nlinarith
      · have h' : (q' : ℝ) + 1 ≤ q := by exact_mod_cast h
        nlinarith
    have hδq : δ ≤ 1 / ((q : ℝ) * q') := by
      rw [le_div_iff₀ hD]
      nlinarith
    rw [hx]; exact hδq.trans (key j _ hD hj0)

theorem sieve_QQ {ι : Type*} [Fintype ι] [DecidableEq ι] (x : ι → ℝ) (Q : ℕ) (hQ : 1 ≤ Q)
    (hx : ∀ δ : ℝ, 0 < δ → δ * ((Q : ℝ) * ((Q : ℝ) - 1)) ≤ 1 → CircleSeparated x δ)
    (L : ℕ) (J : ℝ) (c : Fin L → ℂ) :
    (∑ s, ‖∑ n, c n * sieveHalfPhase (2 * (J + (n.val : ℝ)) * x s)‖ ^ 2) ≤
      ((L : ℝ) - 1 + (Q : ℝ) ^ 2) * ∑ n, ‖c n‖ ^ 2 := by
  set A := ∑ s, ‖∑ n, c n * sieveHalfPhase (2 * (J + (n.val : ℝ)) * x s)‖ ^ 2 with hA
  set S := ∑ n, ‖c n‖ ^ 2 with hSdef
  have hS : 0 ≤ S := Finset.sum_nonneg (fun _ _ => sq_nonneg _)
  have h : ∀ δ : ℝ, 0 < δ → δ * ((Q : ℝ) * ((Q : ℝ) - 1)) ≤ 1 → A ≤ ((L : ℝ) + 1 / δ) * S :=
    fun δ hδ hδQ => separated_additive_sieve x δ hδ (hx δ hδ hδQ) L J c
  rcases eq_or_lt_of_le hQ with h1 | h2
  · subst h1
    simp only [Nat.cast_one, sub_self, mul_zero, one_pow] at h ⊢
    by_contra hlt
    rw [not_le] at hlt
    set d := A - (L : ℝ) * S with hd
    have hdpos : 0 < d := by rw [hd]; nlinarith
    have hδ : 0 < (S + 1) / d := by positivity
    have hh := h ((S + 1) / d) hδ zero_le_one
    rw [one_div_div] at hh
    have hfrac : d / (S + 1) * S < d := by
      rw [div_mul_eq_mul_div, div_lt_iff₀ (by linarith)]
      nlinarith
    nlinarith
  · have hQ2 : (2 : ℝ) ≤ Q := by exact_mod_cast h2
    have hpos : (0 : ℝ) < (Q : ℝ) * ((Q : ℝ) - 1) := by nlinarith
    have hh := h (1 / ((Q : ℝ) * ((Q : ℝ) - 1))) (by positivity)
      (by rw [one_div_mul_cancel hpos.ne'])
    rw [one_div_one_div] at hh
    refine hh.trans (mul_le_mul_of_nonneg_right ?_ hS)
    nlinarith

open Classical in
theorem conj1 : ∀ (M : ℤ) (N Q : ℕ) (a : ℕ → ℂ), 1 ≤ N → 1 ≤ Q → ∑ q ∈ Finset.Icc 1 Q, ∑ r ∈ (Finset.range q).filter (fun r => Nat.Coprime r q), ‖∑ n ∈ Finset.range N, a n * Complex.exp (2 * Real.pi * Complex.I * (((r : ℂ) * ((M + (n : ℤ) : ℤ) : ℂ)) / (q : ℂ)))‖ ^ 2 ≤ ((N - 1 : ℝ) + (Q : ℝ) ^ 2) * ∑ n ∈ Finset.range N, ‖a n‖ ^ 2 := by
  intro M N Q a _hN hQ
  let S : Finset (Σ _ : ℕ, ℕ) :=
    (Finset.Icc 1 Q).sigma (fun q => (Finset.range q).filter (fun r => Nat.Coprime r q))
  let x : S → ℝ := fun s => (s.1.2 : ℝ) / (s.1.1 : ℝ)
  have hx : ∀ δ : ℝ, 0 < δ → δ * ((Q : ℝ) * ((Q : ℝ) - 1)) ≤ 1 → CircleSeparated x δ := by
    intro δ hδ hδQ s t hst m
    obtain ⟨⟨q, r⟩, hs⟩ := s
    obtain ⟨⟨q', r'⟩, ht⟩ := t
    simp only [S, Finset.mem_sigma, Finset.mem_Icc, Finset.mem_filter, Finset.mem_range] at hs ht
    have hne : (r : ℝ) / q ≠ (r' : ℝ) / q' := by
      intro he
      apply hst
      have hq : (q : ℝ) ≠ 0 := by have := hs.1.1; positivity
      have hq' : (q' : ℝ) ≠ 0 := by have := ht.1.1; positivity
      rw [div_eq_div_iff hq hq'] at he
      have hn : r * q' = r' * q := by exact_mod_cast he
      have h1 : q ∣ q' := by
        have : q ∣ q' * r := ⟨r', by rw [mul_comm q' r, hn, mul_comm]⟩
        exact hs.2.2.symm.dvd_of_dvd_mul_right this
      have h2 : q' ∣ q := by
        have : q' ∣ q * r' := ⟨r, by rw [mul_comm q r', ← hn, mul_comm]⟩
        exact ht.2.2.symm.dvd_of_dvd_mul_right this
      have hqq : q = q' := Nat.dvd_antisymm h1 h2
      subst hqq
      have hrr : r = r' := Nat.eq_of_mul_eq_mul_right (by omega) hn
      subst hrr
      rfl
    exact farey_sep hs.1.1 hs.1.2 ht.1.1 ht.1.2 hs.2.1 ht.2.1 hne m hδ hδQ
  have hs := sieve_QQ x Q hQ hx N (M : ℝ) (fun n => a n.val)
  have hL : (∑ q ∈ Finset.Icc 1 Q, ∑ r ∈ (Finset.range q).filter (fun r => Nat.Coprime r q),
      ‖∑ n ∈ Finset.range N, a n * Complex.exp (2 * Real.pi * Complex.I *
        (((r : ℂ) * ((M + (n : ℤ) : ℤ) : ℂ)) / (q : ℂ)))‖ ^ 2) =
      ∑ s : S, ‖∑ n : Fin N, a n.val * sieveHalfPhase (2 * ((M : ℝ) + (n.val : ℝ)) * x s)‖ ^ 2 := by
    rw [Finset.sum_sigma', ← Finset.sum_coe_sort]
    apply Finset.sum_congr rfl
    intro s _
    congr 2
    rw [← Fin.sum_univ_eq_sum_range]
    apply Finset.sum_congr rfl
    intro n _
    congr 1
    unfold sieveHalfPhase
    congr 1
    simp only [x]
    push_cast
    ring
  rw [hL, ← Fin.sum_univ_eq_sum_range (fun n => ‖a n‖ ^ 2)]
  exact hs

end DISoft
end

-- Source: Conjectures/Goldbach/BlueKloostermanModulation/LeafLargeSieve.lean (this project)
section
namespace BlueMod

open Finset

lemma ls_sum_Jd {M : Type*} [AddCommMonoid M] (J : ℝ) (f : ℕ → M) :
    ∑ j ∈ Jd J, f j = ∑ n ∈ range (⌊2 * J⌋₊ - ⌊J⌋₊), f (⌊J⌋₊ + 1 + n) := by
  unfold Jd
  rw [← Finset.Ico_add_one_add_one_eq_Ioc, Finset.sum_Ico_eq_sum_range, Nat.add_sub_add_right]

lemma ls_norm_stdAddChar {c : ℕ} [NeZero c] (y : ZMod c) : ‖(ZMod.stdAddChar y : ℂ)‖ = 1 := by
  rw [ZMod.stdAddChar_apply, Circle.norm_coe]

lemma ls_norm_phase (t : ℝ) : ‖phase t‖ = 1 := by
  unfold phase
  rw [show (2 * (Real.pi : ℂ) * Complex.I * (t : ℂ)) = ((2 * Real.pi * t : ℝ) : ℂ) * Complex.I by
    push_cast; ring]
  exact Complex.norm_exp_ofReal_mul_I _

lemma ls_units_sum_bridge (c : ℕ) [NeZero c] (N M0 : ℕ) (a : ℕ → ℂ) :
    ∑ u : (ZMod c)ˣ, ‖∑ n ∈ range N, a n * ZMod.stdAddChar (((M0 + n : ℕ) : ZMod c) * (u : ZMod c))‖ ^ 2
      = ∑ r ∈ (range c).filter (fun r => Nat.Coprime r c),
          ‖∑ n ∈ range N, a n * Complex.exp (2 * Real.pi * Complex.I *
            (((r : ℂ) * ((((M0 : ℤ) + (n : ℤ) : ℤ)) : ℂ)) / (c : ℂ)))‖ ^ 2 := by
  refine Finset.sum_bij' (fun u _ => (u : ZMod c).val)
    (fun r hr => ZMod.unitOfCoprime r (Finset.mem_filter.mp hr).2) ?_ ?_ ?_ ?_ ?_
  · intro u _
    exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (ZMod.val_lt _), ZMod.val_coe_unit_coprime u⟩
  · intro r _; exact Finset.mem_univ _
  · intro u _
    exact Units.ext (by rw [ZMod.coe_unitOfCoprime, ZMod.natCast_zmod_val])
  · intro r hr
    rw [ZMod.coe_unitOfCoprime, ZMod.val_natCast,
      Nat.mod_eq_of_lt (Finset.mem_range.mp (Finset.mem_filter.mp hr).1)]
  · intro u _
    refine congrArg (fun z : ℂ => ‖z‖ ^ 2) (Finset.sum_congr rfl (fun n _ => ?_))
    refine congrArg (a n * ·) ?_
    have key : ∀ r : ℕ, ZMod.stdAddChar (((M0 + n : ℕ) : ZMod c) * (r : ZMod c)) =
        Complex.exp (2 * Real.pi * Complex.I *
          (((r : ℂ) * ((((M0 : ℤ) + (n : ℤ) : ℤ)) : ℂ)) / (c : ℂ))) := by
      intro r
      rw [show ((M0 + n : ℕ) : ZMod c) * (r : ZMod c) = ((((M0 + n) * r : ℕ) : ℤ) : ZMod c) by
        push_cast; ring, ZMod.stdAddChar_coe]
      congr 1
      push_cast
      ring
    have h := key (u : ZMod c).val
    rwa [ZMod.natCast_zmod_val] at h

lemma ls_largeSieve_range (M0 N Q : ℕ) (hQ : 1 ≤ Q) (a : ℕ → ℂ) :
    ∑ i ∈ range Q, ∑ r ∈ (range (i+1)).filter (fun r => Nat.Coprime r (i+1)),
          ‖∑ n ∈ range N, a n * Complex.exp (2 * Real.pi * Complex.I *
            (((r : ℂ) * ((((M0 : ℤ) + (n : ℤ) : ℤ)) : ℂ)) / ((i+1 : ℕ) : ℂ)))‖ ^ 2
      ≤ ((N - 1 : ℝ) + (Q : ℝ) ^ 2) * ∑ n ∈ range N, ‖a n‖ ^ 2 := by
  rcases Nat.eq_zero_or_pos N with hN | hN
  · subst hN; simp
  have h := DISoft.conj1 (M0 : ℤ) N Q a hN hQ
  have hI : ∀ g : ℕ → ℝ, ∑ q ∈ Finset.Icc 1 Q, g q = ∑ i ∈ range Q, g (i+1) := by
    intro g
    rw [← Finset.Ico_add_one_right_eq_Icc, Finset.sum_Ico_eq_sum_range, Nat.add_sub_cancel]
    exact Finset.sum_congr rfl (fun i _ => by rw [add_comm])
  rw [hI] at h
  convert h using 1

lemma ls_LHS_sum_rewrite (ω : ℝ → ℂ) (R m : ℕ) (H J τ : ℝ) (s : ℤ) (γ : ℕ → ℂ) :
    ∑ j ∈ Jd J, γ j * inner ω R m H τ s j =
      ∑ i ∈ range ⌈(5/2 : ℝ) * H⌉₊, if (i+1).Coprime R then
        (ω ((i+1 : ℕ) / H) * phase (τ * ((i+1 : ℕ) / H))) *
          ∑ x : (ZMod (i+1))ˣ, ZMod.stdAddChar ((m : ZMod (i+1)) * (x : ZMod (i+1))) *
            ∑ j ∈ Jd J, γ j * ZMod.stdAddChar ((s : ZMod (i+1)) * (j : ZMod (i+1)) *
              (R : ZMod (i+1))⁻¹ * (↑x⁻¹ : ZMod (i+1)))
      else 0 := by
  simp only [inner, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  split_ifs with hc
  · simp only [S, AddChar.map_add_eq_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl (fun x _ => Finset.sum_congr rfl (fun j _ => by ring))
  · simp

lemma ls_units_sq_sum (c : ℕ) [NeZero c] (R : ℕ) (hc : Nat.Coprime c R) (s : ℤ) (hs : s = 1 ∨ s = -1)
    (J : ℝ) (γ : ℕ → ℂ) :
    ∑ x : (ZMod c)ˣ, ‖∑ j ∈ Jd J, γ j * ZMod.stdAddChar ((s : ZMod c) * (j : ZMod c) *
        (R : ZMod c)⁻¹ * (↑x⁻¹ : ZMod c))‖ ^ 2
      = ∑ r ∈ (range c).filter (fun r => Nat.Coprime r c),
          ‖∑ n ∈ range (⌊2 * J⌋₊ - ⌊J⌋₊), γ (⌊J⌋₊ + 1 + n) * Complex.exp (2 * Real.pi * Complex.I *
            (((r : ℂ) * (((((⌊J⌋₊ + 1 : ℕ) : ℤ) + (n : ℤ) : ℤ)) : ℂ)) / (c : ℂ)))‖ ^ 2 := by
  obtain ⟨σ, hσ⟩ : ∃ σ : (ZMod c)ˣ, (σ : ZMod c) = (s : ZMod c) := by
    rcases hs with rfl | rfl
    · exact ⟨1, by simp⟩
    · exact ⟨-1, by simp⟩
  set ρ := ZMod.unitOfCoprime R hc.symm
  have hρ : (R : ZMod c)⁻¹ = ((ρ⁻¹ : (ZMod c)ˣ) : ZMod c) := by
    rw [← ZMod.inv_coe_unit, ZMod.coe_unitOfCoprime]
  let e : (ZMod c)ˣ ≃ (ZMod c)ˣ := (Equiv.inv _).trans (Equiv.mulLeft (σ * ρ⁻¹))
  let g : (ZMod c)ˣ → ℝ := fun u =>
    ‖∑ j ∈ Jd J, γ j * ZMod.stdAddChar ((j : ZMod c) * (u : ZMod c))‖ ^ 2
  calc _ = ∑ x : (ZMod c)ˣ, g (e x) := by
        refine Finset.sum_congr rfl (fun x _ => ?_)
        simp only [g, e, Equiv.trans_apply, Equiv.inv_apply, Equiv.coe_mulLeft, Units.val_mul]
        rw [← hσ, hρ]
        refine congrArg (fun z : ℂ => ‖z‖ ^ 2) (Finset.sum_congr rfl (fun j _ => ?_))
        exact congrArg (fun y => γ j * ZMod.stdAddChar y) (by ring)
    _ = ∑ u : (ZMod c)ˣ, g u := Equiv.sum_comp e g
    _ = _ := by
        simp only [g, ls_sum_Jd J]
        exact ls_units_sum_bridge c (⌊2 * J⌋₊ - ⌊J⌋₊) (⌊J⌋₊ + 1) (fun n => γ (⌊J⌋₊ + 1 + n))

lemma ls_omega_bounded (ω : ℝ → ℂ) (hω : GoodWeight ω) : ∃ B : ℝ, 0 < B ∧ ∀ t, ‖ω t‖ ≤ B := by
  have hc : Continuous ω := (hω.1 0).continuous
  have hs : HasCompactSupport ω := HasCompactSupport.of_support_subset_isCompact isCompact_Icc hω.2
  obtain ⟨C, hC⟩ := hc.bounded_above_of_compact_support hs
  exact ⟨max C 1, by positivity, fun t => (hC t).trans (le_max_left _ _)⟩

theorem ls_core_bound (ω : ℝ → ℂ) (B : ℝ) (hB : ∀ t, ‖ω t‖ ≤ B) (R m : ℕ) (H J τ : ℝ) (s : ℤ)
    (γ : ℕ → ℂ) (hH : 1 ≤ H) (hs : s = 1 ∨ s = -1) :
    LHS ω R m H J τ s γ ≤ B * (⌈(5/2 : ℝ) * H⌉₊ : ℝ) *
      Real.sqrt (((⌊2 * J⌋₊ - ⌊J⌋₊ : ℕ) - 1 : ℝ) + (⌈(5/2 : ℝ) * H⌉₊ : ℝ) ^ 2) * Anorm J γ := by
  set Q := ⌈(5/2 : ℝ) * H⌉₊ with hQdef
  set N := ⌊2 * J⌋₊ - ⌊J⌋₊ with hNdef
  have hB0 : 0 ≤ B := (norm_nonneg _).trans (hB 0)
  have hQ1 : 1 ≤ Q := Nat.one_le_iff_ne_zero.mpr (Nat.ceil_pos.mpr (by positivity)).ne'
  let U : ℕ → ℝ := fun i => ∑ r ∈ (range (i+1)).filter (fun r => Nat.Coprime r (i+1)),
          ‖∑ n ∈ range N, γ (⌊J⌋₊ + 1 + n) * Complex.exp (2 * Real.pi * Complex.I *
            (((r : ℂ) * (((((⌊J⌋₊ + 1 : ℕ) : ℤ) + (n : ℤ) : ℤ)) : ℂ)) / ((i+1 : ℕ) : ℂ)))‖ ^ 2
  let φ : ℕ → ℝ := fun i => (Fintype.card (ZMod (i+1))ˣ : ℝ)
  have hU0 : ∀ i, 0 ≤ U i := fun i => Finset.sum_nonneg (fun _ _ => by positivity)
  have hφ0 : ∀ i, 0 ≤ φ i := fun i => by positivity
  have hterm : ∀ i ∈ range Q, ‖(if (i+1).Coprime R then
        (ω ((i+1 : ℕ) / H) * phase (τ * ((i+1 : ℕ) / H))) *
          ∑ x : (ZMod (i+1))ˣ, ZMod.stdAddChar ((m : ZMod (i+1)) * (x : ZMod (i+1))) *
            ∑ j ∈ Jd J, γ j * ZMod.stdAddChar ((s : ZMod (i+1)) * (j : ZMod (i+1)) *
              (R : ZMod (i+1))⁻¹ * (↑x⁻¹ : ZMod (i+1)))
      else 0)‖ ≤ B * (Real.sqrt (φ i) * Real.sqrt (U i)) := by
    intro i _
    split_ifs with hc
    · set T : (ZMod (i+1))ˣ → ℂ := fun x => ∑ j ∈ Jd J, γ j * ZMod.stdAddChar
        ((s : ZMod (i+1)) * (j : ZMod (i+1)) * (R : ZMod (i+1))⁻¹ * (↑x⁻¹ : ZMod (i+1))) with hT
      have hsq : ∑ x, ‖T x‖ ^ 2 = U i := ls_units_sq_sum (i+1) R hc s hs J γ
      have hCS : ∑ x, ‖T x‖ ≤ Real.sqrt (φ i) * Real.sqrt (U i) := by
        have := Real.sum_sqrt_mul_sqrt_le (Finset.univ : Finset (ZMod (i+1))ˣ)
          (f := fun _ => (1 : ℝ)) (g := fun x => ‖T x‖ ^ 2) (fun _ => zero_le_one)
          (fun _ => by positivity)
        simp only [Real.sqrt_one, one_mul, Real.sqrt_sq (norm_nonneg _), Finset.sum_const,
          Finset.card_univ, nsmul_eq_mul, mul_one] at this
        rw [← hsq]
        exact this
      have hw : ‖ω ((i+1 : ℕ) / H) * phase (τ * ((i+1 : ℕ) / H))‖ ≤ B := by
        rw [norm_mul, ls_norm_phase, mul_one]; exact hB _
      have hsum : ‖∑ x : (ZMod (i+1))ˣ, ZMod.stdAddChar ((m : ZMod (i+1)) * (x : ZMod (i+1))) * T x‖
          ≤ ∑ x, ‖T x‖ := by
        refine (norm_sum_le _ _).trans (le_of_eq (Finset.sum_congr rfl (fun x _ => ?_)))
        rw [norm_mul, ls_norm_stdAddChar, one_mul]
      rw [norm_mul]
      exact mul_le_mul hw (hsum.trans hCS) (norm_nonneg _) hB0
    · rw [norm_zero]; exact mul_nonneg hB0 (by positivity)
  have hφ : ∑ i ∈ range Q, φ i ≤ (Q : ℝ) ^ 2 := by
    calc ∑ i ∈ range Q, φ i ≤ ∑ _i ∈ range Q, (Q : ℝ) := by
          refine Finset.sum_le_sum (fun i hi => ?_)
          simp only [φ]
          rw [ZMod.card_units_eq_totient]
          have h1 := Nat.totient_le (i+1)
          have h2 := Finset.mem_range.mp hi
          exact_mod_cast h1.trans h2
      _ = (Q : ℝ) ^ 2 := by simp [sq]
  have hA2 : ∑ n ∈ range N, ‖γ (⌊J⌋₊ + 1 + n)‖ ^ 2 = Anorm J γ ^ 2 := by
    rw [Anorm, Real.sq_sqrt (Finset.sum_nonneg (fun _ _ => by positivity)), ls_sum_Jd J]
  have hX0 : 0 ≤ ((N : ℝ) - 1) + (Q : ℝ) ^ 2 := by
    have : (1 : ℝ) ≤ (Q : ℝ) ^ 2 := by
      have : (1 : ℝ) ≤ Q := by exact_mod_cast hQ1
      nlinarith
    have : (0 : ℝ) ≤ N := Nat.cast_nonneg _
    linarith
  have hU : ∑ i ∈ range Q, U i ≤ (((N : ℝ) - 1) + (Q : ℝ) ^ 2) * Anorm J γ ^ 2 := by
    rw [← hA2]
    exact ls_largeSieve_range (⌊J⌋₊ + 1) N Q hQ1 (fun n => γ (⌊J⌋₊ + 1 + n))
  unfold LHS
  rw [ls_LHS_sum_rewrite]
  calc _ ≤ ∑ i ∈ range Q, B * (Real.sqrt (φ i) * Real.sqrt (U i)) :=
        (norm_sum_le _ _).trans (Finset.sum_le_sum hterm)
    _ = B * ∑ i ∈ range Q, Real.sqrt (φ i) * Real.sqrt (U i) := (Finset.mul_sum _ _ _).symm
    _ ≤ B * (Real.sqrt (∑ i ∈ range Q, φ i) * Real.sqrt (∑ i ∈ range Q, U i)) :=
        mul_le_mul_of_nonneg_left (Real.sum_sqrt_mul_sqrt_le _ hφ0 hU0) hB0
    _ ≤ B * (Real.sqrt ((Q : ℝ) ^ 2) *
          Real.sqrt ((((N : ℝ) - 1) + (Q : ℝ) ^ 2) * Anorm J γ ^ 2)) := by
        gcongr
    _ = _ := by
        rw [Real.sqrt_sq (Nat.cast_nonneg _), Real.sqrt_mul hX0,
          Real.sqrt_sq (show 0 ≤ Anorm J γ from Real.sqrt_nonneg _)]
        ring

theorem ls_core_simple (ω : ℝ → ℂ) (B : ℝ) (hB : ∀ t, ‖ω t‖ ≤ B) (R m : ℕ) (H J τ : ℝ) (s : ℤ)
    (γ : ℕ → ℂ) (hH : 1 ≤ H) (hJ : 1/2 ≤ J) (hs : s = 1 ∨ s = -1) :
    LHS ω R m H J τ s γ ≤ 14 * B * (H * Real.sqrt J + H ^ 2) * Anorm J γ := by
  have hc := ls_core_bound ω B hB R m H J τ s γ hH hs
  set Q := ⌈(5/2 : ℝ) * H⌉₊
  set N := ⌊2 * J⌋₊ - ⌊J⌋₊ with hNdef
  have hB0 : 0 ≤ B := (norm_nonneg _).trans (hB 0)
  have hA0 : 0 ≤ Anorm J γ := Real.sqrt_nonneg _
  have hJ0 : 0 ≤ J := by linarith
  have hQ : (Q : ℝ) ≤ 7/2 * H := by
    have := Nat.ceil_lt_add_one (show 0 ≤ (5/2 : ℝ) * H by positivity)
    linarith
  have hN : (N : ℝ) - 1 ≤ J := by
    have hle : ⌊J⌋₊ ≤ ⌊2 * J⌋₊ := Nat.floor_mono (by linarith)
    have h1 : (N : ℝ) = (⌊2 * J⌋₊ : ℝ) - (⌊J⌋₊ : ℝ) := by rw [hNdef, Nat.cast_sub hle]
    have h2 := Nat.floor_le (show 0 ≤ 2 * J by linarith)
    have h3 := Nat.lt_floor_add_one J
    linarith
  have hsJ := Real.sq_sqrt hJ0
  have hsJ0 := Real.sqrt_nonneg J
  have hQ0 : (0 : ℝ) ≤ Q := Nat.cast_nonneg _
  have hS : Real.sqrt ((N : ℝ) - 1 + (Q : ℝ) ^ 2) ≤ Real.sqrt J + Q := by
    calc Real.sqrt ((N : ℝ) - 1 + (Q : ℝ) ^ 2) ≤ Real.sqrt ((Real.sqrt J + Q) ^ 2) :=
          Real.sqrt_le_sqrt (by nlinarith)
      _ = Real.sqrt J + Q := Real.sqrt_sq (by positivity)
  have h1 : (Q : ℝ) * Real.sqrt ((N : ℝ) - 1 + (Q : ℝ) ^ 2) ≤ (7/2 * H) * (Real.sqrt J + 7/2 * H) :=
    mul_le_mul hQ (hS.trans (by linarith)) (Real.sqrt_nonneg _) (by positivity)
  have h2 : (7/2 * H) * (Real.sqrt J + 7/2 * H) ≤ 14 * (H * Real.sqrt J + H ^ 2) := by
    nlinarith
  calc LHS ω R m H J τ s γ ≤ (B * Anorm J γ) * ((Q : ℝ) * Real.sqrt ((N : ℝ) - 1 + (Q : ℝ) ^ 2)) := by
        rw [hNdef]; linarith [hc]
    _ ≤ (B * Anorm J γ) * (14 * (H * Real.sqrt J + H ^ 2)) :=
        mul_le_mul_of_nonneg_left (h1.trans h2) (mul_nonneg hB0 hA0)
    _ = _ := by ring

theorem ls_regionBound_of_core (P : Region) (κ : ℝ) (hκ : 0 ≤ κ)
    (hP : ∀ (R m : ℕ) (H J τ : ℝ), 0 < R → 0 < m → 1 ≤ H → 1/2 ≤ J → P R m H J τ →
      H * Real.sqrt J + H ^ 2 ≤
        2 * max (H * Real.sqrt R) (max (H * Real.sqrt J) (Real.sqrt ((m : ℝ) * J))) *
          (1 + |τ|) ^ (7 : ℕ)) :
    RegionBound P κ := by
  intro ω hω ε hε
  obtain ⟨B, hB0, hB⟩ := ls_omega_bounded ω hω
  have hhalf : (0 : ℝ) < (1/2 : ℝ) ^ ε := Real.rpow_pos_of_pos (by norm_num) ε
  refine ⟨56 * B / (1/2 : ℝ) ^ ε, by positivity, ?_⟩
  intro R m H J τ s γ hA hPr
  obtain ⟨hR, hm, hH, hJ, hs⟩ := hA
  have h1 := ls_core_simple ω B hB R m H J τ s γ hH hJ hs
  have h2 := hP R m H J τ hR hm hH hJ hPr
  have h3 := shape_lower κ ε hκ hε.le R m H J τ γ hR hm hH hJ
  set Mx := max (H * Real.sqrt R) (max (H * Real.sqrt J) (Real.sqrt ((m : ℝ) * J)))
  set A := Anorm J γ
  set T7 := (1 + |τ|) ^ (7 : ℕ)
  set Pw := ((R : ℝ) * m * J * (H * Real.sqrt R)) ^ ε
  have hA0 : 0 ≤ A := Real.sqrt_nonneg _
  have hT0 : 0 ≤ T7 := by positivity
  have hMx0 : 0 ≤ Mx := (Real.sqrt_nonneg _).trans ((le_max_right _ _).trans (le_max_right _ _))
  have hR1 : (1 : ℝ) ≤ R := by exact_mod_cast hR
  have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have hsR : 1 ≤ Real.sqrt R := by rw [Real.one_le_sqrt]; exact hR1
  have hbase : (1/2 : ℝ) ≤ (R : ℝ) * m * J * (H * Real.sqrt R) := by
    have hRm : (1 : ℝ) ≤ R * m := one_le_mul_of_one_le_of_one_le hR1 hm1
    have hHR : (1 : ℝ) ≤ H * Real.sqrt R := one_le_mul_of_one_le_of_one_le hH hsR
    have : (1/2 : ℝ) ≤ (R : ℝ) * m * J := by nlinarith
    nlinarith
  have hPw : (1/2 : ℝ) ^ ε ≤ Pw := Real.rpow_le_rpow (by norm_num) hbase hε.le
  calc LHS ω R m H J τ s γ ≤ 14 * B * (2 * Mx * T7) * A :=
        h1.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h2 (by positivity)) hA0)
    _ = (56 * B / (1/2 : ℝ) ^ ε) * ((1/2) * Mx * A * (1/2 : ℝ) ^ ε * T7) := by
        field_simp
        ring
    _ ≤ (56 * B / (1/2 : ℝ) ^ ε) * ((1/2) * Mx * A * Pw * T7) := by
        gcongr
    _ ≤ (56 * B / (1/2 : ℝ) ^ ε) * shape κ ε R m H J τ γ :=
        mul_le_mul_of_nonneg_left h3 (by positivity)

theorem leaf_largeSieve' (κ : ℝ) (hκ : 0 ≤ κ) : RegionBound RegLS κ := by
  refine ls_regionBound_of_core RegLS κ hκ ?_
  intro R m H J τ hR hm hH hJ hP
  set Mx := max (H * Real.sqrt R) (max (H * Real.sqrt J) (Real.sqrt ((m : ℝ) * J)))
  have hH0 : 0 ≤ H := by linarith
  have hT1 : (1 : ℝ) ≤ (1 + |τ|) ^ (7 : ℕ) := one_le_pow₀ (by linarith [abs_nonneg τ])
  have hJM : H * Real.sqrt J ≤ Mx := (le_max_left _ _).trans (le_max_right _ _)
  have hMx0 : 0 ≤ Mx := (Real.sqrt_nonneg _).trans ((le_max_right _ _).trans (le_max_right _ _))
  have hH2 : H ^ 2 ≤ Mx := by
    rcases hP with h | h | h
    · have hs : H ≤ Real.sqrt R := by
        calc H = Real.sqrt (H ^ 2) := (Real.sqrt_sq hH0).symm
          _ ≤ Real.sqrt R := Real.sqrt_le_sqrt h
      calc H ^ 2 = H * H := sq H
        _ ≤ H * Real.sqrt R := mul_le_mul_of_nonneg_left hs hH0
        _ ≤ Mx := le_max_left _ _
    · have hs : H ≤ Real.sqrt J := by
        calc H = Real.sqrt (H ^ 2) := (Real.sqrt_sq hH0).symm
          _ ≤ Real.sqrt J := Real.sqrt_le_sqrt h
      calc H ^ 2 = H * H := sq H
        _ ≤ H * Real.sqrt J := mul_le_mul_of_nonneg_left hs hH0
        _ ≤ Mx := hJM
    · calc H ^ 2 = Real.sqrt (H ^ 4) := by
            rw [show H ^ 4 = (H ^ 2) ^ 2 by ring, Real.sqrt_sq (by positivity)]
        _ ≤ Real.sqrt ((m : ℝ) * J) := Real.sqrt_le_sqrt h
        _ ≤ Mx := (le_max_right _ _).trans (le_max_right _ _)
  nlinarith

theorem leaf_tau' (κ : ℝ) (hκ : 0 ≤ κ) : RegionBound RegTau κ := by
  refine ls_regionBound_of_core RegTau κ hκ ?_
  intro R m H J τ hR hm hH hJ hP
  set Mx := max (H * Real.sqrt R) (max (H * Real.sqrt J) (Real.sqrt ((m : ℝ) * J)))
  set T7 := (1 + |τ|) ^ (7 : ℕ)
  have hP' : H ≤ T7 := hP
  have hH0 : 0 ≤ H := by linarith
  have hT1 : (1 : ℝ) ≤ T7 := one_le_pow₀ (by linarith [abs_nonneg τ])
  have hJM : H * Real.sqrt J ≤ Mx := (le_max_left _ _).trans (le_max_right _ _)
  have hMx0 : 0 ≤ Mx := (Real.sqrt_nonneg _).trans ((le_max_right _ _).trans (le_max_right _ _))
  have hsR : 1 ≤ Real.sqrt R := by
    rw [Real.one_le_sqrt]; exact_mod_cast hR
  have hCM : H * Real.sqrt R ≤ Mx := le_max_left _ _
  have hH2 : H ^ 2 ≤ Mx * T7 := by
    calc H ^ 2 = H * H := sq H
      _ ≤ H * T7 := mul_le_mul_of_nonneg_left hP' hH0
      _ ≤ (H * Real.sqrt R) * T7 :=
          mul_le_mul_of_nonneg_right (le_mul_of_one_le_right hH0 hsR) (by linarith)
      _ ≤ Mx * T7 := mul_le_mul_of_nonneg_right hCM (by linarith)
  nlinarith

end BlueMod
end

