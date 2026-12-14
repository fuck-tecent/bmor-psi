import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.MeasureTheory.Measure.OpenPos
import Mathlib.Topology.Algebra.InfiniteSum.Real
import Conjectures.Goldbach.BlueKloostermanModulationV2.Pack09
import Conjectures.Goldbach.BlueKloostermanModulationV2.Pack11
import Conjectures.Goldbach.BlueKloostermanModulationV2.Pack38
import Conjectures.Goldbach.BlueKloostermanModulationV2.Pack41
import Conjectures.Goldbach.BlueKloostermanModulationV2.Pack45

/-
Machine-merged proof bundle for task L-goldbach-blue-kloosterman-modulation-v2 (file 46 of 64).
Contains source files adapted from the repository github.com/Galuisss/erdos-287-lean at commit 5c8d4de04cfcc78f4fe458a526186930c3f3a6ef,
licensed under the Apache License, Version 2.0. Modified: merged into one file, comments removed,
unused declarations removed, proofs repaired for toolchain v4.36.0, module-system markers removed.
The licence text is the file LICENSE at the root of this repository.
-/

-- Source: Erdos287/KuznetsovRadial/SameSignScaledFourier.lean (github.com/Galuisss/erdos-287-lean) ; modified
section
namespace Erdos287.KuznetsovRadial

noncomputable section

open MeasureTheory Set Filter BesselTransform
open scoped Topology FourierTransform


set_option maxHeartbeats 800000 in
theorem fourier_even_eq_cosine {f : ℝ → ℂ} (hf : Integrable f) (hc : Continuous f)
    (he : ∀ u : ℝ, f (-u) = f u) (w : ℝ) :
    𝓕 f w = 2 * ∫ u : ℝ in Ici 0, Complex.cos ((2 * Real.pi * w * u : ℝ) : ℂ) * f u := by
  let F : ℝ → ℂ := fun u => Complex.exp (((-2 * Real.pi * w * u : ℝ) : ℂ) * Complex.I) * f u
  have hF : Integrable F := by
    have hFc : Continuous F := by dsimp [F]; fun_prop
    apply hf.norm.mono' hFc.aestronglyMeasurable
    exact Eventually.of_forall (fun u => by
      simp only [F, norm_mul, Complex.norm_exp, Complex.mul_re, Complex.ofReal_re,
        Complex.I_re, Complex.ofReal_im, Complex.I_im, mul_zero, zero_mul, sub_zero,
        Real.exp_zero, one_mul, le_refl])
  have hFT : 𝓕 f w = ∫ u : ℝ, F u := by
    rw [Real.fourier_eq']
    apply integral_congr_ae
    exact Eventually.of_forall (fun u => by
      simp only [F, RCLike.inner_apply, conj_trivial, smul_eq_mul]
      congr 1
      congr 1
      push_cast
      ring)
  rw [hFT, integral_eq_positive_pair hF]
  have hp (u : ℝ) : F u + F (-u) =
      2 * (Complex.cos ((2 * Real.pi * w * u : ℝ) : ℂ) * f u) := by
    dsimp only [F]
    rw [he]
    have hpos : (((-2 * Real.pi * w * u : ℝ) : ℂ) * Complex.I) =
        -((((2 * Real.pi * w * u : ℝ) : ℂ)) * Complex.I) := by push_cast; ring
    have hneg : (((-2 * Real.pi * w * (-u) : ℝ) : ℂ) * Complex.I) =
        ((((2 * Real.pi * w * u : ℝ) : ℂ)) * Complex.I) := by push_cast; ring
    rw [hpos, hneg]
    linear_combination f u * exp_pair_eq_two_cos (((2 * Real.pi * w * u : ℝ) : ℂ))
  simp_rw [hp]
  rw [integral_const_mul, integral_Ici_eq_integral_Ioi]

set_option maxHeartbeats 800000 in
def dilatedCosineSchwartz {Y : ℝ} (g : LogTest Y) (hY : 0 < Y) (a : ℝ) (ha : 0 < a) : SchwartzMap ℝ ℂ :=
  SchwartzMap.compCLMOfContinuousLinearEquiv ℂ (positiveScaleEquiv a ha) (physicalCosineSchwartz g hY)

set_option maxHeartbeats 800000 in
lemma dilatedCosineSchwartz_apply {Y : ℝ} (g : LogTest Y) (hY : 0 < Y) (a : ℝ) (ha : 0 < a) (q : ℝ) :
    dilatedCosineSchwartz g hY a ha q = physicalCosineSource g (a * q) := by
  change physicalCosineSchwartz g hY (positiveScaleEquiv a ha q) = _
  rw [positiveScaleEquiv_apply, physicalCosineSchwartz_apply]

set_option maxHeartbeats 800000 in
lemma dilatedCosineSchwartz_deriv {Y : ℝ} (g : LogTest Y) (hY : 0 < Y) (a : ℝ) (ha : 0 < a) :
    SchwartzMap.derivCLM ℂ ℂ (dilatedCosineSchwartz g hY a ha) =
      dilatedSchwartzDerivative (physicalCosineDerivativeSchwartz g hY) a ha := by
  ext q
  rw [SchwartzMap.derivCLM_apply]
  have he : (dilatedCosineSchwartz g hY a ha : ℝ → ℂ) = dilatedCosineSource g a :=
    funext (dilatedCosineSchwartz_apply g hY a ha)
  rw [he, (hasDerivAt_dilatedCosineSource g hY a q).deriv,
    dilatedSchwartzDerivative_apply, physicalCosineDerivativeSchwartz_apply, Complex.real_smul]

set_option maxHeartbeats 800000 in
theorem dilatedCosineSchwartz_heat_fourier {Y : ℝ} (g : LogTest Y) (hY : 0 < Y)
    {a : ℝ} (ha : 1 ≤ a) {w : ℝ} (hw : w ≠ 0) :
    𝓕 (schwartzCoshVector (dilatedCosineSchwartz g hY a (lt_of_lt_of_le zero_lt_one ha))) w =
      -sameSignTransform (dilatedPhysical g a) ((Real.pi * w : ℝ) : ℂ) := by
  let F := dilatedCosineSchwartz g hY a (lt_of_lt_of_le zero_lt_one ha)
  have he : ∀ u : ℝ, schwartzCoshVector F (-u) = schwartzCoshVector F u := by
    intro u
    simp only [schwartzCoshVector, Real.cosh_neg]
  rw [fourier_even_eq_cosine (integrable_schwartzCoshVector F) (continuous_schwartzCoshVector F) he]
  have ht : Real.pi * w ≠ 0 := mul_ne_zero Real.pi_ne_zero hw
  have hν : 2 * Complex.I * ((Real.pi * w : ℝ) : ℂ) ∈ BesselConnection.orderStrip := by
    norm_num [BesselConnection.orderStrip, Complex.mul_re]
  have hs : Complex.sin ((Real.pi : ℂ) * (2 * Complex.I * ((Real.pi * w : ℝ) : ℂ))) ≠ 0 := by
    rw [show 2 * Complex.I * ((Real.pi * w : ℝ) : ℂ) = ((2 * (Real.pi * w) : ℝ) : ℂ) * Complex.I by push_cast; ring]
    exact BesselConnection.sin_pi_imag_ne_zero (mul_ne_zero (by norm_num) ht)
  rw [sameSignTransform_dilated_eq_orderCosine g hY ha (Complex.ofReal_ne_zero.mpr ht) hν hs]
  simp only [neg_mul, neg_neg]
  refine congrArg (HMul.hMul _) ?_
  apply integral_congr_ae
  exact Eventually.of_forall (fun u => by
    dsimp only [schwartzCoshVector, F]
    rw [dilatedCosineSchwartz_apply,
      show (2 * Complex.I * ((Real.pi * w : ℝ) : ℂ)) * (u : ℂ) =
        (((2 * Real.pi * w * u : ℝ) : ℂ) * Complex.I) by push_cast; ring,
      Complex.cosh_mul_I])

end

end Erdos287.KuznetsovRadial
end

-- Source: Erdos287/KuznetsovRadial/SameSignScaledHeatFourier.lean (github.com/Galuisss/erdos-287-lean) ; modified
section
namespace Erdos287.KuznetsovRadial

noncomputable section

open MeasureTheory Set Filter BesselTransform
open scoped Topology FourierTransform


set_option maxHeartbeats 700000 in
theorem dilatedHeatDerivative_fourier {Y : ℝ} (g : LogTest Y) (hY : 0 < Y)
    {a : ℝ} (ha : 1 ≤ a) {w : ℝ} (hw : w ≠ 0) :
    𝓕 (schwartzHeatVector (dilatedSchwartzDerivative (physicalCosineDerivativeSchwartz g hY) a
      (lt_of_lt_of_le zero_lt_one ha))) w =
      -(2 * Real.pi * Complex.I * (w : ℂ)) *
        sameSignTransform (dilatedPhysical g a) ((Real.pi * w : ℝ) : ℂ) := by
  let F := dilatedCosineSchwartz g hY a (lt_of_lt_of_le zero_lt_one ha)
  have hh := Real.fourier_deriv (integrable_schwartzCoshVector F)
    (fun u => (hasDerivAt_schwartzCoshVector F u).differentiableAt)
    (by rw [deriv_schwartzCoshVector]; exact integrable_schwartzHeatVector _)
  rw [deriv_schwartzCoshVector] at hh
  change 𝓕 (schwartzHeatVector (SchwartzMap.derivCLM ℂ ℂ
    (dilatedCosineSchwartz g hY a (lt_of_lt_of_le zero_lt_one ha)))) = _ at hh
  rw [dilatedCosineSchwartz_deriv] at hh
  rw [congrFun hh w]
  change (2 * Real.pi * Complex.I * (w : ℂ)) • 𝓕 (schwartzCoshVector F) w = _
  rw [dilatedCosineSchwartz_heat_fourier g hY ha hw]
  simp only [smul_eq_mul, mul_neg, neg_mul]

set_option maxHeartbeats 700000 in
theorem dilatedSameSignTransform_fourier_ae {Y : ℝ} (g : LogTest Y) (hY : 0 < Y)
    {a : ℝ} (ha : 1 ≤ a) :
    (fun t : ℝ => sameSignTransform (dilatedPhysical g a) (t : ℂ)) =ᵐ[volume]
      fun t : ℝ => -𝓕 (schwartzCoshVector (dilatedCosineSchwartz g hY a
        (lt_of_lt_of_le zero_lt_one ha))) (t / Real.pi) := by
  filter_upwards [volume.ae_ne (0 : ℝ)] with t ht
  have hw : t / Real.pi ≠ 0 := div_ne_zero ht Real.pi_ne_zero
  have hh := dilatedCosineSchwartz_heat_fourier g hY ha hw
  rw [mul_div_cancel₀ _ Real.pi_ne_zero] at hh
  exact (neg_eq_iff_eq_neg.mpr hh).symm

end

end Erdos287.KuznetsovRadial
end

-- Source: Erdos287/KuznetsovRadial/SameSignSchwartzConvolution.lean (github.com/Galuisss/erdos-287-lean) ; modified
section
namespace Erdos287.KuznetsovRadial

noncomputable section

open MeasureTheory Set Filter
open scoped Topology FourierTransform ComplexConjugate


set_option maxHeartbeats 800000 in
lemma norm_schwartzHeatVector_uniform (F : SchwartzMap ℝ ℂ) (u : ℝ) :
    ‖schwartzHeatVector F u‖ ≤ 2 * (SchwartzMap.seminorm ℂ 2 0) F := by
  apply (norm_schwartzHeatVector_le F u).trans
  calc
    _ ≤ (2 * (SchwartzMap.seminorm ℂ 2 0) F) * 1 := mul_le_mul_of_nonneg_left
      (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (abs_nonneg u))) (by positivity)
    _ = _ := mul_one _

set_option maxHeartbeats 800000 in
def schwartzHeatConvolutionKernel (F G : SchwartzMap ℝ ℂ) (p : ℝ × ℝ) : ℂ :=
  (logTanhKernel (p.1 - p.2) : ℂ) * (schwartzHeatVector F p.1 * conj (schwartzHeatVector G p.2))

set_option maxHeartbeats 800000 in
lemma schwartzHeatConvolutionKernel_eq_swap (F G : SchwartzMap ℝ ℂ) (p : ℝ × ℝ) :
    schwartzHeatConvolutionKernel F G p =
      convolutionPairKernel (fun u : ℝ => (logTanhKernel u : ℂ))
        (schwartzHeatVector F) (schwartzHeatVector G) p.swap := by
  rcases p with ⟨u, v⟩
  dsimp only [schwartzHeatConvolutionKernel, convolutionPairKernel, Prod.swap_prod_mk]
  rw [show v - u = -(u - v) by ring, logTanhKernel_neg]
  ring

set_option maxHeartbeats 800000 in
theorem integrable_schwartzHeatConvolutionKernel (F G : SchwartzMap ℝ ℂ) :
    Integrable (schwartzHeatConvolutionKernel F G) (volume.prod volume) := by
  have hi := (integrable_convolutionPairKernel integrable_logTanhKernel.ofReal
    (integrable_schwartzHeatVector F) (continuous_schwartzHeatVector G).aestronglyMeasurable
    (norm_schwartzHeatVector_uniform G)).swap
  exact hi.congr (Eventually.of_forall (fun p => (schwartzHeatConvolutionKernel_eq_swap F G p).symm))

set_option maxHeartbeats 800000 in
lemma integrable_schwartzHeatConvolutionKernel_fiber (F G : SchwartzMap ℝ ℂ) (u : ℝ) :
    Integrable (fun v : ℝ => schwartzHeatConvolutionKernel F G (u, v)) := by
  have hk : Integrable (fun v : ℝ => (logTanhKernel (u - v) : ℂ)) :=
    (integrable_logTanhKernel.ofReal : Integrable (fun v : ℝ => (logTanhKernel v : ℂ))).comp_sub_left u
  have hc : AEStronglyMeasurable (fun v : ℝ => conj (schwartzHeatVector G v)) :=
    Complex.continuous_conj.comp_aestronglyMeasurable (continuous_schwartzHeatVector G).aestronglyMeasurable
  have hi := (hk.mul_bdd hc (Eventually.of_forall (fun v => by
    rw [Complex.norm_conj]
    exact norm_schwartzHeatVector_uniform G v))).const_mul (schwartzHeatVector F u)
  exact hi.congr (Eventually.of_forall (fun v => by dsimp only [schwartzHeatConvolutionKernel]; ring))

set_option maxHeartbeats 800000 in
lemma schwartzHeatConvolutionKernel_quadrants (F G : SchwartzMap ℝ ℂ) (u v : ℝ) :
    (schwartzHeatConvolutionKernel F G (u, v) + schwartzHeatConvolutionKernel F G (u, -v)) +
      (schwartzHeatConvolutionKernel F G (-u, v) + schwartzHeatConvolutionKernel F G (-u, -v)) =
        (-2 : ℂ) * schwartzHeatLogDifferenceKernel F G (u, v) := by
  simp only [schwartzHeatConvolutionKernel, schwartzHeatLogDifferenceKernel, schwartzHeatVector_neg,
    map_neg, sub_neg_eq_add]
  rw [show -u - v = -(u + v) by ring, show -u + v = -(u - v) by ring,
    logTanhKernel_neg, logTanhKernel_neg, Complex.ofReal_sub]
  ring

set_option maxHeartbeats 800000 in
theorem integral_schwartzHeatConvolutionKernel (F G : SchwartzMap ℝ ℂ) :
    (∫ p : ℝ × ℝ, schwartzHeatConvolutionKernel F G p ∂volume.prod volume) =
      (-2 : ℂ) * ∫ p : ℝ × ℝ, schwartzHeatLogDifferenceKernel F G p
        ∂(volume.restrict (Ioi (0 : ℝ))).prod (volume.restrict (Ioi (0 : ℝ))) := by
  rw [integral_eq_positive_quadrants (integrable_schwartzHeatConvolutionKernel F G)
    (integrable_schwartzHeatConvolutionKernel_fiber F G)]
  simp_rw [schwartzHeatConvolutionKernel_quadrants, integral_const_mul]
  rw [← integral_prod _ (integrable_schwartzHeatLogDifferenceKernel F G)]

set_option maxHeartbeats 800000 in
theorem schwartzAbelEnergy_eq_convolution (F G : SchwartzMap ℝ ℂ) :
    (∫ q : ℝ in Ioi 1, (q : ℂ) * ((∫ s : ℝ in Ioi q, schwartzAbelKernel F q s) *
      conj (∫ t : ℝ in Ioi q, schwartzAbelKernel G q t))) =
      -(1 / 4 : ℂ) * ∫ p : ℝ × ℝ, schwartzHeatConvolutionKernel F G p ∂volume.prod volume := by
  rw [schwartzAbelEnergy_eq_heatLogDifference, integral_schwartzHeatConvolutionKernel]
  ring

set_option maxHeartbeats 800000 in
theorem schwartzAbelEnergy_eq_fourierPair (F G : SchwartzMap ℝ ℂ) :
    (∫ q : ℝ in Ioi 1, (q : ℂ) * ((∫ s : ℝ in Ioi q, schwartzAbelKernel F q s) *
      conj (∫ t : ℝ in Ioi q, schwartzAbelKernel G q t))) =
      -(1 / 4 : ℂ) * ∫ w : ℝ,
        (𝓕 (schwartzHeatVector F) w * 𝓕 (fun u : ℝ => (logTanhKernel u : ℂ)) w) *
          conj (𝓕 (schwartzHeatVector G) w) := by
  rw [schwartzAbelEnergy_eq_convolution]
  congr 1
  calc
    _ = ∫ p : ℝ × ℝ, convolutionPairKernel (fun u : ℝ => (logTanhKernel u : ℂ))
        (schwartzHeatVector F) (schwartzHeatVector G) p.swap ∂volume.prod volume :=
      integral_congr_ae (Eventually.of_forall (schwartzHeatConvolutionKernel_eq_swap F G))
    _ = ∫ p : ℝ × ℝ, convolutionPairKernel (fun u : ℝ => (logTanhKernel u : ℂ))
        (schwartzHeatVector F) (schwartzHeatVector G) p ∂volume.prod volume := integral_prod_swap _
    _ = _ := convolutionPairKernel_fourier (k := fun u : ℝ => (logTanhKernel u : ℂ))
      integrable_logTanhKernel.ofReal (integrable_schwartzHeatVector F) (integrable_schwartzHeatVector G)
      (integrable_schwartzHeatVector_fourier G) (continuous_schwartzHeatVector G) (norm_schwartzHeatVector_uniform G)

end

end Erdos287.KuznetsovRadial
end

-- Source: Erdos287/KuznetsovRadial/SameSignScaledEnergy.lean (github.com/Galuisss/erdos-287-lean) ; modified
section
namespace Erdos287.KuznetsovRadial

noncomputable section

open MeasureTheory Set Filter BesselTransform
open scoped Topology FourierTransform ComplexConjugate


set_option maxHeartbeats 900000 in
def highDilatedHankelEnergy {Y Z : ℝ} (g : LogTest Y) (h : LogTest Z) (a : ℝ) : ℂ :=
  ∫ q : ℝ in Ioi 1, (q : ℂ) * (hankelSourceTransform g q * conj (dilatedHankelSource h a q))

set_option maxHeartbeats 900000 in
lemma schwartzHeatVector_physicalCosineDerivative {Y : ℝ} (g : LogTest Y) (hY : 0 < Y) :
    schwartzHeatVector (physicalCosineDerivativeSchwartz g hY) = cosineHeatDerivative g := by
  funext u
  rw [schwartzHeatVector, physicalCosineDerivativeSchwartz_apply]
  rfl

set_option maxHeartbeats 900000 in
theorem highDilatedHankelEnergy_eq_fourierPair {Y Z : ℝ} (g : LogTest Y) (h : LogTest Z)
    (hY : 0 < Y) (hZ : 0 < Z) {a : ℝ} (ha : 1 ≤ a) :
    highDilatedHankelEnergy g h a = -(1 / Real.pi ^ 2 : ℂ) * ∫ w : ℝ,
      (𝓕 (cosineHeatDerivative g) w * 𝓕 (fun u : ℝ => (logTanhKernel u : ℂ)) w) *
        conj (𝓕 (schwartzHeatVector (dilatedSchwartzDerivative (physicalCosineDerivativeSchwartz h hZ) a
          (lt_of_lt_of_le zero_lt_one ha))) w) := by
  let F := physicalCosineDerivativeSchwartz g hY
  let G := dilatedSchwartzDerivative (physicalCosineDerivativeSchwartz h hZ) a (lt_of_lt_of_le zero_lt_one ha)
  have hh : highDilatedHankelEnergy g h a = (4 / Real.pi ^ 2 : ℂ) * ∫ q : ℝ in Ioi 1,
      (q : ℂ) * ((∫ s : ℝ in Ioi q, schwartzAbelKernel F q s) *
        conj (∫ t : ℝ in Ioi q, schwartzAbelKernel G q t)) := by
    rw [← integral_const_mul]
    apply setIntegral_congr_fun measurableSet_Ioi
    intro q hq
    dsimp only [highDilatedHankelEnergy]
    rw [hankelSourceTransform_abelKernel g hY hq, dilatedHankelSource_abel_inverse h hZ ha hq,
      map_mul]
    have hc : conj (-(2 / Real.pi : ℂ)) = -(2 / Real.pi : ℂ) := by
      simp only [map_neg, map_div₀, map_ofNat, Complex.conj_ofReal]
    rw [hc]
    change _ = (4 / Real.pi ^ 2 : ℂ) * ((q : ℂ) *
      ((∫ s : ℝ in Ioi q, schwartzAbelKernel F q s) * conj (∫ t : ℝ in Ioi q, schwartzAbelKernel G q t)))
    ring
  rw [hh, schwartzAbelEnergy_eq_fourierPair]
  change _ = -(1 / Real.pi ^ 2 : ℂ) * ∫ w : ℝ,
    (𝓕 (cosineHeatDerivative g) w * 𝓕 (fun u : ℝ => (logTanhKernel u : ℂ)) w) * conj (𝓕 (schwartzHeatVector G) w)
  have he : schwartzHeatVector F = cosineHeatDerivative g := schwartzHeatVector_physicalCosineDerivative g hY
  rw [he]
  ring

set_option maxHeartbeats 900000 in
def sameSignDilatedFourierEnergyDensity {Y Z : ℝ} (g : LogTest Y) (h : LogTest Z) (a w : ℝ) : ℂ :=
  ((w ^ 2 : ℝ) : ℂ) * 𝓕 (fun u : ℝ => (logTanhKernel u : ℂ)) w *
    sameSignTransform g.physical ((Real.pi * w : ℝ) : ℂ) *
      conj (sameSignTransform (dilatedPhysical h a) ((Real.pi * w : ℝ) : ℂ))

set_option maxHeartbeats 900000 in
theorem highDilatedHankelEnergy_eq_fourierEnergy {Y Z : ℝ} (g : LogTest Y) (h : LogTest Z)
    (hY : 1 ≤ Y) (hZ : 0 < Z) {a : ℝ} (ha : 1 ≤ a) :
    highDilatedHankelEnergy g h a = (-4 : ℂ) * ∫ w : ℝ, sameSignDilatedFourierEnergyDensity g h a w := by
  rw [highDilatedHankelEnergy_eq_fourierPair g h (lt_of_lt_of_le zero_lt_one hY) hZ ha]
  have he : (fun w : ℝ =>
      (𝓕 (cosineHeatDerivative g) w * 𝓕 (fun u : ℝ => (logTanhKernel u : ℂ)) w) *
        conj (𝓕 (schwartzHeatVector (dilatedSchwartzDerivative (physicalCosineDerivativeSchwartz h hZ) a
          (lt_of_lt_of_le zero_lt_one ha))) w)) =ᵐ[volume]
      fun w : ℝ => (4 * Real.pi ^ 2 : ℂ) * sameSignDilatedFourierEnergyDensity g h a w := by
    filter_upwards [volume.ae_ne (0 : ℝ)] with w hw
    rw [cosineHeatDerivative_fourier g hY, dilatedHeatDerivative_fourier h hZ ha hw]
    simp only [sameSignDilatedFourierEnergyDensity, map_mul, map_neg, map_ofNat, Complex.conj_ofReal,
      Complex.conj_I, Complex.ofReal_pow]
    ring_nf
    rw [Complex.I_sq]
    ring
  rw [integral_congr_ae he, integral_const_mul]
  have hπ : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  field_simp
  <;> ring

set_option maxHeartbeats 900000 in
def sameSignDilatedEnergyDensity {Y Z : ℝ} (g : LogTest Y) (h : LogTest Z) (a t : ℝ) : ℂ :=
  ((t * Real.tanh (Real.pi * t) : ℝ) : ℂ) * sameSignTransform g.physical (t : ℂ) *
    conj (sameSignTransform (dilatedPhysical h a) (t : ℂ))

set_option maxHeartbeats 900000 in
lemma sameSignDilatedFourierEnergyDensity_scaled {Y Z : ℝ} (g : LogTest Y) (h : LogTest Z) (a w : ℝ) :
    sameSignDilatedFourierEnergyDensity g h a w =
      -(1 / (2 * Real.pi) : ℂ) * sameSignDilatedEnergyDensity g h a (Real.pi * w) := by
  by_cases hw : w = 0
  · subst w
    simp only [sameSignDilatedFourierEnergyDensity, sameSignDilatedEnergyDensity,
      zero_pow (by decide : 2 ≠ 0), Complex.ofReal_zero, zero_mul, mul_zero, Real.tanh_zero]
  · rw [sameSignDilatedFourierEnergyDensity, fourier_logTanhKernel hw, sameSignDilatedEnergyDensity,
      show Real.pi * (Real.pi * w) = Real.pi ^ 2 * w by ring]
    push_cast
    have hwC : (w : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hw
    have hπ : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
    field_simp
    <;> ring

set_option maxHeartbeats 900000 in
theorem highDilatedHankelEnergy_eq_sears_full {Y Z : ℝ} (g : LogTest Y) (h : LogTest Z)
    (hY : 1 ≤ Y) (hZ : 0 < Z) {a : ℝ} (ha : 1 ≤ a) :
    highDilatedHankelEnergy g h a = (2 / Real.pi ^ 2 : ℂ) *
      ∫ t : ℝ, sameSignDilatedEnergyDensity g h a t := by
  rw [highDilatedHankelEnergy_eq_fourierEnergy g h hY hZ ha]
  simp_rw [sameSignDilatedFourierEnergyDensity_scaled g h a]
  rw [integral_const_mul, Measure.integral_comp_mul_left,
    abs_of_pos (inv_pos.mpr Real.pi_pos), Complex.real_smul]
  push_cast
  have hπ : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  field_simp
  <;> ring

end

end Erdos287.KuznetsovRadial
end

-- Source: Erdos287/KuznetsovRadial/SameSignScaledSearsEnergy.lean (github.com/Galuisss/erdos-287-lean) ; modified
section
namespace Erdos287.KuznetsovRadial

noncomputable section

open MeasureTheory Set Filter BesselTransform
open scoped Topology FourierTransform ComplexConjugate


set_option maxHeartbeats 800000 in
lemma sameSignTransform_fun_neg (f : ℝ → ℂ) (t : ℂ) :
    sameSignTransform f (-t) = sameSignTransform f t := by
  simp only [sameSignTransform_eq_physicalKernel, sameSignKernel_neg]

set_option maxHeartbeats 800000 in
theorem integrable_sameSignDilatedEnergyDensity {Y Z : ℝ} (g : LogTest Y) (h : LogTest Z)
    (hY : 1 ≤ Y) (hZ : 0 < Z) {a : ℝ} (ha : 1 ≤ a) : Integrable (sameSignDilatedEnergyDensity g h a) := by
  let F := dilatedCosineSchwartz h hZ a (lt_of_lt_of_le zero_lt_one ha)
  let P := schwartzCoshVector F
  let B : ℝ := ∫ u : ℝ, ‖P u‖
  have he := dilatedSameSignTransform_fourier_ae h hZ ha
  have hc : Continuous (fun t : ℝ => -𝓕 P (t / Real.pi)) := by
    have hFT : Continuous (𝓕 P) :=
      VectorFourier.fourierIntegral_continuous Real.continuous_fourierChar (innerSL ℝ).continuous₂
        (integrable_schwartzCoshVector F)
    exact (hFT.comp (continuous_id.div_const Real.pi)).neg
  have hm : AEStronglyMeasurable (fun t : ℝ => sameSignTransform (dilatedPhysical h a) (t : ℂ)) :=
    hc.aestronglyMeasurable.congr he.symm
  have hb : ∀ᵐ t : ℝ, ‖sameSignTransform (dilatedPhysical h a) (t : ℂ)‖ ≤ B := by
    filter_upwards [he] with t ht
    rw [ht, norm_neg]
    exact Real.norm_fourier_le_integral_norm P _
  have hTc : Continuous (fun t : ℝ => (Real.tanh (Real.pi * t) : ℂ)) := by
    apply Complex.continuous_ofReal.comp
    simp only [Real.tanh_eq_sinh_div_cosh]
    exact (Real.continuous_sinh.comp (continuous_const.mul continuous_id)).div
      (Real.continuous_cosh.comp (continuous_const.mul continuous_id)) (fun t => (Real.cosh_pos _).ne')
  have hfactor : AEStronglyMeasurable (fun t : ℝ => (Real.tanh (Real.pi * t) : ℂ) *
      conj (sameSignTransform (dilatedPhysical h a) (t : ℂ))) :=
    hTc.aestronglyMeasurable.mul (Complex.continuous_conj.comp_aestronglyMeasurable hm)
  have hfactorB : ∀ᵐ t : ℝ, ‖(Real.tanh (Real.pi * t) : ℂ) *
      conj (sameSignTransform (dilatedPhysical h a) (t : ℂ))‖ ≤ B := by
    filter_upwards [hb] with t ht
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, Complex.norm_conj]
    exact (mul_le_of_le_one_left (norm_nonneg _) (abs_tanh_le_one _)).trans ht
  have hi := (integrable_mul_sameSignTransform_real g hY).mul_bdd hfactor hfactorB
  exact hi.congr (Eventually.of_forall (fun t => by
    dsimp only [sameSignDilatedEnergyDensity]
    push_cast
    ring))

set_option maxHeartbeats 800000 in
lemma sameSignDilatedEnergyDensity_neg {Y Z : ℝ} (g : LogTest Y) (h : LogTest Z) (a t : ℝ) :
    sameSignDilatedEnergyDensity g h a (-t) = sameSignDilatedEnergyDensity g h a t := by
  simp only [sameSignDilatedEnergyDensity, Complex.ofReal_neg, sameSignTransform_fun_neg,
    mul_neg, Real.tanh_neg]
  push_cast
  ring

set_option maxHeartbeats 800000 in
theorem highDilatedHankelEnergy_eq_sears_positive {Y Z : ℝ} (g : LogTest Y) (h : LogTest Z)
    (hY : 1 ≤ Y) (hZ : 0 < Z) {a : ℝ} (ha : 1 ≤ a) :
    highDilatedHankelEnergy g h a = (4 / Real.pi ^ 2 : ℂ) *
      ∫ t : ℝ in Ioi 0, sameSignDilatedEnergyDensity g h a t := by
  rw [highDilatedHankelEnergy_eq_sears_full g h hY hZ ha,
    integral_eq_positive_pair (integrable_sameSignDilatedEnergyDensity g h hY hZ ha)]
  simp_rw [sameSignDilatedEnergyDensity_neg, ← two_mul]
  rw [integral_const_mul]
  ring

end

end Erdos287.KuznetsovRadial
end

-- Source: Erdos287/KuznetsovRadial/SameSignScaledPairing.lean (github.com/Galuisss/erdos-287-lean) ; modified
section
namespace Erdos287.KuznetsovRadial

noncomputable section

open MeasureTheory Set Filter BesselTransform
open scoped Topology ComplexConjugate


set_option maxHeartbeats 900000 in
def lowDilatedPairKernel {Y Z : ℝ} (g : LogTest Y) (h : LogTest Z) (a : ℝ) (p : ℝ × ℝ) : ℂ :=
  ((p.1 : ℂ) * hankelSourceTransform g p.1) *
    nAtiveJNat 0 ((p.2 * p.1 : ℝ) : ℂ) * conj (dilatedPhysical h a p.2)

set_option maxHeartbeats 900000 in
theorem integrable_lowDilatedPairKernel {Y Z : ℝ} (g : LogTest Y) (h : LogTest Z)
    (hY : 0 < Y) (hZ : 0 < Z) {a : ℝ} (ha : 0 < a) :
    Integrable (lowDilatedPairKernel g h a)
      ((volume.restrict (Ioc (0 : ℝ) 1)).prod (volume.restrict (Ioi (0 : ℝ)))) := by
  have hR := (integrable_hankelSourceTransform_weight g hY).mono_set
    (show Ioc (0 : ℝ) 1 ⊆ Ioi 0 from fun r hr => hr.1)
  have hX := (integrable_dilatedPhysical h hZ ha).integrableOn (s := Ioi 0)
  have hc : Continuous (lowDilatedPairKernel g h a) := by
    unfold lowDilatedPairKernel
    have hgc := continuous_hankelSourceTransform g hY
    have hhc := continuous_dilatedPhysical h hZ a
    exact (((Complex.continuous_ofReal.comp continuous_fst).mul (hgc.comp continuous_fst)).mul ((continuous_nAtiveJNat 0).comp (Complex.continuous_ofReal.comp (continuous_snd.mul continuous_fst)))).mul (Complex.continuous_conj.comp (hhc.comp continuous_snd))
  apply (hR.norm.mul_prod hX.norm).mono' hc.aestronglyMeasurable
  exact Eventually.of_forall (fun p => by
    rw [lowDilatedPairKernel, norm_mul, norm_mul, Complex.norm_conj]
    exact mul_le_mul_of_nonneg_right
      (mul_le_of_le_one_right (norm_nonneg _) (norm_nAtiveJNat_zero_real_le_one (p.2 * p.1))) (norm_nonneg _))

set_option maxHeartbeats 900000 in
lemma integral_lowDilatedPairKernel_right {Y Z : ℝ} (g : LogTest Y) (h : LogTest Z)
    {a : ℝ} (ha : 0 < a) (r : ℝ) :
    (∫ x : ℝ in Ioi 0, lowDilatedPairKernel g h a (r, x)) = dilatedHankelEnergyIntegrand g h a r := by
  have hh : (∫ x : ℝ in Ioi 0, nAtiveJNat 0 ((x * r : ℝ) : ℂ) * conj (dilatedPhysical h a x)) =
      conj (dilatedHankelSource h a r) := by
    rw [dilatedHankelSource_eq_integral h ha, ← integral_conj]
    apply integral_congr_ae
    exact Eventually.of_forall (fun x => by
      dsimp only
      rw [map_mul, conj_nAtiveJNat_zero_real]
      congr 2
      ring)
  change (∫ x : ℝ in Ioi 0, ((r : ℂ) * hankelSourceTransform g r) *
    nAtiveJNat 0 ((x * r : ℝ) : ℂ) * conj (dilatedPhysical h a x)) = _
  simp_rw [mul_assoc, integral_const_mul]
  rw [hh]
  rfl

set_option maxHeartbeats 900000 in
lemma integral_lowDilatedPairKernel_left {Y Z : ℝ} (g : LogTest Y) (h : LogTest Z)
    (a : ℝ) {x : ℝ} (hx : 0 < x) :
    (∫ r : ℝ in Ioc 0 1, lowDilatedPairKernel g h a (r, x)) =
      neumannProjection g x * conj (dilatedPhysical h a x) / (x : ℂ) := by
  have hh := neumannProjection_eq_lowHankelIntegral g hx
  rw [intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1)] at hh
  rw [hh]
  change (∫ r : ℝ in Ioc 0 1, ((r : ℂ) * hankelSourceTransform g r) *
    nAtiveJNat 0 ((x * r : ℝ) : ℂ) * conj (dilatedPhysical h a x)) = _
  have hxC : (x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hx.ne'
  calc
    _ = (∫ r : ℝ in Ioc 0 1, nAtiveJNat 0 ((x * r : ℝ) : ℂ) *
        ((r : ℂ) * hankelSourceTransform g r)) * conj (dilatedPhysical h a x) := by
      rw [integral_mul_const]
      congr 1
      apply integral_congr_ae
      exact Eventually.of_forall (fun r => by dsimp only; ring)
    _ = _ := by field_simp

set_option maxHeartbeats 900000 in
theorem neumannProjection_dilated_pairing_eq_lowHankel {Y Z : ℝ} (g : LogTest Y) (h : LogTest Z)
    (hY : 0 < Y) (hZ : 0 < Z) {a : ℝ} (ha : 0 < a) :
    (∫ x : ℝ in Ioi 0, neumannProjection g x * conj (dilatedPhysical h a x) / (x : ℂ)) =
      ∫ r : ℝ in Ioc 0 1, dilatedHankelEnergyIntegrand g h a r := by
  have hh := integral_integral_swap (f := fun r x : ℝ => lowDilatedPairKernel g h a (r, x))
    (integrable_lowDilatedPairKernel g h hY hZ ha)
  simp_rw [integral_lowDilatedPairKernel_right g h ha] at hh
  rw [hh]
  apply setIntegral_congr_fun measurableSet_Ioi
  intro x hx
  dsimp only
  exact (integral_lowDilatedPairKernel_left g h a hx).symm

set_option maxHeartbeats 900000 in
theorem physical_dilated_pairing_eq_neumann_add_sears {Y Z : ℝ} (g : LogTest Y) (h : LogTest Z)
    (hY : 1 ≤ Y) (hZ : 0 < Z) {a : ℝ} (ha : 1 ≤ a) :
    (∫ x : ℝ in Ioi 0, g.physical x * conj (dilatedPhysical h a x) / (x : ℂ)) =
      (∫ x : ℝ in Ioi 0, neumannProjection g x * conj (dilatedPhysical h a x) / (x : ℂ)) +
        (4 / Real.pi ^ 2 : ℂ) * ∫ t : ℝ in Ioi 0, sameSignDilatedEnergyDensity g h a t := by
  have hYp : 0 < Y := lt_of_lt_of_le zero_lt_one hY
  have ha0 : 0 < a := lt_of_lt_of_le zero_lt_one ha
  rw [hankelSourceTransform_dilated_parseval g h hYp hZ ha0,
    neumannProjection_dilated_pairing_eq_lowHankel g h hYp hZ ha0,
    ← highDilatedHankelEnergy_eq_sears_positive g h hY hZ ha]
  have hh := intervalIntegral.integral_Ioi_sub_Ioi
    (integrable_dilatedHankelEnergyIntegrand g h hYp hZ ha0).integrableOn (by norm_num : (0 : ℝ) ≤ 1)
  rw [intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1)] at hh
  change (∫ x : ℝ in Ioi 0, dilatedHankelEnergyIntegrand g h a x) - highDilatedHankelEnergy g h a =
    ∫ x : ℝ in Ioc 0 1, dilatedHankelEnergyIntegrand g h a x at hh
  linear_combination hh

end

end Erdos287.KuznetsovRadial
end

-- Source: Erdos287/KuznetsovRadial/SameSignLocalTests.lean (github.com/Galuisss/erdos-287-lean) ; modified
section
namespace Erdos287.KuznetsovRadial

noncomputable section

open MeasureTheory Set Filter BesselTransform
open scoped Topology ContDiff


set_option maxHeartbeats 700000 in
def localTestDilation (c : ℝ) : ℝ := 1 + 100 * Real.exp (c + 1)
set_option maxHeartbeats 700000 in
def localTestScale (c : ℝ) : ℝ := localTestDilation c * Real.exp (-c)

set_option maxHeartbeats 700000 in
lemma localTestDilation_one_le (c : ℝ) : 1 ≤ localTestDilation c := by
  unfold localTestDilation
  linarith [Real.exp_pos (c + 1)]

set_option maxHeartbeats 700000 in
lemma localTestDilation_pos (c : ℝ) : 0 < localTestDilation c :=
  lt_of_lt_of_le zero_lt_one (localTestDilation_one_le c)

set_option maxHeartbeats 700000 in
lemma localTestScale_pos (c : ℝ) : 0 < localTestScale c :=
  mul_pos (localTestDilation_pos c) (Real.exp_pos _)

set_option maxHeartbeats 700000 in
def localLogTest (c : ℝ) (φ : ℝ → ℝ) (hφ : ContDiff ℝ ∞ φ)
    (hs : Function.support φ ⊆ Ioo (c - 1) (c + 1)) : LogTest (localTestScale c) where
  profile u := (φ (u + Real.log (localTestDilation c)) : ℂ)
  smooth := Complex.ofRealCLM.contDiff.comp (hφ.comp (contDiff_id.add contDiff_const))
  compact := by
    apply HasCompactSupport.intro (K := Icc (c - 1 - Real.log (localTestDilation c))
      (c + 1 - Real.log (localTestDilation c))) isCompact_Icc
    intro u hu
    have hz : φ (u + Real.log (localTestDilation c)) = 0 := by
      by_contra hn
      have hh := hs hn
      exact hu ⟨by linarith [hh.1], by linarith [hh.2]⟩
    simp only [hz, Complex.ofReal_zero]
  window u hu := by
    have hn : φ (u + Real.log (localTestDilation c)) ≠ 0 := by
      intro hz
      exact hu (by simp only [hz, Complex.ofReal_zero])
    have hh := hs hn
    have ha := localTestDilation_pos c
    have he : localTestScale c * Real.exp u =
        Real.exp (u + Real.log (localTestDilation c) - c) := by
      rw [localTestScale, Real.exp_sub, Real.exp_add, Real.exp_log ha, Real.exp_neg]
      ring
    refine ⟨?_, ?_, ?_⟩
    · rw [he]
      exact Real.exp_le_exp.mpr (by linarith [hh.1])
    · rw [he]
      exact Real.exp_le_exp.mpr (by linarith [hh.2])
    · have hex : Real.exp u * localTestDilation c < Real.exp (c + 1) := by
        have h := Real.exp_lt_exp.mpr hh.2
        rwa [Real.exp_add, Real.exp_log ha] at h
      have hb : 100 * Real.exp (c + 1) ≤ localTestDilation c := by
        unfold localTestDilation
        linarith
      apply (mul_le_mul_iff_right₀ ha).mp
      nlinarith

set_option maxHeartbeats 700000 in
theorem localLogTest_dilatedPhysical (c : ℝ) (φ : ℝ → ℝ) (hφ : ContDiff ℝ ∞ φ)
    (hs : Function.support φ ⊆ Ioo (c - 1) (c + 1)) {x : ℝ} (hx : 0 < x) :
    dilatedPhysical (localLogTest c φ hφ hs) (localTestDilation c) x = (φ (Real.log x) : ℂ) := by
  have ha := localTestDilation_pos c
  simp only [dilatedPhysical, LogTest.physical, ite_eq_left (div_pos hx ha), localLogTest]
  rw [Real.log_div hx.ne' ha.ne', sub_add_cancel]

set_option maxHeartbeats 700000 in
theorem localLogTest_dilatedPhysical_exp (c : ℝ) (φ : ℝ → ℝ) (hφ : ContDiff ℝ ∞ φ)
    (hs : Function.support φ ⊆ Ioo (c - 1) (c + 1)) (u : ℝ) :
    dilatedPhysical (localLogTest c φ hφ hs) (localTestDilation c) (Real.exp u) = (φ u : ℂ) := by
  rw [localLogTest_dilatedPhysical c φ hφ hs (Real.exp_pos u), Real.log_exp]

end

end Erdos287.KuznetsovRadial
end

-- Source: Erdos287/KuznetsovRadial/SameSignSeparation.lean (github.com/Galuisss/erdos-287-lean) ; modified
section
namespace Erdos287.KuznetsovRadial

noncomputable section

open MeasureTheory Set Filter BesselTransform
open scoped Topology ContDiff ComplexConjugate


set_option maxHeartbeats 700000 in
theorem continuous_eq_zero_of_dilatedLogTests {f : ℝ → ℂ} (hf : Continuous f)
    (hpair : ∀ {Z : ℝ} (h : LogTest Z), 0 < Z → ∀ a : ℝ, 1 ≤ a →
      (∫ u : ℝ, f u * conj (dilatedPhysical h a (Real.exp u))) = 0) :
    ∀ c : ℝ, f c = 0 := by
  intro c
  have hzero : ∀ᵐ u : ℝ, u ∈ Ioo (c - 1) (c + 1) → f u = 0 := by
    apply isOpen_Ioo.ae_eq_zero_of_integral_contDiff_smul_eq_zero
      (hf.locallyIntegrable.locallyIntegrableOn (Ioo (c - 1) (c + 1)))
    intro φ hφ hcφ hsφ
    have hs : Function.support φ ⊆ Ioo (c - 1) (c + 1) :=
      (subset_tsupport φ).trans hsφ
    have hh := hpair (localLogTest c φ hφ hs) (localTestScale_pos c)
      (localTestDilation c) (localTestDilation_one_le c)
    calc
      _ = ∫ u : ℝ, f u * conj (dilatedPhysical (localLogTest c φ hφ hs)
          (localTestDilation c) (Real.exp u)) := by
        apply integral_congr_ae
        exact Eventually.of_forall (fun u => by
          dsimp only
          rw [localLogTest_dilatedPhysical_exp, Complex.conj_ofReal, Complex.real_smul]
          ring)
      _ = 0 := hh
  have hre : f =ᵐ[volume.restrict (Ioo (c - 1) (c + 1))] (0 : ℝ → ℂ) :=
    (ae_restrict_iff' measurableSet_Ioo).mpr hzero
  exact Measure.eqOn_open_of_ae_eq hre isOpen_Ioo hf.continuousOn continuousOn_const ⟨by linarith, by linarith⟩

end

end Erdos287.KuznetsovRadial
end

-- Source: Erdos287/KuznetsovRadial/SameSignInverseKernel.lean (github.com/Galuisss/erdos-287-lean) ; modified
section
namespace Erdos287.KuznetsovRadial

noncomputable section

open MeasureTheory Set Filter BesselTransform
open scoped Topology FourierTransform


set_option maxHeartbeats 700000 in
def sameSignRegularLogKernel (t u : ℝ) : ℂ :=
  (Real.pi : ℂ) / Complex.sinh ((Real.pi : ℂ) * (t : ℂ)) *
    ((Complex.besselJ (2 * Complex.I * (t : ℂ)) (Real.exp u) -
      Complex.besselJ (-2 * Complex.I * (t : ℂ)) (Real.exp u)) / (2 * Complex.I))

set_option maxHeartbeats 700000 in
lemma sameSignRegularLogKernel_eq {t : ℝ} (ht : t ≠ 0) (u : ℝ) :
    sameSignRegularLogKernel t u = sameSignKernel (t : ℂ) (Real.exp u) := by
  rw [sameSignKernel, ite_eq_right (Complex.ofReal_ne_zero.mpr ht)]
  rfl

set_option maxHeartbeats 700000 in
lemma sameSignRegularLogKernel_zero (u : ℝ) : sameSignRegularLogKernel 0 u = 0 := by
  simp only [sameSignRegularLogKernel, Complex.ofReal_zero, mul_zero, Complex.sinh_zero, div_zero, zero_mul]

set_option maxHeartbeats 700000 in
lemma continuous_sameSignRegularLogKernel (t : ℝ) : Continuous (sameSignRegularLogKernel t) := by
  unfold sameSignRegularLogKernel
  exact continuous_const.mul (((continuous_besselJ_exp (2 * Complex.I * (t : ℂ))).sub
    (continuous_besselJ_exp (-2 * Complex.I * (t : ℂ)))).div_const _)

set_option maxHeartbeats 700000 in
lemma measurable_sameSignRegularLogKernel (u : ℝ) : Measurable (fun t : ℝ => sameSignRegularLogKernel t u) := by
  have hJ : Continuous (fun z : ℂ => Complex.besselJ z (Real.exp u)) :=
    (differentiable_nAtiveJ_order_pos (Real.exp_pos u)).continuous
  have hp : Continuous (fun t : ℝ => Complex.besselJ (2 * Complex.I * (t : ℂ)) (Real.exp u)) := hJ.comp (by fun_prop)
  have hm : Continuous (fun t : ℝ => Complex.besselJ (-2 * Complex.I * (t : ℂ)) (Real.exp u)) := hJ.comp (by fun_prop)
  have hden : Continuous (fun t : ℝ => Complex.sinh ((Real.pi : ℂ) * (t : ℂ))) := by fun_prop
  unfold sameSignRegularLogKernel
  exact (measurable_const.div hden.measurable).mul
    ((hp.sub hm).measurable.div measurable_const)

set_option maxHeartbeats 700000 in
lemma measurable_sameSignRegularLogKernel_joint :
    Measurable (fun p : ℝ × ℝ => sameSignRegularLogKernel p.1 p.2) := by
  have hh : Measurable (Function.uncurry (fun u t : ℝ => sameSignRegularLogKernel t u)) :=
    measurable_uncurry_of_continuous_of_measurable
    (u := fun u t : ℝ => sameSignRegularLogKernel t u)
    continuous_sameSignRegularLogKernel measurable_sameSignRegularLogKernel
  have he : (fun p : ℝ × ℝ => sameSignRegularLogKernel p.1 p.2) =
      Function.uncurry (fun u t : ℝ => sameSignRegularLogKernel t u) ∘ Prod.swap := rfl
  rw [he]
  exact hh.comp (measurable_swap : Measurable (Prod.swap : ℝ × ℝ → ℝ × ℝ))

set_option maxHeartbeats 700000 in
theorem norm_sameSignRegularLogKernel_slab {A B u : ℝ} (hu : u ∈ Icc A B) (t : ℝ) :
    ‖sameSignRegularLogKernel t u‖ ≤ sameSignKernelSlabBudget (Real.exp A) (Real.exp B) := by
  by_cases ht : t = 0
  · rw [ht, sameSignRegularLogKernel_zero, norm_zero]
    exact sameSignKernelSlabBudget_nonneg _ _
  · rw [sameSignRegularLogKernel_eq ht]
    exact norm_sameSignKernel_slab (Real.exp_pos A)
      ⟨Real.exp_le_exp.mpr hu.1, Real.exp_le_exp.mpr hu.2⟩ t

set_option maxHeartbeats 700000 in
def sameSignSearsWeight {Y : ℝ} (g : LogTest Y) (t : ℝ) : ℂ :=
  ((t * Real.tanh (Real.pi * t) : ℝ) : ℂ) * sameSignTransform g.physical (t : ℂ)

set_option maxHeartbeats 700000 in
lemma continuous_sameSignSearsWeight {Y : ℝ} (g : LogTest Y) (hY : 1 ≤ Y) :
    Continuous (sameSignSearsWeight g) := by
  have hT : Continuous (fun t : ℝ => Real.tanh (Real.pi * t)) := by
    simp only [Real.tanh_eq_sinh_div_cosh]
    exact (Real.continuous_sinh.comp (continuous_const.mul continuous_id)).div
      (Real.continuous_cosh.comp (continuous_const.mul continuous_id)) (fun t => (Real.cosh_pos _).ne')
  exact (Complex.continuous_ofReal.comp (continuous_id.mul hT)).mul (continuous_sameSignTransform_real g hY)

set_option maxHeartbeats 700000 in
theorem integrable_sameSignSearsWeight {Y : ℝ} (g : LogTest Y) (hY : 1 ≤ Y) :
    Integrable (sameSignSearsWeight g) := by
  have hT : Continuous (fun t : ℝ => (Real.tanh (Real.pi * t) : ℂ)) := by
    apply Complex.continuous_ofReal.comp
    simp only [Real.tanh_eq_sinh_div_cosh]
    exact (Real.continuous_sinh.comp (continuous_const.mul continuous_id)).div
      (Real.continuous_cosh.comp (continuous_const.mul continuous_id)) (fun t => (Real.cosh_pos _).ne')
  have hi := (integrable_mul_sameSignTransform_real g hY).mul_bdd hT.aestronglyMeasurable
    (Eventually.of_forall (fun t => by simpa only [Complex.norm_real, Real.norm_eq_abs] using abs_tanh_le_one (Real.pi * t)))
  exact hi.congr (Eventually.of_forall (fun t => by dsimp only [sameSignSearsWeight]; push_cast; ring))

set_option maxHeartbeats 700000 in
def sameSignSearsInverseLog {Y : ℝ} (g : LogTest Y) (u : ℝ) : ℂ :=
  (4 / Real.pi ^ 2 : ℂ) * ∫ t : ℝ in Ioi 0, sameSignSearsWeight g t * sameSignRegularLogKernel t u

end

end Erdos287.KuznetsovRadial
end

-- Source: Erdos287/KuznetsovRadial/SameSignInverseRegularity.lean (github.com/Galuisss/erdos-287-lean) ; modified
section
namespace Erdos287.KuznetsovRadial

noncomputable section

open MeasureTheory Set Filter BesselTransform
open scoped Topology


set_option maxHeartbeats 700000 in
theorem integrable_sameSignInverseIntegrand {Y : ℝ} (g : LogTest Y) (hY : 1 ≤ Y) (u : ℝ) :
    IntegrableOn (fun t : ℝ => sameSignSearsWeight g t * sameSignRegularLogKernel t u) (Ioi 0) := by
  have hm : AEStronglyMeasurable (fun t : ℝ => sameSignSearsWeight g t * sameSignRegularLogKernel t u)
      (volume.restrict (Ioi 0)) :=
    (continuous_sameSignSearsWeight g hY).aestronglyMeasurable.mul
      (measurable_sameSignRegularLogKernel u).aestronglyMeasurable
  apply ((integrable_sameSignSearsWeight g hY).norm.integrableOn.const_mul
    (sameSignKernelSlabBudget (Real.exp u) (Real.exp u))).mono' hm
  exact Eventually.of_forall (fun t => by
    rw [norm_mul]
    exact (mul_le_mul_of_nonneg_left (norm_sameSignRegularLogKernel_slab (A := u) (B := u) ⟨le_rfl, le_rfl⟩ t)
      (norm_nonneg _)).trans_eq (mul_comm _ _))

set_option maxHeartbeats 700000 in
theorem continuous_sameSignSearsInverseLog {Y : ℝ} (g : LogTest Y) (hY : 1 ≤ Y) :
    Continuous (sameSignSearsInverseLog g) := by
  apply continuous_const.mul
  apply continuous_iff_continuousAt.mpr
  intro u
  let B := sameSignKernelSlabBudget (Real.exp (u - 1)) (Real.exp (u + 1))
  apply continuousAt_of_dominated (bound := fun t : ℝ => B * ‖sameSignSearsWeight g t‖)
  · exact Eventually.of_forall (fun v => (integrable_sameSignInverseIntegrand g hY v).aestronglyMeasurable)
  · filter_upwards [show ∀ᶠ v : ℝ in 𝓝 u, v ∈ Icc (u - 1) (u + 1) from
      Icc_mem_nhds (by linarith) (by linarith)] with v hv
    exact Eventually.of_forall (fun t => by
      rw [norm_mul]
      exact (mul_le_mul_of_nonneg_left (norm_sameSignRegularLogKernel_slab hv t) (norm_nonneg _)).trans_eq (mul_comm _ _))
  · exact (integrable_sameSignSearsWeight g hY).norm.integrableOn.const_mul B
  · exact Eventually.of_forall (fun t =>
      (continuous_const.mul (continuous_sameSignRegularLogKernel t)).continuousAt)

set_option maxHeartbeats 700000 in
def sameSignInversePairKernel {Y : ℝ} (g : LogTest Y) (φ : ℝ → ℂ) (p : ℝ × ℝ) : ℂ :=
  (sameSignSearsWeight g p.1 * sameSignRegularLogKernel p.1 p.2) * φ p.2

set_option maxHeartbeats 700000 in
theorem integrable_sameSignInversePairKernel {Y : ℝ} (g : LogTest Y) (hY : 1 ≤ Y)
    {φ : ℝ → ℂ} (hφ : Continuous φ) (hcφ : HasCompactSupport φ) :
    Integrable (sameSignInversePairKernel g φ) ((volume.restrict (Ioi (0 : ℝ))).prod volume) := by
  obtain ⟨R, hR⟩ := hcφ.exists_bound_of_continuousOn continuous_id.continuousOn
  let B := sameSignKernelSlabBudget (Real.exp (-R)) (Real.exp R)
  have hm : Measurable (sameSignInversePairKernel g φ) :=
    (((continuous_sameSignSearsWeight g hY).measurable.comp measurable_fst).mul
      measurable_sameSignRegularLogKernel_joint).mul (hφ.measurable.comp measurable_snd)
  apply (((integrable_sameSignSearsWeight g hY).norm.integrableOn).mul_prod
    ((hφ.integrable_of_hasCompactSupport hcφ).norm.const_mul B)).mono' hm.aestronglyMeasurable
  exact Eventually.of_forall (fun p => by
    by_cases hp : φ p.2 = 0
    · simp only [sameSignInversePairKernel, hp, mul_zero, norm_zero, le_refl]
    · have hbound : |p.2| ≤ R := by
        simpa only [id_eq, Real.norm_eq_abs] using hR p.2 (subset_tsupport φ hp)
      have hh := norm_sameSignRegularLogKernel_slab (A := -R) (B := R) (abs_le.mp hbound) p.1
      rw [sameSignInversePairKernel, norm_mul, norm_mul]
      exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hh (norm_nonneg _)) (norm_nonneg _)).trans_eq (by ring))

set_option maxHeartbeats 700000 in
theorem sameSignSearsInverseLog_pairing {Y : ℝ} (g : LogTest Y) (hY : 1 ≤ Y)
    {φ : ℝ → ℂ} (hφ : Continuous φ) (hcφ : HasCompactSupport φ) :
    (∫ u : ℝ, sameSignSearsInverseLog g u * φ u) = (4 / Real.pi ^ 2 : ℂ) *
      ∫ t : ℝ in Ioi 0, sameSignSearsWeight g t * (∫ u : ℝ, sameSignRegularLogKernel t u * φ u) := by
  have hh := integral_integral_swap (f := fun t u : ℝ => sameSignInversePairKernel g φ (t, u))
    (integrable_sameSignInversePairKernel g hY hφ hcφ)
  simp only [sameSignInversePairKernel] at hh
  simp_rw [mul_assoc, integral_const_mul] at hh
  simp_rw [sameSignSearsInverseLog, mul_assoc, ← integral_mul_const, integral_const_mul]
  rw [hh]
  simp only [mul_assoc]

end

end Erdos287.KuznetsovRadial
end

-- Source: Erdos287/KuznetsovRadial/SameSignInversePairing.lean (github.com/Galuisss/erdos-287-lean) ; modified
section
namespace Erdos287.KuznetsovRadial

noncomputable section

open MeasureTheory Set Filter BesselTransform
open scoped Topology ComplexConjugate


set_option maxHeartbeats 700000 in
lemma dilatedPhysical_exp {Z : ℝ} (h : LogTest Z) {a : ℝ} (ha : 0 < a) (u : ℝ) :
    dilatedPhysical h a (Real.exp u) = h.profile (u - Real.log a) := by
  simp only [dilatedPhysical, LogTest.physical, ite_eq_left (div_pos (Real.exp_pos u) ha)]
  rw [Real.log_div (Real.exp_pos u).ne' ha.ne', Real.log_exp]

set_option maxHeartbeats 700000 in
def dilatedLogDual {Z : ℝ} (h : LogTest Z) (a u : ℝ) : ℂ := conj (h.profile (u - Real.log a))

set_option maxHeartbeats 700000 in
lemma continuous_dilatedLogDual {Z : ℝ} (h : LogTest Z) (a : ℝ) : Continuous (dilatedLogDual h a) :=
  Complex.continuous_conj.comp (h.smooth.continuous.comp (continuous_id.sub continuous_const))

set_option maxHeartbeats 700000 in
lemma compact_dilatedLogDual {Z : ℝ} (h : LogTest Z) (a : ℝ) : HasCompactSupport (dilatedLogDual h a) := by
  have hh : HasCompactSupport (fun u : ℝ => h.profile (u - Real.log a)) := by
    have hc := h.compact.comp_homeomorph (Homeomorph.addRight (-Real.log a))
    change HasCompactSupport (fun u : ℝ => h.profile (u + -Real.log a)) at hc
    simpa only [sub_eq_add_neg] using hc
  exact hh.comp_left (map_zero _)

set_option maxHeartbeats 700000 in
lemma sameSignTransform_eq_fullLogKernel (f : ℝ → ℂ) (t : ℂ) :
    sameSignTransform f t = ∫ u : ℝ, sameSignKernel t (Real.exp u) * f (Real.exp u) := by
  rw [sameSignTransform_eq_physicalKernel, ← integral_comp_exp]
  apply integral_congr_ae
  exact Eventually.of_forall (fun u => by
    dsimp only
    rw [Complex.real_smul]
    have hu : ((Real.exp u : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (Real.exp_pos u).ne'
    field_simp)

set_option maxHeartbeats 700000 in
lemma sameSignRegularLogKernel_dual {Z : ℝ} (h : LogTest Z) {a : ℝ} (ha : 0 < a)
    {t : ℝ} (ht : t ≠ 0) :
    (∫ u : ℝ, sameSignRegularLogKernel t u * dilatedLogDual h a u) =
      conj (sameSignTransform (dilatedPhysical h a) (t : ℂ)) := by
  rw [sameSignTransform_eq_fullLogKernel, ← integral_conj]
  apply integral_congr_ae
  exact Eventually.of_forall (fun u => by
    dsimp only [dilatedLogDual]
    rw [sameSignRegularLogKernel_eq ht, map_mul,
      conj_sameSignKernel_real_nonzero ht (Real.exp_pos u), dilatedPhysical_exp h ha])

set_option maxHeartbeats 700000 in
theorem sameSignSearsInverseLog_dilated_pairing {Y Z : ℝ} (g : LogTest Y) (h : LogTest Z)
    (hY : 1 ≤ Y) {a : ℝ} (ha : 0 < a) :
    (∫ u : ℝ, sameSignSearsInverseLog g u * conj (dilatedPhysical h a (Real.exp u))) =
      (4 / Real.pi ^ 2 : ℂ) * ∫ t : ℝ in Ioi 0, sameSignDilatedEnergyDensity g h a t := by
  simp_rw [dilatedPhysical_exp h ha]
  change (∫ u : ℝ, sameSignSearsInverseLog g u * dilatedLogDual h a u) = _
  rw [sameSignSearsInverseLog_pairing g hY (continuous_dilatedLogDual h a) (compact_dilatedLogDual h a)]
  congr 1
  apply setIntegral_congr_fun measurableSet_Ioi
  intro t ht
  dsimp only
  rw [sameSignRegularLogKernel_dual h ha ht.ne']
  rfl

set_option maxHeartbeats 700000 in
lemma dilated_physical_pairing_log (f : ℝ → ℂ) {Z : ℝ} (h : LogTest Z) {a : ℝ} (ha : 0 < a) :
    (∫ x : ℝ in Ioi 0, f x * conj (dilatedPhysical h a x) / (x : ℂ)) =
      ∫ u : ℝ, f (Real.exp u) * dilatedLogDual h a u := by
  rw [← integral_comp_exp]
  apply integral_congr_ae
  exact Eventually.of_forall (fun u => by
    dsimp only [dilatedLogDual]
    rw [dilatedPhysical_exp h ha, Complex.real_smul]
    have hu : ((Real.exp u : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (Real.exp_pos u).ne'
    field_simp)

end

end Erdos287.KuznetsovRadial
end

-- Source: Erdos287/KuznetsovRadial/SameSignSearsInversion.lean (github.com/Galuisss/erdos-287-lean) ; modified
section
namespace Erdos287.KuznetsovRadial

noncomputable section

open MeasureTheory Set Filter BesselTransform
open scoped Topology ComplexConjugate


set_option maxHeartbeats 900000 in
def sameSignSearsResidual {Y : ℝ} (g : LogTest Y) (u : ℝ) : ℂ :=
  g.profile u - neumannProjection g (Real.exp u) - sameSignSearsInverseLog g u

set_option maxHeartbeats 900000 in
lemma continuous_sameSignSearsResidual {Y : ℝ} (g : LogTest Y) (hY : 1 ≤ Y) :
    Continuous (sameSignSearsResidual g) := by
  have hN : Continuous (fun u : ℝ => neumannProjection g (Real.exp u)) :=
    (differentiable_neumannProjection g).continuous.comp (Complex.continuous_ofReal.comp Real.continuous_exp)
  exact (g.smooth.continuous.sub hN).sub (continuous_sameSignSearsInverseLog g hY)

set_option maxHeartbeats 900000 in
theorem sameSignSearsResidual_pairing_zero {Y Z : ℝ} (g : LogTest Y) (h : LogTest Z)
    (hY : 1 ≤ Y) (hZ : 0 < Z) {a : ℝ} (ha : 1 ≤ a) :
    (∫ u : ℝ, sameSignSearsResidual g u * conj (dilatedPhysical h a (Real.exp u))) = 0 := by
  have ha0 : 0 < a := lt_of_lt_of_le zero_lt_one ha
  let φ := dilatedLogDual h a
  have hφ : Continuous φ := continuous_dilatedLogDual h a
  have hcφ : HasCompactSupport φ := compact_dilatedLogDual h a
  have hN : Continuous (fun u : ℝ => neumannProjection g (Real.exp u)) :=
    (differentiable_neumannProjection g).continuous.comp (Complex.continuous_ofReal.comp Real.continuous_exp)
  have hG : Integrable (fun u : ℝ => g.profile u * φ u) :=
    (g.smooth.continuous.mul hφ).integrable_of_hasCompactSupport hcφ.mul_left
  have hNP : Integrable (fun u : ℝ => neumannProjection g (Real.exp u) * φ u) :=
    (hN.mul hφ).integrable_of_hasCompactSupport hcφ.mul_left
  have hI : Integrable (fun u : ℝ => sameSignSearsInverseLog g u * φ u) :=
    ((continuous_sameSignSearsInverseLog g hY).mul hφ).integrable_of_hasCompactSupport hcφ.mul_left
  have hw := physical_dilated_pairing_eq_neumann_add_sears g h hY hZ ha
  rw [dilated_physical_pairing_log g.physical h ha0,
    dilated_physical_pairing_log (fun x : ℝ => neumannProjection g x) h ha0] at hw
  simp only [LogTest.physical, ite_eq_left (Real.exp_pos _), Real.log_exp] at hw
  have hi : (4 / Real.pi ^ 2 : ℂ) * ∫ t : ℝ in Ioi 0, sameSignDilatedEnergyDensity g h a t =
      ∫ u : ℝ, sameSignSearsInverseLog g u * φ u := by
    symm
    have hh := sameSignSearsInverseLog_dilated_pairing g h hY ha0
    simpa only [dilatedPhysical_exp h ha0, dilatedLogDual, φ] using hh
  rw [hi] at hw
  simp_rw [dilatedPhysical_exp h ha0]
  change (∫ u : ℝ, (g.profile u - neumannProjection g (Real.exp u) - sameSignSearsInverseLog g u) * φ u) = 0
  have he : (fun u : ℝ => (g.profile u - neumannProjection g (Real.exp u) - sameSignSearsInverseLog g u) * φ u) =
      fun u : ℝ => (g.profile u * φ u - neumannProjection g (Real.exp u) * φ u) - sameSignSearsInverseLog g u * φ u :=
    funext (fun u => by ring)
  have hsub := integral_sub (hG.sub hNP) hI
  have hsub' := integral_sub hG hNP
  simp only [Pi.sub_apply] at hsub hsub'
  rw [he, hsub, hsub']
  change (∫ u : ℝ, g.profile u * φ u) =
    (∫ u : ℝ, neumannProjection g (Real.exp u) * φ u) + ∫ u : ℝ, sameSignSearsInverseLog g u * φ u at hw
  linear_combination hw

set_option maxHeartbeats 900000 in
theorem profile_eq_neumann_add_searsInverseLog {Y : ℝ} (g : LogTest Y) (hY : 1 ≤ Y) (u : ℝ) :
    g.profile u = neumannProjection g (Real.exp u) + sameSignSearsInverseLog g u := by
  have hh := continuous_eq_zero_of_dilatedLogTests (continuous_sameSignSearsResidual g hY)
    (fun h hZ a ha => sameSignSearsResidual_pairing_zero g h hY hZ ha) u
  dsimp only [sameSignSearsResidual] at hh
  linear_combination hh

set_option maxHeartbeats 900000 in
def sameSignSearsInverse {Y : ℝ} (g : LogTest Y) (x : ℝ) : ℂ :=
  (4 / Real.pi ^ 2 : ℂ) * ∫ t : ℝ in Ioi 0, sameSignSearsWeight g t * sameSignKernel (t : ℂ) x

set_option maxHeartbeats 900000 in
lemma sameSignSearsInverseLog_eq {Y : ℝ} (g : LogTest Y) {x : ℝ} (hx : 0 < x) :
    sameSignSearsInverseLog g (Real.log x) = sameSignSearsInverse g x := by
  unfold sameSignSearsInverseLog sameSignSearsInverse
  congr 1
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  rw [sameSignRegularLogKernel_eq ht.ne', Real.exp_log hx]

set_option maxHeartbeats 900000 in
theorem physical_eq_neumann_add_searsInverse {Y : ℝ} (g : LogTest Y) (hY : 1 ≤ Y)
    {x : ℝ} (hx : 0 < x) :
    g.physical x = neumannProjection g x + sameSignSearsInverse g x := by
  have hh := profile_eq_neumann_add_searsInverseLog g hY (Real.log x)
  rw [Real.exp_log hx, sameSignSearsInverseLog_eq g hx] at hh
  simpa only [LogTest.physical, ite_eq_left hx] using hh

end

end Erdos287.KuznetsovRadial
end

-- Source: Erdos287/KuznetsovRadial/SameSignNativeInversion.lean (github.com/Galuisss/erdos-287-lean) ; modified
section
namespace Erdos287.KuznetsovRadial

noncomputable section

open MeasureTheory Set Filter BesselTransform
open scoped Topology

end

end Erdos287.KuznetsovRadial
end

-- Source: Erdos287/KuznetsovRadial/SameSignKleinGordonSeries.lean (github.com/Galuisss/erdos-287-lean) ; modified
section
namespace Erdos287.KuznetsovRadial

noncomputable section

open MeasureTheory Set Filter
open Finset.HasAntidiagonal
open scoped Topology BigOperators


set_option maxHeartbeats 1000000 in
def kleinGordonCosTerm (d p s : ℂ) (q : ℕ × ℕ) : ℂ :=
  (-1 : ℂ) ^ (q.1 + q.2) * (d * s) ^ (2 * q.1) * (p * s) ^ (2 * q.2) *
    ((q.1 + q.2).factorial : ℂ) /
      ((q.1.factorial : ℂ) * (q.2.factorial : ℂ) * ((2 * (q.1 + q.2)).factorial : ℂ))

set_option maxHeartbeats 1000000 in
lemma norm_kleinGordonCosTerm_le (d p s : ℂ) (q : ℕ × ℕ) :
    ‖kleinGordonCosTerm d p s q‖ ≤
      ((‖d * s‖ ^ 2) ^ q.1 / (q.1.factorial : ℝ)) *
        ((‖p * s‖ ^ 2) ^ q.2 / (q.2.factorial : ℝ)) := by
  have hf : ((q.1 + q.2).factorial : ℝ) / ((2 * (q.1 + q.2)).factorial : ℝ) ≤ 1 := by
    apply (div_le_one (by positivity : 0 < ((2 * (q.1 + q.2)).factorial : ℝ))).mpr
    exact_mod_cast Nat.factorial_le (by omega : q.1 + q.2 ≤ 2 * (q.1 + q.2))
  have hn : ‖kleinGordonCosTerm d p s q‖ =
      (((‖d * s‖ ^ 2) ^ q.1 / (q.1.factorial : ℝ)) *
        ((‖p * s‖ ^ 2) ^ q.2 / (q.2.factorial : ℝ))) *
          (((q.1 + q.2).factorial : ℝ) / ((2 * (q.1 + q.2)).factorial : ℝ)) := by
    simp only [kleinGordonCosTerm, norm_div, norm_mul, norm_pow, norm_neg, norm_one,
      one_pow, one_mul, Complex.norm_natCast, pow_mul, mul_pow]
    field_simp
    <;> ring
  rw [hn]
  exact mul_le_of_le_one_right (by positivity) hf

set_option maxHeartbeats 1000000 in
theorem summable_norm_kleinGordonCosTerm (d p s : ℂ) :
    Summable (fun q : ℕ × ℕ => ‖kleinGordonCosTerm d p s q‖) := by
  have hd := Real.summable_pow_div_factorial (‖d * s‖ ^ 2)
  have hp := Real.summable_pow_div_factorial (‖p * s‖ ^ 2)
  have hprod : Summable (fun q : ℕ × ℕ =>
      ((‖d * s‖ ^ 2) ^ q.1 / (q.1.factorial : ℝ)) *
        ((‖p * s‖ ^ 2) ^ q.2 / (q.2.factorial : ℝ))) := by
    apply (summable_prod_of_nonneg (fun q => by positivity)).mpr
    constructor
    · intro j
      change Summable (fun k : ℕ => ((‖d * s‖ ^ 2) ^ j / (j.factorial : ℝ)) *
        ((‖p * s‖ ^ 2) ^ k / (k.factorial : ℝ)))
      exact hp.mul_left _
    · simp_rw [tsum_mul_left]
      exact hd.mul_right _
  exact Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (norm_kleinGordonCosTerm_le d p s) hprod

set_option maxHeartbeats 1000000 in
lemma factorial_ratio_eq_choose (j k : ℕ) :
    ((j + k).factorial : ℂ) / ((j.factorial : ℂ) * (k.factorial : ℂ)) = ((j + k).choose j : ℂ) := by
  have hh := congrArg (fun n : ℕ => (n : ℂ)) (Nat.add_choose_mul_factorial_mul_factorial k j)
  simp only [Nat.add_comm k j, Nat.cast_mul] at hh
  apply (div_eq_iff (mul_ne_zero (by exact_mod_cast Nat.factorial_ne_zero j)
    (by exact_mod_cast Nat.factorial_ne_zero k))).mpr
  linear_combination -hh

set_option maxHeartbeats 1000000 in
lemma kleinGordonCosTerm_binomial (d p s : ℂ) (q : ℕ × ℕ) :
    kleinGordonCosTerm d p s q =
      ((-1 : ℂ) ^ (q.1 + q.2) * s ^ (2 * (q.1 + q.2)) / ((2 * (q.1 + q.2)).factorial : ℂ)) *
        (((q.1 + q.2).choose q.1 : ℂ) * ((d ^ 2) ^ q.1 * (p ^ 2) ^ q.2)) := by
  rw [← factorial_ratio_eq_choose]
  unfold kleinGordonCosTerm
  rw [mul_pow, mul_pow]
  rw [show 2 * (q.1 + q.2) = 2 * q.1 + 2 * q.2 by omega, pow_add]
  simp only [← pow_mul]
  field_simp
  <;> ring

set_option maxHeartbeats 1000000 in
lemma sum_antidiagonal_kleinGordonCosTerm (d p s : ℂ) (n : ℕ) :
    (∑ q ∈ antidiagonal n, kleinGordonCosTerm d p s q) =
      (-1 : ℂ) ^ n * s ^ (2 * n) * (d ^ 2 + p ^ 2) ^ n / ((2 * n).factorial : ℂ) := by
  have hbin := (Commute.all (d ^ 2) (p ^ 2)).add_pow' n
  simp only [nsmul_eq_mul] at hbin
  calc
    _ = ∑ q ∈ antidiagonal n,
        ((-1 : ℂ) ^ n * s ^ (2 * n) / ((2 * n).factorial : ℂ)) *
          ((n.choose q.1 : ℂ) * ((d ^ 2) ^ q.1 * (p ^ 2) ^ q.2)) := by
      apply Finset.sum_congr rfl
      intro q hq
      have hq' : q.1 + q.2 = n := mem_antidiagonal.mp hq
      rw [kleinGordonCosTerm_binomial, hq']
    _ = _ := by rw [← Finset.mul_sum, ← hbin]; ring

set_option maxHeartbeats 1000000 in
theorem tsum_antidiagonal_eq_prod {f : ℕ × ℕ → ℂ} (hf : Summable f) :
    (∑' n : ℕ, ∑ q ∈ antidiagonal n, f q) = ∑' q : ℕ × ℕ, f q := by
  have hh := Finset.HasAntidiagonal.sigmaAntidiagonalEquivProd.tsum_eq f
  have hs := Finset.HasAntidiagonal.sigmaAntidiagonalEquivProd.summable_iff.mpr hf
  have hsig := hs.tsum_sigma' (fun n => (hasSum_fintype _).summable)
  simp only [Function.comp_def] at hsig
  rw [hsig] at hh
  change (∑' n : ℕ, ∑' q : ↥(antidiagonal n), f q.val) = ∑' q : ℕ × ℕ, f q at hh
  calc
    _ = ∑' n : ℕ, ∑' q : ↥(antidiagonal n), f q.val := by
      apply tsum_congr
      intro n
      rw [← Finset.sum_finset_coe, ← tsum_fintype (L := .unconditional _)]
      rfl
    _ = _ := hh

set_option maxHeartbeats 1000000 in
theorem cos_sqrt_eq_tsum_kleinGordon (d p s : ℝ) :
    Complex.cos (((s * Real.sqrt (d ^ 2 + p ^ 2) : ℝ) : ℂ)) =
      ∑' q : ℕ × ℕ, kleinGordonCosTerm (d : ℂ) (p : ℂ) (s : ℂ) q := by
  rw [← tsum_antidiagonal_eq_prod (summable_norm_kleinGordonCosTerm _ _ _).of_norm]
  simp_rw [sum_antidiagonal_kleinGordonCosTerm]
  rw [Complex.cos_eq_tsum]
  apply tsum_congr
  intro n
  have he : (((s * Real.sqrt (d ^ 2 + p ^ 2) : ℝ) : ℂ)) ^ (2 * n) =
      (s : ℂ) ^ (2 * n) * ((d : ℂ) ^ 2 + (p : ℂ) ^ 2) ^ n := by
    have hroot : ((Real.sqrt (d ^ 2 + p ^ 2) : ℝ) : ℂ) ^ 2 = (d : ℂ) ^ 2 + (p : ℂ) ^ 2 := by
      rw [← Complex.ofReal_pow, Real.sq_sqrt (by positivity : 0 ≤ d ^ 2 + p ^ 2)]
      push_cast
      rfl
    rw [Complex.ofReal_mul, mul_pow]
    congr 1
    rw [pow_mul, hroot]
  rw [he]
  ring

end

end Erdos287.KuznetsovRadial
end

-- Source: Erdos287/KuznetsovRadial/SameSignKleinGordonDecomposition.lean (github.com/Galuisss/erdos-287-lean) ; modified
section
namespace Erdos287.KuznetsovRadial

noncomputable section

open MeasureTheory Set Filter
open scoped Topology


set_option maxHeartbeats 800000 in
lemma kleinGordonCosTerm_zero_mass (d p s : ℂ) (j : ℕ) :
    kleinGordonCosTerm d p s (j, 0) = (-1 : ℂ) ^ j * (d * s) ^ (2 * j) / ((2 * j).factorial : ℂ) := by
  simp only [kleinGordonCosTerm, Nat.add_zero, Nat.mul_zero, pow_zero, mul_one,
    Nat.factorial_zero, Nat.cast_one]
  have hj : (j.factorial : ℂ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero j
  field_simp

set_option maxHeartbeats 800000 in
theorem summable_kleinGordonCosTerm_mass_tail (d p s : ℂ) :
    Summable (fun q : ℕ × ℕ => kleinGordonCosTerm d p s (q.1, q.2 + 1)) := by
  have hinj : Function.Injective (fun q : ℕ × ℕ => (q.1, q.2 + 1)) := by
    intro a b hab
    have hh : a.2 + 1 = b.2 + 1 := (Prod.mk.inj hab).2
    exact Prod.ext (Prod.mk.inj hab).1 (Nat.add_right_cancel hh)
  exact (summable_norm_kleinGordonCosTerm d p s).of_norm.comp_injective hinj

set_option maxHeartbeats 800000 in
theorem kleinGordonCosTerm_tsum_split (d p s : ℂ) :
    (∑' q : ℕ × ℕ, kleinGordonCosTerm d p s q) =
      Complex.cos (d * s) + ∑' q : ℕ × ℕ, kleinGordonCosTerm d p s (q.1, q.2 + 1) := by
  have hf := (summable_norm_kleinGordonCosTerm d p s).of_norm
  have ht := summable_kleinGordonCosTerm_mass_tail d p s
  have hz : Summable (fun j : ℕ => kleinGordonCosTerm d p s (j, 0)) := by
    simpa only [kleinGordonCosTerm_zero_mass] using (Complex.hasSum_cos (d * s)).summable
  have he (j : ℕ) : (∑' k : ℕ, kleinGordonCosTerm d p s (j, k)) =
      kleinGordonCosTerm d p s (j, 0) + ∑' k : ℕ, kleinGordonCosTerm d p s (j, k + 1) := by
    simpa only [Finset.sum_range_one] using ((hf.prod_factor j).sum_add_tsum_nat_add 1).symm
  rw [hf.tsum_prod]
  simp_rw [he]
  rw [hz.tsum_add ht.prod, ← ht.tsum_prod]
  simp only [kleinGordonCosTerm_zero_mass]
  rw [(Complex.hasSum_cos (d * s)).tsum_eq]

set_option maxHeartbeats 800000 in
theorem cos_sqrt_eq_cos_add_mass_tail (d p s : ℝ) :
    Complex.cos (((s * Real.sqrt (d ^ 2 + p ^ 2) : ℝ) : ℂ)) =
      Complex.cos (((d * s : ℝ) : ℂ)) +
        ∑' q : ℕ × ℕ, kleinGordonCosTerm (d : ℂ) (p : ℂ) (s : ℂ) (q.1, q.2 + 1) := by
  rw [cos_sqrt_eq_tsum_kleinGordon, kleinGordonCosTerm_tsum_split, Complex.ofReal_mul]

end

end Erdos287.KuznetsovRadial
end

-- Source: Erdos287/KuznetsovRadial/SameSignSonineSeries.lean (github.com/Galuisss/erdos-287-lean) ; modified
section
namespace Erdos287.KuznetsovRadial

noncomputable section

open MeasureTheory Set Filter HolomorphicPoincare
open scoped Topology


set_option maxHeartbeats 1000000 in
def sonineJointTerm (d p s : ℝ) (q : ℕ × ℕ) (r : ℝ) : ℂ :=
  ((-1 : ℂ) ^ q.1 * (((d * r : ℝ) : ℂ)) ^ (2 * q.1) / ((2 * q.1).factorial : ℂ)) *
    natBesselSeriesTerm 1 q.2 ((-(p ^ 2 * (s ^ 2 - r ^ 2) / 4) : ℝ) : ℂ)

set_option maxHeartbeats 1000000 in
def sonineJointMajorant (d p s : ℝ) (q : ℕ × ℕ) : ℝ :=
  ((|d| * s) ^ (2 * q.1) / ((2 * q.1).factorial : ℝ)) *
    ((p ^ 2 * s ^ 2 / 4) ^ q.2 / (q.2.factorial : ℝ))

set_option maxHeartbeats 1000000 in
lemma norm_sonineJointTerm_le (d p : ℝ) {s r : ℝ} (hs : 0 ≤ s) (hr : r ∈ Icc 0 s) (q : ℕ × ℕ) :
    ‖sonineJointTerm d p s q r‖ ≤ sonineJointMajorant d p s q := by
  have ha : 0 ≤ s ^ 2 - r ^ 2 := by nlinarith [hr.1, hr.2]
  have harg : ‖((-(p ^ 2 * (s ^ 2 - r ^ 2) / 4) : ℝ) : ℂ)‖ ≤ p ^ 2 * s ^ 2 / 4 := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_neg, abs_of_nonneg (by positivity)]
    nlinarith [sq_nonneg p, sq_nonneg r, mul_nonneg (sq_nonneg p) (sq_nonneg r)]
  have hB := norm_natBesselSeriesTerm_le 1 q.2 (by positivity : 0 ≤ p ^ 2 * s ^ 2 / 4) harg
  have hA : ‖(-1 : ℂ) ^ q.1 * (((d * r : ℝ) : ℂ)) ^ (2 * q.1) / ((2 * q.1).factorial : ℂ)‖ ≤
      (|d| * s) ^ (2 * q.1) / ((2 * q.1).factorial : ℝ) := by
    simp only [norm_div, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul,
      Complex.norm_real, Real.norm_eq_abs, Complex.norm_natCast, abs_mul, abs_of_nonneg hr.1]
    exact div_le_div_of_nonneg_right
      (pow_le_pow_left₀ (mul_nonneg (abs_nonneg d) hr.1) (mul_le_mul_of_nonneg_left hr.2 (abs_nonneg d)) _) (by positivity)
  rw [sonineJointTerm, norm_mul]
  exact mul_le_mul hA hB (norm_nonneg _) (by positivity)

set_option maxHeartbeats 1000000 in
theorem summable_sonineJointMajorant (d p : ℝ) {s : ℝ} (hs : 0 ≤ s) :
    Summable (sonineJointMajorant d p s) := by
  have hA := (Real.summable_pow_div_factorial (|d| * s)).comp_injective
    (by intro a b h; change 2 * a = 2 * b at h; omega)
  have hB := Real.summable_pow_div_factorial (p ^ 2 * s ^ 2 / 4)
  change Summable (fun q : ℕ × ℕ =>
    ((|d| * s) ^ (2 * q.1) / ((2 * q.1).factorial : ℝ)) *
      ((p ^ 2 * s ^ 2 / 4) ^ q.2 / (q.2.factorial : ℝ)))
  apply (summable_prod_of_nonneg (fun q => by positivity)).mpr
  constructor
  · intro j
    change Summable (fun k : ℕ => ((|d| * s) ^ (2 * j) / ((2 * j).factorial : ℝ)) *
      ((p ^ 2 * s ^ 2 / 4) ^ k / (k.factorial : ℝ)))
    exact hB.mul_left _
  · simp_rw [tsum_mul_left]
    exact hA.mul_right _

set_option maxHeartbeats 1000000 in
lemma integrable_sonineJointTerm (d p s : ℝ) (q : ℕ × ℕ) :
    IntegrableOn (sonineJointTerm d p s q) (Ioc 0 s) := by
  have hc : Continuous (sonineJointTerm d p s q) := by
    unfold sonineJointTerm natBesselSeriesTerm
    fun_prop
  exact hc.continuousOn.integrableOn_Icc.mono_set Ioc_subset_Icc_self

set_option maxHeartbeats 1000000 in
theorem summable_integral_norm_sonineJointTerm (d p : ℝ) {s : ℝ} (hs : 0 ≤ s) :
    Summable (fun q : ℕ × ℕ => ∫ r : ℝ in Ioc 0 s, ‖sonineJointTerm d p s q r‖) := by
  apply Summable.of_nonneg_of_le (fun q => integral_nonneg (fun r => norm_nonneg _)) _
    ((summable_sonineJointMajorant d p hs).mul_left s)
  intro q
  calc
    _ ≤ ∫ _r : ℝ in Ioc 0 s, sonineJointMajorant d p s q :=
      integral_mono_ae (integrable_sonineJointTerm d p s q).norm (integrableOn_const (by simp))
        (by filter_upwards [ae_restrict_mem measurableSet_Ioc] with r hr
            exact norm_sonineJointTerm_le d p hs ⟨hr.1.le, hr.2⟩ q)
    _ = _ := by simp only [setIntegral_const, Real.volume_real_Ioc_of_le hs, sub_zero, smul_eq_mul]

set_option maxHeartbeats 1000000 in
lemma tsum_sonineJointTerm (d p : ℝ) {s r : ℝ} (hs : 0 ≤ s) (hr : r ∈ Icc 0 s) :
    (∑' q : ℕ × ℕ, sonineJointTerm d p s q r) =
      Complex.cos (((d * r : ℝ) : ℂ)) * besselSeries 1 ((-(p ^ 2 * (s ^ 2 - r ^ 2) / 4) : ℝ) : ℂ) := by
  have hnorm : Summable (fun q : ℕ × ℕ => ‖sonineJointTerm d p s q r‖) :=
    Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (norm_sonineJointTerm_le d p hs hr)
      (summable_sonineJointMajorant d p hs)
  have hh := (Complex.hasSum_cos (((d * r : ℝ) : ℂ))).summable.tsum_mul_tsum
    (summable_besselSeries 1 ((-(p ^ 2 * (s ^ 2 - r ^ 2) / 4) : ℝ) : ℂ)) hnorm.of_norm
  rw [(Complex.hasSum_cos (((d * r : ℝ) : ℂ))).tsum_eq] at hh
  exact hh.symm

set_option maxHeartbeats 1000000 in
theorem integral_sonine_eq_tsum (d p : ℝ) {s : ℝ} (hs : 0 ≤ s) :
    (∫ r : ℝ in 0..s, Complex.cos (((d * r : ℝ) : ℂ)) *
      besselSeries 1 ((-(p ^ 2 * (s ^ 2 - r ^ 2) / 4) : ℝ) : ℂ)) =
      ∑' q : ℕ × ℕ, ∫ r : ℝ in 0..s, sonineJointTerm d p s q r := by
  simp_rw [intervalIntegral.integral_of_le hs]
  rw [integral_tsum_of_summable_integral_norm (integrable_sonineJointTerm d p s)
    (summable_integral_norm_sonineJointTerm d p hs)]
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with r hr
  exact (tsum_sonineJointTerm d p hs ⟨hr.1.le, hr.2⟩).symm

end

end Erdos287.KuznetsovRadial
end

-- Source: Erdos287/KuznetsovRadial/SameSignSonineMoments.lean (github.com/Galuisss/erdos-287-lean) ; modified
section
namespace Erdos287.KuznetsovRadial

noncomputable section

open MeasureTheory Set Filter HolomorphicPoincare
open scoped Topology


set_option maxHeartbeats 1200000 in
lemma sonineJointTerm_factor (d p s : ℝ) (q : ℕ × ℕ) :
    sonineJointTerm d p s q = fun r : ℝ =>
      (((-1 : ℂ) ^ q.1 * (d : ℂ) ^ (2 * q.1) * (-(p : ℂ) ^ 2 / 4) ^ q.2) /
        (((2 * q.1).factorial : ℂ) * (q.2.factorial : ℂ) * ((1 + q.2).factorial : ℂ))) *
          (((r ^ (2 * q.1) * (s ^ 2 - r ^ 2) ^ q.2 : ℝ) : ℂ)) := by
  funext r
  unfold sonineJointTerm natBesselSeriesTerm
  have he : ((-(p ^ 2 * (s ^ 2 - r ^ 2) / 4) : ℝ) : ℂ) =
      (-(p : ℂ) ^ 2 / 4) * (((s ^ 2 - r ^ 2 : ℝ) : ℂ)) := by push_cast; ring
  rw [he, mul_pow]
  simp only [Complex.ofReal_mul, Complex.ofReal_pow]
  rw [mul_pow]
  ring

set_option maxHeartbeats 1200000 in
lemma integral_sonineJointTerm_moment (d p s : ℝ) (q : ℕ × ℕ) :
    (∫ r : ℝ in 0..s, sonineJointTerm d p s q r) =
      (((-1 : ℂ) ^ q.1 * (d : ℂ) ^ (2 * q.1) * (-(p : ℂ) ^ 2 / 4) ^ q.2) /
        (((2 * q.1).factorial : ℂ) * (q.2.factorial : ℂ) * ((1 + q.2).factorial : ℂ))) *
      (((s ^ (2 * q.1 + 2 * q.2 + 1) *
        ((2 : ℝ) ^ (2 * q.2 + 1) * ((2 * q.1).factorial : ℝ) * (q.2.factorial : ℝ) *
          ((q.1 + q.2 + 1).factorial : ℝ) /
            ((q.1.factorial : ℝ) * ((2 * q.1 + 2 * q.2 + 2).factorial : ℝ))) : ℝ) : ℂ)) := by
  rw [sonineJointTerm_factor, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_ofReal, DoubleHeight.integral_even_pow_sub_sq_pow_factorial]

set_option maxHeartbeats 1200000 in
theorem integral_sonineJointTerm_eq_mass_tail (d p s : ℝ) (q : ℕ × ℕ) :
    -((p : ℂ) ^ 2 * (s : ℂ) / 2) * (∫ r : ℝ in 0..s, sonineJointTerm d p s q r) =
      kleinGordonCosTerm (d : ℂ) (p : ℂ) (s : ℂ) (q.1, q.2 + 1) := by
  rw [integral_sonineJointTerm_moment, kleinGordonCosTerm]
  have hp : (-(p : ℂ) ^ 2 / 4) ^ q.2 = (-1 : ℂ) ^ q.2 * (p : ℂ) ^ (2 * q.2) / (4 : ℂ) ^ q.2 := by
    rw [show -(p : ℂ) ^ 2 / 4 = (-1 : ℂ) * (p : ℂ) ^ 2 / 4 by ring, div_pow, mul_pow, ← pow_mul]
  have htwo : (2 : ℂ) ^ (2 * q.2 + 1) = 2 * (4 : ℂ) ^ q.2 := by
    rw [pow_add, pow_one, pow_mul]
    norm_num
    ring
  simp only [Complex.ofReal_mul, Complex.ofReal_div, Complex.ofReal_pow, Complex.ofReal_natCast,
    Complex.ofReal_ofNat, Prod.fst, Prod.snd]
  rw [hp, htwo, show 1 + q.2 = q.2 + 1 by omega,
    show q.1 + (q.2 + 1) = q.1 + q.2 + 1 by omega,
    show 2 * (q.1 + q.2 + 1) = 2 * q.1 + 2 * q.2 + 2 by omega,
    show 2 * (q.2 + 1) = 2 * q.2 + 2 by omega]
  simp only [mul_pow, pow_add, pow_one]
  have hj2 : (((2 * q.1).factorial : ℕ) : ℂ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero (2 * q.1)
  have hk : ((q.2.factorial : ℕ) : ℂ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero q.2
  field_simp [hj2, hk]
  <;> ring

end

end Erdos287.KuznetsovRadial
end

-- Source: Erdos287/KuznetsovRadial/SameSignSonineCosine.lean (github.com/Galuisss/erdos-287-lean) ; modified
section
namespace Erdos287.KuznetsovRadial

noncomputable section

open MeasureTheory Set Filter HolomorphicPoincare
open scoped Topology


set_option maxHeartbeats 700000 in
theorem cos_sqrt_eq_sonine (d p : ℝ) {s : ℝ} (hs : 0 ≤ s) :
    Complex.cos (((s * Real.sqrt (d ^ 2 + p ^ 2) : ℝ) : ℂ)) =
      Complex.cos (((d * s : ℝ) : ℂ)) - ((p : ℂ) ^ 2 * (s : ℂ) / 2) *
        ∫ r : ℝ in 0..s, Complex.cos (((d * r : ℝ) : ℂ)) *
          besselSeries 1 ((-(p ^ 2 * (s ^ 2 - r ^ 2) / 4) : ℝ) : ℂ) := by
  rw [cos_sqrt_eq_cos_add_mass_tail, integral_sonine_eq_tsum d p hs, sub_eq_add_neg,
    ← neg_mul, ← tsum_mul_left]
  congr 1
  exact tsum_congr (fun q => (integral_sonineJointTerm_eq_mass_tail d p s q).symm)

set_option maxHeartbeats 700000 in
def sonineBesselKernel (p s r : ℝ) : ℂ :=
  besselSeries 1 ((-(p ^ 2 * (s ^ 2 - r ^ 2) / 4) : ℝ) : ℂ)

set_option maxHeartbeats 700000 in
lemma continuous_sonineBesselKernel (p s : ℝ) : Continuous (sonineBesselKernel p s) := by
  have hF : Differentiable ℂ (besselSeries 1) := fun z => (hasDerivAt_besselSeries 1 z).differentiableAt
  exact hF.continuous.comp (by fun_prop)

set_option maxHeartbeats 700000 in
lemma sonineBesselKernel_zero (p s : ℝ) :
    ((p : ℂ) ^ 2 * (s : ℂ) / 2) * sonineBesselKernel p s 0 = (p : ℂ) * nAtiveJNat 1 ((p * s : ℝ) : ℂ) := by
  rw [nAtiveJNat_eq_series]
  simp only [pow_one, sonineBesselKernel, zero_pow (by decide : 2 ≠ 0), sub_zero]
  have he : -((((p * s : ℝ) : ℂ)) / 2) ^ 2 = ((-(p ^ 2 * s ^ 2 / 4) : ℝ) : ℂ) := by push_cast; ring
  rw [he]
  push_cast
  ring

end

end Erdos287.KuznetsovRadial
end

-- Source: Erdos287/KuznetsovRadial/SameSignCosineCutoff.lean (github.com/Galuisss/erdos-287-lean) ; modified
section
namespace Erdos287.KuznetsovRadial

noncomputable section

open MeasureTheory Set Filter
open scoped Topology


set_option maxHeartbeats 700000 in
def watsonCosineDensity (r : ℝ) : ℂ := (watsonCutoffDensity r + watsonCutoffDensity (-r)) / 2

set_option maxHeartbeats 700000 in
lemma watsonCosineDensity_neg (r : ℝ) : watsonCosineDensity (-r) = watsonCosineDensity r := by
  simp only [watsonCosineDensity, neg_neg, add_comm]

set_option maxHeartbeats 700000 in
lemma continuous_watsonCosineDensity : Continuous watsonCosineDensity := by
  have hc : Continuous watsonCutoffDensity := continuous_angularFourierDensity watsonCutoff_integrable
  exact (hc.add (hc.comp continuous_neg)).div_const 2

set_option maxHeartbeats 700000 in
theorem integrable_watsonCosineDensity : Integrable watsonCosineDensity :=
  (watsonCutoffDensity_integrable.add watsonCutoffDensity_integrable.comp_neg).div_const 2

set_option maxHeartbeats 700000 in
theorem integral_watsonCosineDensity : (∫ r : ℝ, watsonCosineDensity r) = 1 := by
  simp_rw [watsonCosineDensity, div_eq_mul_inv]
  rw [integral_mul_const, integral_add watsonCutoffDensity_integrable watsonCutoffDensity_integrable.comp_neg,
    integral_neg_eq_self, watsonCutoffDensity_mass]
  norm_num

set_option maxHeartbeats 700000 in
theorem integral_watsonCosineDensity_positive : (∫ r : ℝ in Ioi 0, watsonCosineDensity r) = (1 / 2 : ℂ) := by
  have hh := integral_eq_positive_pair integrable_watsonCosineDensity
  simp_rw [watsonCosineDensity_neg, ← two_mul] at hh
  rw [integral_const_mul, integral_watsonCosineDensity] at hh
  linear_combination -hh / 2

set_option maxHeartbeats 700000 in
lemma compact_watsonCutoff_scaled {D : ℝ} (hD : D ≠ 0) :
    HasCompactSupport (fun d : ℝ => watsonCutoff (d / D)) := by
  have hh := watsonCutoff_hasCompactSupport.comp_smul (inv_ne_zero hD)
  simpa only [smul_eq_mul, div_eq_mul_inv, mul_comm] using hh

set_option maxHeartbeats 700000 in
lemma integrable_watsonCutoff_phase {D : ℝ} (hD : D ≠ 0) (s : ℝ) :
    Integrable (fun d : ℝ => watsonCutoff (d / D) * Complex.exp (Complex.I * (s : ℂ) * (d : ℂ))) := by
  have hc : Continuous (fun d : ℝ => watsonCutoff (d / D) * Complex.exp (Complex.I * (s : ℂ) * (d : ℂ))) :=
    (watsonCutoff_contDiff.continuous.comp (continuous_id.div_const D)).mul (by fun_prop)
  exact hc.integrable_of_hasCompactSupport (compact_watsonCutoff_scaled hD).mul_right

set_option maxHeartbeats 700000 in
theorem integral_watsonCutoff_cos {D : ℝ} (hD : 0 < D) (s : ℝ) :
    (∫ d : ℝ, watsonCutoff (d / D) * Complex.cos (((s * d : ℝ) : ℂ))) =
      (2 * Real.pi * D : ℝ) • watsonCosineDensity (D * s) := by
  have he (d : ℝ) : watsonCutoff (d / D) * Complex.cos (((s * d : ℝ) : ℂ)) =
      (watsonCutoff (d / D) * Complex.exp (Complex.I * (s : ℂ) * (d : ℂ)) +
        watsonCutoff (d / D) * Complex.exp (Complex.I * ((-s : ℝ) : ℂ) * (d : ℂ))) / 2 := by
    have hh := exp_pair_eq_two_cos (((s * d : ℝ) : ℂ))
    rw [show Complex.I * (s : ℂ) * (d : ℂ) = (((s * d : ℝ) : ℂ)) * Complex.I by push_cast; ring,
      show Complex.I * ((-s : ℝ) : ℂ) * (d : ℂ) = -((((s * d : ℝ) : ℂ)) * Complex.I) by push_cast; ring]
    linear_combination -(watsonCutoff (d / D) / 2) * hh
  simp_rw [he]
  change (∫ d : ℝ, (watsonCutoff (d / D) * Complex.exp (Complex.I * (s : ℂ) * (d : ℂ)) +
    watsonCutoff (d / D) * Complex.exp (Complex.I * ((-s : ℝ) : ℂ) * (d : ℂ))) * (2 : ℂ)⁻¹) = _
  rw [integral_mul_const, integral_add (integrable_watsonCutoff_phase hD.ne' s) (integrable_watsonCutoff_phase hD.ne' (-s)),
    DoubleHeight.integral_watsonCutoff_phase hD s, DoubleHeight.integral_watsonCutoff_phase hD (-s)]
  simp only [watsonCosineDensity, mul_neg, neg_neg, Complex.real_smul]
  ring

end

end Erdos287.KuznetsovRadial
end

-- Source: Erdos287/KuznetsovRadial/SameSignCosineApproxIdentity.lean (github.com/Galuisss/erdos-287-lean) ; modified
section
namespace Erdos287.KuznetsovRadial

noncomputable section

open MeasureTheory Set Filter
open scoped Topology


set_option maxHeartbeats 900000 in
def cosineIntervalAverage (f : ℝ → ℂ) (D s : ℝ) : ℂ :=
  (D : ℝ) • ∫ r : ℝ in 0..s, watsonCosineDensity (D * r) * f r

set_option maxHeartbeats 900000 in
def cosineIntervalFunction (f : ℝ → ℂ) (D s z : ℝ) : ℂ :=
  (Ioc 0 (D * s)).indicator (fun r : ℝ => watsonCosineDensity r * f (r / D)) z

set_option maxHeartbeats 900000 in
lemma cosineIntervalAverage_eq_integral {f : ℝ → ℂ} {D s : ℝ} (hD : 0 < D) (hs : 0 ≤ s) :
    cosineIntervalAverage f D s = ∫ z : ℝ, cosineIntervalFunction f D s z := by
  have hh := intervalIntegral.smul_integral_comp_mul_left
    (f := fun z : ℝ => watsonCosineDensity z * f (z / D)) (a := 0) (b := s) D
  simp only [mul_zero] at hh
  have he : (fun r : ℝ => watsonCosineDensity (D * r) * f (D * r / D)) =
      fun r : ℝ => watsonCosineDensity (D * r) * f r := by
    funext r
    rw [mul_div_cancel_left₀ r hD.ne']
  rw [he] at hh
  rw [cosineIntervalAverage, hh, intervalIntegral.integral_of_le (mul_nonneg hD.le hs),
    ← integral_indicator measurableSet_Ioc]
  rfl

set_option maxHeartbeats 900000 in
lemma measurable_cosineIntervalFunction {f : ℝ → ℂ} (hf : Continuous f) (D s : ℝ) :
    Measurable (cosineIntervalFunction f D s) :=
  (((continuous_watsonCosineDensity).mul (hf.comp (continuous_id.div_const D))).measurable).indicator measurableSet_Ioc

set_option maxHeartbeats 900000 in
lemma norm_cosineIntervalFunction_le {f : ℝ → ℂ} {C D s : ℝ} (hD : 0 < D) (hs : 0 ≤ s)
    (hbound : ∀ r ∈ Icc 0 s, ‖f r‖ ≤ C) (z : ℝ) :
    ‖cosineIntervalFunction f D s z‖ ≤ C * ‖watsonCosineDensity z‖ := by
  have hC : 0 ≤ C := (norm_nonneg _).trans (hbound 0 ⟨le_rfl, hs⟩)
  by_cases hz : z ∈ Ioc 0 (D * s)
  · have hr : z / D ∈ Icc 0 s :=
      ⟨div_nonneg hz.1.le hD.le, (div_le_iff₀ hD).mpr (by simpa only [mul_comm] using hz.2)⟩
    rw [cosineIntervalFunction, indicator_of_mem hz, norm_mul]
    exact (mul_le_mul_of_nonneg_left (hbound _ hr) (norm_nonneg _)).trans_eq (mul_comm _ _)
  · simp only [cosineIntervalFunction, indicator_of_notMem hz, norm_zero]
    exact mul_nonneg hC (norm_nonneg _)

set_option maxHeartbeats 900000 in
theorem norm_cosineIntervalAverage_le {f : ℝ → ℂ} (hf : Continuous f) {C D s : ℝ}
    (hD : 0 < D) (hs : 0 ≤ s) (hbound : ∀ r ∈ Icc 0 s, ‖f r‖ ≤ C) :
    ‖cosineIntervalAverage f D s‖ ≤ C * ∫ z : ℝ, ‖watsonCosineDensity z‖ := by
  rw [cosineIntervalAverage_eq_integral hD hs, ← integral_const_mul]
  apply norm_integral_le_of_norm_le
    (integrable_watsonCosineDensity.norm.const_mul C)
  exact Eventually.of_forall (norm_cosineIntervalFunction_le hD hs hbound)

set_option maxHeartbeats 900000 in
lemma cosineIntervalFunction_tendsto {f : ℝ → ℂ} (hf : Continuous f) {s : ℝ} (hs : 0 < s) (z : ℝ) :
    Tendsto (fun D : ℝ => cosineIntervalFunction f D s z) atTop
      (𝓝 ((Ioi 0).indicator (fun r : ℝ => watsonCosineDensity r * f 0) z)) := by
  by_cases hz : 0 < z
  · have harg : Tendsto (fun D : ℝ => z / D) atTop (𝓝 0) := tendsto_const_nhds.div_atTop tendsto_id
    have hh := (hf.continuousAt.tendsto.comp harg).const_mul (watsonCosineDensity z)
    rw [indicator_of_mem (show z ∈ Ioi (0 : ℝ) from hz)]
    apply hh.congr'
    filter_upwards [eventually_ge_atTop (z / s)] with D hD
    have hb : z ≤ D * s := (div_le_iff₀ hs).mp hD
    change watsonCosineDensity z * f (z / D) =
      (Ioc 0 (D * s)).indicator (fun r : ℝ => watsonCosineDensity r * f (r / D)) z
    rw [indicator_of_mem (show z ∈ Ioc 0 (D * s) from ⟨hz, hb⟩)]
  · have hn : ∀ D : ℝ, z ∉ Ioc 0 (D * s) := fun D hz' => hz hz'.1
    simp only [cosineIntervalFunction, indicator_of_notMem (show z ∉ Ioi 0 from hz)]
    simpa only [indicator_of_notMem (hn _)] using (tendsto_const_nhds : Tendsto (fun _ : ℝ => (0 : ℂ)) atTop (𝓝 0))

set_option maxHeartbeats 900000 in
theorem cosineIntervalAverage_tendsto {f : ℝ → ℂ} (hf : Continuous f) {s : ℝ} (hs : 0 < s) :
    Tendsto (fun D : ℝ => cosineIntervalAverage f D s) atTop (𝓝 ((1 / 2 : ℂ) * f 0)) := by
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hf.continuousOn
  have hi := integrable_watsonCosineDensity.norm.const_mul C
  have hh := tendsto_integral_filter_of_dominated_convergence
    (fun z : ℝ => C * ‖watsonCosineDensity z‖)
    (Eventually.of_forall (fun D => (measurable_cosineIntervalFunction hf D s).aestronglyMeasurable))
    (by filter_upwards [eventually_gt_atTop 0] with D hD
        exact Eventually.of_forall (norm_cosineIntervalFunction_le hD hs.le hC)) hi
    (Eventually.of_forall (cosineIntervalFunction_tendsto hf hs))
  rw [integral_indicator measurableSet_Ioi, integral_mul_const, integral_watsonCosineDensity_positive] at hh
  apply hh.congr'
  filter_upwards [eventually_gt_atTop 0] with D hD
  exact (cosineIntervalAverage_eq_integral hD hs.le).symm

end

end Erdos287.KuznetsovRadial
end

-- Source: Erdos287/KuznetsovRadial/SameSignSonineBounds.lean (github.com/Galuisss/erdos-287-lean) ; modified
section
namespace Erdos287.KuznetsovRadial

noncomputable section

open MeasureTheory Set Filter HolomorphicPoincare
open scoped Topology


set_option maxHeartbeats 700000 in
theorem norm_besselSeries_le_exp (n : ℕ) (z : ℂ) : ‖besselSeries n z‖ ≤ Real.exp ‖z‖ := by
  have hb (k : ℕ) : ‖natBesselSeriesTerm n k z‖ ≤ ‖z‖ ^ k / (k.factorial : ℝ) :=
    norm_natBesselSeriesTerm_le n k (norm_nonneg z) le_rfl
  have hs : Summable (fun k : ℕ => ‖natBesselSeriesTerm n k z‖) :=
    Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hb (Real.summable_pow_div_factorial ‖z‖)
  have he : (∑' k : ℕ, ‖z‖ ^ k / (k.factorial : ℝ)) = Real.exp ‖z‖ := by
    rw [Real.exp_eq_exp_ℝ]
    exact (NormedSpace.expSeries_div_hasSum_exp ‖z‖).tsum_eq
  change ‖∑' k : ℕ, natBesselSeriesTerm n k z‖ ≤ _
  exact (norm_tsum_le_tsum_norm hs).trans ((hs.tsum_le_tsum hb (Real.summable_pow_div_factorial ‖z‖)).trans_eq he)

set_option maxHeartbeats 700000 in
theorem norm_sonineBesselKernel_le {p s r : ℝ} (hs : 0 ≤ s) (hr : r ∈ Icc 0 s) :
    ‖sonineBesselKernel p s r‖ ≤ Real.exp (p ^ 2 * s ^ 2 / 4) := by
  apply (norm_besselSeries_le_exp 1 _).trans
  apply Real.exp_le_exp.mpr
  have ha : 0 ≤ s ^ 2 - r ^ 2 := by nlinarith [hr.1, hr.2]
  rw [Complex.norm_real, Real.norm_eq_abs, abs_neg, abs_of_nonneg (by positivity)]
  nlinarith [mul_nonneg (sq_nonneg p) (sq_nonneg r)]

set_option maxHeartbeats 700000 in
theorem norm_sonineBesselKernel_le_budget {p s r X : ℝ} (hs : 0 ≤ s) (hr : r ∈ Icc 0 s)
    (hp : p ^ 2 * s ^ 2 ≤ X ^ 2) :
    ‖sonineBesselKernel p s r‖ ≤ Real.exp (X ^ 2 / 4) := by
  exact (norm_sonineBesselKernel_le hs hr).trans (Real.exp_le_exp.mpr (by linarith))

end

end Erdos287.KuznetsovRadial
end

-- Source: Erdos287/KuznetsovRadial/SameSignKGCutoffIdentity.lean (github.com/Galuisss/erdos-287-lean) ; modified
section
namespace Erdos287.KuznetsovRadial

noncomputable section

open MeasureTheory Set Filter
open scoped Topology


set_option maxHeartbeats 700000 in
def kgCutoffCosKernel (D p s : ℝ) : ℂ :=
  ∫ d : ℝ, watsonCutoff (d / D) *
    Complex.cos (((s * Real.sqrt (p ^ 2 + d ^ 2) : ℝ) : ℂ))

set_option maxHeartbeats 700000 in
def kgCutoffSonineJoint (D p s : ℝ) (dr : ℝ × ℝ) : ℂ :=
  watsonCutoff (dr.1 / D) *
    (Complex.cos (((dr.1 * dr.2 : ℝ) : ℂ)) * sonineBesselKernel p s dr.2)

set_option maxHeartbeats 700000 in
lemma norm_kgCutoffSonineJoint_le (D p s : ℝ) (dr : ℝ × ℝ) :
    ‖kgCutoffSonineJoint D p s dr‖ ≤
      ‖watsonCutoff (dr.1 / D)‖ * ‖sonineBesselKernel p s dr.2‖ := by
  have hc : ‖Complex.cos (((dr.1 * dr.2 : ℝ) : ℂ))‖ ≤ 1 := by
    rw [← Complex.ofReal_cos, Complex.norm_real, Real.norm_eq_abs]
    exact Real.abs_cos_le_one _
  simp only [kgCutoffSonineJoint, norm_mul]
  simpa only [one_mul] using mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right hc (norm_nonneg _)) (norm_nonneg _)

set_option maxHeartbeats 700000 in
lemma integrable_kgCutoffSonineJoint {D : ℝ} (hD : D ≠ 0) (p s : ℝ) :
    Integrable (kgCutoffSonineJoint D p s)
      (volume.prod (volume.restrict (Ioc 0 s))) := by
  have hχ : Integrable (fun d : ℝ => watsonCutoff (d / D)) :=
    (watsonCutoff_contDiff.continuous.comp (continuous_id.div_const D)).integrable_of_hasCompactSupport
      (compact_watsonCutoff_scaled hD)
  have hK : IntegrableOn (sonineBesselKernel p s) (Ioc 0 s) :=
    (continuous_sonineBesselKernel p s).continuousOn.integrableOn_Icc.mono_set Ioc_subset_Icc_self
  have hc : Continuous (kgCutoffSonineJoint D p s) := by
    have hcos : Continuous (fun dr : ℝ × ℝ =>
        Complex.cos (((dr.1 * dr.2 : ℝ) : ℂ))) := by fun_prop
    unfold kgCutoffSonineJoint
    exact ((watsonCutoff_contDiff.continuous.comp
      (continuous_fst.div_const D)).mul
        (hcos.mul ((continuous_sonineBesselKernel p s).comp continuous_snd)))
  exact (hχ.norm.mul_prod hK.norm).mono' hc.aestronglyMeasurable
    (Eventually.of_forall (norm_kgCutoffSonineJoint_le D p s))

set_option maxHeartbeats 700000 in
lemma integrable_watsonCutoff_cos {D : ℝ} (hD : D ≠ 0) (s : ℝ) :
    Integrable (fun d : ℝ => watsonCutoff (d / D) *
      Complex.cos (((s * d : ℝ) : ℂ))) := by
  exact ((watsonCutoff_contDiff.continuous.comp (continuous_id.div_const D)).mul
    (by fun_prop)).integrable_of_hasCompactSupport (compact_watsonCutoff_scaled hD).mul_right

set_option maxHeartbeats 700000 in
theorem kgCutoffCosKernel_eq_sonine {D : ℝ} (hD : 0 < D) (p : ℝ) {s : ℝ} (hs : 0 ≤ s) :
    kgCutoffCosKernel D p s =
      (2 * Real.pi * D : ℝ) • watsonCosineDensity (D * s) -
        (Real.pi * p ^ 2 * s * D : ℝ) •
          ∫ r : ℝ in 0..s, watsonCosineDensity (D * r) * sonineBesselKernel p s r := by
  let c : ℂ := (p : ℂ) ^ 2 * (s : ℂ) / 2
  have hj := integrable_kgCutoffSonineJoint hD.ne' p s
  have htail : Integrable (fun d : ℝ => c * ∫ r : ℝ in Ioc 0 s,
      kgCutoffSonineJoint D p s (d, r)) := hj.integral_prod_left.const_mul c
  have he (d : ℝ) : watsonCutoff (d / D) *
      Complex.cos (((s * Real.sqrt (p ^ 2 + d ^ 2) : ℝ) : ℂ)) =
      watsonCutoff (d / D) * Complex.cos (((s * d : ℝ) : ℂ)) -
        c * ∫ r : ℝ in Ioc 0 s, kgCutoffSonineJoint D p s (d, r) := by
    rw [add_comm (p ^ 2) (d ^ 2), cos_sqrt_eq_sonine d p hs,
      intervalIntegral.integral_of_le hs]
    change watsonCutoff (d / D) * (Complex.cos (((d * s : ℝ) : ℂ)) -
      c * ∫ r : ℝ in Ioc 0 s, Complex.cos (((d * r : ℝ) : ℂ)) * sonineBesselKernel p s r) =
        watsonCutoff (d / D) * Complex.cos (((s * d : ℝ) : ℂ)) -
          c * ∫ r : ℝ in Ioc 0 s, watsonCutoff (d / D) *
            (Complex.cos (((d * r : ℝ) : ℂ)) * sonineBesselKernel p s r)
    rw [integral_const_mul, mul_comm s d]
    ring
  unfold kgCutoffCosKernel
  simp_rw [he]
  rw [integral_sub (integrable_watsonCutoff_cos hD.ne' s) htail,
    integral_watsonCutoff_cos hD s, integral_const_mul,
    integral_integral_swap (f := fun d r : ℝ => kgCutoffSonineJoint D p s (d, r)) hj]
  congr 1
  have hi (r : ℝ) : (∫ d : ℝ, kgCutoffSonineJoint D p s (d, r)) =
      (2 * Real.pi * D : ℝ) •
        (watsonCosineDensity (D * r) * sonineBesselKernel p s r) := by
    simp only [kgCutoffSonineJoint, ← mul_assoc]
    have hm (d : ℝ) : Complex.cos (((d * r : ℝ) : ℂ)) =
        Complex.cos (((r * d : ℝ) : ℂ)) := by rw [mul_comm d r]
    simp_rw [hm]
    rw [integral_mul_const]
    rw [integral_watsonCutoff_cos hD r, smul_mul_assoc]
  simp_rw [hi]
  rw [integral_smul, ← intervalIntegral.integral_of_le hs]
  simp only [c, Complex.real_smul]
  push_cast
  ring

set_option maxHeartbeats 700000 in
theorem kgCutoffCosKernel_eq_cosineIntervalAverage {D : ℝ} (hD : 0 < D) (p : ℝ)
    {s : ℝ} (hs : 0 ≤ s) :
    kgCutoffCosKernel D p s =
      (2 * Real.pi * D : ℝ) • watsonCosineDensity (D * s) -
        (Real.pi * p ^ 2 * s : ℝ) •
          cosineIntervalAverage (sonineBesselKernel p s) D s := by
  rw [kgCutoffCosKernel_eq_sonine hD p hs, cosineIntervalAverage, smul_smul]

end

end Erdos287.KuznetsovRadial
end

-- Source: Erdos287/KuznetsovRadial/SameSignKGCutoffProfile.lean (github.com/Galuisss/erdos-287-lean) ; modified
section
namespace Erdos287.KuznetsovRadial

noncomputable section

open MeasureTheory Set Filter DoubleHeight
open scoped Topology ContDiff


set_option maxHeartbeats 900000 in
def kgCutoffExpKernel (D p s : ℝ) : ℂ :=
  ∫ d : ℝ, watsonCutoff (d / D) *
    Complex.exp (Complex.I * (s : ℂ) * (Real.sqrt (p ^ 2 + d ^ 2) : ℂ))

set_option maxHeartbeats 900000 in
lemma integrable_watsonCutoff_scaled {D : ℝ} (hD : D ≠ 0) :
    Integrable (fun d : ℝ => watsonCutoff (d / D)) :=
  (watsonCutoff_contDiff.continuous.comp (continuous_id.div_const D)).integrable_of_hasCompactSupport
    (compact_watsonCutoff_scaled hD)

set_option maxHeartbeats 900000 in
lemma integrable_kgCutoffExpKernel {D : ℝ} (hD : D ≠ 0) (p s : ℝ) :
    Integrable (fun d : ℝ => watsonCutoff (d / D) *
      Complex.exp (Complex.I * (s : ℂ) * (Real.sqrt (p ^ 2 + d ^ 2) : ℂ))) := by
  exact ((watsonCutoff_contDiff.continuous.comp (continuous_id.div_const D)).mul
    (by fun_prop)).integrable_of_hasCompactSupport (compact_watsonCutoff_scaled hD).mul_right

set_option maxHeartbeats 900000 in
lemma continuous_kgCutoffExpKernel {D : ℝ} (hD : D ≠ 0) :
    Continuous (fun ps : ℝ × ℝ => kgCutoffExpKernel D ps.1 ps.2) := by
  apply continuous_of_dominated
    (bound := fun d : ℝ => ‖watsonCutoff (d / D)‖)
  · intro ps
    exact (integrable_kgCutoffExpKernel hD ps.1 ps.2).aestronglyMeasurable
  · intro ps
    apply Eventually.of_forall
    intro d
    simp [Complex.norm_exp]
  · exact (integrable_watsonCutoff_scaled hD).norm
  · apply Eventually.of_forall
    intro d
    fun_prop

set_option maxHeartbeats 900000 in
lemma kgCutoffCosKernel_abs (D p s : ℝ) :
    kgCutoffCosKernel D p |s| = kgCutoffCosKernel D p s := by
  unfold kgCutoffCosKernel
  refine congrArg (MeasureTheory.integral _) ?_
  funext d
  rcases le_total 0 s with hs | hs
  · rw [abs_of_nonneg hs]
  · rw [abs_of_nonpos hs, neg_mul, Complex.ofReal_neg, Complex.cos_neg]

set_option maxHeartbeats 900000 in
lemma kgCutoffCosKernel_eq_exp_pair {D : ℝ} (hD : D ≠ 0) (p s : ℝ) :
    kgCutoffCosKernel D p s = (kgCutoffExpKernel D p s + kgCutoffExpKernel D p (-s)) / 2 := by
  have he (d : ℝ) : watsonCutoff (d / D) *
      Complex.cos (((s * Real.sqrt (p ^ 2 + d ^ 2) : ℝ) : ℂ)) =
      (watsonCutoff (d / D) *
          Complex.exp (Complex.I * (s : ℂ) * (Real.sqrt (p ^ 2 + d ^ 2) : ℂ)) +
        watsonCutoff (d / D) *
          Complex.exp (Complex.I * ((-s : ℝ) : ℂ) * (Real.sqrt (p ^ 2 + d ^ 2) : ℂ))) / 2 := by
    have hh := exp_pair_eq_two_cos (((s * Real.sqrt (p ^ 2 + d ^ 2) : ℝ) : ℂ))
    rw [show Complex.I * (s : ℂ) * (Real.sqrt (p ^ 2 + d ^ 2) : ℂ) =
      (((s * Real.sqrt (p ^ 2 + d ^ 2) : ℝ) : ℂ)) * Complex.I by push_cast; ring,
      show Complex.I * ((-s : ℝ) : ℂ) * (Real.sqrt (p ^ 2 + d ^ 2) : ℂ) =
        -((((s * Real.sqrt (p ^ 2 + d ^ 2) : ℝ) : ℂ)) * Complex.I) by push_cast; ring]
    linear_combination -(watsonCutoff (d / D) / 2) * hh
  unfold kgCutoffCosKernel kgCutoffExpKernel
  simp_rw [he]
  change (∫ d : ℝ, (watsonCutoff (d / D) *
      Complex.exp (Complex.I * (s : ℂ) * (Real.sqrt (p ^ 2 + d ^ 2) : ℂ)) +
    watsonCutoff (d / D) *
      Complex.exp (Complex.I * ((-s : ℝ) : ℂ) * (Real.sqrt (p ^ 2 + d ^ 2) : ℂ))) * (2 : ℂ)⁻¹) = _
  rw [integral_mul_const, integral_add (integrable_kgCutoffExpKernel hD p s)
    (integrable_kgCutoffExpKernel hD p (-s))]
  rfl

set_option maxHeartbeats 900000 in
lemma continuous_kgProfileGeometricWatsonP (x : ℝ) : Continuous (geometricWatsonP x) := by
  unfold geometricWatsonP
  exact continuous_const.div (by fun_prop) (fun s => (Real.sqrt_pos.mpr (by positivity)).ne')

set_option maxHeartbeats 900000 in
lemma geometricWatsonP_test_support {φ : ℝ → ℂ} {l U x s : ℝ} (hl : 0 < l)
    (hcut : ∀ P, φ P ≠ 0 → l ≤ P ∧ P ≤ U) (hs : φ (geometricWatsonP x s) ≠ 0) :
    |s| ≤ x / l := by
  have hroot : 0 < Real.sqrt (1 + s ^ 2) := Real.sqrt_pos.mpr (by positivity)
  have hm : l * Real.sqrt (1 + s ^ 2) ≤ x :=
    (le_div_iff₀ hroot).mp (hcut _ hs).1
  have hsq : Real.sqrt (1 + s ^ 2) ^ 2 = 1 + s ^ 2 := Real.sq_sqrt (by positivity)
  have habs : |s| ≤ Real.sqrt (1 + s ^ 2) := by
    nlinarith [sq_abs s, abs_nonneg s]
  exact habs.trans ((le_div_iff₀ hl).mpr (by nlinarith))

set_option maxHeartbeats 900000 in
def kgCutoffExpProfileIntegrand (φ : ℝ → ℂ) (D x s : ℝ) : ℂ :=
  (1 / (Real.pi ^ 2 * Real.sqrt (1 + s ^ 2)) : ℝ) •
    (φ (geometricWatsonP x s) * kgCutoffExpKernel D (geometricWatsonP x s) s)

set_option maxHeartbeats 900000 in
def kgCutoffCosProfileIntegrand (φ : ℝ → ℂ) (D x s : ℝ) : ℂ :=
  (1 / (Real.pi ^ 2 * Real.sqrt (1 + s ^ 2)) : ℝ) •
    (φ (geometricWatsonP x s) * kgCutoffCosKernel D (geometricWatsonP x s) |s|)

set_option maxHeartbeats 900000 in
lemma continuous_kgCutoffExpProfileIntegrand {φ : ℝ → ℂ} (hφ : Continuous φ)
    {D : ℝ} (hD : D ≠ 0) (x : ℝ) : Continuous (kgCutoffExpProfileIntegrand φ D x) := by
  have hw : Continuous (fun s : ℝ => 1 / (Real.pi ^ 2 * Real.sqrt (1 + s ^ 2))) := by
    apply Continuous.div (f := fun _ : ℝ => (1 : ℝ)) (g := fun s : ℝ => Real.pi ^ 2 * Real.sqrt (1 + s ^ 2))
      continuous_const (by fun_prop)
    intro s
    exact mul_ne_zero (pow_ne_zero _ Real.pi_ne_zero) (Real.sqrt_pos.mpr (by positivity)).ne'
  have hP : Continuous (fun s : ℝ => (geometricWatsonP x s, s)) :=
    (continuous_kgProfileGeometricWatsonP x).prodMk continuous_id
  have hK : Continuous (fun s : ℝ => kgCutoffExpKernel D (geometricWatsonP x s) s) :=
    Continuous.comp (g := fun ps : ℝ × ℝ => kgCutoffExpKernel D ps.1 ps.2)
      (f := fun s : ℝ => (geometricWatsonP x s, s)) (continuous_kgCutoffExpKernel hD) hP
  have hA : Continuous (fun s : ℝ => φ (geometricWatsonP x s)) :=
    Continuous.comp (g := φ) (f := geometricWatsonP x) hφ (continuous_kgProfileGeometricWatsonP x)
  have hB : Continuous (fun s : ℝ => φ (geometricWatsonP x s) * kgCutoffExpKernel D (geometricWatsonP x s) s) :=
    Continuous.mul hA hK
  have hC := Continuous.smul (f := fun s : ℝ => 1 / (Real.pi ^ 2 * Real.sqrt (1 + s ^ 2)))
    (g := fun s : ℝ => φ (geometricWatsonP x s) * kgCutoffExpKernel D (geometricWatsonP x s) s) hw hB
  exact hC

set_option maxHeartbeats 900000 in
lemma compact_kgCutoffExpProfileIntegrand {φ : ℝ → ℂ} {l U D x : ℝ} (hl : 0 < l)
    (hcut : ∀ P, φ P ≠ 0 → l ≤ P ∧ P ≤ U) :
    HasCompactSupport (kgCutoffExpProfileIntegrand φ D x) := by
  apply HasCompactSupport.of_support_subset_isCompact (isCompact_Icc (a := -(x / l)) (b := x / l))
  intro s hs
  apply abs_le.mp
  apply geometricWatsonP_test_support hl hcut
  intro hz
  exact hs (by simp [kgCutoffExpProfileIntegrand, hz])

set_option maxHeartbeats 900000 in
theorem integrable_cutoffSameSignWatsonProfile {φ : ℝ → ℂ} (hφ : ContDiff ℝ ∞ φ)
    {l U D x : ℝ} (hl : 0 < l) (hD : 0 < D)
    (hcut : ∀ P, φ P ≠ 0 → l ≤ P ∧ P ≤ U) (_hx : 0 < x) :
    Integrable (kgCutoffExpProfileIntegrand φ D x) :=
  (continuous_kgCutoffExpProfileIntegrand hφ.continuous hD.ne' x).integrable_of_hasCompactSupport
    (compact_kgCutoffExpProfileIntegrand hl hcut)

set_option maxHeartbeats 900000 in
lemma kgCutoffCosProfileIntegrand_eq_exp_pair {φ : ℝ → ℂ} {D : ℝ} (hD : D ≠ 0)
    (x s : ℝ) : kgCutoffCosProfileIntegrand φ D x s =
      (kgCutoffExpProfileIntegrand φ D x s + kgCutoffExpProfileIntegrand φ D x (-s)) / 2 := by
  have hP : geometricWatsonP x (-s) = geometricWatsonP x s := by simp [geometricWatsonP]
  rw [kgCutoffCosProfileIntegrand, kgCutoffCosKernel_abs, kgCutoffCosKernel_eq_exp_pair hD]
  simp only [kgCutoffExpProfileIntegrand, neg_sq, hP, Complex.real_smul]
  ring

set_option maxHeartbeats 900000 in
theorem cutoffSameSignWatsonProfile_eq_kgCutoffCosKernel {φ : ℝ → ℂ} (hφ : ContDiff ℝ ∞ φ)
    {l U D x : ℝ} (hl : 0 < l) (hD : 0 < D)
    (hcut : ∀ P, φ P ≠ 0 → l ≤ P ∧ P ≤ U) (hx : 0 < x) :
    cutoffSameSignWatsonProfile φ D x =
      ∫ s : ℝ, (1 / (Real.pi ^ 2 * Real.sqrt (1 + s ^ 2)) : ℝ) •
        (φ (geometricWatsonP x s) * kgCutoffCosKernel D (geometricWatsonP x s) |s|) := by
  change (∫ s : ℝ, kgCutoffExpProfileIntegrand φ D x s) =
    ∫ s : ℝ, kgCutoffCosProfileIntegrand φ D x s
  have hi := integrable_cutoffSameSignWatsonProfile hφ hl hD hcut hx
  simp_rw [kgCutoffCosProfileIntegrand_eq_exp_pair hD.ne' x, div_eq_mul_inv]
  rw [integral_mul_const, integral_add hi hi.comp_neg, integral_neg_eq_self]
  ring

end

end Erdos287.KuznetsovRadial
end

-- Source: Erdos287/KuznetsovRadial/SameSignSonineParameter.lean (github.com/Galuisss/erdos-287-lean) ; modified
section
namespace Erdos287.KuznetsovRadial

noncomputable section

open MeasureTheory Set Filter HolomorphicPoincare
open scoped Topology


set_option maxHeartbeats 700000 in
lemma cosineIntervalAverage_eq_unitInterval (D p s : ℝ) :
    cosineIntervalAverage (sonineBesselKernel p s) D s =
      (D * s : ℝ) • ∫ r : ℝ in 0..1,
        watsonCosineDensity (D * s * r) * sonineBesselKernel p s (s * r) := by
  have hh := intervalIntegral.smul_integral_comp_mul_left
    (f := fun r : ℝ => watsonCosineDensity (D * r) * sonineBesselKernel p s r)
    (a := 0) (b := 1) s
  simp only [mul_zero, mul_one] at hh
  rw [cosineIntervalAverage, ← hh, smul_smul]
  simp only [mul_assoc]

set_option maxHeartbeats 700000 in
theorem stronglyMeasurable_cosineIntervalAverage_parameter
    {p σ : ℝ → ℝ} (hp : Continuous p) (hσ : Continuous σ) (D : ℝ) :
    StronglyMeasurable (fun s : ℝ =>
      cosineIntervalAverage (sonineBesselKernel (p s) (σ s)) D (σ s)) := by
  have hF : Continuous (besselSeries 1) :=
    (show Differentiable ℂ (besselSeries 1) from
      fun z => (hasDerivAt_besselSeries 1 z).differentiableAt).continuous
  have harg : Continuous (fun sr : ℝ × ℝ =>
      ((-((p sr.1) ^ 2 * ((σ sr.1) ^ 2 - (σ sr.1 * sr.2) ^ 2) / 4) : ℝ) : ℂ)) := by
    fun_prop
  have hK : Continuous (fun sr : ℝ × ℝ =>
      sonineBesselKernel (p sr.1) (σ sr.1) (σ sr.1 * sr.2)) := hF.comp harg
  have hc : Continuous (fun sr : ℝ × ℝ =>
      watsonCosineDensity (D * σ sr.1 * sr.2) *
        sonineBesselKernel (p sr.1) (σ sr.1) (σ sr.1 * sr.2)) :=
    (continuous_watsonCosineDensity.comp
      ((continuous_const.mul (hσ.comp continuous_fst)).mul continuous_snd)).mul hK
  have hm := hc.stronglyMeasurable.integral_prod_right'
    (ν := volume.restrict (Ioc (0 : ℝ) 1))
  have hs := ((continuous_const : Continuous (fun _ : ℝ => D)).mul hσ).stronglyMeasurable.smul hm
  simp_rw [cosineIntervalAverage_eq_unitInterval,
    intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1)]
  exact hs

end

end Erdos287.KuznetsovRadial
end

-- Source: Erdos287/KuznetsovRadial/SameSignWatsonTail.lean (github.com/Galuisss/erdos-287-lean) ; modified
section
namespace Erdos287.KuznetsovRadial

noncomputable section

open MeasureTheory Set Filter HolomorphicPoincare DoubleHeight
open scoped Topology


set_option maxHeartbeats 700000 in
lemma continuous_geometricWatsonP (x : ℝ) : Continuous (geometricWatsonP x) := by
  exact continuous_const.div (Real.continuous_sqrt.comp (continuous_const.add (continuous_id.pow 2)))
    (fun s => (Real.sqrt_pos.mpr (by positivity : 0 < 1 + s ^ 2)).ne')

set_option maxHeartbeats 700000 in
lemma geometricWatsonP_sq_mul (x s : ℝ) :
    geometricWatsonP x s ^ 2 * (1 + s ^ 2) = x ^ 2 := by
  rw [geometricWatsonP, div_pow, Real.sq_sqrt (by positivity)]
  exact div_mul_cancel₀ _ (by positivity : (1 + s ^ 2 : ℝ) ≠ 0)

set_option maxHeartbeats 700000 in
lemma geometricWatsonP_mass_le (x s : ℝ) :
    geometricWatsonP x s ^ 2 * |s| ^ 2 ≤ x ^ 2 := by
  have hh := geometricWatsonP_sq_mul x s
  rw [sq_abs]
  nlinarith [sq_nonneg (geometricWatsonP x s)]

set_option maxHeartbeats 700000 in
lemma geometricWatsonP_sq_le (x s : ℝ) : geometricWatsonP x s ^ 2 ≤ x ^ 2 := by
  have hh := geometricWatsonP_sq_mul x s
  nlinarith [mul_nonneg (sq_nonneg (geometricWatsonP x s)) (sq_nonneg s)]

set_option maxHeartbeats 700000 in
lemma geometricWatsonP_support_bound {φ : ℝ → ℂ} {l U x : ℝ} (hl : 0 < l)
    (hcut : ∀ P, φ P ≠ 0 → l ≤ P ∧ P ≤ U) {s : ℝ}
    (hs : dilateDITest φ s x ≠ 0) : |s| ≤ x / l := by
  have hn : φ (geometricWatsonP x s) ≠ 0 := by
    intro hh
    change φ (x / Real.sqrt (1 + s ^ 2)) = 0 at hh
    exact hs (by simp only [dilateDITest, inverseWatsonRoot, hh, smul_zero])
  have hP := (hcut _ hn).1
  have hroot : 0 < Real.sqrt (1 + s ^ 2) := Real.sqrt_pos.mpr (by positivity)
  have hpx : l * Real.sqrt (1 + s ^ 2) ≤ x := (le_div_iff₀ hroot).mp hP
  have hsr : |s| ≤ Real.sqrt (1 + s ^ 2) := Real.abs_le_sqrt (by linarith)
  exact (le_div_iff₀ hl).mpr (by
    simpa only [mul_comm] using (mul_le_mul_of_nonneg_left hsr hl.le).trans hpx)

set_option maxHeartbeats 700000 in
def sameSignWatsonTail (φ : ℝ → ℂ) (D x s : ℝ) : ℂ :=
  dilateDITest φ s x * (((geometricWatsonP x s) ^ 2 * |s| : ℝ) : ℂ) *
    cosineIntervalAverage (sonineBesselKernel (geometricWatsonP x s) |s|) D |s|

set_option maxHeartbeats 700000 in
def sameSignWatsonTailLimit (φ : ℝ → ℂ) (x s : ℝ) : ℂ :=
  dilateDITest φ s x * (geometricWatsonP x s : ℂ) *
    nAtiveJNat 1 (((geometricWatsonP x s * |s| : ℝ) : ℂ))

set_option maxHeartbeats 700000 in
lemma stronglyMeasurable_sameSignWatsonTail {φ : ℝ → ℂ} (hφ : Continuous φ) (D x : ℝ) :
    StronglyMeasurable (sameSignWatsonTail φ D x) := by
  have hA := stronglyMeasurable_cosineIntervalAverage_parameter
    (continuous_geometricWatsonP x) continuous_abs D
  have hc : Continuous (fun s : ℝ => (((geometricWatsonP x s) ^ 2 * |s| : ℝ) : ℂ)) :=
    Complex.continuous_ofReal.comp (((continuous_geometricWatsonP x).pow 2).mul continuous_abs)
  exact (((continuous_dilateDITest_parameter hφ x).stronglyMeasurable.mul
    hc.stronglyMeasurable).mul hA)

set_option maxHeartbeats 700000 in
lemma sameSignWatsonTail_tendsto (φ : ℝ → ℂ) (x s : ℝ) :
    Tendsto (fun D : ℝ => sameSignWatsonTail φ D x s) atTop
      (𝓝 (sameSignWatsonTailLimit φ x s)) := by
  by_cases hs : s = 0
  · subst s
    simp only [sameSignWatsonTail, sameSignWatsonTailLimit, abs_zero, mul_zero,
      Complex.ofReal_zero, zero_mul, nAtiveJNat_eq_series, pow_one, zero_div,
      mul_zero, mul_one, tendsto_const_nhds]
  · have hh := (cosineIntervalAverage_tendsto
      (continuous_sonineBesselKernel (geometricWatsonP x s) |s|) (abs_pos.mpr hs)).const_mul
        (dilateDITest φ s x * (((geometricWatsonP x s) ^ 2 * |s| : ℝ) : ℂ))
    have he : (dilateDITest φ s x * (((geometricWatsonP x s) ^ 2 * |s| : ℝ) : ℂ)) *
        ((1 / 2 : ℂ) * sonineBesselKernel (geometricWatsonP x s) |s| 0) =
          sameSignWatsonTailLimit φ x s := by
      have hj := sonineBesselKernel_zero (geometricWatsonP x s) |s|
      dsimp only [sameSignWatsonTailLimit]
      push_cast at hj ⊢
      linear_combination dilateDITest φ s x * hj
    rw [he] at hh
    exact hh

end

end Erdos287.KuznetsovRadial
end

-- Source: Erdos287/KuznetsovRadial/SameSignWatsonTailLimit.lean (github.com/Galuisss/erdos-287-lean) ; modified
section
namespace Erdos287.KuznetsovRadial

noncomputable section

open MeasureTheory Set Filter HolomorphicPoincare DoubleHeight
open scoped Topology


set_option maxHeartbeats 700000 in
def sameSignWatsonTailBudget (l x C : ℝ) : ℝ :=
  C * (x ^ 2 * (x / l)) *
    (Real.exp (x ^ 2 / 4) * ∫ z : ℝ, ‖watsonCosineDensity z‖)

set_option maxHeartbeats 700000 in
def sameSignWatsonTailMajorant (l x C s : ℝ) : ℝ :=
  (Icc (-(x / l)) (x / l)).indicator (fun _ => sameSignWatsonTailBudget l x C) s

set_option maxHeartbeats 700000 in
lemma integrable_sameSignWatsonTailMajorant (l x C : ℝ) :
    Integrable (sameSignWatsonTailMajorant l x C) :=
  (integrableOn_const (s := Icc (-(x / l)) (x / l)) measure_Icc_lt_top.ne).integrable_indicator measurableSet_Icc

set_option maxHeartbeats 700000 in
theorem norm_sameSignWatsonTail_le {φ : ℝ → ℂ} {l U C D x : ℝ}
    (hl : 0 < l) (hD : 0 < D) (hx : 0 < x)
    (hcut : ∀ P, φ P ≠ 0 → l ≤ P ∧ P ≤ U) (hbound : ∀ P, ‖φ P‖ ≤ C) (s : ℝ) :
    ‖sameSignWatsonTail φ D x s‖ ≤ sameSignWatsonTailMajorant l x C s := by
  have hC : 0 ≤ C := (norm_nonneg (φ 0)).trans (hbound 0)
  have hB : 0 ≤ sameSignWatsonTailBudget l x C := by
    unfold sameSignWatsonTailBudget
    positivity
  by_cases hs : s ∈ Icc (-(x / l)) (x / l)
  · rw [sameSignWatsonTailMajorant, indicator_of_mem hs]
    have ha : |s| ≤ x / l := abs_le.mpr hs
    have hcoef : geometricWatsonP x s ^ 2 * |s| ≤ x ^ 2 * (x / l) :=
      mul_le_mul (geometricWatsonP_sq_le x s) ha (abs_nonneg s) (sq_nonneg x)
    have hA : ‖cosineIntervalAverage (sonineBesselKernel (geometricWatsonP x s) |s|) D |s|‖ ≤
        Real.exp (x ^ 2 / 4) * ∫ z : ℝ, ‖watsonCosineDensity z‖ :=
      norm_cosineIntervalAverage_le (continuous_sonineBesselKernel _ _) hD (abs_nonneg s)
        (fun r hr => norm_sonineBesselKernel_le_budget (abs_nonneg s) hr (geometricWatsonP_mass_le x s))
    rw [sameSignWatsonTail, norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (mul_nonneg (sq_nonneg _) (abs_nonneg _))]
    exact mul_le_mul (mul_le_mul (norm_dilateDITest_le hbound s x) hcoef
      (mul_nonneg (sq_nonneg _) (abs_nonneg _)) hC) hA (norm_nonneg _)
        (mul_nonneg hC (mul_nonneg (sq_nonneg x) (div_nonneg hx.le hl.le)))
  · have hz : dilateDITest φ s x = 0 := by
      by_contra hn
      exact hs (abs_le.mp (geometricWatsonP_support_bound hl hcut hn))
    simp only [sameSignWatsonTail, hz, zero_mul, norm_zero,
      sameSignWatsonTailMajorant, indicator_of_notMem hs, le_refl]

set_option maxHeartbeats 700000 in
theorem integrable_sameSignWatsonTail {φ : ℝ → ℂ} (hφ : Continuous φ)
    {l U D x : ℝ} (hl : 0 < l) (hD : 0 < D) (hx : 0 < x)
    (hcut : ∀ P, φ P ≠ 0 → l ≤ P ∧ P ≤ U) :
    Integrable (sameSignWatsonTail φ D x) := by
  have hc : HasCompactSupport φ :=
    HasCompactSupport.of_support_subset_isCompact isCompact_Icc (fun P hP => hcut P hP)
  obtain ⟨C, hbound⟩ := hφ.bounded_above_of_compact_support hc
  exact (integrable_sameSignWatsonTailMajorant l x C).mono'
    (stronglyMeasurable_sameSignWatsonTail hφ D x).aestronglyMeasurable
    (Eventually.of_forall (norm_sameSignWatsonTail_le hl hD hx hcut hbound))

set_option maxHeartbeats 700000 in
theorem integral_sameSignWatsonTail_tendsto {φ : ℝ → ℂ} (hφ : Continuous φ)
    {l U x : ℝ} (hl : 0 < l) (hx : 0 < x)
    (hcut : ∀ P, φ P ≠ 0 → l ≤ P ∧ P ≤ U) :
    Tendsto (fun D : ℝ => ∫ s : ℝ, sameSignWatsonTail φ D x s) atTop
      (𝓝 (∫ s : ℝ, sameSignWatsonTailLimit φ x s)) := by
  have hc : HasCompactSupport φ :=
    HasCompactSupport.of_support_subset_isCompact isCompact_Icc (fun P hP => hcut P hP)
  obtain ⟨C, hbound⟩ := hφ.bounded_above_of_compact_support hc
  exact tendsto_integral_filter_of_dominated_convergence (sameSignWatsonTailMajorant l x C)
    (Eventually.of_forall (fun D => (stronglyMeasurable_sameSignWatsonTail hφ D x).aestronglyMeasurable))
    (by filter_upwards [eventually_gt_atTop 0] with D hD
        exact Eventually.of_forall (norm_sameSignWatsonTail_le hl hD hx hcut hbound))
    (integrable_sameSignWatsonTailMajorant l x C)
    (Eventually.of_forall (sameSignWatsonTail_tendsto φ x))

end

end Erdos287.KuznetsovRadial
end

-- Source: Erdos287/KuznetsovRadial/SameSignSonineAddition.lean (github.com/Galuisss/erdos-287-lean) ; modified
section
namespace Erdos287.KuznetsovRadial

noncomputable section

open MeasureTheory Set Filter HolomorphicPoincare
open Finset.HasAntidiagonal
open scoped Topology BigOperators


set_option maxHeartbeats 900000 in
def sonineAddTerm (z w : ℂ) (q : ℕ × ℕ) : ℂ :=
  z ^ q.1 * w ^ q.2 /
    ((q.1.factorial : ℂ) * (q.2.factorial : ℂ) * ((q.1 + q.2).factorial : ℂ))

set_option maxHeartbeats 900000 in
def sonineAddMajorant (z w : ℂ) (q : ℕ × ℕ) : ℝ :=
  (‖z‖ ^ q.1 / (q.1.factorial : ℝ)) * (‖w‖ ^ q.2 / (q.2.factorial : ℝ))

set_option maxHeartbeats 900000 in
lemma summable_sonineAddMajorant (z w : ℂ) : Summable (sonineAddMajorant z w) := by
  have hz := Real.summable_pow_div_factorial ‖z‖
  have hw := Real.summable_pow_div_factorial ‖w‖
  change Summable (fun q : ℕ × ℕ =>
    (‖z‖ ^ q.1 / (q.1.factorial : ℝ)) * (‖w‖ ^ q.2 / (q.2.factorial : ℝ)))
  apply (summable_prod_of_nonneg (fun q => by positivity)).mpr
  constructor
  · intro j
    change Summable (fun k : ℕ => (‖z‖ ^ j / (j.factorial : ℝ)) *
      (‖w‖ ^ k / (k.factorial : ℝ)))
    exact hw.mul_left _
  · simp_rw [tsum_mul_left]
    exact hz.mul_right _

set_option maxHeartbeats 900000 in
lemma norm_sonineAddTerm_le (z w : ℂ) (q : ℕ × ℕ) :
    ‖sonineAddTerm z w q‖ ≤ sonineAddMajorant z w q := by
  have hf : (1 : ℝ) ≤ ((q.1 + q.2).factorial : ℝ) := by
    exact_mod_cast Nat.one_le_iff_ne_zero.mpr (Nat.factorial_ne_zero (q.1 + q.2))
  rw [sonineAddTerm, norm_div, norm_mul, norm_pow, norm_pow,
    norm_mul, norm_mul, Complex.norm_natCast, Complex.norm_natCast, Complex.norm_natCast]
  calc
    _ = sonineAddMajorant z w q / ((q.1 + q.2).factorial : ℝ) := by
      unfold sonineAddMajorant
      field_simp
    _ ≤ _ := div_le_self (by unfold sonineAddMajorant; positivity) hf

set_option maxHeartbeats 900000 in
lemma summable_norm_sonineAddTerm (z w : ℂ) :
    Summable (fun q : ℕ × ℕ => ‖sonineAddTerm z w q‖) :=
  Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (norm_sonineAddTerm_le z w)
    (summable_sonineAddMajorant z w)

set_option maxHeartbeats 900000 in
lemma sum_antidiagonal_sonineAddTerm (z w : ℂ) (n : ℕ) :
    (∑ q ∈ antidiagonal n, sonineAddTerm z w q) = natBesselSeriesTerm 0 n (z + w) := by
  have hb := (Commute.all z w).add_pow' n
  simp only [nsmul_eq_mul] at hb
  calc
    _ = (1 / ((n.factorial : ℂ) * (n.factorial : ℂ))) *
        ∑ q ∈ antidiagonal n, (n.choose q.1 : ℂ) * (z ^ q.1 * w ^ q.2) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro q hq
      have hqn : q.1 + q.2 = n := mem_antidiagonal.mp hq
      rw [← hqn, ← factorial_ratio_eq_choose]
      unfold sonineAddTerm
      have hn : ((q.1 + q.2).factorial : ℂ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero _
      field_simp
    _ = _ := by rw [← hb]; simp only [natBesselSeriesTerm, Nat.zero_add]; ring

set_option maxHeartbeats 900000 in
lemma besselSeries_zero_add_eq_tsum (z w : ℂ) :
    besselSeries 0 (z + w) = ∑' q : ℕ × ℕ, sonineAddTerm z w q := by
  rw [← tsum_antidiagonal_eq_prod (summable_norm_sonineAddTerm z w).of_norm]
  simp_rw [sum_antidiagonal_sonineAddTerm]
  rfl

set_option maxHeartbeats 900000 in
lemma sonineAddTerm_tsum_split (z w : ℂ) :
    (∑' q : ℕ × ℕ, sonineAddTerm z w q) = besselSeries 0 z +
      ∑' q : ℕ × ℕ, sonineAddTerm z w (q.1, q.2 + 1) := by
  have hf := (summable_norm_sonineAddTerm z w).of_norm
  have hinj : Function.Injective (fun q : ℕ × ℕ => (q.1, q.2 + 1)) := by
    intro a b h
    exact Prod.ext (Prod.mk.inj h).1 (Nat.add_right_cancel (Prod.mk.inj h).2)
  have ht : Summable (fun q : ℕ × ℕ => sonineAddTerm z w (q.1, q.2 + 1)) :=
    hf.comp_injective hinj
  have hz : Summable (fun j : ℕ => sonineAddTerm z w (j, 0)) :=
    hf.comp_injective (fun a b h => (Prod.mk.inj h).1)
  have he (j : ℕ) : (∑' k : ℕ, sonineAddTerm z w (j, k)) =
      sonineAddTerm z w (j, 0) + ∑' k : ℕ, sonineAddTerm z w (j, k + 1) := by
    simpa only [Finset.sum_range_one] using ((hf.prod_factor j).sum_add_tsum_nat_add 1).symm
  rw [hf.tsum_prod]
  simp_rw [he]
  rw [hz.tsum_add ht.prod, ← ht.tsum_prod]
  congr 1
  apply tsum_congr
  intro j
  simp only [sonineAddTerm, natBesselSeriesTerm, pow_zero, mul_one, Nat.add_zero,
    Nat.factorial_zero, Nat.cast_one, Nat.zero_add]

set_option maxHeartbeats 900000 in
def sonineConvolutionTerm (z w : ℂ) (q : ℕ × ℕ) (t : ℝ) : ℂ :=
  natBesselSeriesTerm 0 q.1 (z * (t : ℂ)) *
    natBesselSeriesTerm 1 q.2 (w * (1 - (t : ℂ)))

set_option maxHeartbeats 900000 in
lemma norm_sonineConvolutionTerm_le (z w : ℂ) {t : ℝ} (ht : t ∈ Icc 0 1) (q : ℕ × ℕ) :
    ‖sonineConvolutionTerm z w q t‖ ≤ sonineAddMajorant z w q := by
  have htN : ‖(t : ℂ)‖ ≤ 1 := by rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg ht.1]; exact ht.2
  have huN : ‖1 - (t : ℂ)‖ ≤ 1 := by
    rw [← Complex.ofReal_one, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (sub_nonneg.mpr ht.2)]
    linarith [ht.1]
  have hz : ‖z * (t : ℂ)‖ ≤ ‖z‖ := by rw [norm_mul]; exact mul_le_of_le_one_right (norm_nonneg _) htN
  have hw : ‖w * (1 - (t : ℂ))‖ ≤ ‖w‖ := by rw [norm_mul]; exact mul_le_of_le_one_right (norm_nonneg _) huN
  exact (norm_mul _ _).trans_le (mul_le_mul
    (norm_natBesselSeriesTerm_le 0 q.1 (norm_nonneg _) hz)
    (norm_natBesselSeriesTerm_le 1 q.2 (norm_nonneg _) hw) (norm_nonneg _) (by positivity))

set_option maxHeartbeats 900000 in
lemma integrable_sonineConvolutionTerm (z w : ℂ) (q : ℕ × ℕ) :
    IntegrableOn (sonineConvolutionTerm z w q) (Ioc 0 1) := by
  have hc : Continuous (sonineConvolutionTerm z w q) := by
    unfold sonineConvolutionTerm natBesselSeriesTerm
    fun_prop
  exact hc.continuousOn.integrableOn_Icc.mono_set Ioc_subset_Icc_self

set_option maxHeartbeats 900000 in
lemma summable_integral_norm_sonineConvolutionTerm (z w : ℂ) :
    Summable (fun q : ℕ × ℕ => ∫ t : ℝ in Ioc 0 1, ‖sonineConvolutionTerm z w q t‖) := by
  apply Summable.of_nonneg_of_le (fun _ => integral_nonneg (fun _ => norm_nonneg _)) _
    (summable_sonineAddMajorant z w)
  intro q
  calc
    _ ≤ ∫ _t : ℝ in Ioc 0 1, sonineAddMajorant z w q :=
      integral_mono_ae (integrable_sonineConvolutionTerm z w q).norm (integrableOn_const (by simp))
        (by filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
            exact norm_sonineConvolutionTerm_le z w ⟨ht.1.le, ht.2⟩ q)
    _ = _ := by simp

set_option maxHeartbeats 900000 in
lemma integral_sonineConvolutionTerm (z w : ℂ) (q : ℕ × ℕ) :
    w * (∫ t : ℝ in 0..1, sonineConvolutionTerm z w q t) =
      sonineAddTerm z w (q.1, q.2 + 1) := by
  have he : sonineConvolutionTerm z w q = fun t : ℝ =>
      (z ^ q.1 * w ^ q.2 /
        ((q.1.factorial : ℂ) * (q.1.factorial : ℂ) *
          (q.2.factorial : ℂ) * ((q.2 + 1).factorial : ℂ))) *
        ((t : ℂ) ^ q.1 * (1 - (t : ℂ)) ^ q.2) := by
    funext t
    simp only [sonineConvolutionTerm, natBesselSeriesTerm, Nat.zero_add, Nat.add_comm 1 q.2, mul_pow]
    ring
  rw [he, intervalIntegral.integral_const_mul, integral_pow_one_sub_pow_complex,
    sonineAddTerm]
  have hj : (q.1.factorial : ℂ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero _
  have hk : (q.2.factorial : ℂ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero _
  rw [show q.1 + (q.2 + 1) = q.1 + q.2 + 1 by omega, pow_succ]
  field_simp
  <;> ring

set_option maxHeartbeats 900000 in
theorem besselSeries_zero_add_sonine (z w : ℂ) :
    besselSeries 0 (z + w) = besselSeries 0 z +
      w * ∫ t : ℝ in 0..1, besselSeries 0 (z * (t : ℂ)) *
        besselSeries 1 (w * (1 - (t : ℂ))) := by
  have he {t : ℝ} (ht : t ∈ Icc 0 1) :
      (∑' q : ℕ × ℕ, sonineConvolutionTerm z w q t) =
        besselSeries 0 (z * (t : ℂ)) * besselSeries 1 (w * (1 - (t : ℂ))) := by
    have hs : Summable (fun q => ‖sonineConvolutionTerm z w q t‖) :=
      Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (norm_sonineConvolutionTerm_le z w ht)
        (summable_sonineAddMajorant z w)
    exact ((summable_besselSeries 0 _).tsum_mul_tsum (summable_besselSeries 1 _) hs.of_norm).symm
  have hi : (∫ t : ℝ in 0..1, besselSeries 0 (z * (t : ℂ)) *
      besselSeries 1 (w * (1 - (t : ℂ)))) =
        ∑' q : ℕ × ℕ, ∫ t : ℝ in 0..1, sonineConvolutionTerm z w q t := by
    simp_rw [intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1)]
    rw [integral_tsum_of_summable_integral_norm (integrable_sonineConvolutionTerm z w)
      (summable_integral_norm_sonineConvolutionTerm z w)]
    apply integral_congr_ae
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    exact (he ⟨ht.1.le, ht.2⟩).symm
  rw [besselSeries_zero_add_eq_tsum, sonineAddTerm_tsum_split, hi, ← tsum_mul_left]
  congr 1
  exact tsum_congr (fun q => (integral_sonineConvolutionTerm z w q).symm)

end

end Erdos287.KuznetsovRadial
end

-- Source: Erdos287/KuznetsovRadial/SameSignSonineRadial.lean (github.com/Galuisss/erdos-287-lean) ; modified
section
namespace Erdos287.KuznetsovRadial

noncomputable section

open MeasureTheory Set HolomorphicPoincare
open scoped Topology


set_option maxHeartbeats 700000 in
lemma besselSeries_zero_add_radial (z w : ℂ) (x : ℝ) :
    besselSeries 0 ((z + w) * (x : ℂ) ^ 2) =
      besselSeries 0 (z * (x : ℂ) ^ 2) +
        2 * w * ∫ r : ℝ in 0..x, (r : ℂ) *
          (besselSeries 0 (z * (r : ℂ) ^ 2) *
            besselSeries 1 (w * ((x : ℂ) ^ 2 - (r : ℂ) ^ 2))) := by
  let F : ℝ → ℂ := fun u => besselSeries 0 (z * (u : ℂ)) *
    besselSeries 1 (w * ((x : ℂ) ^ 2 - (u : ℂ)))
  have hB (n : ℕ) : Continuous (besselSeries n) :=
    (show Differentiable ℂ (besselSeries n) from
      fun u => (hasDerivAt_besselSeries n u).differentiableAt).continuous
  have hc : Continuous F := by
    exact ((hB 0).comp (by fun_prop)).mul ((hB 1).comp (by fun_prop))
  have hsub := intervalIntegral.integral_deriv_smul_comp
    (f := fun r : ℝ => r ^ 2) (f' := fun r => 2 * r) (g := F)
    (a := 0) (b := x)
    (fun r _ => by
      simpa only [Nat.cast_ofNat, Nat.reduceSub, pow_one] using hasDerivAt_pow 2 r)
    (by fun_prop) hc
  simp only [zero_pow (by decide : 2 ≠ 0), Function.comp_apply] at hsub
  have hscale := intervalIntegral.smul_integral_comp_mul_left (f := F) (a := 0) (b := 1) (x ^ 2)
  simp only [mul_zero, mul_one] at hscale
  have hrad : (∫ r : ℝ in 0..x, (2 * r : ℝ) • F (r ^ 2)) =
      (2 : ℂ) * ∫ r : ℝ in 0..x, (r : ℂ) *
        (besselSeries 0 (z * (r : ℂ) ^ 2) *
          besselSeries 1 (w * ((x : ℂ) ^ 2 - (r : ℂ) ^ 2))) := by
    rw [← intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_congr
    intro r _
    simp only [F, Complex.real_smul, Complex.ofReal_mul, Complex.ofReal_ofNat, Complex.ofReal_pow]
    ring
  have hadd := besselSeries_zero_add_sonine (z * (x : ℂ) ^ 2) (w * (x : ℂ) ^ 2)
  have he : (∫ t : ℝ in 0..1, besselSeries 0 (z * (x : ℂ) ^ 2 * (t : ℂ)) *
      besselSeries 1 (w * (x : ℂ) ^ 2 * (1 - (t : ℂ)))) =
        ∫ t : ℝ in 0..1, F (x ^ 2 * t) := by
    apply intervalIntegral.integral_congr
    intro t _
    simp only [F, Complex.ofReal_mul, Complex.ofReal_pow]
    congr 2 <;> ring
  rw [he] at hadd
  have hm := congrArg (fun v : ℂ => w * v) hscale
  rw [← hsub, hrad] at hm
  simp only [Complex.real_smul, Complex.ofReal_pow] at hm
  rw [show z * (x : ℂ) ^ 2 + w * (x : ℂ) ^ 2 = (z + w) * (x : ℂ) ^ 2 by ring] at hadd
  linear_combination hadd + hm

set_option maxHeartbeats 700000 in
theorem nAtiveJNat_zero_sqrt_add_one (q x : ℝ) :
    nAtiveJNat 0 (((Real.sqrt (q ^ 2 + 1) * x : ℝ) : ℂ)) =
      nAtiveJNat 0 (((q * x : ℝ) : ℂ)) -
        (1 / 2 : ℂ) * ∫ r : ℝ in 0..x, (r : ℂ) *
          (nAtiveJNat 0 (((q * r : ℝ) : ℂ)) *
            besselSeries 1 (((-(x ^ 2 - r ^ 2) / 4 : ℝ) : ℂ))) := by
  have hh := besselSeries_zero_add_radial (-((q : ℂ) ^ 2) / 4) (-1 / 4) x
  have hs : ((Real.sqrt (q ^ 2 + 1) : ℝ) : ℂ) ^ 2 = (q : ℂ) ^ 2 + 1 := by
    rw [← Complex.ofReal_pow, Real.sq_sqrt (by positivity)]
    push_cast
    rfl
  simp only [nAtiveJNat_eq_series, pow_zero, one_mul]
  have hleft : -((((Real.sqrt (q ^ 2 + 1) * x : ℝ) : ℂ)) / 2) ^ 2 =
      (-((q : ℂ) ^ 2) / 4 + -1 / 4) * (x : ℂ) ^ 2 := by
    rw [Complex.ofReal_mul]
    calc
      _ = -((Real.sqrt (q ^ 2 + 1) : ℂ) ^ 2 * (x : ℂ) ^ 2) / 4 := by ring
      _ = _ := by rw [hs]; ring
  have harg (r : ℝ) : -((((q * r : ℝ) : ℂ)) / 2) ^ 2 =
      (-((q : ℂ) ^ 2) / 4) * (r : ℂ) ^ 2 := by push_cast; ring
  have htail (r : ℝ) : (((-(x ^ 2 - r ^ 2) / 4 : ℝ) : ℂ)) =
      (-1 / 4 : ℂ) * ((x : ℂ) ^ 2 - (r : ℂ) ^ 2) := by push_cast; ring
  rw [hleft, harg]
  simp_rw [harg, htail]
  linear_combination hh

end

end Erdos287.KuznetsovRadial
end

