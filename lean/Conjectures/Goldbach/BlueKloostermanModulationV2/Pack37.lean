import Mathlib.Algebra.BigOperators.Module
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Support
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.Fourier.FourierTransformDeriv
import Mathlib.Analysis.Fourier.Inversion
import Mathlib.Analysis.Normed.Ring.InfiniteSum
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.NumberTheory.ArithmeticFunction.Moebius
import Mathlib.NumberTheory.EulerProduct.DirichletLSeries
import Conjectures.Goldbach.BlueKloostermanModulationV2.Pack04
import Conjectures.Goldbach.BlueKloostermanModulationV2.Pack07
import Conjectures.Goldbach.BlueKloostermanModulationV2.Pack23
import Conjectures.Goldbach.BlueKloostermanModulationV2.Pack26
import Conjectures.Goldbach.BlueKloostermanModulationV2.Pack29
import Conjectures.Goldbach.BlueKloostermanModulationV2.Pack30
import Conjectures.Goldbach.BlueKloostermanModulationV2.Pack35
import Conjectures.Goldbach.BlueKloostermanModulationV2.Pack36

/-
Machine-merged proof bundle for task L-goldbach-blue-kloosterman-modulation-v2 (file 37 of 64).
Contains source files adapted from the repository github.com/Galuisss/erdos-287-lean at commit 5c8d4de04cfcc78f4fe458a526186930c3f3a6ef,
licensed under the Apache License, Version 2.0. Modified: merged into one file, comments removed,
unused declarations removed, proofs repaired for toolchain v4.36.0, module-system markers removed.
The licence text is the file LICENSE at the root of this repository.
-/

-- Source: Erdos287/KuznetsovRadial/CutoffWatson.lean (github.com/Galuisss/erdos-287-lean) ; modified
section
namespace Erdos287.KuznetsovRadial

noncomputable section

open MeasureTheory Set Filter
open scoped Topology

def cutoffWatsonProduct (ν : ℂ) (P : ℝ) (χ : ℝ → ℂ) : ℂ :=
  (1 / (2 * Real.pi) : ℝ) • ∫ d : ℝ, χ d *
    (BesselTransform.K ν (watsonLeftArgument P d) * BesselTransform.K ν (watsonRightArgument P d))

lemma inverseWatsonKernel_neg (ν : ℂ) (P s : ℝ) :
    inverseWatsonKernel ν P (-s) = inverseWatsonKernel ν P s := by
  simp only [inverseWatsonKernel, inverseWatsonRoot, neg_sq]

private lemma pk19226a_integrable_cutoffWatson_double (ν : ℂ) {P : ℝ} (hP : 0 < P)
    {χ : ℝ → ℂ} (hχ : Continuous χ) (hiχ : Integrable χ) :
    Integrable (fun p : ℝ × ℝ => χ p.1 * (inverseWatsonKernel ν P p.2 *
      Complex.exp (Complex.I * (((p.1 * p.2 : ℝ)) : ℂ)))) := by
  have hiG := (inverseWatson_jet_integrable ν hP).1
  have hGc : Continuous (inverseWatsonKernel ν P) := continuous_iff_continuousAt.mpr
    (fun s => (hasDerivAt_inverseWatsonKernel ν hP s).continuousAt)
  apply (hiχ.norm.mul_prod hiG.norm).mono' (by fun_prop)
  apply Eventually.of_forall
  rintro ⟨d, s⟩
  simp only [norm_mul]
  have he : ‖Complex.exp (Complex.I * (((d * s : ℝ)) : ℂ))‖ = 1 := by simp [Complex.norm_exp]
  rw [he, mul_one]

private lemma pk19226a_cutoffWatsonProduct_eq_density_neg (ν : ℂ) {P : ℝ} (hP : 0 < P)
    {χ : ℝ → ℂ} (hχ : Continuous χ) (hiχ : Integrable χ) :
    cutoffWatsonProduct ν P χ = ∫ s : ℝ, angularFourierDensity χ (-s) * inverseWatsonKernel ν P s := by
  unfold cutoffWatsonProduct
  simp_rw [← integral_inverseWatsonKernel_phase ν hP, ← integral_const_mul]
  rw [integral_integral_swap (f := fun d s => χ d *
    (inverseWatsonKernel ν P s * Complex.exp (Complex.I * (((d * s : ℝ)) : ℂ))))
      (pk19226a_integrable_cutoffWatson_double ν hP hχ hiχ), ← integral_smul]
  apply integral_congr_ae
  apply Eventually.of_forall
  intro s
  dsimp only
  rw [angularFourierDensity_eq_integral]
  have heq (d : ℝ) : χ d * (inverseWatsonKernel ν P s *
      Complex.exp (Complex.I * (((d * s : ℝ)) : ℂ))) =
      (χ d * Complex.exp (-Complex.I * ((-s : ℝ) : ℂ) * (d : ℂ))) * inverseWatsonKernel ν P s := by
    have he : Complex.I * (((d * s : ℝ)) : ℂ) = -Complex.I * ((-s : ℝ) : ℂ) * (d : ℂ) := by
      push_cast
      ring
    rw [he]
    ring
  simp_rw [heq]
  rw [integral_mul_const]
  rw [Complex.real_smul, Complex.real_smul]
  ring

theorem cutoffWatsonProduct_eq_density (ν : ℂ) {P : ℝ} (hP : 0 < P)
    {χ : ℝ → ℂ} (hχ : Continuous χ) (hiχ : Integrable χ) :
    cutoffWatsonProduct ν P χ = ∫ s : ℝ, angularFourierDensity χ s * inverseWatsonKernel ν P s := by
  rw [pk19226a_cutoffWatsonProduct_eq_density_neg ν hP hχ hiχ]
  have h := integral_neg_eq_self
    (fun s : ℝ => angularFourierDensity χ (-s) * inverseWatsonKernel ν P s) volume
  simpa only [neg_neg, inverseWatsonKernel_neg] using h.symm

theorem angularFourierDensity_scale {D : ℝ} (hD : 0 < D) (χ : ℝ → ℂ) (s : ℝ) :
    angularFourierDensity (fun d => χ (d / D)) s = D • angularFourierDensity χ (D * s) := by
  rw [angularFourierDensity_eq_integral, angularFourierDensity_eq_integral]
  let f : ℝ → ℂ := fun d => χ (d / D) * Complex.exp (-Complex.I * (s : ℂ) * (d : ℂ))
  have hs := congrArg (fun z : ℂ => D • z) (Measure.integral_comp_mul_left f D)
  rw [smul_smul, abs_of_pos (inv_pos.mpr hD), mul_inv_cancel₀ hD.ne', one_smul] at hs
  have heq (d : ℝ) : f (D * d) = χ d * Complex.exp (-Complex.I * ((D * s : ℝ) : ℂ) * (d : ℂ)) := by
    unfold f
    rw [mul_div_cancel_left₀ _ hD.ne']
    congr 1
    congr 1
    push_cast
    ring
  simp_rw [heq] at hs
  rw [← hs, smul_comm]

theorem cutoffWatsonProduct_scale (ν : ℂ) {P D : ℝ} (hP : 0 < P) (hD : 0 < D)
    {χ : ℝ → ℂ} (hχ : Continuous χ) (hiχ : Integrable χ) :
    cutoffWatsonProduct ν P (fun d => χ (d / D)) =
      ∫ s : ℝ, angularFourierDensity χ s * inverseWatsonKernel ν P (s / D) := by
  have hi : Integrable (fun d : ℝ => χ (d / D)) := by
    simpa only [div_eq_mul_inv] using hiχ.comp_mul_right' (inv_ne_zero hD.ne')
  rw [cutoffWatsonProduct_eq_density ν hP (by fun_prop) hi]
  simp_rw [angularFourierDensity_scale hD χ]
  have hs := congrArg (fun z : ℂ => D • z) (Measure.integral_comp_mul_left
    (fun s : ℝ => angularFourierDensity χ s * inverseWatsonKernel ν P (s / D)) D)
  rw [smul_smul, abs_of_pos (inv_pos.mpr hD), mul_inv_cancel₀ hD.ne', one_smul] at hs
  rw [← hs]
  simp_rw [mul_div_cancel_left₀ _ hD.ne']
  rw [← integral_smul]
  apply integral_congr_ae
  exact Eventually.of_forall (fun s => smul_mul_assoc D (angularFourierDensity χ (D * s)) (inverseWatsonKernel ν P s))

end

end Erdos287.KuznetsovRadial
end

-- Source: Erdos287/KuznetsovRadial/InverseWatsonUniform.lean (github.com/Galuisss/erdos-287-lean) ; modified
section
namespace Erdos287.KuznetsovRadial

noncomputable section

open MeasureTheory Set Filter
open scoped Topology FourierTransform

lemma realK_order_cap {r R x : ℝ} (hx : 0 < x) (hR : |r| ≤ R) :
    SpectralKernel.K r x ≤ SpectralKernel.K R x := by
  have hR0 : 0 ≤ R := (abs_nonneg r).trans hR
  apply integral_mono (SpectralKernel.integrable_integrand r hx) (SpectralKernel.integrable_integrand R hx)
  intro u
  unfold SpectralKernel.integrand
  apply mul_le_mul_of_nonneg_left _ (Real.exp_pos _).le
  apply Real.cosh_le_cosh.mpr
  rw [abs_mul, abs_mul, abs_of_nonneg hR0]
  exact mul_le_mul_of_nonneg_right hR (abs_nonneg u)

lemma watsonBoundConstant_order_cap (ν : ℂ) {A p : ℝ} (hp : 0 < p) (hν : |ν.re| ≤ A) :
    watsonBoundConstant ν p ≤ 1 + 3 * SpectralKernel.K (A + 2) (p / 2) := by
  have h0 := realK_order_cap (half_pos hp) (hν.trans (by linarith : A ≤ A + 2))
  have h1 : abs (|ν.re| + 1) ≤ A + 2 := by rw [abs_of_nonneg (by positivity)]; linarith
  have h2 : abs (|ν.re| + 2) ≤ A + 2 := by rw [abs_of_nonneg (by positivity)]; linarith
  have hh1 := realK_order_cap (half_pos hp) h1
  have hh2 := realK_order_cap (half_pos hp) h2
  unfold watsonBoundConstant
  linarith

def inverseWatsonFourierCoefficient (A p : ℝ) : ℝ :=
  (1 + (4 * Real.pi ^ 2)⁻¹ * (p ^ 2 + 4 * p + 4)) *
    (1 + 3 * SpectralKernel.K (2 * A + 2) (p / 2)) *
      ∫ s : ℝ, Real.exp (-(p / 2) * |s|)

def inverseWatsonProductCoefficient (A p : ℝ) : ℝ :=
  (1 + (2 * Real.pi) ^ 2) * inverseWatsonFourierCoefficient A p

lemma inverseWatsonFourierCoefficient_nonnegative {A p : ℝ} (hp : 0 < p) :
    0 ≤ inverseWatsonFourierCoefficient A p := by
  have hK := BesselTransform.realK_nonneg (2 * A + 2) (p / 2)
  have hi : 0 ≤ ∫ s : ℝ, Real.exp (-(p / 2) * |s|) := integral_nonneg (fun _ => (Real.exp_pos _).le)
  unfold inverseWatsonFourierCoefficient
  positivity

lemma inverseWatsonProductCoefficient_nonnegative {A p : ℝ} (hp : 0 < p) :
    0 ≤ inverseWatsonProductCoefficient A p :=
  mul_nonneg (by positivity) (inverseWatsonFourierCoefficient_nonnegative hp)

theorem inverseWatson_fourier_uniform_bound (ν : ℂ) {A p : ℝ} (hp : 0 < p)
    (hν : |ν.re| ≤ A) (w : ℝ) :
    (1 + w ^ 2) * ‖𝓕 (inverseWatsonKernel ν p) w‖ ≤ inverseWatsonFourierCoefficient A p := by
  obtain ⟨h0, h1, h2⟩ := inverseWatson_jet_integrable ν hp
  have hE := integrable_exp_neg_abs (half_pos hp)
  have hI0 : (∫ s : ℝ, ‖inverseWatsonKernel ν p s‖) ≤
      watsonBoundConstant (2 * ν) p * ∫ s : ℝ, Real.exp (-(p / 2) * |s|) := by
    rw [← integral_const_mul]
    exact integral_mono h0.norm (hE.const_mul _) (fun s => (inverseWatson_jet_norm_bounds ν hp s).1)
  have hI2 : (∫ s : ℝ, ‖inverseWatsonSecond ν p s‖) ≤
      ((p ^ 2 + 4 * p + 4) * watsonBoundConstant (2 * ν) p) *
        ∫ s : ℝ, Real.exp (-(p / 2) * |s|) := by
    rw [← integral_const_mul]
    exact integral_mono h2.norm (hE.const_mul _) (fun s => (inverseWatson_jet_norm_bounds ν hp s).2.2)
  have hν2 : |(2 * ν).re| ≤ 2 * A := by
    have h := mul_le_mul_of_nonneg_left hν (by norm_num : (0 : ℝ) ≤ 2)
    simpa [Complex.mul_re, abs_mul] using h
  have hB := watsonBoundConstant_order_cap (2 * ν) hp hν2
  have hInv : 0 ≤ (4 * Real.pi ^ 2)⁻¹ := by positivity
  have hJ : 0 ≤ ∫ s : ℝ, Real.exp (-(p / 2) * |s|) := integral_nonneg (fun _ => (Real.exp_pos _).le)
  calc
    _ ≤ (∫ s : ℝ, ‖inverseWatsonKernel ν p s‖) +
        (4 * Real.pi ^ 2)⁻¹ * ∫ s : ℝ, ‖inverseWatsonSecond ν p s‖ :=
      fourier_two_jet_bound h0 h1 h2 (hasDerivAt_inverseWatsonKernel ν hp)
        (hasDerivAt_inverseWatsonFirst ν hp) w
    _ ≤ (watsonBoundConstant (2 * ν) p * ∫ s : ℝ, Real.exp (-(p / 2) * |s|)) +
        (4 * Real.pi ^ 2)⁻¹ * (((p ^ 2 + 4 * p + 4) * watsonBoundConstant (2 * ν) p) *
          ∫ s : ℝ, Real.exp (-(p / 2) * |s|)) :=
      (add_le_add) hI0 (mul_le_mul_of_nonneg_left hI2 hInv)
    _ = (1 + (4 * Real.pi ^ 2)⁻¹ * (p ^ 2 + 4 * p + 4)) *
        watsonBoundConstant (2 * ν) p * ∫ s : ℝ, Real.exp (-(p / 2) * |s|) := by ring
    _ ≤ _ := by
      unfold inverseWatsonFourierCoefficient
      gcongr

theorem inverseWatson_product_uniform_bound (ν : ℂ) {A p : ℝ} (hp : 0 < p)
    (hν : |ν.re| ≤ A) (d : ℝ) :
    ‖BesselTransform.K ν (watsonLeftArgument p d) * BesselTransform.K ν (watsonRightArgument p d)‖ ≤
      inverseWatsonProductCoefficient A p * (1 + d ^ 2)⁻¹ := by
  let w := -d / (2 * Real.pi)
  have hw : -2 * Real.pi * w = d := by unfold w; field_simp
  have hF : 𝓕 (inverseWatsonKernel ν p) w =
      BesselTransform.K ν (watsonLeftArgument p d) * BesselTransform.K ν (watsonRightArgument p d) := by
    rw [inverseWatsonKernel_fourier ν hp, hw]
  have hscale : 1 + d ^ 2 ≤ (1 + (2 * Real.pi) ^ 2) * (1 + w ^ 2) := by
    have hd : d = -(2 * Real.pi) * w := by nlinarith [hw]
    rw [hd]
    nlinarith [sq_nonneg (2 * Real.pi), sq_nonneg w]
  apply (le_mul_inv_iff₀ (by positivity : 0 < 1 + d ^ 2)).mpr
  rw [← hF]
  calc
    _ ≤ ((1 + (2 * Real.pi) ^ 2) * (1 + w ^ 2)) * ‖𝓕 (inverseWatsonKernel ν p) w‖ := by
      simpa only [mul_comm] using mul_le_mul_of_nonneg_right hscale (norm_nonneg (𝓕 (inverseWatsonKernel ν p) w))
    _ ≤ (1 + (2 * Real.pi) ^ 2) * inverseWatsonFourierCoefficient A p := by
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left (inverseWatson_fourier_uniform_bound ν hp hν w) (by positivity)
    _ = _ := rfl

end

end Erdos287.KuznetsovRadial
end

-- Source: Erdos287/KuznetsovRadial/InverseWatsonProfile.lean (github.com/Galuisss/erdos-287-lean) ; modified
section
namespace Erdos287.KuznetsovRadial

noncomputable section

open MeasureTheory Set Filter
open scoped Topology

variable {KSpace : Type*} [TopologicalSpace KSpace] [CompactSpace KSpace]

def doubleOrderCoordinate (q : C(KSpace, ℝ)) : C(KSpace, ℝ) :=
  (4 : ℝ) • q - ContinuousMap.const KSpace (3 / 4)

lemma doubleOrderCoordinate_apply (q : C(KSpace, ℝ)) (r : KSpace) :
    doubleOrderCoordinate q r = 4 * q r - 3 / 4 := rfl

lemma spectralOrder_double (r : ℝ) : spectralOrder (4 * r - 3 / 4) = 2 * spectralOrder r := by
  unfold spectralOrder
  rw [show 1 / 4 - (4 * r - 3 / 4) = 4 * (1 / 4 - r) by ring,
    show 4 * r - 3 / 4 - 1 / 4 = 4 * (r - 1 / 4) by ring,
    Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 4), Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 4)]
  norm_num
  push_cast
  ring

def inverseWatsonProductProfile (q : C(KSpace, ℝ)) (P d : ℝ) : C(KSpace, ℝ) :=
  kProfile q (watsonLeftArgument P d) * kProfile q (watsonRightArgument P d)

theorem continuous_inverseWatsonProductProfile (q : C(KSpace, ℝ)) {P : ℝ} (hP : 0 < P) :
    Continuous (inverseWatsonProductProfile q P) := by
  have hL : Continuous (fun d : ℝ => kProfile q (watsonLeftArgument P d)) := by
    apply continuous_iff_continuousAt.mpr
    intro d
    exact ContinuousAt.comp (f := watsonLeftArgument P) (x := d)
      (hasDerivAt_kProfile q (watson_product_arguments hP d).1).continuousAt
      (by unfold watsonLeftArgument; fun_prop)
  have hR : Continuous (fun d : ℝ => kProfile q (watsonRightArgument P d)) := by
    apply continuous_iff_continuousAt.mpr
    intro d
    exact ContinuousAt.comp (f := watsonRightArgument P) (x := d)
      (hasDerivAt_kProfile q (watson_product_arguments hP d).2.1).continuousAt
      (by unfold watsonRightArgument; fun_prop)
  exact hL.mul hR

lemma inverseWatsonProductProfile_apply (q : C(KSpace, ℝ)) {P : ℝ} (hP : 0 < P)
    (d : ℝ) (r : KSpace) :
    inverseWatsonProductProfile q P d r =
      (BesselTransform.K (spectralOrder (q r)) (watsonLeftArgument P d) *
        BesselTransform.K (spectralOrder (q r)) (watsonRightArgument P d)).re := by
  obtain ⟨hL, hR, _, _⟩ := watson_product_arguments hP d
  rw [inverseWatsonProductProfile, ContinuousMap.mul_apply, kProfile_apply q hL r,
    kProfile_apply q hR r]
  have hc : (((BesselTransform.K (spectralOrder (q r)) (watsonLeftArgument P d)).re *
      (BesselTransform.K (spectralOrder (q r)) (watsonRightArgument P d)).re : ℝ) : ℂ) =
      BesselTransform.K (spectralOrder (q r)) (watsonLeftArgument P d) *
        BesselTransform.K (spectralOrder (q r)) (watsonRightArgument P d) := by
    rw [Complex.ofReal_mul, K_spectralOrder_real, K_spectralOrder_real]
  simpa only [Complex.ofReal_re] using congrArg Complex.re hc

theorem norm_inverseWatsonProductProfile (q : C(KSpace, ℝ)) {P : ℝ} (hP : 0 < P) (d : ℝ) :
    ‖inverseWatsonProductProfile q P d‖ ≤
      inverseWatsonProductCoefficient (profileOrderBound q) P * (1 + d ^ 2)⁻¹ := by
  apply (ContinuousMap.norm_le _ (mul_nonneg (inverseWatsonProductCoefficient_nonnegative hP)
    (by positivity))).mpr
  intro r
  rw [inverseWatsonProductProfile_apply q hP d r]
  exact (Complex.abs_re_le_norm _).trans
    (inverseWatson_product_uniform_bound (spectralOrder (q r)) hP (spectralOrder_re_bound q r) d)

theorem integrable_inverseWatsonProductProfile (q : C(KSpace, ℝ)) {P : ℝ} (hP : 0 < P) :
    Integrable (inverseWatsonProductProfile q P) := by
  apply (integrable_inv_one_add_sq.const_mul (inverseWatsonProductCoefficient (profileOrderBound q) P)).mono'
    (continuous_inverseWatsonProductProfile q hP).aestronglyMeasurable
  exact Eventually.of_forall (norm_inverseWatsonProductProfile q hP)

end

end Erdos287.KuznetsovRadial
end

-- Source: Erdos287/KuznetsovRadial/InverseWatsonOperator.lean (github.com/Galuisss/erdos-287-lean) ; modified
section
namespace Erdos287.KuznetsovRadial

noncomputable section

open MeasureTheory Set Filter SpectralResolution
open scoped Topology

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

end

end Erdos287.KuznetsovRadial
end

-- Source: Erdos287/KuznetsovRadial/KAdditionDerivative.lean (github.com/Galuisss/erdos-287-lean) ; modified
section
namespace Erdos287.KuznetsovRadial

noncomputable section

open MeasureTheory Set Filter
open scoped Topology

private lemma pke85587_linear_mul_exp_neg_le {a r : ℝ} (ha : 0 < a) (hr : 0 ≤ r) :
    r * Real.exp (-a * r) ≤ 1 / a := by
  have hh := mul_le_mul_of_nonneg_right (Real.add_one_le_exp (a * r))
    (Real.exp_pos (-a * r)).le
  have he : Real.exp (a * r) * Real.exp (-a * r) = 1 := by
    rw [← Real.exp_add, show a * r + -a * r = 0 by ring, Real.exp_zero]
  rw [he] at hh
  apply (le_div_iff₀ ha).mpr
  nlinarith [Real.exp_pos (-a * r)]

def kAdditionDerivativeIntegrand (x y θ t : ℝ) : ℂ :=
  (-2 * (t : ℂ)) * (weightedImaginaryK x θ t * weightedImaginaryK y θ t)

lemma kAdditionDerivative_uniform_bound {x y θ α δ : ℝ} (hx : 0 < x) (hy : 0 < y)
    (hδ : 0 ≤ δ) (hδpi : δ < Real.pi / 2) (hθα : |θ| ≤ α) (hαδ : α < δ) (t : ℝ) :
    ‖kAdditionDerivativeIntegrand x y θ t‖ ≤
      (2 * (SpectralKernel.K 0 (x * Real.cos δ) * SpectralKernel.K 0 (y * Real.cos δ)) /
        (δ - α)) * Real.exp (-(δ - α) * |t|) := by
  let C := SpectralKernel.K 0 (x * Real.cos δ) * SpectralKernel.K 0 (y * Real.cos δ)
  have hC : 0 ≤ C := mul_nonneg (BesselTransform.realK_nonneg _ _) (BesselTransform.realK_nonneg _ _)
  have hgap : 0 < δ - α := sub_pos.mpr hαδ
  rw [kAdditionDerivativeIntegrand, norm_mul]
  have hnorm : ‖(-2 : ℂ) * (t : ℂ)‖ = 2 * |t| := by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    norm_num
  rw [hnorm]
  calc
    _ ≤ (2 * |t|) * (C * Real.exp (-(2 * (δ - α)) * |t|)) :=
      mul_le_mul_of_nonneg_left (norm_weightedImaginaryK_product_le hx hy hδ hδpi hθα hαδ t)
        (by positivity)
    _ = (2 * C) * (|t| * Real.exp (-(δ - α) * |t|)) * Real.exp (-(δ - α) * |t|) := by
      rw [show -(2 * (δ - α)) * |t| = -(δ - α) * |t| + -(δ - α) * |t| by ring,
        Real.exp_add]
      ring
    _ ≤ (2 * C) * (1 / (δ - α)) * Real.exp (-(δ - α) * |t|) := by
      gcongr
      exact pke85587_linear_mul_exp_neg_le hgap (abs_nonneg t)
    _ = _ := by unfold C; ring

end

end Erdos287.KuznetsovRadial
end

-- Source: Erdos287/KuznetsovRadial/KLTransform.lean (github.com/Galuisss/erdos-287-lean) ; modified
section
namespace Erdos287.KuznetsovRadial

noncomputable section

open MeasureTheory Set Filter
open scoped Topology

def klHeightDensity (f : ℝ → ℂ) (y : ℝ) : ℂ := (1 / y : ℝ) • f y

theorem klHeightDensity_integrable {f : ℝ → ℂ} (hf : Continuous f) {l U : ℝ} (hl : 0 < l)
    (hcut : ∀ y, f y ≠ 0 → l ≤ y ∧ y ≤ U) :
    IntegrableOn (klHeightDensity f) (Ioi (0 : ℝ)) := by
  apply (integrable_comp_exp _).mp
  have hi := integrable_probe_exp hf hl hcut
  apply hi.congr
  apply Eventually.of_forall
  intro R
  simp only [klHeightDensity, smul_smul]
  rw [show Real.exp R * (1 / Real.exp R) = 1 by field_simp, one_smul]

lemma realK_antitone_argument (r : ℝ) {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    SpectralKernel.K r b ≤ SpectralKernel.K r a := by
  apply integral_mono (SpectralKernel.integrable_integrand r (ha.trans_le hab))
    (SpectralKernel.integrable_integrand r ha)
  intro u
  unfold SpectralKernel.integrand
  apply mul_le_mul_of_nonneg_right _ (Real.cosh_pos _).le
  apply Real.exp_le_exp.mpr
  nlinarith [mul_le_mul_of_nonneg_right hab (Real.cosh_pos u).le]

end

end Erdos287.KuznetsovRadial
end

-- Source: Erdos287/KuznetsovRadial/KTestProfile.lean (github.com/Galuisss/erdos-287-lean) ; modified
section
namespace Erdos287.KuznetsovRadial

noncomputable section

open MeasureTheory Set Filter SpectralResolution
open scoped Topology

variable {KSpace : Type*} [TopologicalSpace KSpace] [CompactSpace KSpace]

def kTestIntegrand (q : C(KSpace, ℝ)) (φ : ℝ → ℂ) (P : ℝ) : C(KSpace, ℂ) :=
  (1 / P : ℝ) • (φ P • complexifyProfile (kProfile q P))

def kTestProfile (q : C(KSpace, ℝ)) (φ : ℝ → ℂ) : C(KSpace, ℂ) :=
  ∫ P in Ioi (0 : ℝ), kTestIntegrand q φ P

def diTestProfile (q : C(KSpace, ℝ)) (φ : ℝ → ℂ) : C(KSpace, ℂ) :=
  (2 : ℝ) • kTestProfile (doubleOrderCoordinate q) φ

lemma integrable_kTestIntegrand (q : C(KSpace, ℝ)) {φ : ℝ → ℂ} (hφ : Continuous φ)
    {l U : ℝ} (hl : 0 < l) (hcut : ∀ P, φ P ≠ 0 → l ≤ P ∧ P ≤ U) :
    IntegrableOn (kTestIntegrand q φ) (Ioi (0 : ℝ)) := by
  have hK : ContinuousOn (kProfile q) (Icc l U) := by
    intro P hP
    exact (hasDerivAt_kProfile q (hl.trans_le hP.1)).continuousAt.continuousWithinAt
  have hquot : ContinuousOn (fun P : ℝ => 1 / P) (Icc l U) :=
    continuousOn_const.div continuous_id.continuousOn (fun P hP => (hl.trans_le hP.1).ne')
  have hh : ContinuousOn (kTestIntegrand q φ) (Icc l U) :=
    hquot.smul (hφ.continuousOn.smul (complexifyProfile.continuous.comp_continuousOn hK))
  apply (hh.integrableOn_compact isCompact_Icc).of_forall_sdiff_eq_zero measurableSet_Ioi
  rintro P ⟨_, hP⟩
  have hz : φ P = 0 := by by_contra hn; exact hP (hcut P hn)
  simp only [kTestIntegrand, hz, zero_smul, smul_zero]

lemma kTestProfile_apply (q : C(KSpace, ℝ)) {φ : ℝ → ℂ} (hφ : Continuous φ)
    {l U : ℝ} (hl : 0 < l) (hcut : ∀ P, φ P ≠ 0 → l ≤ P ∧ P ≤ U) (r : KSpace) :
    kTestProfile q φ r = ∫ P in Ioi (0 : ℝ), (1 / P : ℝ) •
      (φ P * ((BesselTransform.K (spectralOrder (q r)) P).re : ℂ)) := by
  rw [kTestProfile, ContinuousMap.integral_apply (integrable_kTestIntegrand q hφ hl hcut)]
  apply setIntegral_congr_fun measurableSet_Ioi
  intro P hP
  simp only [kTestIntegrand, ContinuousMap.smul_apply, complexifyProfile_apply,
    kProfile_apply q hP r, smul_eq_mul]

lemma kTestProfile_eq_nAtiveProbeProfile (q : C(KSpace, ℝ)) {φ : ℝ → ℂ} (hφ : Continuous φ)
    {l U : ℝ} (hl : 0 < l) (hcut : ∀ P, φ P ≠ 0 → l ≤ P ∧ P ≤ U) :
    kTestProfile q φ = nAtiveProbeProfile q (fun s => φ (2 * Real.pi * s)) := by
  have hscale : 0 < 2 * Real.pi := by positivity
  have hscaledcut (s : ℝ) (hs : φ (2 * Real.pi * s) ≠ 0) :
      l / (2 * Real.pi) ≤ s ∧ s ≤ U / (2 * Real.pi) := by
    have h := hcut (2 * Real.pi * s) hs
    exact ⟨(div_le_iff₀ hscale).mpr (by linarith), (le_div_iff₀ hscale).mpr (by linarith)⟩
  ext r
  have hscaledcont : Continuous (fun s : ℝ => φ (2 * Real.pi * s)) := by fun_prop
  rw [kTestProfile_apply q hφ hl hcut r,
    nAtiveProbeProfile_apply q hscaledcont (div_pos hl hscale) hscaledcut r]
  exact (SpectralProbe.complex_logIntegral_dilate
    (fun P => φ P * ((BesselTransform.K (spectralOrder (q r)) P).re : ℂ)) hscale).symm

theorem diTestProfile_apply (q : C(KSpace, ℝ)) {φ : ℝ → ℂ} (hφ : Continuous φ)
    {l U : ℝ} (hl : 0 < l) (hcut : ∀ P, φ P ≠ 0 → l ≤ P ∧ P ≤ U) (r : KSpace) :
    diTestProfile q φ r = 2 * ∫ P in Ioi (0 : ℝ), BesselTransform.K (2 * spectralOrder (q r)) P *
      (φ P / (P : ℂ)) := by
  rw [diTestProfile, ContinuousMap.smul_apply,
    kTestProfile_apply (doubleOrderCoordinate q) hφ hl hcut r]
  simp only [doubleOrderCoordinate_apply, spectralOrder_double]
  rw [RCLike.real_smul_eq_coe_smul (K := ℂ)]
  norm_num only [smul_eq_mul, Complex.ofReal_ofNat]
  congr 1
  apply setIntegral_congr_fun measurableSet_Ioi
  intro P _
  dsimp only
  have hreal : ((BesselTransform.K (2 * spectralOrder (q r)) P).re : ℂ) =
      BesselTransform.K (2 * spectralOrder (q r)) P := by
    rw [← spectralOrder_double]
    exact K_spectralOrder_real _ _
  rw [Complex.real_smul, hreal]
  push_cast
  ring

section Operators

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

end Operators

end

end Erdos287.KuznetsovRadial
end

-- Source: Erdos287/KuznetsovRadial/CutoffWatsonProfile.lean (github.com/Galuisss/erdos-287-lean) ; modified
section
namespace Erdos287.KuznetsovRadial

noncomputable section

open MeasureTheory Set Filter
open scoped Topology

variable {KSpace : Type*} [TopologicalSpace KSpace] [CompactSpace KSpace]

lemma norm_complexifyProfile_le (f : C(KSpace, ℝ)) : ‖complexifyProfile f‖ ≤ ‖f‖ := by
  apply (ContinuousMap.norm_le _ (norm_nonneg f)).mpr
  intro r
  simpa only [complexifyProfile_apply, Complex.norm_real] using f.norm_coe_le_norm r

def inverseWatsonKernelProfile (q : C(KSpace, ℝ)) (P s : ℝ) : C(KSpace, ℝ) :=
  (1 / inverseWatsonRoot s : ℝ) •
    kProfile (doubleOrderCoordinate q) (P * inverseWatsonRoot s)

theorem continuous_inverseWatsonKernelProfile (q : C(KSpace, ℝ)) {P : ℝ} (hP : 0 < P) :
    Continuous (inverseWatsonKernelProfile q P) := by
  have hroot : Continuous inverseWatsonRoot := by unfold inverseWatsonRoot; fun_prop
  have harg : Continuous (fun s : ℝ => P * inverseWatsonRoot s) := continuous_const.mul hroot
  have hK : Continuous (fun s : ℝ => kProfile (doubleOrderCoordinate q) (P * inverseWatsonRoot s)) := by
    apply continuous_iff_continuousAt.mpr
    intro s
    exact ContinuousAt.comp (f := fun s : ℝ => P * inverseWatsonRoot s) (x := s)
      (hasDerivAt_kProfile (doubleOrderCoordinate q) (mul_pos hP (inverseWatsonRoot_pos s))).continuousAt harg.continuousAt
  exact (continuous_const.div hroot (fun s => (inverseWatsonRoot_pos s).ne')).smul hK

theorem norm_inverseWatsonKernelProfile (q : C(KSpace, ℝ)) {P : ℝ} (hP : 0 < P) (s : ℝ) :
    ‖inverseWatsonKernelProfile q P s‖ ≤ SpectralKernel.K (profileOrderBound (doubleOrderCoordinate q)) P := by
  have hz := inverseWatsonRoot_pos s
  have hz1 := inverseWatsonRoot_ge_one s
  have hk := (norm_kProfile_le (doubleOrderCoordinate q) (mul_pos hP hz)).trans
    (realK_antitone_argument _ hP (le_mul_of_one_le_right hP.le hz1))
  rw [inverseWatsonKernelProfile, norm_smul, Real.norm_eq_abs, abs_of_pos (one_div_pos.mpr hz)]
  calc
    _ ≤ 1 * SpectralKernel.K (profileOrderBound (doubleOrderCoordinate q)) P := by
      exact mul_le_mul ((div_le_one hz).mpr hz1) hk (norm_nonneg _) zero_le_one
    _ = _ := one_mul _

lemma complexify_inverseWatsonProductProfile (q : C(KSpace, ℝ)) {P : ℝ} (hP : 0 < P)
    (d : ℝ) (r : KSpace) :
    complexifyProfile (inverseWatsonProductProfile q P d) r =
      BesselTransform.K (spectralOrder (q r)) (watsonLeftArgument P d) *
        BesselTransform.K (spectralOrder (q r)) (watsonRightArgument P d) := by
  obtain ⟨hL, hR, _, _⟩ := watson_product_arguments hP d
  rw [complexifyProfile_apply, inverseWatsonProductProfile, ContinuousMap.mul_apply,
    kProfile_apply q hL r, kProfile_apply q hR r, Complex.ofReal_mul,
    K_spectralOrder_real, K_spectralOrder_real]

lemma complexify_inverseWatsonKernelProfile (q : C(KSpace, ℝ)) {P : ℝ} (hP : 0 < P)
    (s : ℝ) (r : KSpace) :
    complexifyProfile (inverseWatsonKernelProfile q P s) r =
      inverseWatsonKernel (spectralOrder (q r)) P s := by
  rw [complexifyProfile_apply, inverseWatsonKernelProfile, ContinuousMap.smul_apply,
    kProfile_apply _ (mul_pos hP (inverseWatsonRoot_pos s)) r, doubleOrderCoordinate_apply,
    spectralOrder_double]
  have hreal : ((BesselTransform.K (2 * spectralOrder (q r)) (P * inverseWatsonRoot s)).re : ℂ) =
      BesselTransform.K (2 * spectralOrder (q r)) (P * inverseWatsonRoot s) := by
    rw [← spectralOrder_double]
    exact K_spectralOrder_real _ _
  simp only [smul_eq_mul, Complex.ofReal_mul, Complex.ofReal_div, Complex.ofReal_one]
  rw [hreal, inverseWatsonKernel]
  ring

def cutoffWatsonProductProfile (q : C(KSpace, ℝ)) (P D : ℝ) : C(KSpace, ℂ) :=
  (1 / (2 * Real.pi) : ℝ) • ∫ d : ℝ,
    watsonCutoff (d / D) • complexifyProfile (inverseWatsonProductProfile q P d)

lemma integrable_cutoffWatsonProfile (q : C(KSpace, ℝ)) {P : ℝ} (hP : 0 < P) (D : ℝ) :
    Integrable (fun d : ℝ => watsonCutoff (d / D) • complexifyProfile (inverseWatsonProductProfile q P d)) := by
  have hi := complexifyProfile.integrable_comp (integrable_inverseWatsonProductProfile q hP)
  have hcont : Continuous (fun d : ℝ => watsonCutoff (d / D)) :=
    watsonCutoff_contDiff.continuous.comp (continuous_id.div_const D)
  apply hi.norm.mono' (hcont.aestronglyMeasurable.smul hi.aestronglyMeasurable)
  apply Eventually.of_forall
  intro d
  simp only [Pi.smul_apply']
  rw [norm_smul]
  exact mul_le_of_le_one_left (norm_nonneg _) (watsonCutoff_norm_le_one (d / D))

lemma integrable_cutoffWatson_frequency (q : C(KSpace, ℝ)) {P : ℝ} (hP : 0 < P) (D : ℝ) :
    Integrable (fun s : ℝ => watsonCutoffDensity s • complexifyProfile (inverseWatsonKernelProfile q P (s / D))) := by
  have hcont : Continuous (fun s : ℝ => complexifyProfile (inverseWatsonKernelProfile q P (s / D))) :=
    complexifyProfile.continuous.comp ((continuous_inverseWatsonKernelProfile q hP).comp (continuous_id.div_const D))
  apply (watsonCutoffDensity_integrable.norm.mul_const
    (SpectralKernel.K (profileOrderBound (doubleOrderCoordinate q)) P)).mono'
      (watsonCutoffDensity_integrable.aestronglyMeasurable.smul hcont.aestronglyMeasurable)
  apply Eventually.of_forall
  intro s
  simp only [Pi.smul_apply']
  rw [norm_smul]
  exact mul_le_mul_of_nonneg_left ((norm_complexifyProfile_le _).trans
    (norm_inverseWatsonKernelProfile q hP (s / D))) (norm_nonneg _)

theorem cutoffWatsonProductProfile_eq_density (q : C(KSpace, ℝ)) {P D : ℝ} (hP : 0 < P) (hD : 0 < D) :
    cutoffWatsonProductProfile q P D = ∫ s : ℝ,
      watsonCutoffDensity s • complexifyProfile (inverseWatsonKernelProfile q P (s / D)) := by
  ext r
  rw [cutoffWatsonProductProfile, ContinuousMap.smul_apply,
    ContinuousMap.integral_apply (integrable_cutoffWatsonProfile q hP D),
    ContinuousMap.integral_apply (integrable_cutoffWatson_frequency q hP D)]
  simp only [ContinuousMap.smul_apply, complexify_inverseWatsonProductProfile q hP,
    complexify_inverseWatsonKernelProfile q hP, smul_eq_mul, watsonCutoffDensity]
  exact cutoffWatsonProduct_scale (spectralOrder (q r)) hP hD watsonCutoff_contDiff.continuous watsonCutoff_integrable

end

end Erdos287.KuznetsovRadial
end

-- Source: Erdos287/KuznetsovRadial/DITestDilation.lean (github.com/Galuisss/erdos-287-lean) ; modified
section
namespace Erdos287.KuznetsovRadial

noncomputable section

open MeasureTheory Set Filter
open scoped Topology


variable {KSpace : Type*} [TopologicalSpace KSpace] [CompactSpace KSpace]

set_option maxHeartbeats 800000 in
def dilateDITest (φ : ℝ → ℂ) (s x : ℝ) : ℂ :=
  (1 / inverseWatsonRoot s : ℝ) • φ (x / inverseWatsonRoot s)

set_option maxHeartbeats 800000 in
lemma dilateDITest_continuous {φ : ℝ → ℂ} (hφ : Continuous φ) (s : ℝ) :
    Continuous (dilateDITest φ s) := by
  exact (continuous_const : Continuous (fun _ : ℝ => (1 / inverseWatsonRoot s : ℝ))).smul
    (hφ.comp (continuous_id.div_const (inverseWatsonRoot s)))

set_option maxHeartbeats 800000 in
lemma dilateDITest_support {φ : ℝ → ℂ} {l U : ℝ}
    (hcut : ∀ P, φ P ≠ 0 → l ≤ P ∧ P ≤ U) (s x : ℝ) (hx : dilateDITest φ s x ≠ 0) :
    l * inverseWatsonRoot s ≤ x ∧ x ≤ U * inverseWatsonRoot s := by
  have hn : φ (x / inverseWatsonRoot s) ≠ 0 := by
    intro h
    exact hx (by simp only [dilateDITest, h, smul_zero])
  have hh := hcut (x / inverseWatsonRoot s) hn
  exact ⟨(le_div_iff₀ (inverseWatsonRoot_pos s)).mp hh.1,
    (div_le_iff₀ (inverseWatsonRoot_pos s)).mp hh.2⟩

set_option maxHeartbeats 800000 in
theorem kTestProfile_dilate (q : C(KSpace, ℝ)) (φ : ℝ → ℂ) (s : ℝ) :
    kTestProfile (doubleOrderCoordinate q) (dilateDITest φ s) =
      ∫ P in Ioi (0 : ℝ), klHeightDensity φ P • complexifyProfile (inverseWatsonKernelProfile q P s) := by
  let c := inverseWatsonRoot s
  have hc : 0 < c := inverseWatsonRoot_pos s
  have hs := integral_comp_mul_left_Ioi' (kTestIntegrand (doubleOrderCoordinate q) (dilateDITest φ s)) 0 hc
  simp only [mul_zero] at hs
  rw [kTestProfile, ← hs, ← integral_smul]
  apply setIntegral_congr_fun measurableSet_Ioi
  intro P hP
  dsimp only
  apply ContinuousMap.ext
  intro r
  simp only [kTestIntegrand, dilateDITest, inverseWatsonKernelProfile, klHeightDensity,
    ContinuousMap.smul_apply, complexifyProfile_apply, Complex.real_smul, smul_eq_mul,
    Complex.ofReal_mul, Complex.ofReal_div, Complex.ofReal_one]
  dsimp only [c]
  rw [mul_div_cancel_left₀ _ hc.ne', show P * inverseWatsonRoot s = inverseWatsonRoot s * P by ring]
  field_simp

set_option maxHeartbeats 800000 in
lemma integrable_dilatedKTestIntegrand (q : C(KSpace, ℝ)) {φ : ℝ → ℂ} (hφ : Continuous φ)
    {l U : ℝ} (hl : 0 < l) (hcut : ∀ P, φ P ≠ 0 → l ≤ P ∧ P ≤ U) (s : ℝ) :
    IntegrableOn (fun P => klHeightDensity φ P • complexifyProfile (inverseWatsonKernelProfile q P s))
      (Ioi (0 : ℝ)) := by
  have hk : ContinuousOn (fun P : ℝ => kProfile (doubleOrderCoordinate q) (P * inverseWatsonRoot s)) (Icc l U) := by
    intro P hP
    exact ContinuousAt.comp (f := fun P : ℝ => P * inverseWatsonRoot s) (x := P)
      (hasDerivAt_kProfile (doubleOrderCoordinate q)
        (mul_pos (hl.trans_le hP.1) (inverseWatsonRoot_pos s))).continuousAt
      (by fun_prop) |>.continuousWithinAt
  have hquot : ContinuousOn (fun P : ℝ => 1 / P) (Icc l U) :=
    continuousOn_const.div continuous_id.continuousOn (fun P hP => (hl.trans_le hP.1).ne')
  have hG : ContinuousOn (fun P : ℝ => complexifyProfile (inverseWatsonKernelProfile q P s)) (Icc l U) := by
    exact complexifyProfile.continuous.comp_continuousOn
      ((continuousOn_const : ContinuousOn (fun _ : ℝ => (1 / inverseWatsonRoot s : ℝ)) (Icc l U)).smul hk)
  have hh : ContinuousOn (fun P => klHeightDensity φ P • complexifyProfile (inverseWatsonKernelProfile q P s)) (Icc l U) :=
    (hquot.smul hφ.continuousOn).smul hG
  apply (hh.integrableOn_compact isCompact_Icc).of_forall_sdiff_eq_zero measurableSet_Ioi
  rintro P ⟨_, hP⟩
  have hz : φ P = 0 := by by_contra hn; exact hP (hcut P hn)
  simp only [klHeightDensity, hz, smul_zero, zero_smul]

set_option maxHeartbeats 800000 in
lemma norm_dilatedKTestIntegrand (q : C(KSpace, ℝ)) {φ : ℝ → ℂ} {l U : ℝ} (hl : 0 < l)
    (hcut : ∀ P, φ P ≠ 0 → l ≤ P ∧ P ≤ U) (s : ℝ) {P : ℝ} (hP : 0 < P) :
    ‖klHeightDensity φ P • complexifyProfile (inverseWatsonKernelProfile q P s)‖ ≤
      ‖klHeightDensity φ P‖ * SpectralKernel.K (profileOrderBound (doubleOrderCoordinate q)) l := by
  by_cases hz : φ P = 0
  · simp only [klHeightDensity, hz, smul_zero, zero_smul, norm_zero, zero_mul, le_refl]
  rw [norm_smul]
  apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
  exact (norm_complexifyProfile_le _).trans ((norm_inverseWatsonKernelProfile q hP s).trans
    (realK_antitone_argument _ hl (hcut P hz).1))

set_option maxHeartbeats 800000 in
theorem continuous_kTestProfile_dilate (q : C(KSpace, ℝ)) {φ : ℝ → ℂ} (hφ : Continuous φ)
    {l U : ℝ} (hl : 0 < l) (hcut : ∀ P, φ P ≠ 0 → l ≤ P ∧ P ≤ U) :
    Continuous (fun s : ℝ => kTestProfile (doubleOrderCoordinate q) (dilateDITest φ s)) := by
  simp_rw [kTestProfile_dilate]
  apply continuous_of_dominated
    (bound := fun P => ‖klHeightDensity φ P‖ * SpectralKernel.K (profileOrderBound (doubleOrderCoordinate q)) l)
  · intro s
    exact (integrable_dilatedKTestIntegrand q hφ hl hcut s).aestronglyMeasurable
  · intro s
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with P hP
    exact norm_dilatedKTestIntegrand q hl hcut s hP
  · exact (klHeightDensity_integrable hφ hl hcut).norm.mul_const _
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with P hP
    exact (continuous_const : Continuous (fun _ : ℝ => klHeightDensity φ P)).smul
      (complexifyProfile.continuous.comp (continuous_inverseWatsonKernelProfile q hP))

set_option maxHeartbeats 800000 in
theorem norm_kTestProfile_dilate (q : C(KSpace, ℝ)) {φ : ℝ → ℂ} (hφ : Continuous φ)
    {l U : ℝ} (hl : 0 < l) (hcut : ∀ P, φ P ≠ 0 → l ≤ P ∧ P ≤ U) (s : ℝ) :
    ‖kTestProfile (doubleOrderCoordinate q) (dilateDITest φ s)‖ ≤
      (∫ P in Ioi (0 : ℝ), ‖klHeightDensity φ P‖) *
        SpectralKernel.K (profileOrderBound (doubleOrderCoordinate q)) l := by
  rw [kTestProfile_dilate, ← integral_mul_const]
  apply norm_integral_le_of_norm_le ((klHeightDensity_integrable hφ hl hcut).norm.mul_const _)
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with P hP
  exact norm_dilatedKTestIntegrand q hl hcut s hP

set_option maxHeartbeats 800000 in
lemma dilateDITest_zero (φ : ℝ → ℂ) : dilateDITest φ 0 = φ := by
  ext x
  simp only [dilateDITest, inverseWatsonRoot, zero_pow (by decide : (2 : ℕ) ≠ 0),
    (add_zero), Real.sqrt_one, div_one, one_smul]

end

end Erdos287.KuznetsovRadial
end

-- Source: Erdos287/KernelIntegrals/Physical.lean (github.com/Galuisss/erdos-287-lean) ; modified
section
namespace Erdos287.KernelIntegrals

noncomputable section

open MeasureTheory Set

end

end Erdos287.KernelIntegrals
end

-- Source: Erdos287/KernelIntegrals/Symmetry.lean (github.com/Galuisss/erdos-287-lean) ; modified
section
namespace Erdos287.KernelIntegrals

noncomputable section

open Set

local instance (α : Type*) : DecidableEq α := Classical.decEq α

end

end Erdos287.KernelIntegrals
end

-- Source: Erdos287/BFMCoefficients/Primitive.lean (github.com/Galuisss/erdos-287-lean) ; modified
section
seal Erdos287.KernelIntegrals.chi
namespace Erdos287.BFMCoefficients

noncomputable section

open MeasureTheory Set Filter
open KernelIntegrals
open scoped Topology ContDiff

def gridFactor (j : ℕ) (y : ℝ) : ℝ := xi j y * g y

def negativeCutoff (h t : ℝ) : ℝ := chi (-4 * t / h - 1)

theorem negativeCutoff_contDiff (h : ℝ) {n : ℕ∞} :
    ContDiff ℝ n (negativeCutoff h) := by
  exact chi_contDiff.comp (by fun_prop)

theorem negativeCutoff_eq_one {h t : ℝ} (hh : 0 < h) (ht : 0 ≤ t) :
    negativeCutoff h t = 1 := by
  apply chi_eq_one
  have : 0 ≤ t / h := div_nonneg ht hh.le
  rw [mul_div_assoc]
  linarith

theorem negativeCutoff_eq_zero {h t : ℝ} (hh : 0 < h) (ht : t ≤ -h / 2) :
    negativeCutoff h t = 0 := by
  apply chi_eq_zero
  apply (le_sub_iff_add_le).mpr
  apply (le_div_iff₀ hh).mpr
  nlinarith

def extendedFactor (h : ℝ) (j : ℕ) (t : ℝ) : ℝ :=
  negativeCutoff h t * gridFactor j (t / h)

theorem extendedFactor_eq_zero_left {h : ℝ} (hh : 0 < h) (j : ℕ)
    {t : ℝ} (ht : t ≤ -h / 2) : extendedFactor h j t = 0 := by
  simp [extendedFactor, negativeCutoff_eq_zero hh ht]

theorem extendedFactor_eq_zero_right {h : ℝ} (hh : 0 < h) (j : ℕ)
    {t : ℝ} (ht : h * (j + 1) ≤ t) : extendedFactor h j t = 0 := by
  have hy : (j : ℝ) + 1 ≤ t / h := (le_div_iff₀ hh).mpr (by simpa [mul_comm] using ht)
  simp [extendedFactor, gridFactor, xi_eq_zero_of_upper j hy]

theorem extendedFactor_contDiff {h : ℝ} (hh : 0 < h) (j : ℕ) {n : ℕ∞} :
    ContDiff ℝ n (extendedFactor h j) := by
  rw [contDiff_iff_contDiffAt]
  intro t
  by_cases ht : -3 * h / 4 < t
  · have hne : 1 + t / h ≠ 0 := by
      have : -(3 / 4 : ℝ) < t / h := (lt_div_iff₀ hh).mpr (by linarith)
      linarith
    apply (negativeCutoff_contDiff h).contDiffAt.mul
    apply ((xi_contDiff j).contDiffAt.comp t (by fun_prop : ContDiffAt ℝ n (fun x : ℝ ↦ x / h) t)).mul
    exact contDiffAt_const.div (by fun_prop) hne
  · have ht' : t < -h / 2 := by linarith
    have heq : extendedFactor h j =ᶠ[𝓝 t] (fun _ ↦ 0) := by
      filter_upwards [Iio_mem_nhds ht'] with x hx
      exact extendedFactor_eq_zero_left hh j hx.le
    exact contDiffAt_const.congr_of_eventuallyEq heq

theorem extendedFactor_nonneg {h : ℝ} (hh : 0 < h) (j : ℕ) (t : ℝ) :
    0 ≤ extendedFactor h j t := by
  by_cases ht : t ≤ -h / 2
  · rw [extendedFactor_eq_zero_left hh j ht]
  · have hy : -(1 / 2 : ℝ) < t / h := (lt_div_iff₀ hh).mpr (by linarith)
    exact mul_nonneg (chi_nonneg _) (mul_nonneg (xi_nonneg _ _)
      (div_nonneg zero_le_one (by linarith : 0 ≤ 1 + t / h)))

def primitive (h : ℝ) (j : ℕ) (t : ℝ) : ℝ :=
  ∫ u in t..h * (j + 1), extendedFactor h j u

theorem primitive_hasDerivAt {h : ℝ} (hh : 0 < h) (j : ℕ) (t : ℝ) :
    HasDerivAt (primitive h j) (-extendedFactor h j t) t := by
  have hc := (extendedFactor_contDiff hh j (n := 0)).continuous
  exact intervalIntegral.integral_hasDerivAt_left (hc.intervalIntegrable _ _)
    hc.stronglyMeasurable.stronglyMeasurableAtFilter hc.continuousAt

theorem primitive_contDiff {h : ℝ} (hh : 0 < h) (j : ℕ) :
    ContDiff ℝ ∞ (primitive h j) := by
  apply contDiff_infty_iff_deriv.mpr
  refine ⟨fun t ↦ (primitive_hasDerivAt hh j t).differentiableAt, ?_⟩
  have hd : deriv (primitive h j) = fun t ↦ -extendedFactor h j t :=
    funext fun t ↦ (primitive_hasDerivAt hh j t).deriv
  rw [hd]
  exact (extendedFactor_contDiff hh j).neg

theorem primitive_eq_zero_right {h : ℝ} (hh : 0 < h) (j : ℕ)
    {t : ℝ} (ht : h * (j + 1) ≤ t) : primitive h j t = 0 := by
  unfold primitive
  apply intervalIntegral.integral_zero_ae
  filter_upwards with u
  intro hu
  rw [uIoc_of_ge ht] at hu
  exact extendedFactor_eq_zero_right hh j hu.1.le

theorem primitive_nonneg {h : ℝ} (hh : 0 < h) (j : ℕ) (t : ℝ) :
    0 ≤ primitive h j t := by
  by_cases ht : h * (j + 1) ≤ t
  · rw [primitive_eq_zero_right hh j ht]
  · exact intervalIntegral.integral_nonneg_of_forall (le_of_not_ge ht)
      (extendedFactor_nonneg hh j)

def smoothPrimitive (h : ℝ) (j : ℕ) (t : ℝ) : ℝ :=
  negativeCutoff h t * primitive h j t

theorem smoothPrimitive_contDiff {h : ℝ} (hh : 0 < h) (j : ℕ) :
    ContDiff ℝ ∞ (smoothPrimitive h j) :=
  (negativeCutoff_contDiff h).mul (primitive_contDiff hh j)

theorem smoothPrimitive_eq_zero_left {h : ℝ} (hh : 0 < h) (j : ℕ)
    {t : ℝ} (ht : t ≤ -h / 2) : smoothPrimitive h j t = 0 := by
  simp [smoothPrimitive, negativeCutoff_eq_zero hh ht]

theorem smoothPrimitive_eq_zero_right {h : ℝ} (hh : 0 < h) (j : ℕ)
    {t : ℝ} (ht : h * (j + 1) ≤ t) : smoothPrimitive h j t = 0 := by
  simp [smoothPrimitive, primitive_eq_zero_right hh j ht]

theorem xi_le_one (j : ℕ) (y : ℝ) : xi j y ≤ 1 := by
  cases j with
  | zero => exact chi_le_one y
  | succ j =>
    have h0 := chi_nonneg (y - j)
    have h1 := chi_le_one (y - (j + 1))
    change chi (y - (j + 1)) - chi (y - j) ≤ 1
    linarith

end

end Erdos287.BFMCoefficients
end

-- Source: Erdos287/BFMCoefficients/Finite.lean (github.com/Galuisss/erdos-287-lean) ; modified
section
namespace Erdos287.BFMCoefficients

noncomputable section

open scoped BigOperators
open KernelIntegrals

local instance (α : Type*) : DecidableEq α := Classical.decEq α
local instance (p : Prop) : Decidable p := Classical.propDecidable p

def primitiveTensor {k : ℕ} (h : ℝ) (j : Fin k → Fin k) (t : Fin k → ℝ) : ℝ :=
  ∏ i, smoothPrimitive h (j i) (t i)

def primitiveKernel (k : ℕ) (h δ : ℝ) (t : Fin k → ℝ) : ℝ :=
  ∑ j : Fin k → Fin k,
    if h * ∑ i, ((j i : ℕ) + 1 : ℝ) ≤ δ then primitiveTensor h j t else 0

def coefficient (k : ℕ) (h δ N : ℝ) (d : Fin k → ℕ) : ℝ :=
  (∏ i, (ArithmeticFunction.moebius (d i) : ℝ)) *
    primitiveKernel k h δ (fun i ↦ Real.log (d i) / Real.log N)

theorem coefficient_eq_zero_of_coord_zero {k : ℕ} (h δ N : ℝ) (d : Fin k → ℕ)
    (i : Fin k) (hi : d i = 0) : coefficient k h δ N d = 0 := by
  unfold coefficient
  have hz : (∏ i, (ArithmeticFunction.moebius (d i) : ℝ)) = 0 := by
    apply Finset.prod_eq_zero (Finset.mem_univ i)
    simp [hi]
  rw [hz, zero_mul]

theorem coefficient_ne_zero_coords_pos {k : ℕ} {h δ N : ℝ} {d : Fin k → ℕ}
    (hd : coefficient k h δ N d ≠ 0) (i : Fin k) : 0 < d i := by
  by_contra hz
  exact hd (coefficient_eq_zero_of_coord_zero h δ N d i (by omega))

theorem coefficient_log_support {k : ℕ} {h δ N : ℝ} (hh : 0 < h) (_hN : 1 < N)
    {d : Fin k → ℕ} (hd : coefficient k h δ N d ≠ 0) :
    (∑ i, Real.log (d i) / Real.log N) ≤ δ := by
  have hp := (mul_ne_zero_iff.mp hd).2
  obtain ⟨j, _, hj⟩ := Finset.exists_ne_zero_of_sum_ne_zero hp
  split_ifs at hj with hadm
  · have hprod : ∀ i, smoothPrimitive h (j i) (Real.log (d i) / Real.log N) ≠ 0 :=
      fun i ↦ (Finset.prod_ne_zero_iff.mp hj) i (Finset.mem_univ i)
    calc
      (∑ i, Real.log (d i) / Real.log N) ≤ ∑ i, h * ((j i : ℕ) + 1) := by
        apply Finset.sum_le_sum
        intro i _
        by_contra ht
        exact hprod i (smoothPrimitive_eq_zero_right hh (j i) (le_of_not_ge ht))
      _ = h * ∑ i, ((j i : ℕ) + 1 : ℝ) := (Finset.mul_sum _ _ _).symm
      _ ≤ δ := hadm
  · exact (hj rfl).elim

theorem coefficient_prod_support {k : ℕ} {h δ N : ℝ} (hh : 0 < h) (hN : 1 < N)
    {d : Fin k → ℕ} (hd : coefficient k h δ N d ≠ 0) :
    ((∏ i, d i : ℕ) : ℝ) ≤ N ^ δ := by
  have hlogN : 0 < Real.log N := Real.log_pos hN
  have hcoord : ∀ i, (d i : ℝ) ≠ 0 := fun i ↦
    Nat.cast_ne_zero.mpr (coefficient_ne_zero_coords_pos hd i).ne'
  have hsum := (div_le_iff₀ hlogN).mp (show (∑ i, Real.log (d i)) / Real.log N ≤ δ by
    simpa only [Finset.sum_div] using coefficient_log_support hh hN hd)
  have heq : Real.log ((∏ i, d i : ℕ) : ℝ) = ∑ i, Real.log (d i) := by
    rw [Nat.cast_prod]
    exact Real.log_prod fun i _ ↦ hcoord i
  have hprod : (0 : ℝ) < (∏ i, d i : ℕ) := by
    exact_mod_cast Finset.prod_pos fun i _ ↦ coefficient_ne_zero_coords_pos hd i
  calc
    ((∏ i, d i : ℕ) : ℝ) = Real.exp (∑ i, Real.log (d i)) := by
      rw [← heq, Real.exp_log hprod]
    _ ≤ Real.exp (Real.log N * δ) := Real.exp_le_exp.mpr (by simpa [mul_comm] using hsum)
    _ = N ^ δ := (Real.rpow_def_of_pos (zero_lt_one.trans hN) δ).symm

def supportBox (k : ℕ) (R : ℝ) : Finset (Fin k → ℕ) :=
  Fintype.piFinset (fun _ ↦ Finset.range (⌊R⌋₊ + 1))

theorem coefficient_mem_supportBox {k : ℕ} {h δ N : ℝ} (hh : 0 < h) (hN : 1 < N)
    {d : Fin k → ℕ} (hd : coefficient k h δ N d ≠ 0) :
    d ∈ supportBox k (N ^ δ) := by
  rw [supportBox, Fintype.mem_piFinset]
  intro i
  rw [Finset.mem_range, Nat.lt_add_one_iff]
  apply Nat.le_floor (le_trans _ (coefficient_prod_support hh hN hd))
  exact_mod_cast Finset.single_le_prod (fun j _ ↦ coefficient_ne_zero_coords_pos hd j)
    (Finset.mem_univ i)

def coefficients (k : ℕ) (h δ N : ℝ) (hh : 0 < h) (hN : 1 < N) :
    (Fin k → ℕ) →₀ ℝ :=
  Finsupp.onFinset (supportBox k (N ^ δ)) (coefficient k h δ N)
    (fun _ ↦ coefficient_mem_supportBox hh hN)

def squareWeight (k : ℕ) (h δ N : ℝ) (hh : 0 < h) (hN : 1 < N)
    (a : Fin k → ℕ) (n : ℕ) : ℝ :=
  MaynardSieve.squareWeight a (coefficients k h δ N hh hN) n

theorem squareWeight_nonneg (k : ℕ) (h δ N : ℝ) (hh : 0 < h) (hN : 1 < N)
    (a : Fin k → ℕ) (n : ℕ) : 0 ≤ squareWeight k h δ N hh hN a n :=
  MaynardSieve.squareWeight_nonneg _ _ _

end

end Erdos287.BFMCoefficients
end

-- Source: Erdos287/BFMCoefficients/DerivativeBounds.lean (github.com/Galuisss/erdos-287-lean) ; modified
section
seal Erdos287.KernelIntegrals.kernelDerivativeOrder Erdos287.KernelIntegrals.chi
namespace Erdos287.BFMCoefficients

noncomputable section

open MeasureTheory Set Filter KernelIntegrals
open scoped Topology ContDiff

def cutoffDerivativeBase : ℝ := 4 * (kernelDerivativeOrder : ℝ) + 4

theorem cutoffDerivativeBase_ge_one : 1 ≤ cutoffDerivativeBase := by
  unfold cutoffDerivativeBase
  linarith [Nat.cast_nonneg (α := ℝ) kernelDerivativeOrder]

theorem negativeCutoff_derivative_bound (h : ℝ) (r : ℕ)
    (hr : r ≤ kernelDerivativeOrder + 1) (t : ℝ) :
    |iteratedDeriv r (negativeCutoff h) t| ≤
      (4 * |h⁻¹| * cutoffDerivativeBase) ^ r := by
  have heq : negativeCutoff h = fun t ↦ (fun x ↦ chi (x - 1)) ((-4 / h) * t) := by
    ext t
    simp [negativeCutoff]
    congr 1
    ring
  have hc : ContDiff ℝ r (fun x : ℝ ↦ chi (x - 1)) := chi_contDiff.comp (by fun_prop)
  rw [heq, iteratedDeriv_comp_const_mul hc,
    iteratedDeriv_comp_sub_const]
  simp only [abs_mul, abs_pow]
  calc
    _ ≤ |-4 / h| ^ r * cutoffDerivativeBase ^ r :=
      mul_le_mul_of_nonneg_left (chi_derivative_bound r hr _) (by positivity)
    _ = _ := by
      rw [← mul_pow]
      congr 1
      simp [div_eq_mul_inv, abs_inv]

def factorDerivativeBudget (r : ℕ) : ℝ :=
  2 ^ (5 * r + 2) * (r.factorial : ℝ) * cutoffDerivativeBase ^ (2 * r)

theorem factorDerivativeBudget_nonneg (r : ℕ) : 0 ≤ factorDerivativeBudget r := by
  unfold factorDerivativeBudget cutoffDerivativeBase
  positivity

theorem extendedFactor_one_derivative_bound (j r : ℕ)
    (hr : r ≤ kernelDerivativeOrder + 1) (t : ℝ) :
    |iteratedDeriv r (extendedFactor 1 j) t| ≤ factorDerivativeBudget r := by
  by_cases ht : t < -(1 / 2 : ℝ)
  · have heq : extendedFactor 1 j =ᶠ[𝓝 t] fun _ ↦ 0 := by
      filter_upwards [Iio_mem_nhds ht] with x hx
      exact extendedFactor_eq_zero_left (by norm_num) j (by change x < -(1 / 2 : ℝ) at hx; norm_num; linarith)
    rw [heq.iteratedDeriv_eq r]
    simpa using factorDerivativeBudget_nonneg r
  · have ht' : -(1 / 2 : ℝ) ≤ t := le_of_not_gt ht
    have hf : ContDiffAt ℝ r (negativeCutoff 1) t := (negativeCutoff_contDiff 1).contDiffAt
    have hg : ContDiffAt ℝ r (gridFactor j) t := by
      apply (xi_contDiff j).contDiffAt.mul
      apply contDiffAt_const.div (by fun_prop)
      linarith
    have hB := cutoffDerivativeBase_ge_one
    have hterms : ∀ l ∈ Finset.range (r + 1),
        |(r.choose l : ℝ) * iteratedDeriv l (negativeCutoff 1) t *
          iteratedDeriv (r - l) (gridFactor j) t| ≤
        (r.choose l : ℝ) *
          ((4 * cutoffDerivativeBase) ^ r *
            (2 ^ (2 * r + 2) * (r.factorial : ℝ) * cutoffDerivativeBase ^ r)) := by
      intro l hl
      have hlr : l ≤ r := by have := Finset.mem_range.mp hl; omega
      have hc : |iteratedDeriv l (negativeCutoff 1) t| ≤
          (4 * cutoffDerivativeBase) ^ r := by
        apply (negativeCutoff_derivative_bound 1 l (by omega) t).trans
        simp only [inv_one, abs_one, mul_one]
        exact pow_le_pow_right₀ (by linarith) hlr
      have hg' : |iteratedDeriv (r - l) (gridFactor j) t| ≤
          2 ^ (2 * r + 2) * (r.factorial : ℝ) * cutoffDerivativeBase ^ r := by
        apply (gridFactor_derivative_bound j (r - l) (by omega) ht').trans
        apply mul_le_mul
        · apply mul_le_mul
          · exact pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (by omega)
          · exact_mod_cast Nat.factorial_le (show r - l ≤ r by omega)
          · positivity
          · positivity
        · exact pow_le_pow_right₀ hB (by omega)
        · positivity
        · positivity
      rw [abs_mul, abs_mul, abs_of_nonneg (Nat.cast_nonneg _)]
      calc
        _ = (r.choose l : ℝ) *
          (|iteratedDeriv l (negativeCutoff 1) t| *
            |iteratedDeriv (r - l) (gridFactor j) t|) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left
          (mul_le_mul hc hg' (abs_nonneg _) (by positivity)) (Nat.cast_nonneg _)
    have heq : extendedFactor 1 j = negativeCutoff 1 * gridFactor j := by
      ext x
      simp [extendedFactor]
    rw [heq, iteratedDeriv_mul hf hg]
    calc
      _ ≤ ∑ l ∈ Finset.range (r + 1),
          |(r.choose l : ℝ) * iteratedDeriv l (negativeCutoff 1) t *
            iteratedDeriv (r - l) (gridFactor j) t| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ l ∈ Finset.range (r + 1), (r.choose l : ℝ) *
          ((4 * cutoffDerivativeBase) ^ r *
            (2 ^ (2 * r + 2) * (r.factorial : ℝ) * cutoffDerivativeBase ^ r)) :=
        Finset.sum_le_sum hterms
      _ = (2 : ℝ) ^ r * ((4 * cutoffDerivativeBase) ^ r *
          (2 ^ (2 * r + 2) * (r.factorial : ℝ) * cutoffDerivativeBase ^ r)) := by
        rw [← Finset.sum_mul]
        congr 1
        exact_mod_cast Nat.sum_range_choose r
      _ = factorDerivativeBudget r := by
        unfold factorDerivativeBudget
        rw [mul_pow, show (4 : ℝ) = 2 ^ 2 by norm_num, ← pow_mul,
          show 5 * r + 2 = r + 2 * r + (2 * r + 2) by omega,
          show 2 * r = r + r by omega, pow_add, pow_add, pow_add]
        ring

theorem extendedFactor_derivative_bound {h : ℝ} (hh : 0 < h) (j r : ℕ)
    (hr : r ≤ kernelDerivativeOrder + 1) (t : ℝ) :
    |iteratedDeriv r (extendedFactor h j) t| ≤
      |h⁻¹| ^ r * factorDerivativeBudget r := by
  have heq : extendedFactor h j = fun t ↦ extendedFactor 1 j (h⁻¹ * t) := by
    ext t
    simp [extendedFactor, negativeCutoff, div_eq_mul_inv]
    congr 2 <;> ring
  rw [heq, iteratedDeriv_comp_const_mul (extendedFactor_contDiff (by norm_num) j)]
  simp only [abs_mul, abs_pow]
  exact mul_le_mul_of_nonneg_left (extendedFactor_one_derivative_bound j r hr _)
    (by positivity)

theorem primitive_iteratedDeriv_succ {h : ℝ} (hh : 0 < h) (j r : ℕ) (t : ℝ) :
    iteratedDeriv (r + 1) (primitive h j) t = -iteratedDeriv r (extendedFactor h j) t := by
  have hd : deriv (primitive h j) = fun t ↦ -extendedFactor h j t :=
    funext fun t ↦ (primitive_hasDerivAt hh j t).deriv
  rw [iteratedDeriv_succ', hd]
  exact iteratedDeriv_neg r (extendedFactor h j) t

theorem extendedFactor_le_two {h : ℝ} (hh : 0 < h) (j : ℕ) (t : ℝ) :
    extendedFactor h j t ≤ 2 := by
  by_cases ht : t ≤ -h / 2
  · rw [extendedFactor_eq_zero_left hh j ht]
    norm_num
  · have hy : -(1 / 2 : ℝ) < t / h := (lt_div_iff₀ hh).mpr (by linarith)
    have hg0 : 0 ≤ g (t / h) := div_nonneg zero_le_one (by linarith)
    have hg2 : g (t / h) ≤ 2 := by
      apply (div_le_iff₀ (by linarith : 0 < 1 + t / h)).mpr
      linarith
    calc
      extendedFactor h j t ≤ gridFactor j (t / h) :=
        mul_le_of_le_one_left (mul_nonneg (xi_nonneg _ _) hg0) (chi_le_one _)
      _ ≤ g (t / h) := mul_le_of_le_one_left hg0 (xi_le_one j _)
      _ ≤ 2 := hg2

theorem primitive_le {h : ℝ} (hh : 0 < h) (j : ℕ) (t : ℝ) :
    primitive h j t ≤ 2 * h * (j + 2) := by
  let L : ℝ := -h / 2
  let U : ℝ := h * (j + 1)
  have hc := (extendedFactor_contDiff hh j (n := 0)).continuous
  have hLU : L ≤ U := by
    dsimp [L, U]
    nlinarith [mul_nonneg hh.le (Nat.cast_nonneg (α := ℝ) j)]
  have hmass : primitive h j L ≤ 2 * h * (j + 2) := by
    calc
      primitive h j L ≤ ∫ _u in L..U, (2 : ℝ) :=
        intervalIntegral.integral_mono_on hLU (hc.intervalIntegrable _ _)
          intervalIntegrable_const (fun u _ ↦ extendedFactor_le_two hh j u)
      _ ≤ 2 * h * (j + 2) := by
        simp [L, U]
        nlinarith
  apply le_trans _ hmass
  by_cases htL : t ≤ L
  · have hz : (∫ u in t..L, extendedFactor h j u) = 0 := by
      apply intervalIntegral.integral_zero_ae
      filter_upwards with u
      intro hu
      rw [uIoc_of_le htL] at hu
      exact extendedFactor_eq_zero_left hh j hu.2
    have hsplit := intervalIntegral.integral_add_adjacent_intervals (μ := volume)
      (hc.intervalIntegrable t L) (hc.intervalIntegrable L U)
    rw [hz, zero_add] at hsplit
    exact le_of_eq hsplit.symm
  · have hanti : Antitone (primitive h j) :=
      antitone_of_deriv_nonpos (fun u ↦ (primitive_hasDerivAt hh j u).differentiableAt)
        (fun u ↦ by
          rw [(primitive_hasDerivAt hh j u).deriv]
          exact neg_nonpos.mpr (extendedFactor_nonneg hh j u))
    exact hanti (le_of_not_ge htL)

def primitiveDerivativeBudget (h : ℝ) (j : ℕ) : ℕ → ℝ
  | 0 => 2 * h * (j + 2)
  | r + 1 => |h⁻¹| ^ r * factorDerivativeBudget r

theorem primitiveDerivativeBudget_nonneg {h : ℝ} (hh : 0 < h) (j r : ℕ) :
    0 ≤ primitiveDerivativeBudget h j r := by
  cases r with
  | zero => dsimp [primitiveDerivativeBudget]; positivity
  | succ r => exact mul_nonneg (by positivity) (factorDerivativeBudget_nonneg r)

theorem primitive_derivative_bound {h : ℝ} (hh : 0 < h) (j r : ℕ)
    (hr : r ≤ kernelDerivativeOrder + 2) (t : ℝ) :
    |iteratedDeriv r (primitive h j) t| ≤ primitiveDerivativeBudget h j r := by
  cases r with
  | zero =>
    simpa only [primitiveDerivativeBudget, iteratedDeriv_zero, abs_of_nonneg (primitive_nonneg hh j t)] using
      primitive_le hh j t
  | succ r =>
    rw [primitive_iteratedDeriv_succ hh, abs_neg]
    exact extendedFactor_derivative_bound hh j r (by omega) t

def smoothPrimitiveDerivativeBudget (h : ℝ) (j r : ℕ) : ℝ :=
  ∑ l ∈ Finset.range (r + 1), (r.choose l : ℝ) *
    (4 * |h⁻¹| * cutoffDerivativeBase) ^ l * primitiveDerivativeBudget h j (r - l)

theorem smoothPrimitive_derivative_bound {h : ℝ} (hh : 0 < h) (j r : ℕ)
    (hr : r ≤ kernelDerivativeOrder + 1) (t : ℝ) :
    |iteratedDeriv r (smoothPrimitive h j) t| ≤ smoothPrimitiveDerivativeBudget h j r := by
  have hB : 0 ≤ cutoffDerivativeBase := le_trans (by norm_num) cutoffDerivativeBase_ge_one
  have hf : ContDiffAt ℝ r (negativeCutoff h) t := (negativeCutoff_contDiff h).contDiffAt
  have hg : ContDiffAt ℝ r (primitive h j) t :=
    ((primitive_contDiff hh j).of_le (by simp)).contDiffAt
  change |iteratedDeriv r (negativeCutoff h * primitive h j) t| ≤ _
  rw [iteratedDeriv_mul hf hg]
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  apply Finset.sum_le_sum
  intro l hl
  have hlr : l ≤ r := by have := Finset.mem_range.mp hl; omega
  rw [abs_mul, abs_mul, abs_of_nonneg (Nat.cast_nonneg _)]
  apply mul_le_mul
  · exact mul_le_mul_of_nonneg_left (negativeCutoff_derivative_bound h l (by omega) t)
      (Nat.cast_nonneg _)
  · exact primitive_derivative_bound hh j (r - l) (by omega) t
  · positivity
  · positivity

end

end Erdos287.BFMCoefficients
end

-- Source: Erdos287/BFMCoefficients/Fourier.lean (github.com/Galuisss/erdos-287-lean) ; modified
section
seal Erdos287.KernelIntegrals.kernelDerivativeOrder
namespace Erdos287.BFMCoefficients

noncomputable section

open MeasureTheory Set Filter KernelIntegrals
open scoped Topology ContDiff FourierTransform

def expPrimitive (h : ℝ) (j : ℕ) (t : ℝ) : ℝ :=
  Real.exp t * smoothPrimitive h j t

theorem expPrimitive_contDiff {h : ℝ} (hh : 0 < h) (j : ℕ) :
    ContDiff ℝ ∞ (expPrimitive h j) :=
  Real.contDiff_exp.mul (smoothPrimitive_contDiff hh j)

theorem hasCompactSupport_iteratedDeriv {f : ℝ → ℂ} (hf : HasCompactSupport f) (r : ℕ) :
    HasCompactSupport (iteratedDeriv r f) := by
  induction r with
  | zero => exact hf
  | succ r ih => simpa only [iteratedDeriv_succ] using ih.deriv

theorem smoothPrimitiveDerivativeBudget_nonneg {h : ℝ} (hh : 0 < h) (j r : ℕ) :
    0 ≤ smoothPrimitiveDerivativeBudget h j r := by
  apply Finset.sum_nonneg
  intro l _
  exact mul_nonneg (mul_nonneg (Nat.cast_nonneg _)
    (pow_nonneg (by have := cutoffDerivativeBase_ge_one; positivity) _))
    (primitiveDerivativeBudget_nonneg hh j _)

def expPrimitiveDerivativeBudget (h : ℝ) (j r : ℕ) : ℝ :=
  Real.exp (h * (j + 1)) * ∑ l ∈ Finset.range (r + 1),
    (r.choose l : ℝ) * smoothPrimitiveDerivativeBudget h j (r - l)

theorem expPrimitiveDerivativeBudget_nonneg {h : ℝ} (hh : 0 < h) (j r : ℕ) :
    0 ≤ expPrimitiveDerivativeBudget h j r := by
  apply mul_nonneg (Real.exp_pos _).le
  exact Finset.sum_nonneg fun l _ ↦
    mul_nonneg (Nat.cast_nonneg _) (smoothPrimitiveDerivativeBudget_nonneg hh j _)

theorem expPrimitive_derivative_zero_outside {h : ℝ} (hh : 0 < h) (j r : ℕ)
    {t : ℝ} (ht : t ∉ Icc (-h / 2) (h * (j + 1))) :
    iteratedDeriv r (expPrimitive h j) t = 0 := by
  have heq : expPrimitive h j =ᶠ[𝓝 t] fun _ ↦ 0 := by
    simp only [mem_Icc, not_and_or, not_le] at ht
    rcases ht with ht | ht
    · filter_upwards [Iio_mem_nhds ht] with u hu
      simp [expPrimitive, smoothPrimitive_eq_zero_left hh j hu.le]
    · filter_upwards [Ioi_mem_nhds ht] with u hu
      simp [expPrimitive, smoothPrimitive_eq_zero_right hh j hu.le]
  rw [heq.iteratedDeriv_eq r]
  simp

theorem expPrimitive_derivative_bound {h : ℝ} (hh : 0 < h) (j r : ℕ)
    (hr : r ≤ kernelDerivativeOrder + 1) (t : ℝ) :
    |iteratedDeriv r (expPrimitive h j) t| ≤ expPrimitiveDerivativeBudget h j r := by
  by_cases ht : t ≤ h * (j + 1)
  · have hderiv : ∀ l, iteratedDeriv l Real.exp t = Real.exp t := by
      intro l
      simpa using congrFun (iteratedDeriv_exp_const_mul l 1) t
    change |iteratedDeriv r (Real.exp * smoothPrimitive h j) t| ≤ _
    rw [iteratedDeriv_mul Real.contDiff_exp.contDiffAt
      (((smoothPrimitive_contDiff hh j).of_le (by simp)).contDiffAt)]
    calc
      _ ≤ ∑ l ∈ Finset.range (r + 1),
          |(r.choose l : ℝ) * iteratedDeriv l Real.exp t *
            iteratedDeriv (r - l) (smoothPrimitive h j) t| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ l ∈ Finset.range (r + 1), Real.exp (h * (j + 1)) *
          ((r.choose l : ℝ) * smoothPrimitiveDerivativeBudget h j (r - l)) := by
        apply Finset.sum_le_sum
        intro l hl
        have hlr : l ≤ r := by have := Finset.mem_range.mp hl; omega
        rw [hderiv, abs_mul, abs_mul, abs_of_nonneg (Nat.cast_nonneg _),
          abs_of_pos (Real.exp_pos _)]
        calc
          _ ≤ ((r.choose l : ℝ) * Real.exp (h * (j + 1))) *
              smoothPrimitiveDerivativeBudget h j (r - l) := by
            apply mul_le_mul
            · exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ht) (Nat.cast_nonneg _)
            · exact smoothPrimitive_derivative_bound hh j (r - l) (by omega) t
            · positivity
            · positivity
          _ = _ := by ring
      _ = _ := (Finset.mul_sum _ _ _).symm
  · rw [expPrimitive_derivative_zero_outside hh j r (by intro hmem; exact ht hmem.2)]
    simpa using expPrimitiveDerivativeBudget_nonneg hh j r

theorem iteratedDeriv_ofReal {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f) (r : ℕ) :
    iteratedDeriv r (fun t ↦ (f t : ℂ)) = fun t ↦ ((iteratedDeriv r f t : ℝ) : ℂ) := by
  induction r with
  | zero => rfl
  | succ r ih =>
    rw [iteratedDeriv_succ, ih]
    funext t
    simpa only [iteratedDeriv_succ] using
      ((hf.differentiable_iteratedDeriv r (by exact_mod_cast ENat.natCast_lt_top r) t).hasDerivAt.ofReal_comp).deriv

def complexExpPrimitive (h : ℝ) (j : ℕ) (t : ℝ) : ℂ := expPrimitive h j t

theorem complexExpPrimitive_contDiff {h : ℝ} (hh : 0 < h) (j : ℕ) :
    ContDiff ℝ ∞ (complexExpPrimitive h j) :=
  Complex.ofRealCLM.contDiff.comp (expPrimitive_contDiff hh j)

theorem complexExpPrimitive_hasCompactSupport {h : ℝ} (hh : 0 < h) (j : ℕ) :
    HasCompactSupport (complexExpPrimitive h j) := by
  apply HasCompactSupport.intro (isCompact_Icc (a := -h / 2) (b := h * (j + 1)))
  intro t ht
  change (expPrimitive h j t : ℂ) = 0
  rw [← iteratedDeriv_zero (f := expPrimitive h j), expPrimitive_derivative_zero_outside hh j 0 ht]
  simp

theorem complexExpPrimitive_integrable_derivative {h : ℝ} (hh : 0 < h) (j r : ℕ) :
    Integrable (iteratedDeriv r (complexExpPrimitive h j)) :=
  ((complexExpPrimitive_contDiff hh j).continuous_iteratedDeriv r (by simp)).integrable_of_hasCompactSupport
    (hasCompactSupport_iteratedDeriv (complexExpPrimitive_hasCompactSupport hh j) r)

def profileL1Budget (h : ℝ) (j r : ℕ) : ℝ :=
  (h * (j + 1) + h / 2) * expPrimitiveDerivativeBudget h j r

theorem complexExpPrimitive_derivative_l1_bound {h : ℝ} (hh : 0 < h) (j r : ℕ)
    (hr : r ≤ kernelDerivativeOrder + 1) :
    (∫ t, ‖iteratedDeriv r (complexExpPrimitive h j) t‖) ≤ profileL1Budget h j r := by
  have hD := expPrimitiveDerivativeBudget_nonneg hh j r
  have hI := (complexExpPrimitive_integrable_derivative hh j r).norm
  have hcast : ∀ t, ‖iteratedDeriv r (complexExpPrimitive h j) t‖ =
      |iteratedDeriv r (expPrimitive h j) t| := by
    intro t
    rw [show complexExpPrimitive h j = fun t ↦ (expPrimitive h j t : ℂ) from rfl,
      iteratedDeriv_ofReal (expPrimitive_contDiff hh j)]
    exact Complex.norm_real _
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero
    (s := Icc (-h / 2) (h * (j + 1))) (fun t ht ↦ by
      rw [hcast, expPrimitive_derivative_zero_outside hh j r ht, abs_zero])]
  calc
    _ ≤ ∫ _t in Icc (-h / 2) (h * (j + 1)), expPrimitiveDerivativeBudget h j r := by
      apply setIntegral_mono_on hI.integrableOn (integrableOn_const measure_Icc_lt_top.ne) measurableSet_Icc
      intro t _
      rw [hcast]
      exact expPrimitive_derivative_bound hh j r hr t
    _ = _ := by
      have hwidth : 0 ≤ h * (j + 1) + h / 2 := by positivity
      simp [profileL1Budget, neg_div, hwidth]

def mellinCoefficient (h : ℝ) (j : ℕ) (s : ℝ) : ℂ :=
  (1 / (2 * Real.pi)) • 𝓕 (complexExpPrimitive h j) (s / (2 * Real.pi))

def fourierDecayBudget (h : ℝ) (j r : ℕ) : ℝ :=
  2 ^ r * ((2 * Real.pi) ^ r * profileL1Budget h j 0 + profileL1Budget h j r)

theorem mellinCoefficient_continuous {h : ℝ} (hh : 0 < h) (j : ℕ) :
    Continuous (mellinCoefficient h j) := by
  have hf : Integrable (complexExpPrimitive h j) :=
    complexExpPrimitive_integrable_derivative hh j 0
  have hc : Continuous (𝓕 (complexExpPrimitive h j)) :=
    VectorFourier.fourierIntegral_continuous Real.continuous_fourierChar
      (innerSL ℝ).continuous₂ hf
  exact (continuous_const (y := (1 / (2 * Real.pi) : ℝ))).smul
    (hc.comp (continuous_id.div_const (2 * Real.pi)))

theorem mellinCoefficient_weighted_bound {h : ℝ} (hh : 0 < h) (j r : ℕ)
    (hr : r ≤ kernelDerivativeOrder + 1) (s : ℝ) :
    (1 + |s|) ^ r * ‖mellinCoefficient h j s‖ ≤ fourierDecayBudget h j r := by
  let c : ℝ := 2 * Real.pi
  have hc : 0 < c := by dsimp [c]; positivity
  have hc1 : 1 ≤ c := by dsimp [c]; linarith [Real.pi_gt_three]
  have hcr : 0 < c ^ r := pow_pos hc r
  have hstd := Real.one_add_pow_mul_norm_fourier_le
    ((complexExpPrimitive_contDiff hh j).of_le (by simp) : ContDiff ℝ r _)
    (fun n _ ↦ complexExpPrimitive_integrable_derivative hh j n) (s / c)
  have hid : c ^ r * (1 + |s / c| ^ r) = c ^ r + |s| ^ r := by
    rw [abs_div, abs_of_pos hc, div_pow]
    field_simp
  have hFreq : (1 + |s| ^ r) * ‖𝓕 (complexExpPrimitive h j) (s / c)‖ ≤
      c ^ r * (profileL1Budget h j 0) + profileL1Budget h j r := by
    calc
      _ ≤ (c ^ r * (1 + |s / c| ^ r)) * ‖𝓕 (complexExpPrimitive h j) (s / c)‖ := by
        rw [hid]
        exact mul_le_mul_of_nonneg_right (by linarith [one_le_pow₀ (n := r) hc1]) (norm_nonneg _)
      _ ≤ c ^ r * ((∫ t, ‖complexExpPrimitive h j t‖) +
          (c ^ r)⁻¹ * ∫ t, ‖iteratedDeriv r (complexExpPrimitive h j) t‖) := by
        simpa only [mul_assoc] using mul_le_mul_of_nonneg_left hstd hcr.le
      _ = c ^ r * (∫ t, ‖complexExpPrimitive h j t‖) +
          ∫ t, ‖iteratedDeriv r (complexExpPrimitive h j) t‖ := by
        field_simp
      _ ≤ _ := add_le_add
        (mul_le_mul_of_nonneg_left (complexExpPrimitive_derivative_l1_bound hh j 0 (by omega)) hcr.le)
        (complexExpPrimitive_derivative_l1_bound hh j r hr)
  have hnorm : ‖mellinCoefficient h j s‖ ≤ ‖𝓕 (complexExpPrimitive h j) (s / c)‖ := by
    rw [mellinCoefficient, norm_smul, Real.norm_eq_abs, abs_of_pos (div_pos zero_lt_one hc)]
    exact mul_le_of_le_one_left (norm_nonneg _) ((div_le_one hc).mpr hc1)
  have hadd : (1 + |s|) ^ r ≤ 2 ^ r * (1 + |s| ^ r) := by
    calc
      _ ≤ 2 ^ (r - 1) * ((1 : ℝ) ^ r + |s| ^ r) := add_pow_le zero_le_one (abs_nonneg _) r
      _ ≤ _ := by
        simp only [one_pow]
        exact mul_le_mul_of_nonneg_right
          (pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (by omega)) (by positivity)
  calc
    _ ≤ (2 ^ r * (1 + |s| ^ r)) * ‖𝓕 (complexExpPrimitive h j) (s / c)‖ :=
      mul_le_mul hadd hnorm (norm_nonneg _) (by positivity)
    _ ≤ 2 ^ r * (c ^ r * profileL1Budget h j 0 + profileL1Budget h j r) := by
      simpa only [mul_assoc] using mul_le_mul_of_nonneg_left hFreq (by positivity : 0 ≤ (2 : ℝ) ^ r)
    _ = _ := rfl

theorem mellinCoefficient_integrable {h : ℝ} (hh : 0 < h) (j : ℕ) :
    Integrable (mellinCoefficient h j) := by
  have hm : 2 ≤ kernelDerivativeOrder + 1 := by unfold kernelDerivativeOrder; omega
  apply (integrable_inv_one_add_sq.const_mul (fourierDecayBudget h j 2)).mono'
    (mellinCoefficient_continuous hh j).aestronglyMeasurable
  apply Eventually.of_forall
  intro s
  have hb := mellinCoefficient_weighted_bound hh j 2 hm s
  have hden : 0 < 1 + s ^ 2 := by positivity
  have hden' : 1 + s ^ 2 ≤ (1 + |s|) ^ 2 := by nlinarith [abs_nonneg s, sq_abs s]
  apply (le_mul_inv_iff₀ hden).mpr
  calc
    _ ≤ ‖mellinCoefficient h j s‖ * (1 + |s|) ^ 2 :=
      mul_le_mul_of_nonneg_left hden' (norm_nonneg _)
    _ ≤ _ := by simpa only [mul_comm] using hb

end

end Erdos287.BFMCoefficients
end

-- Source: Erdos287/BFMCoefficients/Inversion.lean (github.com/Galuisss/erdos-287-lean) ; modified
section
namespace Erdos287.BFMCoefficients

noncomputable section

open MeasureTheory Set Filter KernelIntegrals
open scoped Topology ContDiff FourierTransform

theorem complexExpPrimitive_fourier_integrable {h : ℝ} (hh : 0 < h) (j : ℕ) :
    Integrable (𝓕 (complexExpPrimitive h j)) := by
  let c : ℝ := 2 * Real.pi
  have hc : c ≠ 0 := by dsimp [c]; positivity
  have hi := ((mellinCoefficient_integrable hh j).comp_mul_left' hc).smul c
  apply hi.congr
  apply Eventually.of_forall
  intro s
  change c • ((1 / c) • 𝓕 (complexExpPrimitive h j) (c * s / c)) = _
  rw [mul_div_cancel_left₀ _ hc, smul_smul, one_div, mul_inv_cancel₀ hc, one_smul]

theorem mellinCoefficient_inverse {h : ℝ} (hh : 0 < h) (j : ℕ) (t : ℝ) :
    (∫ s, mellinCoefficient h j s * Complex.exp ((s : ℂ) * Complex.I * t)) =
      complexExpPrimitive h j t := by
  let c : ℝ := 2 * Real.pi
  have hc : 0 < c := by dsimp [c]; positivity
  let g : ℝ → ℂ := fun s ↦ mellinCoefficient h j s * Complex.exp ((s : ℂ) * Complex.I * t)
  have hchange : (∫ s, g s) = c • ∫ u, g (c * u) := by
    rw [Measure.integral_comp_mul_left, abs_of_pos (inv_pos.mpr hc), smul_smul,
      mul_inv_cancel₀ hc.ne', one_smul]
  have hinv := (complexExpPrimitive_integrable_derivative hh j 0).fourierInv_fourier_eq
    (complexExpPrimitive_fourier_integrable hh j) (complexExpPrimitive_contDiff hh j).continuous.continuousAt
    (v := t)
  calc
    (∫ s, g s) = c • ∫ u, g (c * u) := hchange
    _ = ∫ u, Complex.exp (((c * (u * t) : ℝ) : ℂ) * Complex.I) *
        𝓕 (complexExpPrimitive h j) u := by
      have heq : ∀ u, g (c * u) = (1 / c) •
          (Complex.exp (((c * (u * t) : ℝ) : ℂ) * Complex.I) *
            𝓕 (complexExpPrimitive h j) u) := by
        intro u
        simp only [g, mellinCoefficient, Complex.real_smul, c]
        rw [mul_div_cancel_left₀ _ (by positivity : (2 * Real.pi : ℝ) ≠ 0)]
        have he : Complex.exp (((2 * Real.pi * u : ℝ) : ℂ) * Complex.I * t) =
            Complex.exp (((2 * Real.pi * (u * t) : ℝ) : ℂ) * Complex.I) := by
          congr 1
          push_cast
          ring
        rw [he]
        ring
      simp_rw [heq]
      rw [integral_smul, smul_smul, one_div, mul_inv_cancel₀ hc.ne', one_smul]
    _ = complexExpPrimitive h j t := by
      simpa [Real.fourierInv_eq', RCLike.inner_apply, smul_eq_mul,
        mul_comm, mul_left_comm, mul_assoc, c] using hinv

def mellinDensity (h : ℝ) (j : ℕ) (s : ℝ) : ℂ := mellinCoefficient h j (-s)

def mellinExponential (t s : ℝ) : ℂ :=
  Complex.exp (-((1 + (s : ℂ) * Complex.I) * (t : ℂ)))

theorem mellinDensity_integrable {h : ℝ} (hh : 0 < h) (j : ℕ) :
    Integrable (mellinDensity h j) := (mellinCoefficient_integrable hh j).comp_neg

theorem mellinExponential_norm (t s : ℝ) :
    ‖mellinExponential t s‖ = Real.exp (-t) := by
  rw [mellinExponential, Complex.norm_exp]
  congr 1
  simp

theorem mellinIntegrand_integrable {h : ℝ} (hh : 0 < h) (j : ℕ) (t : ℝ) :
    Integrable (fun s ↦ mellinDensity h j s * mellinExponential t s) := by
  apply ((mellinDensity_integrable hh j).norm.const_mul (Real.exp (-t))).mono'
  · apply Continuous.aestronglyMeasurable
    exact ((mellinCoefficient_continuous hh j).comp continuous_neg).mul (by unfold mellinExponential; fun_prop)
  · apply Eventually.of_forall
    intro s
    rw [norm_mul, mellinExponential_norm, mul_comm]

def tensorMellinIntegrand {k : ℕ} (h : ℝ) (j : Fin k → Fin k)
    (t s : Fin k → ℝ) : ℂ :=
  ∏ i, mellinDensity h (j i) (s i) * mellinExponential (t i) (s i)

end

end Erdos287.BFMCoefficients
end

-- Source: Erdos287/BFMCoefficients/NumericalBudget.lean (github.com/Galuisss/erdos-287-lean) ; modified
section
namespace Erdos287.BFMCoefficients

noncomputable section

open KernelIntegrals

private theorem pk3af0f2_factorBudget_le_power {K : ℝ} (hK : 8 ≤ K)
    (hB : cutoffDerivativeBase ≤ K ^ 2) {r : ℕ} (hr : (r : ℝ) ≤ K ^ 2) :
    factorDerivativeBudget r ≤ K ^ (11 * r + 2) := by
  have hK0 : 0 ≤ K := by linarith
  have hB0 : 0 ≤ cutoffDerivativeBase := le_trans (by norm_num) cutoffDerivativeBase_ge_one
  have htwo : (2 : ℝ) ≤ K := by linarith
  have hf : (r.factorial : ℝ) ≤ K ^ (2 * r) := by
    calc
      _ ≤ (r : ℝ) ^ r := by exact_mod_cast Nat.factorial_le_pow r
      _ ≤ (K ^ 2) ^ r := pow_le_pow_left₀ (Nat.cast_nonneg _) hr r
      _ = _ := by rw [← pow_mul]
  calc
    factorDerivativeBudget r ≤ K ^ (5 * r + 2) * K ^ (2 * r) * K ^ (4 * r) := by
      apply mul_le_mul
      · exact mul_le_mul (pow_le_pow_left₀ (by norm_num) htwo _) hf (by positivity) (by positivity)
      · simpa only [← pow_mul, show 2 * (2 * r) = 4 * r by omega] using pow_le_pow_left₀
          (le_trans (by norm_num) cutoffDerivativeBase_ge_one) hB (2 * r)
      · positivity
      · positivity
    _ = _ := by rw [← pow_add, ← pow_add]; congr 1; omega

seal sieveDimension

end

end Erdos287.BFMCoefficients
end

-- Source: Erdos287/BFMCoefficients/MellinCoefficients.lean (github.com/Galuisss/erdos-287-lean) ; modified
section
namespace Erdos287.BFMCoefficients

noncomputable section

open MeasureTheory Set Filter KernelIntegrals
open scoped BigOperators

local instance (α : Type*) : DecidableEq α := Classical.decEq α
local instance (p : Prop) : Decidable p := Classical.propDecidable p

def kernelMellinIntegrand (k : ℕ) (h δ : ℝ) (t s : Fin k → ℝ) : ℂ :=
  ∑ j : Fin k → Fin k,
    if h * ∑ i, ((j i : ℕ) + 1 : ℝ) ≤ δ then tensorMellinIntegrand h j t s else 0

def kernelMellinDensity (k : ℕ) (h δ : ℝ) (s : Fin k → ℝ) : ℂ :=
  ∑ j : Fin k → Fin k,
    if h * ∑ i, ((j i : ℕ) + 1 : ℝ) ≤ δ then ∏ i, mellinDensity h (j i) (s i) else 0

def divisorMellinFactor {k : ℕ} (N : ℝ) (d : Fin k → ℕ) (s : Fin k → ℝ) : ℂ :=
  ∏ i, (ArithmeticFunction.moebius (d i) : ℂ) *
    mellinExponential (Real.log (d i) / Real.log N) (s i)

seal sieveDimension

end

end Erdos287.BFMCoefficients
end

-- Source: Erdos287/BFMCoefficients.lean (github.com/Galuisss/erdos-287-lean) ; modified
section
namespace Erdos287

noncomputable section

open BFMCoefficients

seal sieveDimension

end

end Erdos287
end

-- Source: Erdos287/ZeroMoment.lean (github.com/Galuisss/erdos-287-lean) ; modified
section
namespace Erdos287

noncomputable section

open MaynardSieve

namespace IntegerTemplate

variable {k : ℕ} (A : IntegerTemplate k)

end IntegerTemplate

seal sieveDimension

end

end Erdos287
end

-- Source: Erdos287/ZeroMomentMellin/AbsoluteConvergence.lean (github.com/Galuisss/erdos-287-lean) ; modified
section
namespace Erdos287.ZeroMomentMellin

noncomputable section

open MeasureTheory Set Filter
open BFMCoefficients

local instance (p : Prop) : Decidable p := Classical.propDecidable p

def gcdCoordinates (x : ℕ × ℕ) : ℕ × (ℕ × ℕ) :=
  (Nat.gcd x.1 x.2, x.1 / Nat.gcd x.1 x.2, x.2 / Nat.gcd x.1 x.2)

theorem gcdCoordinates_injective : Function.Injective gcdCoordinates := by
  intro x y hxy
  have hg := congrArg Prod.fst hxy
  have ha := congrArg (fun z : ℕ × (ℕ × ℕ) ↦ z.2.1) hxy
  have hb := congrArg (fun z : ℕ × (ℕ × ℕ) ↦ z.2.2) hxy
  dsimp [gcdCoordinates] at hg ha hb
  apply Prod.ext
  · calc
      x.1 = (x.1 / Nat.gcd x.1 x.2) * Nat.gcd x.1 x.2 := (Nat.div_mul_cancel (Nat.gcd_dvd_left _ _)).symm
      _ = (y.1 / Nat.gcd y.1 y.2) * Nat.gcd y.1 y.2 := by rw [ha, hg]
      _ = y.1 := Nat.div_mul_cancel (Nat.gcd_dvd_left _ _)
  · calc
      x.2 = (x.2 / Nat.gcd x.1 x.2) * Nat.gcd x.1 x.2 := (Nat.div_mul_cancel (Nat.gcd_dvd_right _ _)).symm
      _ = (y.2 / Nat.gcd y.1 y.2) * Nat.gcd y.1 y.2 := by rw [hb, hg]
      _ = y.2 := Nat.div_mul_cancel (Nat.gcd_dvd_right _ _)

def pairMajorant (ε : ℝ) (x : ℕ × ℕ) : ℝ :=
  (Nat.gcd x.1 x.2 : ℝ) ^ (-1 - 2 * ε) *
    ((x.1 / Nat.gcd x.1 x.2 : ℕ) : ℝ) ^ (-1 - ε) *
    ((x.2 / Nat.gcd x.1 x.2 : ℕ) : ℝ) ^ (-1 - ε)

theorem pairMajorant_nonneg (ε : ℝ) (x : ℕ × ℕ) : 0 ≤ pairMajorant ε x := by
  unfold pairMajorant
  positivity

theorem pairMajorant_eq {ε : ℝ} {d e : ℕ} (hd : 0 < d) (he : 0 < e) :
    pairMajorant ε (d, e) =
      (d : ℝ) ^ (-ε) * (e : ℝ) ^ (-ε) / (Nat.lcm d e : ℝ) := by
  let g := Nat.gcd d e
  let a := d / g
  let b := e / g
  have hg : 0 < g := Nat.gcd_pos_of_pos_left e hd
  have hda : a * g = d := Nat.div_mul_cancel (Nat.gcd_dvd_left d e)
  have heb : b * g = e := Nat.div_mul_cancel (Nat.gcd_dvd_right d e)
  have ha : 0 < a := by nlinarith
  have hb : 0 < b := by nlinarith
  have hl : Nat.lcm d e = g * a * b := by
    apply Nat.eq_of_mul_eq_mul_left hg
    calc
      g * Nat.lcm d e = d * e := Nat.gcd_mul_lcm d e
      _ = g * (g * a * b) := by rw [← hda, ← heb]; ring
  have hgR : (0 : ℝ) < g := by exact_mod_cast hg
  have haR : (0 : ℝ) < a := by exact_mod_cast ha
  have hbR : (0 : ℝ) < b := by exact_mod_cast hb
  have hgp : (g : ℝ) ^ (-1 - 2 * ε) =
      ((g : ℝ) ^ (-ε) * (g : ℝ) ^ (-ε)) / g := by
    rw [show -1 - 2 * ε = (-ε + -ε) - 1 by ring,
      Real.rpow_sub hgR, Real.rpow_add hgR, Real.rpow_one]
  have hap : (a : ℝ) ^ (-1 - ε) = (a : ℝ) ^ (-ε) / a := by
    rw [show -1 - ε = -ε - 1 by ring, Real.rpow_sub haR, Real.rpow_one]
  have hbp : (b : ℝ) ^ (-1 - ε) = (b : ℝ) ^ (-ε) / b := by
    rw [show -1 - ε = -ε - 1 by ring, Real.rpow_sub hbR, Real.rpow_one]
  change (g : ℝ) ^ (-1 - 2 * ε) * (a : ℝ) ^ (-1 - ε) * (b : ℝ) ^ (-1 - ε) = _
  rw [hgp, hap, hbp, hl, ← hda, ← heb]
  push_cast
  rw [Real.mul_rpow haR.le hgR.le, Real.mul_rpow hbR.le hgR.le]
  field_simp

def tuplePairMajorant (k : ℕ) (ε : ℝ) (x : (Fin k → ℕ) × (Fin k → ℕ)) : ℝ :=
  ∏ i, pairMajorant ε (x.1 i, x.2 i)

def coordinateDirichletTerm (N : ℝ) (d e : ℕ) (s s' : ℝ) : ℂ :=
  ((ArithmeticFunction.moebius d : ℂ) * mellinExponential (Real.log d / Real.log N) s) *
    ((ArithmeticFunction.moebius e : ℂ) * mellinExponential (Real.log e / Real.log N) s') /
      (Nat.lcm d e : ℂ)

def crtDirichletTerm {k : ℕ} (A : IntegerTemplate k) (U : ℕ) (N : ℝ)
    (x : (Fin k → ℕ) × (Fin k → ℕ)) (s s' : Fin k → ℝ) : ℂ :=
  (A.divisorPairDensity U x.1 x.2 : ℂ) * divisorMellinFactor N x.1 s * divisorMellinFactor N x.2 s'

end

end Erdos287.ZeroMomentMellin
end

-- Source: Erdos287/ZeroMomentMellin/Fubini.lean (github.com/Galuisss/erdos-287-lean) ; modified
section
namespace Erdos287.ZeroMomentMellin

noncomputable section

open MeasureTheory Set Filter BFMCoefficients

end

end Erdos287.ZeroMomentMellin
end

-- Source: Erdos287/ZeroMomentMellin/FourierTails.lean (github.com/Galuisss/erdos-287-lean) ; modified
section
namespace Erdos287.ZeroMomentMellin

noncomputable section

open MeasureTheory Set Filter BFMCoefficients KernelIntegrals

seal sieveDimension

def highFrequencySet (k : ℕ) (H : ℝ) : Set ((Fin k → ℝ) × (Fin k → ℝ)) :=
  {z | ∃ i, H < |z.1 i| ∨ H < |z.2 i|}

theorem measurableSet_highFrequencySet (k : ℕ) (H : ℝ) : MeasurableSet (highFrequencySet k H) := by
  unfold highFrequencySet
  simp_rw [ofPred_exists, ofPred_or]
  apply MeasurableSet.iUnion
  intro i
  exact (measurableSet_lt measurable_const (by fun_prop)).union
    (measurableSet_lt measurable_const (by fun_prop))

end

end Erdos287.ZeroMomentMellin
end

-- Source: Erdos287/ZeroMomentMellin/PrimeSupport.lean (github.com/Galuisss/erdos-287-lean) ; modified
section
namespace Erdos287.ZeroMomentMellin

noncomputable section

open MeasureTheory Set Filter BFMCoefficients

def tuplePrimeSupport {k : ℕ} (x : (Fin k → ℕ) × (Fin k → ℕ)) : Finset ℕ :=
  Finset.univ.biUnion fun i ↦ (x.1 i).primeFactors ∪ (x.2 i).primeFactors

theorem mem_tuplePrimeSupport {k : ℕ} (x : (Fin k → ℕ) × (Fin k → ℕ)) (p : ℕ) :
    p ∈ tuplePrimeSupport x ↔ ∃ i, p ∈ (x.1 i).primeFactors ∨ p ∈ (x.2 i).primeFactors := by
  classical
  simp [tuplePrimeSupport]

end

end Erdos287.ZeroMomentMellin
end

-- Source: Erdos287/ZeroMomentMellin/Decorations.lean (github.com/Galuisss/erdos-287-lean) ; modified
section
namespace Erdos287.ZeroMomentMellin

noncomputable section

open MeasureTheory Set Filter BFMCoefficients

local instance (p : Prop) : Decidable p := Classical.propDecidable p

inductive PrimeState (k : ℕ)
  | absent
  | left (i : Fin k)
  | right (i : Fin k)
  | both (i : Fin k)
  deriving DecidableEq, Fintype

instance (k : ℕ) : Zero (PrimeState k) := ⟨PrimeState.absent⟩

abbrev OutsidePrime (W : ℕ) := {p : ℕ // p.Prime ∧ ¬p ∣ W}

abbrev PrimeDecoration (k W : ℕ) := OutsidePrime W →₀ PrimeState k

def leftPrimes {k W : ℕ} (a : PrimeDecoration k W) (i : Fin k) : Finset (OutsidePrime W) :=
  a.support.filter fun p ↦ a p = PrimeState.left i ∨ a p = PrimeState.both i

def rightPrimes {k W : ℕ} (a : PrimeDecoration k W) (i : Fin k) : Finset (OutsidePrime W) :=
  a.support.filter fun p ↦ a p = PrimeState.right i ∨ a p = PrimeState.both i

def assemble {k W : ℕ} (a : PrimeDecoration k W) : (Fin k → ℕ) × (Fin k → ℕ) :=
  (fun i ↦ ∏ p ∈ leftPrimes a i, (p : ℕ), fun i ↦ ∏ p ∈ rightPrimes a i, (p : ℕ))

theorem prime_dvd_product_iff {W : ℕ} (p : OutsidePrime W) (S : Finset (OutsidePrime W)) :
    (p : ℕ) ∣ ∏ q ∈ S, (q : ℕ) ↔ p ∈ S := by
  constructor
  · intro h
    have hp : Nat.Prime (p : ℕ) := p.property.1
    obtain ⟨q, hq, hpq⟩ := (hp.prime.dvd_finsetProd_iff _).mp h
    have hpq' : p = q := Subtype.ext ((q.property.1.dvd_iff_eq p.property.1.ne_one).mp hpq).symm
    exact hpq'.symm ▸ hq
  · intro hp
    exact Finset.dvd_prod_of_mem _ hp

theorem prime_dvd_assemble_left {k W : ℕ} (a : PrimeDecoration k W) (p : OutsidePrime W) (i : Fin k) :
    (p : ℕ) ∣ (assemble a).1 i ↔ a p = PrimeState.left i ∨ a p = PrimeState.both i := by
  rw [assemble, prime_dvd_product_iff]
  simp only [leftPrimes, Finset.mem_filter, Finsupp.mem_support_iff]
  constructor
  · exact And.right
  · intro h
    refine ⟨?_, h⟩
    rcases h with h | h <;> rw [h] <;>
      change _ ≠ PrimeState.absent <;> intro hz <;> cases hz

theorem prime_dvd_assemble_right {k W : ℕ} (a : PrimeDecoration k W) (p : OutsidePrime W) (i : Fin k) :
    (p : ℕ) ∣ (assemble a).2 i ↔ a p = PrimeState.right i ∨ a p = PrimeState.both i := by
  rw [assemble, prime_dvd_product_iff]
  simp only [rightPrimes, Finset.mem_filter, Finsupp.mem_support_iff]
  constructor
  · exact And.right
  · intro h
    refine ⟨?_, h⟩
    rcases h with h | h <;> rw [h] <;>
      change _ ≠ PrimeState.absent <;> intro hz <;> cases hz

theorem product_primes_coprime {W : ℕ} (S : Finset (OutsidePrime W)) :
    (∏ p ∈ S, (p : ℕ)).Coprime W :=
  Nat.Coprime.prod_left fun p _ ↦ (p.property.1.coprime_iff_not_dvd).mpr p.property.2

end

end Erdos287.ZeroMomentMellin
end

-- Source: Erdos287/ZeroMomentMellin/LocalFactors.lean (github.com/Galuisss/erdos-287-lean) ; modified
section
namespace Erdos287.ZeroMomentMellin

noncomputable section

open MeasureTheory Set Filter BFMCoefficients

end

end Erdos287.ZeroMomentMellin
end

-- Source: Erdos287/ZeroMomentMellin/ArithmeticFactorization.lean (github.com/Galuisss/erdos-287-lean) ; modified
section
namespace Erdos287.ZeroMomentMellin

noncomputable section

open MeasureTheory Set Filter BFMCoefficients

local instance (p : Prop) : Decidable p := Classical.propDecidable p

theorem mellinExponential_add (t u s : ℝ) :
    mellinExponential (t + u) s = mellinExponential t s * mellinExponential u s := by
  unfold mellinExponential
  rw [← Complex.exp_add]
  congr 1
  push_cast
  ring

end

end Erdos287.ZeroMomentMellin
end

-- Source: Erdos287/ZeroMomentMellin/FinsuppEuler.lean (github.com/Galuisss/erdos-287-lean) ; modified
section
namespace Erdos287.ZeroMomentMellin

noncomputable section

open MeasureTheory Set Filter
open scoped Topology

section

variable {ι M : Type*} [DecidableEq ι] [Zero M]

def extendState (P : Finset ι) (v : P → M) : ι →₀ M :=
  Finsupp.onFinset P (fun i ↦ if hi : i ∈ P then v ⟨i, hi⟩ else 0)
    (fun i hi ↦ by by_contra h; exact hi (by simp [h]))

@[simp] theorem extendState_apply_mem (P : Finset ι) (v : P → M) (i : P) :
    extendState P v i = v i := by simp [extendState]

variable [Fintype M] [DecidableEq M]

end

end

end Erdos287.ZeroMomentMellin
end

-- Source: Erdos287/ZeroMomentMellin/EulerProduct.lean (github.com/Galuisss/erdos-287-lean) ; modified
section
namespace Erdos287.ZeroMomentMellin

noncomputable section

open MeasureTheory Set Filter

end

end Erdos287.ZeroMomentMellin
end

-- Source: Erdos287/ZeroMomentMellin/ZetaProduct.lean (github.com/Galuisss/erdos-287-lean) ; modified
section
namespace Erdos287.ZeroMomentMellin

noncomputable section

open MeasureTheory Set Filter BFMCoefficients EulerFactors
open scoped Topology

end

end Erdos287.ZeroMomentMellin
end

-- Source: Erdos287/ZeroMomentMellin/GlobalBound.lean (github.com/Galuisss/erdos-287-lean) ; modified
section
namespace Erdos287.ZeroMomentMellin

noncomputable section

open MeasureTheory Set Filter BFMCoefficients

theorem rpow_series_le_two_add_inv {ε : ℝ} (hε : 0 < ε) :
    (∑' n : ℕ, (n : ℝ) ^ (-1 - ε)) ≤ 2 + ε⁻¹ := by
  have hs : 1 < (1 + (ε : ℂ)).re := by simpa using hε
  have heq : ((∑' n : ℕ, (n : ℝ) ^ (-1 - ε) : ℝ) : ℂ) = riemannZeta (1 + (ε : ℂ)) := by
    rw [Complex.ofReal_tsum, ← tsum_riemannZetaSummand hs]
    apply tsum_congr
    intro n
    rw [Complex.ofReal_cpow (Nat.cast_nonneg _)]
    change ((n : ℝ) : ℂ) ^ ((-1 - ε : ℝ) : ℂ) = (n : ℂ) ^ (-(1 + (ε : ℂ)))
    congr 1
    push_cast
    ring
  have hbound := ZetaApprox.norm_zeta_sub_pole hs
  have hζ : ‖riemannZeta (1 + (ε : ℂ))‖ ≤ 2 + ε⁻¹ := by
    have hn : ‖(1 : ℂ) + ε‖ = 1 + ε := by
      rw [← Complex.ofReal_one, ← Complex.ofReal_add, Complex.norm_real, Real.norm_of_nonneg (by linarith)]
    have htri := (norm_add_le (riemannZeta (1 + (ε : ℂ)) - 1 / ε) (1 / (ε : ℂ)))
    simp only [sub_add_cancel] at htri
    have hi : ‖1 / (ε : ℂ)‖ = ε⁻¹ := by simp [Real.norm_of_nonneg hε.le, one_div]
    rw [show (1 + (ε : ℂ)) - 1 = ε by ring, hn] at hbound
    simp only [Complex.add_re, Complex.one_re, Complex.ofReal_re] at hbound
    have hratio : (1 + ε) / (1 + ε) = 1 := div_self (by linarith)
    rw [hratio] at hbound
    rw [hi] at htri
    linarith
  have hn : 0 ≤ ∑' n : ℕ, (n : ℝ) ^ (-1 - ε) := tsum_nonneg (fun _ ↦ by positivity)
  rw [← heq, Complex.norm_real, Real.norm_of_nonneg hn] at hζ
  exact hζ

end

end Erdos287.ZeroMomentMellin
end

-- Source: Erdos287/SinglePrimeMoment/TotientSeries.lean (github.com/Galuisss/erdos-287-lean) ; modified
section
namespace Erdos287.SinglePrimeMoment

noncomputable section

open ZeroMomentMellin

def divisorFactorPair (x : Σ n : ℕ, n.divisors) : ℕ × ℕ := (x.2.val, x.1 / x.2.val)

theorem divisorFactorPair_mul (x : Σ n : ℕ, n.divisors) :
    (divisorFactorPair x).1 * (divisorFactorPair x).2 = x.1 :=
  Nat.mul_div_cancel' (Nat.dvd_of_mem_divisors x.2.property)

theorem divisorFactorPair_injective : Function.Injective divisorFactorPair := by
  intro x y h
  have hn : x.1 = y.1 := by rw [← divisorFactorPair_mul x, ← divisorFactorPair_mul y, h]
  cases x with
  | mk n d =>
    cases y with
    | mk m e =>
      dsimp only at hn
      subst m
      congr 1
      apply Subtype.ext
      exact congrArg Prod.fst h

theorem divisor_rpow_sigma {ε : ℝ} (hε : 0 < ε) :
    Summable (fun x : Σ n : ℕ, n.divisors ↦ (x.1 : ℝ) ^ (-1 - ε)) := by
  have hs : Summable (fun n : ℕ ↦ (n : ℝ) ^ (-1 - ε)) := Real.summable_nat_rpow.mpr (by linarith)
  have hp := hs.mul_of_nonneg hs (fun _ ↦ by positivity) (fun _ ↦ by positivity)
  apply (hp.comp_injective divisorFactorPair_injective).congr
  intro x
  dsimp only [Function.comp_def]
  rw [← Real.mul_rpow (Nat.cast_nonneg _) (Nat.cast_nonneg _), ← Nat.cast_mul, divisorFactorPair_mul]

theorem divisor_rpow_summable {ε : ℝ} (hε : 0 < ε) :
    Summable (fun n : ℕ ↦ (n.divisors.card : ℝ) * (n : ℝ) ^ (-1 - ε)) := by
  have hs := ((summable_sigma_of_nonneg (fun x : Σ n : ℕ, n.divisors ↦
    (by positivity : 0 ≤ (x.1 : ℝ) ^ (-1 - ε)))).mp (divisor_rpow_sigma hε)).2
  simpa only [tsum_fintype, Finset.sum_const, Finset.card_univ, Fintype.card_coe, nsmul_eq_mul] using hs

theorem divisor_rpow_tsum_bound {ε : ℝ} (hε : 0 < ε) :
    (∑' n : ℕ, (n.divisors.card : ℝ) * (n : ℝ) ^ (-1 - ε)) ≤ (2 + ε⁻¹) ^ 2 := by
  have hs : Summable (fun n : ℕ ↦ (n : ℝ) ^ (-1 - ε)) := Real.summable_nat_rpow.mpr (by linarith)
  have hp := hs.mul_of_nonneg hs (fun _ ↦ by positivity) (fun _ ↦ by positivity)
  have ht := tsum_comp_le_tsum_of_inj hp (fun _ ↦ by positivity) divisorFactorPair_injective
  have hid : (∑' x : Σ n : ℕ, n.divisors,
      ((divisorFactorPair x).1 : ℝ) ^ (-1 - ε) * ((divisorFactorPair x).2 : ℝ) ^ (-1 - ε)) =
      ∑' n : ℕ, (n.divisors.card : ℝ) * (n : ℝ) ^ (-1 - ε) := by
    have hf : (fun x : Σ n : ℕ, n.divisors ↦
      ((divisorFactorPair x).1 : ℝ) ^ (-1 - ε) * ((divisorFactorPair x).2 : ℝ) ^ (-1 - ε)) =
      (fun x : Σ n : ℕ, n.divisors ↦ (x.1 : ℝ) ^ (-1 - ε)) := by
      funext x
      rw [← Real.mul_rpow (Nat.cast_nonneg _) (Nat.cast_nonneg _), ← Nat.cast_mul, divisorFactorPair_mul]
    rw [hf, (divisor_rpow_sigma hε).tsum_sigma]
    simp only [tsum_fintype, Finset.sum_const, Finset.card_univ, Fintype.card_coe, nsmul_eq_mul]
  dsimp only [Function.comp_def] at ht
  rw [hid, ← hs.tsum_mul_tsum hs hp] at ht
  exact ht.trans (by
    have hn : 0 ≤ ∑' n : ℕ, (n : ℝ) ^ (-1 - ε) := tsum_nonneg (fun _ ↦ by positivity)
    simpa only [pow_two] using mul_le_mul (rpow_series_le_two_add_inv hε)
      (rpow_series_le_two_add_inv hε) hn (by positivity : 0 ≤ 2 + ε⁻¹))

end

end Erdos287.SinglePrimeMoment
end

-- Source: Erdos287/HolomorphicPoincare/WeightTwoSeries.lean (github.com/Galuisss/erdos-287-lean) ; modified
section
namespace Erdos287.HolomorphicPoincare

noncomputable section

open MaassPoincare

lemma norm_kloostermanSum_le_seed (q : ℕ) [NeZero q] (m n : ℕ) (hn : 0 < n) :
    ‖kloostermanSum q m n‖ ≤ (q.divisors.card : ℝ) * Real.sqrt n * Real.sqrt q := by
  rw [kloostermanSum_eq_project, Kloosterman.sum_intCast]
  simp only [Int.cast_natCast]
  have hh := Kloosterman.completeKloosterman_weil_zmod q (m : ZMod q) (n : ℤ)
  simp only [Int.natAbs_natCast] at hh
  have hg : q.gcd ((m : ZMod q).val.gcd n) ≤ n :=
    Nat.le_of_dvd hn ((Nat.gcd_dvd_right q _).trans (Nat.gcd_dvd_right _ n))
  have hgR : (q.gcd ((m : ZMod q).val.gcd n) : ℝ) ≤ (n : ℝ) := by exact_mod_cast hg
  exact hh.trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hgR) (by positivity))
    (by positivity))

lemma norm_weightTwo_trace_term_le {N n m : ℕ} (hn : 0 < n) (hm : 0 < m)
    (q : Modulus N) :
    ‖kloostermanSum q.val m n * traceKernel 2 n m q.val‖ ≤
      (Real.pi * Real.exp (2 * Real.pi) * m * Real.sqrt n) *
        ((q.val.divisors.card : ℝ) * (q.val : ℝ) ^ (-1 - (1 / 2 : ℝ))) := by
  have hq : (0 : ℝ) < q.val := by exact_mod_cast q.property.1
  rw [norm_mul]
  have hh := mul_le_mul (norm_kloostermanSum_le_seed q.val m n hn)
    (norm_traceKernel_two_le hn hm hq) (norm_nonneg _) (by positivity)
  apply hh.trans_eq
  have he : Real.sqrt q.val / (q.val : ℝ) ^ 2 =
      (q.val : ℝ) ^ (-1 - (1 / 2 : ℝ)) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_sub hq]
    norm_num
  calc
    _ = (Real.pi * Real.exp (2 * Real.pi) * m * Real.sqrt n) *
        ((q.val.divisors.card : ℝ) * (Real.sqrt q.val / (q.val : ℝ) ^ 2)) := by ring
    _ = _ := by rw [he]

theorem summable_weightTwo_bessel_trace {N n m : ℕ} (hn : 0 < n) (hm : 0 < m) :
    Summable (fun q : Modulus N => kloostermanSum q.val m n * traceKernel 2 n m q.val) := by
  have hs := ((SinglePrimeMoment.divisor_rpow_summable
    (by norm_num : (0 : ℝ) < 1 / 2)).comp_injective
      (Subtype.val_injective (p := fun q : ℕ => 0 < q ∧ N ∣ q))).mul_left
        (Real.pi * Real.exp (2 * Real.pi) * m * Real.sqrt n)
  exact hs.of_norm_bounded (norm_weightTwo_trace_term_le hn hm)

def weightTwoCoefficient (N n m : ℕ) : ℂ :=
  if m = 0 then 0 else (if m = n then 1 else 0) +
    ∑' q : Modulus N, kloostermanSum q.val m n * traceKernel 2 n m q.val

end

end Erdos287.HolomorphicPoincare
end

-- Source: Erdos287/HolomorphicPoincare/WeightedCompletion.lean (github.com/Galuisss/erdos-287-lean) ; modified
section
namespace Erdos287.HolomorphicPoincare

noncomputable section

open Finset

def completionBudget (q : ℕ) (n : ℤ) : ℝ :=
  (3 + 2 * Real.log q) *
    ((q.divisors.card : ℝ) * Real.sqrt (q.gcd n.natAbs) * Real.sqrt q)

theorem norm_weighted_reciprocal_le (q : ℕ) [NeZero q] (n : ℤ) (W : ℕ → ℂ) :
    ‖∑ j ∈ range q, Kloosterman.reciprocalPhase q n (j : ZMod q) * W j‖ ≤
      completionBudget q n * (‖W (q - 1)‖ +
        ∑ j ∈ range (q - 1), ‖W (j + 1) - W j‖) := by
  let a : ℕ → ℂ := fun j => Kloosterman.reciprocalPhase q n (j : ZMod q)
  have hB (L : ℕ) (hL : L ≤ q) : ‖∑ j ∈ range L, a j‖ ≤ completionBudget q n := by
    simpa only [Kloosterman.incompleteReciprocal, Int.cast_zero, zero_add, a, completionBudget]
      using Kloosterman.incompleteReciprocal_norm_le_weil q n 0 L hL
  have hidentity := Finset.sum_range_by_parts' a W q
  simp only [smul_eq_mul] at hidentity
  rw [hidentity]
  calc
    _ ≤ ‖(∑ j ∈ range q, a j) * W (q - 1)‖ +
        ‖∑ i ∈ range (q - 1), (∑ j ∈ range (i + 1), a j) * (W (i + 1) - W i)‖ :=
      norm_sub_le _ _
    _ ≤ completionBudget q n * ‖W (q - 1)‖ +
        ∑ i ∈ range (q - 1), completionBudget q n * ‖W (i + 1) - W i‖ := by
      apply add_le_add
      · rw [norm_mul]
        exact mul_le_mul_of_nonneg_right (hB q le_rfl) (norm_nonneg _)
      · apply (norm_sum_le _ _).trans
        apply Finset.sum_le_sum
        intro i hi
        rw [norm_mul]
        exact mul_le_mul_of_nonneg_right (hB (i + 1) (by
          have := Finset.mem_range.mp hi
          omega)) (norm_nonneg _)
    _ = _ := by rw [mul_add, mul_sum]

end

end Erdos287.HolomorphicPoincare
end

-- Source: Erdos287/HolomorphicPoincare/WeightedPeriodization.lean (github.com/Galuisss/erdos-287-lean) ; modified
section
namespace Erdos287.HolomorphicPoincare

noncomputable section

open MeasureTheory Finset

def reciprocalBlock (q : ℕ) [NeZero q] (n : ℤ) (f : ℝ → ℂ) (x : ℝ) (k : ℤ) : ℂ :=
  ∑ j ∈ range q, Kloosterman.reciprocalPhase q n (j : ZMod q) * f ((x + k) + (j : ℝ) / q)

theorem reciprocalBlock_summable_norm_and_bound (q : ℕ) [NeZero q] (n : ℤ)
    {f f' : ℝ → ℂ} (hf : Integrable f) (hf' : Integrable f')
    (hd : ∀ t, HasDerivAt f (f' t) t) (x : ℝ) :
    Summable (fun k : ℤ => ‖reciprocalBlock q n f x k‖) ∧
      ‖∑' k : ℤ, reciprocalBlock q n f x k‖ ≤
        completionBudget q n * ((∫ t : ℝ, ‖f t‖) + 2 * ∫ t : ℝ, ‖f' t‖) := by
  have hq : (0 : ℝ) < q := by exact_mod_cast NeZero.pos q
  have hq1 : (1 : ℝ) ≤ q := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne q)
  have hB : 0 ≤ completionBudget q n := by
    unfold completionBudget
    have := Real.log_nonneg hq1
    positivity
  let a : ℝ := x + ((q - 1 : ℕ) : ℝ) / q
  have hs := sampling_norm_summable_and_tsum_le hf hf' hd a
  have hi := hf'.norm.hasSum_intervalIntegral x
  let majorant : ℤ → ℝ := fun k => completionBudget q n *
    (‖f (a + k)‖ + ∫ t in (x + k)..(x + k) + 1, ‖f' t‖)
  have hmajorant : Summable majorant := (hs.1.add hi.summable).mul_left _
  have hpoint (k : ℤ) : ‖reciprocalBlock q n f x k‖ ≤ majorant k := by
    have hh := norm_weighted_reciprocal_le q n (fun j => f ((x + k) + (j : ℝ) / q))
    apply hh.trans
    apply mul_le_mul_of_nonneg_left _ hB
    have hend : (x + (k : ℝ)) + ((q - 1 : ℕ) : ℝ) / q = a + k := by dsimp [a]; ring
    rw [hend]
    apply add_le_add le_rfl
    exact finite_variation_le_integral hf' hd (NeZero.pos q) (x + k)
  have hsum : Summable (fun k : ℤ => ‖reciprocalBlock q n f x k‖) :=
    hmajorant.of_nonneg_of_le (fun _ => norm_nonneg _) hpoint
  refine ⟨hsum, ?_⟩
  apply (norm_tsum_le_tsum_norm hsum).trans
  apply (hsum.tsum_le_tsum hpoint hmajorant).trans
  calc
    (∑' k : ℤ, majorant k) = completionBudget q n *
        ((∑' k : ℤ, ‖f (a + k)‖) + ∫ t : ℝ, ‖f' t‖) := by
      unfold majorant
      rw [tsum_mul_left, hs.1.tsum_add hi.summable, hi.tsum_eq]
    _ ≤ completionBudget q n *
        (((∫ t : ℝ, ‖f t‖) + ∫ t : ℝ, ‖f' t‖) + ∫ t : ℝ, ‖f' t‖) :=
      mul_le_mul_of_nonneg_left (add_le_add hs.2 le_rfl) hB
    _ = _ := by ring

end

end Erdos287.HolomorphicPoincare
end

-- Source: Erdos287/HolomorphicPoincare/CompletionSeries.lean (github.com/Galuisss/erdos-287-lean) ; modified
section
namespace Erdos287.HolomorphicPoincare

noncomputable section

open MaassPoincare

lemma completionBudget_nonneg (q : ℕ) [NeZero q] (n : ℤ) : 0 ≤ completionBudget q n := by
  have hq : (1 : ℝ) ≤ q := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne q)
  have := Real.log_nonneg hq
  unfold completionBudget
  positivity

lemma completionBudget_div_sq_le (q n : ℕ) [NeZero q] (hn : 0 < n) :
    completionBudget q n / (q : ℝ) ^ 2 ≤
      (11 * Real.sqrt n) * ((q.divisors.card : ℝ) * (q : ℝ) ^ (-1 - (1 / 4 : ℝ))) := by
  have hq : (0 : ℝ) < q := by exact_mod_cast NeZero.pos q
  have hq1 : (1 : ℝ) ≤ q := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne q)
  have hp : (1 : ℝ) ≤ (q : ℝ) ^ (1 / 4 : ℝ) := Real.one_le_rpow hq1 (by norm_num)
  have hl := Real.log_le_rpow_div hq.le (by norm_num : (0 : ℝ) < 1 / 4)
  have hlog : 3 + 2 * Real.log q ≤ 11 * (q : ℝ) ^ (1 / 4 : ℝ) := by nlinarith
  have hg : q.gcd n ≤ n := Nat.le_of_dvd hn (Nat.gcd_dvd_right q n)
  have hgR : (q.gcd n : ℝ) ≤ n := by exact_mod_cast hg
  have hsqrt := Real.sqrt_le_sqrt hgR
  have hb : completionBudget q n ≤
      (11 * (q : ℝ) ^ (1 / 4 : ℝ)) * ((q.divisors.card : ℝ) * Real.sqrt n * Real.sqrt q) := by
    unfold completionBudget
    simp only [Int.natAbs_natCast]
    exact mul_le_mul hlog (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hsqrt (by positivity)) (by positivity)) (by positivity) (by positivity)
  apply (div_le_div_of_nonneg_right hb (sq_nonneg (q : ℝ))).trans_eq
  have he : (q : ℝ) ^ (1 / 4 : ℝ) * Real.sqrt q / (q : ℝ) ^ 2 =
      (q : ℝ) ^ (-1 - (1 / 4 : ℝ)) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_add hq, ← Real.rpow_natCast, ← Real.rpow_sub hq]
    norm_num
  calc
    _ = (11 * Real.sqrt n) * ((q.divisors.card : ℝ) *
        ((q : ℝ) ^ (1 / 4 : ℝ) * Real.sqrt q / (q : ℝ) ^ 2)) := by ring
    _ = _ := by rw [he]

theorem summable_completionBudget_div_sq {N n : ℕ} (hn : 0 < n) :
    Summable (fun q : Modulus N => completionBudget q.val n / (q.val : ℝ) ^ 2) := by
  have hs := ((SinglePrimeMoment.divisor_rpow_summable
    (by norm_num : (0 : ℝ) < 1 / 4)).comp_injective
      (Subtype.val_injective (p := fun q : ℕ => 0 < q ∧ N ∣ q))).mul_left (11 * Real.sqrt n)
  exact hs.of_nonneg_of_le (fun q => div_nonneg (completionBudget_nonneg q.val n) (sq_nonneg _))
    (fun q => completionBudget_div_sq_le q.val n hn)

end

end Erdos287.HolomorphicPoincare
end

-- Source: Erdos287/HolomorphicPoincare/InterpolatedKernel.lean (github.com/Galuisss/erdos-287-lean) ; modified
section
seal Real.instZero Real.instOne Real.instAdd Real.instNeg Real.instMul Real.instInv Real.instLT Real.instLE Real.instMax Real.instMin
section

namespace Erdos287.HolomorphicPoincare

noncomputable section

def weightTwoKernelConstant : ℝ := 4 * Real.exp (2 * Real.pi)

lemma weightTwoKernelConstant_pos : 0 < weightTwoKernelConstant := by
  unfold weightTwoKernelConstant
  positivity

theorem norm_traceKernel_two_interpolated {n m : ℕ} (hn : 0 < n) (hm : 0 < m)
    {c : ℝ} (hc : 0 < c) :
    ‖traceKernel 2 n m c‖ ≤
      weightTwoKernelConstant * (m : ℝ) ^ (7 / 8 : ℝ) * c ^ (-7 / 4 : ℝ) := by
  let D := weightTwoKernelConstant
  have hD : 0 ≤ D := weightTwoKernelConstant_pos.le
  have hmR : (0 : ℝ) < m := by exact_mod_cast hm
  have hsmall : ‖traceKernel 2 n m c‖ ≤ D * m * c ^ (-2 : ℝ) := by
    apply (norm_traceKernel_two_le hn hm hc).trans
    rw [Real.rpow_neg hc.le, Real.rpow_two]
    dsimp only [D, weightTwoKernelConstant]
    have hh := mul_le_mul_of_nonneg_right Real.pi_lt_four.le
      (show 0 ≤ Real.exp (2 * Real.pi) * m / c ^ 2 by positivity)
    convert hh using 1 <;> ring
  have hlarge : ‖traceKernel 2 n m c‖ ≤ D * (m : ℝ) ^ (1 / 2 : ℝ) * c ^ (-1 : ℝ) := by
    have hh := norm_traceKernel_two_le_sqrt hn hm hc
    rw [Real.rpow_neg_one, ← Real.sqrt_eq_rpow]
    exact hh
  calc
    _ = ‖traceKernel 2 n m c‖ ^ (3 / 4 : ℝ) *
        ‖traceKernel 2 n m c‖ ^ (1 / 4 : ℝ) := by
      rw [← Real.rpow_add' (norm_nonneg _) (by norm_num : (3 / 4 : ℝ) + 1 / 4 ≠ 0)]
      norm_num
    _ ≤ (D * m * c ^ (-2 : ℝ)) ^ (3 / 4 : ℝ) *
        (D * (m : ℝ) ^ (1 / 2 : ℝ) * c ^ (-1 : ℝ)) ^ (1 / 4 : ℝ) :=
      mul_le_mul (Real.rpow_le_rpow (norm_nonneg _) hsmall (by norm_num))
        (Real.rpow_le_rpow (norm_nonneg _) hlarge (by norm_num)) (by positivity) (by positivity)
    _ = _ := by
      simp only [Real.mul_rpow (mul_nonneg hD hmR.le) (Real.rpow_nonneg hc.le _),
        Real.mul_rpow (mul_nonneg hD (Real.rpow_nonneg hmR.le _)) (Real.rpow_nonneg hc.le _),
        Real.mul_rpow hD hmR.le, Real.mul_rpow hD (Real.rpow_nonneg hmR.le _),
        ← Real.rpow_mul hc.le, ← Real.rpow_mul hmR.le]
      calc
        _ = (D ^ (3 / 4 : ℝ) * D ^ (1 / 4 : ℝ)) *
            ((m : ℝ) ^ (3 / 4 : ℝ) * (m : ℝ) ^ ((1 / 2 : ℝ) * (1 / 4))) *
            (c ^ ((-2 : ℝ) * (3 / 4)) * c ^ ((-1 : ℝ) * (1 / 4))) := by ring
        _ = _ := by
          rw [← Real.rpow_add weightTwoKernelConstant_pos,
            ← Real.rpow_add hmR, ← Real.rpow_add hc]
          norm_num

end

end Erdos287.HolomorphicPoincare
end
end

-- Source: Erdos287/HolomorphicPoincare/EndpointCoefficientBound.lean (github.com/Galuisss/erdos-287-lean) ; modified
section
namespace Erdos287.HolomorphicPoincare

noncomputable section

open MaassPoincare

lemma norm_weightTwo_trace_term_interpolated {N n m : ℕ} (hn : 0 < n) (hm : 0 < m)
    (q : Modulus N) :
    ‖kloostermanSum q.val m n * traceKernel 2 n m q.val‖ ≤
      (weightTwoKernelConstant * Real.sqrt n * (m : ℝ) ^ (7 / 8 : ℝ)) *
        ((q.val.divisors.card : ℝ) * (q.val : ℝ) ^ (-1 - (1 / 4 : ℝ))) := by
  have hq : (0 : ℝ) < q.val := by exact_mod_cast q.property.1
  rw [norm_mul]
  apply (mul_le_mul (norm_kloostermanSum_le_seed q.val m n hn)
    (norm_traceKernel_two_interpolated hn hm hq) (norm_nonneg _) (by positivity)).trans_eq
  rw [show Real.sqrt (q.val : ℝ) = (q.val : ℝ) ^ (1 / 2 : ℝ) from Real.sqrt_eq_rpow _]
  have he : (q.val : ℝ) ^ (1 / 2 : ℝ) * (q.val : ℝ) ^ (-7 / 4 : ℝ) =
      (q.val : ℝ) ^ (-1 - (1 / 4 : ℝ)) := by
    rw [← Real.rpow_add hq]
    norm_num
  calc
    _ = (weightTwoKernelConstant * Real.sqrt n * (m : ℝ) ^ (7 / 8 : ℝ)) *
        (q.val.divisors.card : ℝ) *
          ((q.val : ℝ) ^ (1 / 2 : ℝ) * (q.val : ℝ) ^ (-7 / 4 : ℝ)) := by ring
    _ = _ := by rw [he]; ring

lemma divisor_modulus_tsum_le {N : ℕ} :
    (∑' q : Modulus N, (q.val.divisors.card : ℝ) *
      (q.val : ℝ) ^ (-1 - (1 / 4 : ℝ))) ≤ 36 := by
  have hs := SinglePrimeMoment.divisor_rpow_summable (by norm_num : (0 : ℝ) < 1 / 4)
  have hh := tsum_comp_le_tsum_of_inj hs (fun _ => by positivity)
    (Subtype.val_injective (p := fun q : ℕ => 0 < q ∧ N ∣ q))
  apply hh.trans
  convert SinglePrimeMoment.divisor_rpow_tsum_bound (by norm_num : (0 : ℝ) < 1 / 4)
    using 1 <;> norm_num

def weightTwoCoefficientConstant (n : ℕ) : ℝ :=
  1 + 36 * weightTwoKernelConstant * Real.sqrt n

theorem norm_weightTwoCoefficient_le {N n m : ℕ} (hn : 0 < n) (hm : 0 < m) :
    ‖weightTwoCoefficient N n m‖ ≤
      weightTwoCoefficientConstant n * (m : ℝ) ^ (7 / 8 : ℝ) := by
  have hmR : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have hp : (1 : ℝ) ≤ (m : ℝ) ^ (7 / 8 : ℝ) := Real.one_le_rpow hmR (by norm_num)
  have hnorm := (summable_weightTwo_bessel_trace (N := N) hn hm).norm
  have henv := ((SinglePrimeMoment.divisor_rpow_summable
    (by norm_num : (0 : ℝ) < 1 / 4)).comp_injective
      (Subtype.val_injective (p := fun q : ℕ => 0 < q ∧ N ∣ q))).mul_left
        (weightTwoKernelConstant * Real.sqrt n * (m : ℝ) ^ (7 / 8 : ℝ))
  have hh := (norm_tsum_le_tsum_norm hnorm).trans
    (hnorm.tsum_le_tsum (norm_weightTwo_trace_term_interpolated hn hm) henv)
  rw [tsum_mul_left] at hh
  have hsum := mul_le_mul_of_nonneg_left (divisor_modulus_tsum_le (N := N))
    (show 0 ≤ weightTwoKernelConstant * Real.sqrt n * (m : ℝ) ^ (7 / 8 : ℝ) by
      exact mul_nonneg (mul_nonneg weightTwoKernelConstant_pos.le (Real.sqrt_nonneg _))
        (Real.rpow_nonneg (Nat.cast_nonneg _) _))
  rw [weightTwoCoefficient, if_neg (Nat.ne_of_gt hm)]
  apply (norm_add_le _ _).trans
  have hdiag : ‖(if m = n then 1 else 0 : ℂ)‖ ≤ 1 := by split_ifs <;> norm_num
  apply (add_le_add hdiag (hh.trans hsum)).trans
  unfold weightTwoCoefficientConstant
  nlinarith

end

end Erdos287.HolomorphicPoincare
end

-- Source: Erdos287/KuznetsovRadial/SameSignNeumannArithmetic.lean (github.com/Galuisss/erdos-287-lean) ; modified
section
namespace Erdos287.KuznetsovRadial

noncomputable section

open MeasureTheory Set Filter BesselTransform MaassPoincare HolomorphicPoincare
open scoped Topology


set_option maxHeartbeats 1800000 in
def neumannMajorant {Y : ℝ} (g : LogTest Y) (R : ℝ) (n : ℕ) : ℝ :=
  (4 * derivativeBudget g * Real.exp (R ^ 2 / 3)) * (2 * R) ^ n / (n.factorial : ℝ)

set_option maxHeartbeats 1800000 in
lemma neumannMajorant_nonneg {Y : ℝ} (g : LogTest Y) {R : ℝ} (hR : 0 ≤ R) (n : ℕ) :
    0 ≤ neumannMajorant g R n := by
  unfold neumannMajorant
  have hD := derivativeBudget_nonneg g
  positivity

set_option maxHeartbeats 1800000 in
lemma summable_neumannMajorant_odd {Y : ℝ} (g : LogTest Y) (R : ℝ) :
    Summable (fun k : ℕ => neumannMajorant g R (2 * k + 1)) := by
  have hh : Summable (neumannMajorant g R) := by
    change Summable (fun n : ℕ => (4 * derivativeBudget g * Real.exp (R ^ 2 / 3)) *
      (2 * R) ^ n / (n.factorial : ℝ))
    simpa only [neumannMajorant, mul_div_assoc] using
      (Real.summable_pow_div_factorial (2 * R)).mul_left
        (4 * derivativeBudget g * Real.exp (R ^ 2 / 3))
  exact hh.comp_injective (by intro a b h; change 2 * a + 1 = 2 * b + 1 at h; omega)

set_option maxHeartbeats 1800000 in
lemma norm_neumannTerm_div_le {Y : ℝ} (g : LogTest Y) {R c : ℝ}
    (hR : 0 ≤ R) (hc : 1 ≤ c) {n : ℕ} (hn : 1 ≤ n) {z : ℂ} (hz : ‖z‖ ≤ R) :
    ‖neumannTerm g n (z / (c : ℂ))‖ ≤ neumannMajorant g R n / c := by
  have hcp : 0 < c := lt_of_lt_of_le zero_lt_one hc
  have hrc : 0 ≤ R / c := div_nonneg hR hcp.le
  have hz' : ‖z / (c : ℂ)‖ ≤ R / c := by
    simpa only [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hcp] using
      div_le_div_of_nonneg_right hz hcp.le
  apply (norm_neumannTerm_le g hrc n hz').trans
  have he : Real.exp ((R / c) ^ 2 / 3) ≤ Real.exp (R ^ 2 / 3) := by
    gcongr
    exact div_le_self hR hc
  have hpow : c ≤ c ^ n := by simpa only [pow_one] using pow_le_pow_right₀ hc hn
  have hD := derivativeBudget_nonneg g
  calc
    _ ≤ (4 * derivativeBudget g * Real.exp (R ^ 2 / 3)) *
        ((2 * R) ^ n / c ^ n) / (n.factorial : ℝ) := by
      rw [show (2 * (R / c)) ^ n = (2 * R) ^ n / c ^ n by
        rw [show 2 * (R / c) = (2 * R) / c by ring, div_pow]]
      exact div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left he (by positivity))
          (by positivity)) (by positivity)
    _ ≤ (4 * derivativeBudget g * Real.exp (R ^ 2 / 3)) *
        ((2 * R) ^ n / c) / (n.factorial : ℝ) := by
      gcongr
    _ = _ := by unfold neumannMajorant; ring

set_option maxHeartbeats 1800000 in
def neumannArithmeticTerm {Y : ℝ} (g : LogTest Y) {N : ℕ} (n m : ℕ)
    (k : ℕ) (q : Modulus N) : ℂ :=
  kloostermanSum q.val n m / (q.val : ℂ) *
    neumannTerm g (2 * k + 1)
      (((4 * Real.pi * Real.sqrt ((n : ℝ) * m)) : ℂ) / (q.val : ℂ))

set_option maxHeartbeats 1800000 in
lemma norm_neumannArithmeticTerm_le {Y : ℝ} (g : LogTest Y) {N : ℕ} (n m : ℕ)
    (hm : 0 < m) (k : ℕ) (q : Modulus N) :
    ‖neumannArithmeticTerm g n m k q‖ ≤
      neumannMajorant g (4 * Real.pi * Real.sqrt ((n : ℝ) * m)) (2 * k + 1) *
        ((Real.sqrt m) * (q.val.divisors.card : ℝ) *
          (q.val : ℝ) ^ (-1 - (1 / 2 : ℝ))) := by
  have hq : (0 : ℝ) < q.val := by exact_mod_cast q.property.1
  have hq1 : (1 : ℝ) ≤ q.val := by exact_mod_cast q.property.1
  have hR : 0 ≤ 4 * Real.pi * Real.sqrt ((n : ℝ) * m) := by positivity
  have hz : ‖(((4 * Real.pi * Real.sqrt ((n : ℝ) * m)) : ℝ) : ℂ)‖ ≤
      4 * Real.pi * Real.sqrt ((n : ℝ) * m) := by
    simp only [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hR, le_refl]
  have hJ := norm_neumannTerm_div_le g hR hq1 (by omega : 1 ≤ 2 * k + 1) hz
  simp only [Complex.ofReal_mul, Complex.ofReal_ofNat, Complex.ofReal_natCast] at hJ
  have hK := norm_kloostermanSum_le_seed q.val n m hm
  rw [neumannArithmeticTerm, norm_mul, norm_div, Complex.norm_natCast]
  apply (mul_le_mul (div_le_div_of_nonneg_right hK hq.le) hJ (norm_nonneg _) (by positivity)).trans_eq
  have he : Real.sqrt q.val / (q.val : ℝ) ^ 2 =
      (q.val : ℝ) ^ (-1 - (1 / 2 : ℝ)) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_sub hq]
    norm_num
  calc
    _ = neumannMajorant g (4 * Real.pi * Real.sqrt ((n : ℝ) * m)) (2 * k + 1) *
        ((Real.sqrt m) * (q.val.divisors.card : ℝ) * (Real.sqrt q.val / (q.val : ℝ) ^ 2)) := by ring
    _ = _ := by rw [he]

set_option maxHeartbeats 1800000 in
theorem summable_norm_neumannArithmeticTerm {Y : ℝ} (g : LogTest Y) {N : ℕ}
    (n m : ℕ) (hm : 0 < m) :
    Summable (fun p : ℕ × Modulus N => ‖neumannArithmeticTerm g n m p.1 p.2‖) := by
  have hs : Summable (fun q : Modulus N => (Real.sqrt m) *
      ((q.val.divisors.card : ℝ) * (q.val : ℝ) ^ (-1 - (1 / 2 : ℝ)))) :=
    ((SinglePrimeMoment.divisor_rpow_summable
    (by norm_num : (0 : ℝ) < 1 / 2)).comp_injective
      (Subtype.val_injective (p := fun q : ℕ => 0 < q ∧ N ∣ q))).mul_left (Real.sqrt m)
  have hs' : Summable (fun q : Modulus N => (Real.sqrt m) * (q.val.divisors.card : ℝ) *
      (q.val : ℝ) ^ (-1 - (1 / 2 : ℝ))) := by
    convert hs using 1
    funext q
    ring
  have hmajor := (summable_neumannMajorant_odd g
    (4 * Real.pi * Real.sqrt ((n : ℝ) * m))).mul_of_nonneg hs'
      (fun k => neumannMajorant_nonneg g (by positivity) _) (fun q => by positivity)
  exact Summable.of_nonneg_of_le (fun _ => norm_nonneg _)
    (fun p => norm_neumannArithmeticTerm_le g n m hm p.1 p.2) hmajor

set_option maxHeartbeats 1800000 in
theorem neumannArithmeticTerm_tsum_comm {Y : ℝ} (g : LogTest Y) {N : ℕ}
    (n m : ℕ) (hm : 0 < m) :
    (∑' k : ℕ, ∑' q : Modulus N, neumannArithmeticTerm g n m k q) =
      ∑' q : Modulus N, kloostermanSum q.val n m / (q.val : ℂ) *
        neumannProjection g (((4 * Real.pi * Real.sqrt ((n : ℝ) * m)) : ℂ) / (q.val : ℂ)) := by
  rw [← ((summable_norm_neumannArithmeticTerm g n m hm).of_norm).tsum_comm]
  apply tsum_congr
  intro q
  rw [neumannProjection, ← tsum_mul_left]
  rfl

end

end Erdos287.KuznetsovRadial
end

-- Source: Erdos287/KuznetsovRadial/CutoffPhysicalLimit.lean (github.com/Galuisss/erdos-287-lean) ; modified
section
namespace Erdos287.KuznetsovRadial

noncomputable section

open MeasureTheory Set Filter
open scoped Topology

lemma continuous_dilateDITest_parameter {φ : ℝ → ℂ} (hφ : Continuous φ) (x : ℝ) :
    Continuous (fun s : ℝ => dilateDITest φ s x) := by
  have hroot : Continuous inverseWatsonRoot := by unfold inverseWatsonRoot; fun_prop
  exact (continuous_const.div hroot (fun s => (inverseWatsonRoot_pos s).ne')).smul
    (hφ.comp (continuous_const.div hroot (fun s => (inverseWatsonRoot_pos s).ne')))

lemma norm_dilateDITest_le {φ : ℝ → ℂ} {C : ℝ} (hbound : ∀ x, ‖φ x‖ ≤ C) (s x : ℝ) :
    ‖dilateDITest φ s x‖ ≤ C := by
  have hC : 0 ≤ C := (norm_nonneg (φ 0)).trans (hbound 0)
  rw [dilateDITest, norm_smul, Real.norm_eq_abs, abs_of_pos (one_div_pos.mpr (inverseWatsonRoot_pos s))]
  have hi : 1 / inverseWatsonRoot s ≤ 1 :=
    (div_le_one (inverseWatsonRoot_pos s)).mpr (inverseWatsonRoot_ge_one s)
  exact (mul_le_mul hi (hbound _) (norm_nonneg _) zero_le_one).trans_eq (one_mul C)

def cutoffPhysicalAverage (φ : ℝ → ℂ) (D x : ℝ) : ℂ :=
  ∫ s : ℝ, watsonCutoffDensity (-s) * dilateDITest φ (s / D) x

lemma integrable_cutoffPhysicalAverage {φ : ℝ → ℂ} (hφ : Continuous φ) {C : ℝ}
    (hbound : ∀ x, ‖φ x‖ ≤ C) (D x : ℝ) :
    Integrable (fun s : ℝ => watsonCutoffDensity (-s) * dilateDITest φ (s / D) x) := by
  have hi := watsonCutoffDensity_integrable.comp_neg
  have hm := hi.aestronglyMeasurable.mul
    (((continuous_dilateDITest_parameter hφ x).comp (continuous_id.div_const D)).aestronglyMeasurable)
  apply (hi.norm.mul_const C).mono' hm
  apply Eventually.of_forall
  intro s
  simp only [Pi.mul_apply, Function.comp_apply, id_eq]
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_left (norm_dilateDITest_le hbound (s / D) x) (norm_nonneg _)

theorem cutoffPhysicalAverage_tendsto {φ : ℝ → ℂ} (hφ : Continuous φ)
    {l U : ℝ} (hcut : ∀ P, φ P ≠ 0 → l ≤ P ∧ P ≤ U) (x : ℝ) :
    Tendsto (fun D : ℝ => cutoffPhysicalAverage φ D x) atTop (𝓝 (φ x)) := by
  have hcompact : HasCompactSupport φ :=
    HasCompactSupport.of_support_subset_isCompact isCompact_Icc (fun P hP => hcut P hP)
  obtain ⟨C, hbound⟩ := hφ.bounded_above_of_compact_support hcompact
  have hi := watsonCutoffDensity_integrable.comp_neg
  have hlim (s : ℝ) : Tendsto (fun D : ℝ => watsonCutoffDensity (-s) * dilateDITest φ (s / D) x)
      atTop (𝓝 (watsonCutoffDensity (-s) * φ x)) := by
    have harg : Tendsto (fun D : ℝ => s / D) atTop (𝓝 0) := tendsto_const_nhds.div_atTop tendsto_id
    have hh := ((continuous_dilateDITest_parameter hφ x).continuousAt.tendsto.comp harg).const_mul
      (watsonCutoffDensity (-s))
    simpa only [Function.comp_apply, dilateDITest_zero] using hh
  have hh := tendsto_integral_filter_of_dominated_convergence (fun s : ℝ => ‖watsonCutoffDensity (-s)‖ * C)
    (Eventually.of_forall (fun D => (integrable_cutoffPhysicalAverage hφ hbound D x).aestronglyMeasurable))
    (Eventually.of_forall (fun D => Eventually.of_forall (fun s => by
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_left (norm_dilateDITest_le hbound (s / D) x) (norm_nonneg _))))
    (hi.norm.mul_const C) (Eventually.of_forall hlim)
  have hmass : (∫ s : ℝ, watsonCutoffDensity (-s)) = 1 := by
    rw [integral_neg_eq_self, watsonCutoffDensity_mass]
  rw [integral_mul_const, hmass, one_mul] at hh
  exact hh

end

end Erdos287.KuznetsovRadial
end

-- Source: Erdos287/KuznetsovRadial/DIInverse.lean (github.com/Galuisss/erdos-287-lean) ; modified
section
namespace Erdos287.KuznetsovRadial

noncomputable section

open MeasureTheory Set Filter SpectralResolution
open scoped Topology

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

end

end Erdos287.KuznetsovRadial
end

