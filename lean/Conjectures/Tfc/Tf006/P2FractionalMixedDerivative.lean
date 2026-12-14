import Conjectures.Tfc.Tf006.P2FractionalDensityC1
import Conjectures.Tfc.Tf006.P2FractionalConormalFlux
import Mathlib.Analysis.Calculus.ContDiff.Convolution
import Mathlib.Tactic

-- Ported from the official TFC Apache-2.0 4.32.1 reference archive
-- (commit 243c7a8980cd5688cb28803d8a461ec88d290945) to the 4.36.0 toolchain.

/-!
# Genuine spatial derivative of the literal extension height derivative

F044 / TF006, original consumer Section 6. Actual compact C1 source,
normalized Poisson mass and the already proved literal conormal identity
pay a mixed derivative and its near-boundary bound. Only derivative energy
is used; the shifted comparison's constant tail is not put in dotH^s.
-/

noncomputable section
open Set Filter MeasureTheory
open scoped Topology Convolution

namespace TfcTf000.P2Fractional

open RadialBoundary

def poissonSourceGradient {N : ℕ} (s : ℝ) (rho : Profile N)
    (x : Space N) (y : ℝ) : Space N →L[ℝ] ℝ :=
  ∫ z, poissonKernel N s z y • fderiv ℝ rho (x - z) ∂lebesgue N

/-- True CLM-row L1 precedes the Poisson source-gradient norm estimate. -/
theorem poissonSourceGradient_row_integrable (N : ℕ) {s : ℝ} (hs : 0 < s)
    {rho : Profile N} (hc : ContDiff ℝ 1 rho) {C : ℝ}
    (hC : ∀ z, ‖fderiv ℝ rho z‖ ≤ C) (x : Space N) {y : ℝ} (hy : 0 < y) :
    Integrable (fun z => poissonKernel N s z y • fderiv ℝ rho (x - z)) (lebesgue N) := by
  have hk := poissonKernel_integrable N hs hy
  have hm : AEStronglyMeasurable
      (fun z : Space N => poissonKernel N s z y • fderiv ℝ rho (x - z)) (lebesgue N) :=
    (poissonKernel_continuous N s hy).aestronglyMeasurable.smul
      ((hc.continuous_fderiv one_ne_zero).comp
        (continuous_const.sub continuous_id)).aestronglyMeasurable
  apply (hk.const_mul C).mono' hm
  apply Eventually.of_forall
  intro z
  change ‖poissonKernel N s z y • fderiv ℝ rho (x - z)‖ ≤ C * poissonKernel N s z y
  rw [norm_smul, Real.norm_of_nonneg (poissonKernel_pos N hs z hy).le]
  exact (mul_le_mul_of_nonneg_left (hC (x - z)) (poissonKernel_pos N hs z hy).le).trans_eq (mul_comm _ _)

/-- The actual Poisson integral is differentiated using the paid compact C1 source. -/
theorem poissonExtension_hasFDerivAt_source (N : ℕ) {s : ℝ} (hs : 0 < s)
    {rho : Profile N} (hc : ContDiff ℝ 1 rho) (hcompact : HasCompactSupport rho)
    (x : Space N) {y : ℝ} (hy : 0 < y) :
    HasFDerivAt (fun v : Space N => poissonExtension s rho v y)
      (poissonSourceGradient s rho x y) x := by
  letI : SFinite (lebesgue N) := by unfold lebesgue; infer_instance
  letI : (lebesgue N).IsAddLeftInvariant := by unfold lebesgue; infer_instance
  have hd := hcompact.hasFDerivAt_convolution_right (ContinuousLinearMap.mul ℝ ℝ)
    (poissonKernel_integrable N hs hy).locallyIntegrable hc x
  have he : ((fun z : Space N => poissonKernel N s z y) ⋆[
      ContinuousLinearMap.mul ℝ ℝ, lebesgue N] rho) =
      (fun v : Space N => poissonExtension s rho v y) := by
    funext v
    rfl
  have hD : (((fun z : Space N => poissonKernel N s z y) ⋆[
      (ContinuousLinearMap.mul ℝ ℝ).precompR (Space N), lebesgue N] fderiv ℝ rho) x) =
      poissonSourceGradient s rho x y := by
    unfold convolution poissonSourceGradient
    apply integral_congr_ae
    apply Eventually.of_forall
    intro z
    ext v
    simp only [ContinuousLinearMap.precompR_apply, ContinuousLinearMap.compL_apply,
      ContinuousLinearMap.comp_apply, ContinuousLinearMap.mul_apply',
      ContinuousLinearMap.smul_apply, smul_eq_mul]
  rw [he, hD] at hd
  exact HasFDerivAt.of_isLittleOTVS hd.isLittleOTVS

/-- The true mass-one Poisson kernel preserves the actual bounded source derivative. -/
theorem poissonSourceGradient_norm_bound (N : ℕ) {s : ℝ} (hs : 0 < s)
    {rho : Profile N} (hc : ContDiff ℝ 1 rho) {C : ℝ}
    (hC : ∀ z, ‖fderiv ℝ rho z‖ ≤ C) (x : Space N) {y : ℝ} (hy : 0 < y) :
    ‖poissonSourceGradient s rho x y‖ ≤ C := by
  have hi := poissonSourceGradient_row_integrable N hs hc hC x hy
  have hk := poissonKernel_integrable N hs hy
  unfold poissonSourceGradient
  calc
    _ ≤ ∫ z, ‖poissonKernel N s z y • fderiv ℝ rho (x - z)‖ ∂lebesgue N :=
      norm_integral_le_integral_norm _
    _ ≤ ∫ z, C * poissonKernel N s z y ∂lebesgue N := by
      apply integral_mono_ae hi.norm (hk.const_mul C)
      apply Eventually.of_forall
      intro z
      change ‖poissonKernel N s z y • fderiv ℝ rho (x - z)‖ ≤ C * poissonKernel N s z y
      rw [norm_smul, Real.norm_of_nonneg (poissonKernel_pos N hs z hy).le]
      exact (mul_le_mul_of_nonneg_left (hC (x - z)) (poissonKernel_pos N hs z hy).le).trans_eq (mul_comm _ _)
    _ = C := by rw [integral_const_mul, poissonKernel_integral N hs hy, mul_one]

/-- A genuine mixed derivative of the literal height derivative, with fixed Gamma constants. -/
theorem rieszExtension_heightGradient_hasFDerivAt_source {N : ℕ} {s : ℝ}
    (hs : 0 < s) (hs1 : s < 1) (hN : 2 * s < (N : ℝ)) {rho : Profile N}
    (hrho : Integrable rho (lebesgue N)) (hc : ContDiff ℝ 1 rho)
    (hcompact : HasCompactSupport rho) (x : Space N) {y : ℝ} (hy : 0 < y) :
    HasFDerivAt (fun v : Space N => deriv (fun t : ℝ => rieszExtension (2 * s) rho v t) y)
      (-((extensionConstant s * y ^ (1 - 2 * s))⁻¹) •
        poissonSourceGradient (1 - s) rho x y) x := by
  let A : ℝ := extensionConstant s * y ^ (1 - 2 * s)
  have hA : A ≠ 0 := (mul_pos (extensionConstant_pos hs hs1)
    (Real.rpow_pos_of_pos hy _)).ne'
  have he : (fun v : Space N => deriv (fun t : ℝ => rieszExtension (2 * s) rho v t) y) =
      (fun v : Space N => -(A⁻¹) * poissonExtension (1 - s) rho v y) := by
    funext v
    have hf : -A * deriv (fun t : ℝ => rieszExtension (2 * s) rho v t) y =
        poissonExtension (1 - s) rho v y := by
      simpa only [A, neg_mul] using rieszExtension_normalized_flux_eq_poisson hs hs1 hN hrho v hy
    calc
      _ = -(A⁻¹) * (-A * deriv (fun t : ℝ => rieszExtension (2 * s) rho v t) y) := by
        field_simp [hA] <;> ring
      _ = _ := by rw [hf]
  have hd := (poissonExtension_hasFDerivAt_source N (sub_pos.mpr hs1) hc hcompact x hy).const_mul (-(A⁻¹))
  rw [← he] at hd
  exact HasFDerivAt.of_isLittleOTVS hd.isLittleOTVS

/-- The actual mixed derivative has the precise integrable near-height growth. -/
theorem rieszExtension_heightGradient_fderiv_bound {N : ℕ} {s : ℝ}
    (hs : 0 < s) (hs1 : s < 1) (hN : 2 * s < (N : ℝ)) {rho : Profile N}
    (hrho : Integrable rho (lebesgue N)) (hc : ContDiff ℝ 1 rho)
    (hcompact : HasCompactSupport rho) {C : ℝ}
    (hC : ∀ z, ‖fderiv ℝ rho z‖ ≤ C) (x : Space N) {y : ℝ} (hy : 0 < y) :
    ‖fderiv ℝ (fun v : Space N => deriv (fun t : ℝ => rieszExtension (2 * s) rho v t) y) x‖ ≤
      (C / extensionConstant s) * y ^ (2 * s - 1) := by
  have hA : 0 < extensionConstant s * y ^ (1 - 2 * s) :=
    mul_pos (extensionConstant_pos hs hs1) (Real.rpow_pos_of_pos hy _)
  rw [(rieszExtension_heightGradient_hasFDerivAt_source hs hs1 hN hrho hc hcompact x hy).fderiv,
    norm_smul, Real.norm_eq_abs, abs_neg, abs_inv, abs_of_pos hA]
  have hinv : (y ^ (1 - 2 * s))⁻¹ = y ^ (2 * s - 1) := by
    rw [← Real.rpow_neg hy.le]
    congr 1
    ring
  calc
    _ ≤ (extensionConstant s * y ^ (1 - 2 * s))⁻¹ * C :=
      mul_le_mul_of_nonneg_left (poissonSourceGradient_norm_bound N (sub_pos.mpr hs1) hc hC x hy)
        (inv_nonneg.mpr hA.le)
    _ = _ := by rw [mul_inv_rev, hinv, div_eq_mul_inv]; ring

/-- Every original ground pays genuine spatial differentiability and a bound for its height derivative. -/
theorem ground_rieszExtension_heightGradient_spatial_bound {params : Parameters}
    (hp : OriginalSlice params) {u : Profile params.N} (w : WeakRadialWitness u)
    (hu : IsGroundState params u) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x : Space params.N, ∀ y : ℝ, 0 < y →
      DifferentiableAt ℝ
        (fun v : Space params.N => deriv (fun t : ℝ =>
          rieszExtension params.alpha (plasmaDensity (params := params) w) v t) y) x ∧
      ‖fderiv ℝ (fun v : Space params.N => deriv (fun t : ℝ =>
          rieszExtension params.alpha (plasmaDensity (params := params) w) v t) y) x‖ ≤
        C * y ^ (params.alpha - 1) := by
  obtain ⟨D, hD, hb⟩ := ground_plasmaDensity_fderiv_bound hp w hu
  have hc := ground_plasmaDensity_contDiff_one hp w hu
  have hcompact := plasmaDensity_hasCompactSupport (params := params) w
  have hi := plasmaDensity_integrable w hu hp.p_eq_two
  have hs := hp.order_pos_lt_one
  have hd := extensionConstant_pos hs.1 hs.2
  have hAlpha : 2 * fractionalOrder params.alpha = params.alpha := by
    unfold fractionalOrder
    ring
  refine ⟨D / extensionConstant (fractionalOrder params.alpha), div_nonneg hD hd.le, ?_⟩
  intro x y hy
  constructor
  · have h := (rieszExtension_heightGradient_hasFDerivAt_source hs.1 hs.2
      hp.dimension_gt_twice_order hi hc hcompact x hy).differentiableAt
    simpa only [hAlpha] using h
  · have h := rieszExtension_heightGradient_fderiv_bound hs.1 hs.2
      hp.dimension_gt_twice_order hi hc hcompact hb x hy
    simpa only [hAlpha] using h

end TfcTf000.P2Fractional
