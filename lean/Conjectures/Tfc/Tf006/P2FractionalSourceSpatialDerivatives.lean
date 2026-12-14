import Conjectures.Tfc.Tf006.P2FractionalTraceDerivativeHolder
import Conjectures.Tfc.Tf006.P2FractionalSpatialConvolution
import Conjectures.Tfc.Tf006.P2FractionalRieszTrace
import Mathlib.Analysis.Calculus.ContDiff.Convolution
import Mathlib.Tactic

-- Ported from the official TFC Apache-2.0 4.32.1 reference archive
-- (commit 243c7a8980cd5688cb28803d8a461ec88d290945) to the 4.36.0 toolchain.

/-!
# Actual source formulas for positive-height spatial derivatives and their trace

F044 / TF006, original consumer Section 6. Derivatives are moved onto the
actual compact C1 source. Every operator-valued row is genuinely finite
before evaluation. The second ray derivative and the original first ray
derivative trace are literal derivatives of the defined Riesz extension.
These identities are inputs to the remaining near-height bounds and
Hamiltonian argument; no differentiation of a Hamiltonian is claimed.
-/

noncomputable section
open Set Filter MeasureTheory
open scoped Topology Convolution

namespace TfcTf000.P2Fractional

open RadialBoundary

def extensionSourceGradient {N : ℕ} (alpha : ℝ) (rho : Profile N)
    (x : Space N) (y : ℝ) : Space N →L[ℝ] ℝ :=
  ∫ z, extendedRieszKernel N alpha (x - z) y • fderiv ℝ rho z ∂lebesgue N

def extensionDirectionalSourceHessian {N : ℕ} (alpha : ℝ) (rho : Profile N)
    (theta x : Space N) (y : ℝ) : Space N →L[ℝ] ℝ :=
  ∫ z, (extendedRieszSpatialGradient N alpha (x - z) y) theta •
    fderiv ℝ rho z ∂lebesgue N

private theorem compactSource_gradientRow_integrable {N : ℕ} {rho k : Profile N}
    (hc : ContDiff ℝ 1 rho) (hcompact : HasCompactSupport rho)
    (hk : LocallyIntegrable k (lebesgue N)) (x : Space N) :
    Integrable (fun z => k (x - z) • fderiv ℝ rho z) (lebesgue N) := by
  letI : (lebesgue N).IsAddHaarMeasure := by unfold lebesgue; infer_instance
  have hi := (hcompact.fderiv ℝ).convolutionExists_right
    (ContinuousLinearMap.lsmul ℝ ℝ :
      ℝ →L[ℝ] (Space N →L[ℝ] ℝ) →L[ℝ] (Space N →L[ℝ] ℝ))
    hk (hc.continuous_fderiv one_ne_zero) x
  simpa only [ContinuousLinearMap.lsmul_apply] using hi.integrable_swap

private theorem compactSource_convolution_hasFDerivAt {N : ℕ} {rho k : Profile N}
    (hc : ContDiff ℝ 1 rho) (hcompact : HasCompactSupport rho)
    (hk : LocallyIntegrable k (lebesgue N)) (x : Space N) :
    HasFDerivAt (fun v : Space N => ∫ z, k (v - z) * rho z ∂lebesgue N)
      (∫ z, k (x - z) • fderiv ℝ rho z ∂lebesgue N) x := by
  letI : SFinite (lebesgue N) := by unfold lebesgue; infer_instance
  letI : (lebesgue N).IsAddHaarMeasure := by unfold lebesgue; infer_instance
  have hd := hcompact.hasFDerivAt_convolution_right (ContinuousLinearMap.mul ℝ ℝ) hk hc x
  have he : (k ⋆[ContinuousLinearMap.mul ℝ ℝ, lebesgue N] rho) =
      (fun v : Space N => ∫ z, k (v - z) * rho z ∂lebesgue N) := by
    funext v
    rw [convolution_eq_swap]
    rfl
  have hD : ((k ⋆[(ContinuousLinearMap.mul ℝ ℝ).precompR (Space N),
      lebesgue N] fderiv ℝ rho) x) =
      ∫ z, k (x - z) • fderiv ℝ rho z ∂lebesgue N := by
    rw [convolution_eq_swap]
    apply integral_congr_ae
    apply Eventually.of_forall
    intro z
    ext v
    simp only [ContinuousLinearMap.precompR_apply, ContinuousLinearMap.compL_apply,
      ContinuousLinearMap.comp_apply, ContinuousLinearMap.mul_apply',
      ContinuousLinearMap.smul_apply, smul_eq_mul]
  rw [he, hD] at hd
  exact HasFDerivAt.of_isLittleOTVS hd.isLittleOTVS

/-- The true finite first source-gradient row is established before evaluating its integral. -/
theorem extensionSourceGradient_row_integrable {N : ℕ} {alpha : ℝ} {rho : Profile N}
    (hc : ContDiff ℝ 1 rho) (hcompact : HasCompactSupport rho) (x : Space N)
    {y : ℝ} (hy : 0 < y) :
    Integrable (fun z => extendedRieszKernel N alpha (x - z) y • fderiv ℝ rho z)
      (lebesgue N) := by
  letI : (lebesgue N).IsAddHaarMeasure := by unfold lebesgue; infer_instance
  have hk : Continuous (fun z : Space N => extendedRieszKernel N alpha z y) := by
    apply continuous_iff_continuousAt.mpr
    intro z
    exact (extendedRieszKernel_hasFDerivAt_spatial N alpha z hy).continuousAt
  exact compactSource_gradientRow_integrable hc hcompact hk.locallyIntegrable x

/-- A genuine first derivative of the literal extension is moved onto the actual C1 source. -/
theorem rieszExtension_hasFDerivAt_source {N : ℕ} {alpha : ℝ} {rho : Profile N}
    (hc : ContDiff ℝ 1 rho) (hcompact : HasCompactSupport rho) (x : Space N)
    {y : ℝ} (hy : 0 < y) :
    HasFDerivAt (fun v : Space N => rieszExtension alpha rho v y)
      (extensionSourceGradient alpha rho x y) x := by
  letI : (lebesgue N).IsAddHaarMeasure := by unfold lebesgue; infer_instance
  have hk : Continuous (fun z : Space N => extendedRieszKernel N alpha z y) := by
    apply continuous_iff_continuousAt.mpr
    intro z
    exact (extendedRieszKernel_hasFDerivAt_spatial N alpha z hy).continuousAt
  exact compactSource_convolution_hasFDerivAt hc hcompact hk.locallyIntegrable x

/-- Evaluation uses genuine first-row L1, not a totalized integral argument. -/
theorem extensionSourceGradient_apply {N : ℕ} {alpha : ℝ} {rho : Profile N}
    (hc : ContDiff ℝ 1 rho) (hcompact : HasCompactSupport rho) (x v : Space N)
    {y : ℝ} (hy : 0 < y) :
    (extensionSourceGradient alpha rho x y) v =
      ∫ z, extendedRieszKernel N alpha (x - z) y * (fderiv ℝ rho z) v ∂lebesgue N := by
  have hi := extensionSourceGradient_row_integrable (alpha := alpha) hc hcompact x hy
  unfold extensionSourceGradient
  rw [ContinuousLinearMap.integral_apply hi v]
  exact integral_congr_ae (Eventually.of_forall fun z => by
    simp only [ContinuousLinearMap.smul_apply, smul_eq_mul])

/-- The genuine directional second source row is finite at every positive height. -/
theorem extensionDirectionalSourceHessian_row_integrable {N : ℕ} {alpha : ℝ}
    {rho : Profile N} (hc : ContDiff ℝ 1 rho) (hcompact : HasCompactSupport rho)
    (theta x : Space N) {y : ℝ} (hy : 0 < y) :
    Integrable (fun z => (extendedRieszSpatialGradient N alpha (x - z) y) theta •
      fderiv ℝ rho z) (lebesgue N) := by
  letI : (lebesgue N).IsAddHaarMeasure := by unfold lebesgue; infer_instance
  have hk : Continuous (fun z : Space N =>
      (extendedRieszSpatialGradient N alpha z y) theta) :=
    (ContinuousLinearMap.apply ℝ ℝ theta).continuous.comp
      (extendedRieszSpatialGradient_continuous N alpha hy)
  exact compactSource_gradientRow_integrable hc hcompact hk.locallyIntegrable x

/-- The actual directional first derivative has a genuine spatial derivative, moved onto the source. -/
theorem rieszExtension_directionalGradient_hasFDerivAt_source {N : ℕ} {alpha : ℝ}
    (ha : 0 < alpha) (haN : alpha < (N : ℝ)) {rho : Profile N}
    (hrho : Integrable rho (lebesgue N)) (hc : ContDiff ℝ 1 rho)
    (hcompact : HasCompactSupport rho) (theta x : Space N) {y : ℝ} (hy : 0 < y) :
    HasFDerivAt (fun v : Space N =>
      (fderiv ℝ (fun a : Space N => rieszExtension alpha rho a y) v) theta)
      (extensionDirectionalSourceHessian alpha rho theta x y) x := by
  letI : (lebesgue N).IsAddHaarMeasure := by unfold lebesgue; infer_instance
  have hk : Continuous (fun z : Space N =>
      (extendedRieszSpatialGradient N alpha z y) theta) :=
    (ContinuousLinearMap.apply ℝ ℝ theta).continuous.comp
      (extendedRieszSpatialGradient_continuous N alpha hy)
  have hd := compactSource_convolution_hasFDerivAt hc hcompact hk.locallyIntegrable x
  have he : (fun v : Space N => ∫ z,
      (extendedRieszSpatialGradient N alpha (v - z) y) theta * rho z ∂lebesgue N) =
      (fun v : Space N =>
        (fderiv ℝ (fun a : Space N => rieszExtension alpha rho a y) v) theta) := by
    funext v
    rw [rieszExtension_fderiv_spatial ha haN hrho v hy,
      ContinuousLinearMap.integral_apply
        (extendedRieszSpatialGradient_row_integrable ha haN hrho v hy) theta]
    exact integral_congr_ae (Eventually.of_forall fun z => by
      simp only [ContinuousLinearMap.smul_apply, smul_eq_mul, mul_comm])
  rw [he] at hd
  exact hd

/-- The second ray derivative is a literal derivative of the already defined extension. -/
theorem rieszExtension_ray_deriv_hasDerivAt_source {N : ℕ} {alpha : ℝ}
    (ha : 0 < alpha) (haN : alpha < (N : ℝ)) {rho : Profile N}
    (hrho : Integrable rho (lebesgue N)) (hc : ContDiff ℝ 1 rho)
    (hcompact : HasCompactSupport rho) (theta : Space N) (r : ℝ)
    {y : ℝ} (hy : 0 < y) :
    HasDerivAt (deriv (fun t : ℝ => rieszExtension alpha rho (t • theta) y))
      ((extensionDirectionalSourceHessian alpha rho theta (r • theta) y) theta) r := by
  have hline (t : ℝ) : HasDerivAt (fun a : ℝ => a • theta) theta t := by
    simpa only [one_smul] using (hasDerivAt_id' t).smul_const theta
  have he : (fun t : ℝ =>
      (fderiv ℝ (fun a : Space N => rieszExtension alpha rho a y) (t • theta)) theta) =
      deriv (fun t : ℝ => rieszExtension alpha rho (t • theta) y) := by
    funext t
    have hF : HasFDerivAt (fun a : Space N => rieszExtension alpha rho a y)
        (fderiv ℝ (fun a : Space N => rieszExtension alpha rho a y) (t • theta))
        (t • theta) :=
      (rieszExtension_hasFDerivAt_source hc hcompact (t • theta) hy).differentiableAt.hasFDerivAt
    have hd : HasDerivAt (fun a : ℝ => rieszExtension alpha rho (a • theta) y)
        ((fderiv ℝ (fun a : Space N => rieszExtension alpha rho a y) (t • theta)) theta) t := by
      rw [hasDerivAt_iff_hasFDerivAt]
      apply HasFDerivAt.of_isLittleOTVS
      have hrem := (hF.comp_hasDerivAt t (hline t)).hasFDerivAt.isLittleOTVS
      exact hrem.congr_left fun a => by
        simp only [Function.comp_apply, ContinuousLinearMap.toSpanSingleton_apply, smul_eq_mul]
    exact hd.deriv.symm
  have hd := (rieszExtension_directionalGradient_hasFDerivAt_source ha haN hrho hc
    hcompact theta (r • theta) hy).comp_hasDerivAt r (hline r)
  change HasDerivAt (fun t : ℝ =>
    (fderiv ℝ (fun a : Space N => rieszExtension alpha rho a y) (t • theta)) theta)
    ((extensionDirectionalSourceHessian alpha rho theta (r • theta) y) theta) r at hd
  rw [he] at hd
  exact hd

set_option maxHeartbeats 3000000 in
/-- The actual directional derivative reaches the genuine boundary source-gradient integral. -/
theorem rieszExtension_directionalGradient_tendsto_source {N : ℕ} (hN : 1 ≤ N)
    {alpha : ℝ} (ha : 0 < alpha) (haN : alpha < (N : ℝ)) {rho : Profile N}
    (hc : ContDiff ℝ 1 rho) (hcompact : HasCompactSupport rho) (theta x : Space N) :
    Tendsto (fun y : ℝ =>
      (fderiv ℝ (fun a : Space N => rieszExtension alpha rho a y) x) theta)
      (𝓝[>] 0) (𝓝 ((rieszSourceGradient alpha rho x) theta)) := by
  letI : (lebesgue N).IsAddHaarMeasure := by unfold lebesgue; infer_instance
  let rhoV : Profile N := fun z => (fderiv ℝ rho z) theta
  have hcV : Continuous rhoV :=
    (hc.continuous_fderiv_apply one_ne_zero).comp
      (continuous_id.prodMk (continuous_const : Continuous (fun _ : Space N => theta)))
  have hsV : HasCompactSupport rhoV := hcompact.fderiv_apply ℝ theta
  have hiV : Integrable rhoV (lebesgue N) := hcV.integrable_of_hasCompactSupport hsV
  have hrV : Integrable (fun z => rieszKernel N alpha (x - z) * rhoV z) (lebesgue N) :=
    (hsV.convolutionExists_right (ContinuousLinearMap.mul ℝ ℝ)
      (rieszKernel_locallyIntegrable hN ha haN) hcV x).integrable_swap
  have ht : Tendsto (fun y : ℝ => rieszExtension alpha rhoV x y)
      (𝓝[>] 0) (𝓝 ((rieszSourceGradient alpha rho x) theta)) := by
    rw [rieszSourceGradient_apply hN ha haN hc hcompact x theta]
    exact rieszExtension_tendsto_trace hN ha haN hiV x hrV
  apply Filter.Tendsto.congr' _ ht
  filter_upwards [self_mem_nhdsWithin] with y hy
  have hypos : 0 < y := Set.mem_Ioi.mp hy
  symm
  rw [(rieszExtension_hasFDerivAt_source hc hcompact x hypos).fderiv,
    extensionSourceGradient_apply hc hcompact x theta hypos]
  rfl

/-- Every original ground pays the first ray derivative trace; no source regularity is assumed. -/
theorem ground_rieszExtension_ray_deriv_tendsto_potential {params : Parameters}
    (hp : OriginalSlice params) {u : Profile params.N} (w : WeakRadialWitness u)
    (hu : IsGroundState params u) (theta : Space params.N) (r : ℝ) :
    Tendsto (fun y : ℝ => deriv (fun t : ℝ =>
      rieszExtension params.alpha (plasmaDensity (params := params) w) (t • theta) y) r)
      (𝓝[>] 0) (𝓝 (deriv (fun t : ℝ => potential params u (t • theta)) r)) := by
  have hc := ground_plasmaDensity_contDiff_one hp w hu
  have hs := plasmaDensity_hasCompactSupport (params := params) w
  have hline : HasDerivAt (fun t : ℝ => t • theta) theta r := by
    simpa only [one_smul] using (hasDerivAt_id' r).smul_const theta
  have hpot : HasDerivAt (fun t : ℝ => potential params u (t • theta))
      ((fderiv ℝ (potential params u) (r • theta)) theta) r :=
    (ground_potential_contDiff_one hp w hu).differentiable one_ne_zero
      |>.differentiableAt.hasFDerivAt.comp_hasDerivAt r hline
  rw [hpot.deriv, ground_potential_fderiv_eq_rieszSourceGradient hp w hu (r • theta)]
  have ht := rieszExtension_directionalGradient_tendsto_source hp.1 hp.isAdmissible.alpha_pos
    hp.isAdmissible.alpha_lt_N hc hs theta (r • theta)
  apply Filter.Tendsto.congr' _ ht
  filter_upwards [self_mem_nhdsWithin] with y hy
  have hF : HasFDerivAt (fun a : Space params.N =>
      rieszExtension params.alpha (plasmaDensity (params := params) w) a y)
      (fderiv ℝ (fun a : Space params.N =>
        rieszExtension params.alpha (plasmaDensity (params := params) w) a y) (r • theta))
      (r • theta) :=
    (rieszExtension_hasFDerivAt_source hc hs (r • theta) (Set.mem_Ioi.mp hy)).differentiableAt.hasFDerivAt
  have hd : HasDerivAt (fun t : ℝ =>
      rieszExtension params.alpha (plasmaDensity (params := params) w) (t • theta) y)
      ((fderiv ℝ (fun a : Space params.N =>
        rieszExtension params.alpha (plasmaDensity (params := params) w) a y) (r • theta)) theta) r := by
    rw [hasDerivAt_iff_hasFDerivAt]
    apply HasFDerivAt.of_isLittleOTVS
    have hrem := (hF.comp_hasDerivAt r hline).hasFDerivAt.isLittleOTVS
    exact hrem.congr_left fun a => by
      simp only [Function.comp_apply, ContinuousLinearMap.toSpanSingleton_apply, smul_eq_mul]
  exact hd.deriv.symm

end TfcTf000.P2Fractional
