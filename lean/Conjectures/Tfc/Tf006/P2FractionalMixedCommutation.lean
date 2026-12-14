import Conjectures.Tfc.Tf006.P2FractionalSourceSpatialDerivatives
import Conjectures.Tfc.Tf006.P2FractionalMixedDerivative
import Mathlib.Tactic

-- Ported from the official TFC Apache-2.0 4.32.1 reference archive
-- (commit 243c7a8980cd5688cb28803d8a461ec88d290945) to the 4.36.0 toolchain.

/-!
# Actual mixed ray-height derivative identity for the Hamiltonian

F044 / TF006, original consumer Section 6. The true ray derivative is
the extension of the actual directional C1 source derivative. Its height
derivative and the true ray derivative of the literal height derivative
are identified through the same finite normalized Poisson source integral.
No mixed regularity or Schwarz commutation hypothesis is assumed.
-/

noncomputable section
open Set Filter MeasureTheory
open scoped Topology

namespace TfcTf000.P2Fractional

open RadialBoundary

/-- The literal ray derivative is the true extension of the actual directional source derivative. -/
theorem rieszExtension_ray_deriv_eq_source_extension {N : ℕ} {alpha : ℝ}
    {rho : Profile N} (hc : ContDiff ℝ 1 rho) (hcompact : HasCompactSupport rho)
    (theta : Space N) (r : ℝ) {y : ℝ} (hy : 0 < y) :
    deriv (fun t : ℝ => rieszExtension alpha rho (t • theta) y) r =
      rieszExtension alpha (fun z : Space N => (fderiv ℝ rho z) theta) (r • theta) y := by
  have hline : HasDerivAt (fun t : ℝ => t • theta) theta r := by
    simpa only [one_smul] using (hasDerivAt_id' r).smul_const theta
  have hd : HasDerivAt (fun t : ℝ => rieszExtension alpha rho (t • theta) y)
      ((extensionSourceGradient alpha rho (r • theta) y) theta) r := by
    rw [hasDerivAt_iff_hasFDerivAt]
    apply HasFDerivAt.of_isLittleOTVS
    have hrem := ((rieszExtension_hasFDerivAt_source (alpha := alpha) hc hcompact (r • theta) hy).comp_hasDerivAt
      r hline).hasFDerivAt.isLittleOTVS
    exact hrem.congr_left fun a => by
      simp only [Function.comp_apply, ContinuousLinearMap.toSpanSingleton_apply, smul_eq_mul]
  calc
    _ = (extensionSourceGradient alpha rho (r • theta) y) theta := hd.deriv
    _ = ∫ z : Space N, extendedRieszKernel N alpha (r • theta - z) y *
        (fderiv ℝ rho z) theta ∂lebesgue N :=
      extensionSourceGradient_apply hc hcompact (r • theta) theta hy
    _ = _ := rfl

/-- A true finite Poisson operator row is evaluated before identifying the source extension. -/
theorem poissonSourceGradient_apply_source_extension {N : ℕ} {s : ℝ} (hs : 0 < s)
    {rho : Profile N} (hc : ContDiff ℝ 1 rho) (hcompact : HasCompactSupport rho)
    (theta x : Space N) {y : ℝ} (hy : 0 < y) :
    (poissonSourceGradient s rho x y) theta =
      poissonExtension s (fun z : Space N => (fderiv ℝ rho z) theta) x y := by
  obtain ⟨C, hC⟩ := (hcompact.fderiv ℝ).exists_bound_of_continuous
    (hc.continuous_fderiv one_ne_zero)
  have hi := poissonSourceGradient_row_integrable N hs hc hC x hy
  unfold poissonSourceGradient poissonExtension
  rw [ContinuousLinearMap.integral_apply hi theta]
  exact integral_congr_ae (Eventually.of_forall fun z => by
    simp only [ContinuousLinearMap.smul_apply, smul_eq_mul])

set_option maxHeartbeats 3000000 in
/-- Both literal mixed derivatives have the same genuinely finite normalized source integral. -/
theorem rieszExtension_ray_mixed_hasDerivAt_height {N : ℕ} {s : ℝ}
    (hs : 0 < s) (hs1 : s < 1) (hN : 2 * s < (N : ℝ))
    {rho : Profile N} (hc : ContDiff ℝ 1 rho) (hcompact : HasCompactSupport rho)
    (theta : Space N) (r : ℝ) {y : ℝ} (hy : 0 < y) :
    HasDerivAt (fun a : ℝ => deriv (fun t : ℝ =>
      rieszExtension (2 * s) rho (t • theta) a) r)
      (deriv (fun t : ℝ => deriv (fun a : ℝ =>
        rieszExtension (2 * s) rho (t • theta) a) y) r) y := by
  letI : (lebesgue N).IsAddHaarMeasure := by unfold lebesgue; infer_instance
  let rhoV : Profile N := fun z => (fderiv ℝ rho z) theta
  let x : Space N := r • theta
  let A : ℝ := extensionConstant s * y ^ (1 - 2 * s)
  let M : ℝ := -(A⁻¹) * poissonExtension (1 - s) rhoV x y
  have hrho : Integrable rho (lebesgue N) :=
    hc.continuous.integrable_of_hasCompactSupport hcompact
  have hcV : Continuous rhoV :=
    (hc.continuous_fderiv_apply one_ne_zero).comp
      (continuous_id.prodMk (continuous_const : Continuous (fun _ : Space N => theta)))
  have hsV : HasCompactSupport rhoV := hcompact.fderiv_apply ℝ theta
  have hiV : Integrable rhoV (lebesgue N) := hcV.integrable_of_hasCompactSupport hsV
  have hA : A ≠ 0 := (mul_pos (extensionConstant_pos hs hs1)
    (Real.rpow_pos_of_pos hy _)).ne'
  have hline : HasDerivAt (fun t : ℝ => t • theta) theta r := by
    simpa only [one_smul] using (hasDerivAt_id' r).smul_const theta
  have hD : HasDerivAt (fun t : ℝ => deriv (fun a : ℝ =>
        rieszExtension (2 * s) rho (t • theta) a) y)
      ((-((extensionConstant s * y ^ (1 - 2 * s))⁻¹) •
        poissonSourceGradient (1 - s) rho x y) theta) r := by
    rw [hasDerivAt_iff_hasFDerivAt]
    apply HasFDerivAt.of_isLittleOTVS
    have hrem := ((rieszExtension_heightGradient_hasFDerivAt_source hs hs1 hN hrho hc
      hcompact x hy).comp_hasDerivAt r hline).hasFDerivAt.isLittleOTVS
    exact hrem.congr_left fun a => by
      simp only [Function.comp_apply, ContinuousLinearMap.toSpanSingleton_apply, smul_eq_mul]
  have hmix : deriv (fun t : ℝ => deriv (fun a : ℝ =>
        rieszExtension (2 * s) rho (t • theta) a) y) r = M := by
    rw [hD.deriv]
    dsimp only [M, A]
    simp only [ContinuousLinearMap.smul_apply, smul_eq_mul]
    rw [poissonSourceGradient_apply_source_extension (sub_pos.mpr hs1) hc hcompact theta x hy]
  have hY := (rieszExtension_hasDerivAt_height (by linarith : 0 < 2 * s) hN hiV x hy).2
  have hf : -A * deriv (fun a : ℝ => rieszExtension (2 * s) rhoV x a) y =
      poissonExtension (1 - s) rhoV x y := by
    simpa only [A, neg_mul] using
      rieszExtension_normalized_flux_eq_poisson hs hs1 hN hiV x hy
  rw [hY.deriv] at hf
  have hvalue : (∫ z : Space N, extendedRieszHeightDerivative N (2 * s) (x - z) y *
      rhoV z ∂lebesgue N) = M := by
    calc
      _ = -(A⁻¹) * (-A * (∫ z : Space N,
          extendedRieszHeightDerivative N (2 * s) (x - z) y * rhoV z ∂lebesgue N)) := by
        field_simp [hA] <;> ring
      _ = -(A⁻¹) * poissonExtension (1 - s) rhoV x y := by rw [hf]
      _ = M := rfl
  rw [hvalue] at hY
  have he : (fun a : ℝ => deriv (fun t : ℝ =>
      rieszExtension (2 * s) rho (t • theta) a) r) =ᶠ[𝓝 y]
        (fun a : ℝ => rieszExtension (2 * s) rhoV x a) := by
    filter_upwards [Ioi_mem_nhds hy] with a ha
    exact rieszExtension_ray_deriv_eq_source_extension hc hcompact theta r (Set.mem_Ioi.mp ha)
  rw [hmix, hasDerivAt_iff_hasFDerivAt]
  exact hY.hasFDerivAt.congr_of_eventuallyEq he

/-- Every original ground pays the literal mixed equality without an added regularity premise. -/
theorem ground_rieszExtension_ray_mixed_hasDerivAt_height {params : Parameters}
    (hp : OriginalSlice params) {u : Profile params.N} (w : WeakRadialWitness u)
    (hu : IsGroundState params u) (theta : Space params.N) (r : ℝ)
    {y : ℝ} (hy : 0 < y) :
    HasDerivAt (fun a : ℝ => deriv (fun t : ℝ => rieszExtension params.alpha
      (plasmaDensity (params := params) w) (t • theta) a) r)
      (deriv (fun t : ℝ => deriv (fun a : ℝ => rieszExtension params.alpha
        (plasmaDensity (params := params) w) (t • theta) a) y) r) y := by
  have hs := hp.order_pos_lt_one
  have hAlpha : 2 * fractionalOrder params.alpha = params.alpha := by
    unfold fractionalOrder
    ring
  have h := rieszExtension_ray_mixed_hasDerivAt_height hs.1 hs.2 hp.dimension_gt_twice_order
    (ground_plasmaDensity_contDiff_one hp w hu)
    (plasmaDensity_hasCompactSupport (params := params) w) theta r hy
  simpa only [hAlpha] using h

end TfcTf000.P2Fractional
