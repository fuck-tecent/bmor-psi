import Conjectures.Tfc.Tf006.P2FractionalComparisonHeightRows
import Conjectures.Tfc.Tf006.P2FractionalRadialExtension
import Mathlib.Tactic

-- Ported from the official TFC Apache-2.0 4.32.1 reference archive
-- (commit 243c7a8980cd5688cb28803d8a461ec88d290945) to the 4.36.0 toolchain.

/-!
# True fixed-ray comparison energy dominated by actual physical energy

F044 / TF006 Section6 finite-energy radial tail. The arbitrary physical
point is treated by genuine radial equality and a unit directional
operator bound; the origin is separate. No sphere-AE or fixed-slice
assumption is used. One exactly attributed generic TVS derivative
chain is verbatim private-access reuse recorded before code.
-/

noncomputable section
open MeasureTheory Set Filter
open scoped Topology RealInnerProductSpace

namespace TfcTf000.P2Fractional

open RadialBoundary OriginalPositiveInverse TfcTf000.NewtonRepresentation

private theorem generic_comparison_hasFDerivAt {N : ℕ} {f g : Space N → ℝ}
    {L M : Space N →L[ℝ] ℝ} {lambda mu c : ℝ} {x : Space N}
    (hf : HasFDerivAt f L (mu • x)) (hg : HasFDerivAt g M x) :
    HasFDerivAt (fun v : Space N => lambda * f (mu • v) - g v + c)
      ((lambda * mu) • L - M) x := by
  have hshift : Tendsto (fun v : Space N => mu • v) (𝓝 x) (𝓝 (mu • x)) :=
    (continuous_const_smul (T := Space N) mu).tendsto x
  have hrem : (fun v : Space N =>
      f (mu • v) - f (mu • x) - L (mu • v - mu • x)) =o[ℝ; 𝓝 x]
        (fun v : Space N => mu • v - mu • x) :=
    hf.isLittleOTVS.comp_tendsto hshift
  have hlinear := (mu • ContinuousLinearMap.id ℝ (Space N)).isBigOTVS_comp
    (f := fun v : Space N => v - x) (l := 𝓝 x)
  have hlinear' : (fun v : Space N => mu • v - mu • x) =O[ℝ; 𝓝 x]
      (fun v : Space N => v - x) :=
    hlinear.congr_left fun v => by
      simp only [Function.comp_def, ContinuousLinearMap.smul_apply, ContinuousLinearMap.id_apply]
      exact smul_sub mu v x
  have hrem1 := hrem.trans_isBigOTVS hlinear'
  have houtput := (lambda • ContinuousLinearMap.id ℝ ℝ).isBigOTVS_comp
    (f := fun v : Space N => f (mu • v) - f (mu • x) - L (mu • v - mu • x))
    (l := 𝓝 x)
  have hscaled := houtput.trans_isLittleOTVS hrem1
  have hcombined := hscaled.add hg.isLittleOTVS.neg_left
  apply HasFDerivAt.of_isLittleOTVS
  exact hcombined.congr_left fun v => by
    simp only [Function.comp_def, Pi.add_apply, Pi.neg_apply,
      ContinuousLinearMap.smul_apply, ContinuousLinearMap.id_apply,
      ContinuousLinearMap.sub_apply, smul_eq_mul]
    rw [show mu • v - mu • x = mu • (v - x) from (smul_sub mu v x).symm,
      map_smul]
    simp only [smul_eq_mul]
    ring


def comparisonRayTotalEnergyHeightIntegrand {N : ℕ} (alpha : ℝ) (rho sigma : Profile N)
    (lambda mu : ℝ) (theta : Space N) (r y : ℝ) : ℝ :=
  y ^ (1 - alpha) *
    ((comparisonRaySpatialDerivative alpha rho sigma lambda mu theta r y) ^ 2 +
      (comparisonRayHeightDerivative alpha rho sigma lambda mu theta r y) ^ 2)

/-- Actual original positive-height inputs give a genuine spatial derivative of the retained-tail comparison. -/
theorem ground_centerMatchingComparison_hasFDerivAt_spatial {params : Parameters}
    (hp : OriginalSlice params) {u v : Profile params.N}
    (w : WeakRadialWitness u) (z : WeakRadialWitness v)
    (hu : IsGroundState params u) (hv : IsGroundState params v)
    (x : Space params.N) {y : ℝ} (hy : 0 < y) :
    HasFDerivAt (fun t : Space params.N => plasmaComparisonExtension params.alpha
      (plasmaDensity (params := params) w) (plasmaDensity (params := params) z)
      (centerMatchingAmplitude params u v) (centerMatchingDilation params u v) t y)
      (fderiv ℝ (fun t : Space params.N => plasmaComparisonExtension params.alpha
        (plasmaDensity (params := params) w) (plasmaDensity (params := params) z)
        (centerMatchingAmplitude params u v) (centerMatchingDilation params u v) t y) x) x := by
  let lambda := centerMatchingAmplitude params u v
  let mu := centerMatchingDilation params u v
  have hmu : 0 < mu := centerMatchingDilation_pos hp w z hu hv
  have h1 := rieszExtension_hasFDerivAt_spatial (alpha := params.alpha)
    hp.isAdmissible.alpha_pos hp.isAdmissible.alpha_lt_N (plasmaDensity_integrable w hu hp.p_eq_two)
    (mu • x) (mul_pos hmu hy)
  have h2 := rieszExtension_hasFDerivAt_spatial (alpha := params.alpha)
    hp.isAdmissible.alpha_pos hp.isAdmissible.alpha_lt_N (plasmaDensity_integrable z hv hp.p_eq_two) x hy
  have hraw := generic_comparison_hasFDerivAt (lambda := lambda) (c := 1 - lambda) h1 h2
  change HasFDerivAt (fun t : Space params.N =>
    lambda * rieszExtension params.alpha (plasmaDensity (params := params) w) (mu • t) (mu * y) -
      rieszExtension params.alpha (plasmaDensity (params := params) z) t y + (1 - lambda))
    (fderiv ℝ (fun t : Space params.N =>
      lambda * rieszExtension params.alpha (plasmaDensity (params := params) w) (mu • t) (mu * y) -
        rieszExtension params.alpha (plasmaDensity (params := params) z) t y + (1 - lambda)) x) x
  exact hraw.congr_fderiv hraw.fderiv.symm

/-- Genuine norm-radial equality identifies the literal derivative on any two unit rays. -/
theorem ground_comparisonRaySpatialDerivative_eq_unit_directions {params : Parameters}
    (hp : OriginalSlice params) {u v : Profile params.N}
    (w : WeakRadialWitness u) (z : WeakRadialWitness v)
    (hu : IsGroundState params u) (hv : IsGroundState params v)
    {theta eta : Space params.N} (htheta : ‖theta‖ = 1) (heta : ‖eta‖ = 1)
    (r : ℝ) {y : ℝ} (hy : 0 < y) :
    comparisonRaySpatialDerivative params.alpha (plasmaDensity (params := params) w)
      (plasmaDensity (params := params) z) (centerMatchingAmplitude params u v)
      (centerMatchingDilation params u v) theta r y =
    comparisonRaySpatialDerivative params.alpha (plasmaDensity (params := params) w)
      (plasmaDensity (params := params) z) (centerMatchingAmplitude params u v)
      (centerMatchingDilation params u v) eta r y := by
  have heq :
      (fun t : ℝ => plasmaComparisonExtension params.alpha (plasmaDensity (params := params) w)
        (plasmaDensity (params := params) z) (centerMatchingAmplitude params u v)
        (centerMatchingDilation params u v) (t • theta) y) =
      (fun t : ℝ => plasmaComparisonExtension params.alpha (plasmaDensity (params := params) w)
        (plasmaDensity (params := params) z) (centerMatchingAmplitude params u v)
        (centerMatchingDilation params u v) (t • eta) y) := by
    funext t
    exact ground_centerMatchingComparison_same_norm hp w z hu hv
      (by simp only [norm_smul, htheta, heta, mul_one]) hy
  unfold comparisonRaySpatialDerivative
  rw [heq]

/-- Every physical point controls the true fixed unit-ray radial derivative by the actual operator norm. -/
theorem ground_comparisonRaySpatialDerivative_norm_le_spatial_gradient {params : Parameters}
    (hp : OriginalSlice params) {u v : Profile params.N}
    (w : WeakRadialWitness u) (z : WeakRadialWitness v)
    (hu : IsGroundState params u) (hv : IsGroundState params v)
    {theta : Space params.N} (htheta : ‖theta‖ = 1)
    (x : Space params.N) {y : ℝ} (hy : 0 < y) :
    ‖comparisonRaySpatialDerivative params.alpha (plasmaDensity (params := params) w)
      (plasmaDensity (params := params) z) (centerMatchingAmplitude params u v)
      (centerMatchingDilation params u v) theta ‖x‖ y‖ ≤
    ‖fderiv ℝ (fun t : Space params.N => plasmaComparisonExtension params.alpha
      (plasmaDensity (params := params) w) (plasmaDensity (params := params) z)
      (centerMatchingAmplitude params u v) (centerMatchingDilation params u v) t y) x‖ := by
  by_cases hx : x = 0
  · subst x
    have h0 : comparisonRaySpatialDerivative params.alpha (plasmaDensity (params := params) w)
        (plasmaDensity (params := params) z) (centerMatchingAmplitude params u v)
        (centerMatchingDilation params u v) theta 0 y = 0 :=
      ground_centerMatchingComparison_deriv_ray_origin hp w z hu hv theta hy
    rw [norm_zero, h0, norm_zero]
    exact norm_nonneg _
  · let eta : Space params.N := ‖x‖⁻¹ • x
    have hxpos : 0 < ‖x‖ := norm_pos_iff.mpr hx
    have heta : ‖eta‖ = 1 := by
      dsimp only [eta]
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg x))]
      exact inv_mul_cancel₀ hxpos.ne'
    have hpoint : ‖x‖ • eta = x := by
      dsimp only [eta]
      rw [smul_smul, mul_inv_cancel₀ hxpos.ne', one_smul]
    let U : Space params.N → ℝ := fun t => plasmaComparisonExtension params.alpha
      (plasmaDensity (params := params) w) (plasmaDensity (params := params) z)
      (centerMatchingAmplitude params u v) (centerMatchingDilation params u v) t y
    have hfd : HasFDerivAt U (fderiv ℝ U x) (‖x‖ • eta) := by
      rw [hpoint]
      exact ground_centerMatchingComparison_hasFDerivAt_spatial hp w z hu hv x hy
    have hraw := hfd.comp_hasDerivAt ‖x‖ ((hasDerivAt_id ‖x‖).smul_const eta)
    have hd : HasDerivAt (fun t : ℝ => U (t • eta)) ((fderiv ℝ U x) eta) ‖x‖ := by
      rw [hasDerivAt_iff_hasFDerivAt]
      apply HasFDerivAt.of_isLittleOTVS
      exact hraw.hasFDerivAt.isLittleOTVS.congr_left fun t => by
        simp only [Function.comp_def, id_def, Pi.smul_apply, one_smul,
          ContinuousLinearMap.toSpanSingleton_apply, smul_eq_mul]
    have hvalue : comparisonRaySpatialDerivative params.alpha (plasmaDensity (params := params) w)
        (plasmaDensity (params := params) z) (centerMatchingAmplitude params u v)
        (centerMatchingDilation params u v) eta ‖x‖ y = (fderiv ℝ U x) eta := hd.deriv
    rw [ground_comparisonRaySpatialDerivative_eq_unit_directions hp w z hu hv htheta heta ‖x‖ hy,
      hvalue]
    simpa only [heta, mul_one] using (fderiv ℝ U x).le_opNorm eta

/-- Actual same-norm equality on a positive-height neighborhood identifies the true height derivative. -/
theorem ground_comparisonRayHeightDerivative_at_norm {params : Parameters}
    (hp : OriginalSlice params) {u v : Profile params.N}
    (w : WeakRadialWitness u) (z : WeakRadialWitness v)
    (hu : IsGroundState params u) (hv : IsGroundState params v)
    {theta : Space params.N} (htheta : ‖theta‖ = 1)
    (x : Space params.N) {y : ℝ} (hy : 0 < y) :
    comparisonRayHeightDerivative params.alpha (plasmaDensity (params := params) w)
      (plasmaDensity (params := params) z) (centerMatchingAmplitude params u v)
      (centerMatchingDilation params u v) theta ‖x‖ y =
    deriv (fun t : ℝ => plasmaComparisonExtension params.alpha (plasmaDensity (params := params) w)
      (plasmaDensity (params := params) z) (centerMatchingAmplitude params u v)
      (centerMatchingDilation params u v) x t) y := by
  have heq :
      (fun t : ℝ => plasmaComparisonExtension params.alpha (plasmaDensity (params := params) w)
        (plasmaDensity (params := params) z) (centerMatchingAmplitude params u v)
        (centerMatchingDilation params u v) (‖x‖ • theta) t) =ᶠ[𝓝 y]
      (fun t : ℝ => plasmaComparisonExtension params.alpha (plasmaDensity (params := params) w)
        (plasmaDensity (params := params) z) (centerMatchingAmplitude params u v)
        (centerMatchingDilation params u v) x t) := by
    filter_upwards [Ioi_mem_nhds hy] with t ht
    exact ground_centerMatchingComparison_same_norm hp w z hu hv
      (by rw [norm_smul, Real.norm_of_nonneg (norm_nonneg x), htheta, mul_one]) (mem_Ioi.mp ht)
  exact heq.deriv_eq

/-- The actual total fixed-ray energy is bounded by the actual physical gradient energy at every point. -/
theorem ground_comparisonRayTotalEnergy_at_norm_le_physical {params : Parameters}
    (hp : OriginalSlice params) {u v : Profile params.N}
    (w : WeakRadialWitness u) (z : WeakRadialWitness v)
    (hu : IsGroundState params u) (hv : IsGroundState params v)
    {theta : Space params.N} (htheta : ‖theta‖ = 1)
    (x : Space params.N) {y : ℝ} (hy : 0 < y) :
    comparisonRayTotalEnergyHeightIntegrand params.alpha (plasmaDensity (params := params) w)
      (plasmaDensity (params := params) z) (centerMatchingAmplitude params u v)
      (centerMatchingDilation params u v) theta ‖x‖ y ≤
    weightedComparisonGradientEnergy params.alpha (plasmaDensity (params := params) w)
      (plasmaDensity (params := params) z) (centerMatchingAmplitude params u v)
      (centerMatchingDilation params u v) (x, y) := by
  have hR := ground_comparisonRaySpatialDerivative_norm_le_spatial_gradient hp w z hu hv htheta x hy
  have hR2 :
      (comparisonRaySpatialDerivative params.alpha (plasmaDensity (params := params) w)
        (plasmaDensity (params := params) z) (centerMatchingAmplitude params u v)
        (centerMatchingDilation params u v) theta ‖x‖ y) ^ 2 ≤
      ‖fderiv ℝ (fun t : Space params.N => plasmaComparisonExtension params.alpha
        (plasmaDensity (params := params) w) (plasmaDensity (params := params) z)
        (centerMatchingAmplitude params u v) (centerMatchingDilation params u v) t y) x‖ ^ 2 := by
    simpa only [Real.norm_eq_abs, sq_abs] using
      (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mpr hR
  have hY := ground_comparisonRayHeightDerivative_at_norm hp w z hu hv htheta x hy
  unfold comparisonRayTotalEnergyHeightIntegrand weightedComparisonGradientEnergy
  apply mul_le_mul_of_nonneg_left _ (Real.rpow_nonneg hy.le _)
  rw [hY]
  simpa only [Real.norm_eq_abs, sq_abs] using add_le_add hR2 (le_refl
    ((deriv (fun t : ℝ => plasmaComparisonExtension params.alpha
      (plasmaDensity (params := params) w) (plasmaDensity (params := params) z)
      (centerMatchingAmplitude params u v) (centerMatchingDilation params u v) x t) y) ^ 2))

/-- The genuine original comparison square rows give every true total energy height row L1. -/
theorem ground_comparisonRayTotalEnergy_height_integrable {params : Parameters}
    (hp : OriginalSlice params) {u v : Profile params.N}
    (w : WeakRadialWitness u) (z : WeakRadialWitness v)
    (hu : IsGroundState params u) (hv : IsGroundState params v)
    {theta : Space params.N} (htheta : ‖theta‖ = 1) (r : ℝ) :
    IntegrableOn (comparisonRayTotalEnergyHeightIntegrand params.alpha
      (plasmaDensity (params := params) w) (plasmaDensity (params := params) z)
      (centerMatchingAmplitude params u v) (centerMatchingDilation params u v) theta r) (Ioi 0) := by
  have h := ground_comparisonRayEnergy_height_integrable hp w z hu hv htheta r
  apply IntegrableOn.congr_fun (h.1.add h.2.1) _ measurableSet_Ioi
  intro y hy
  simp only [Pi.add_apply, comparisonRayTotalEnergyHeightIntegrand]
  ring

end TfcTf000.P2Fractional
