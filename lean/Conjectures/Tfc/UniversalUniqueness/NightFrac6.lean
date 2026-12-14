import Mathlib
import Conjectures.Tfc.UniversalUniqueness.NightFrac1
import Conjectures.Tfc.UniversalUniqueness.NightFrac2
import Conjectures.Tfc.UniversalUniqueness.NightFrac5
import Conjectures.Tfc.Tf000.Covariance
import Conjectures.Tfc.Tf000.OriginalSymmetry
import Conjectures.Tfc.Tf001.FinalRadialJump

-- TF006 quadratic fractional case with the common Newton and mass definitions.
-- Adapted from goldbach-proofs at 2af586ccdbc3ec220e91ebb2d52a1f83cb6bbe0f under Apache-2.0.
noncomputable section
open Set Filter MeasureTheory
open scoped Topology

namespace TfcTf000.P2Fractional

open RadialBoundary

def plasmaComparisonLocalTerm (params : Parameters) (u v : Profile params.N)
    (x : Space params.N) : ℝ :=
  plasmaComparisonCoefficient params u v x * (plasmaComparisonTrace params u v x) ^ 2 / 2

def plasmaComparisonCancellation (params : Parameters) (u v : Profile params.N)
    (theta : Space params.N) (r : ℝ) : ℝ :=
  deriv (fun t : ℝ => plasmaComparisonSource params u v (t • theta)) r *
      plasmaComparisonTrace params u v (r • theta) -
    plasmaComparisonSource params u v (r • theta) *
      deriv (fun t : ℝ => plasmaComparisonTrace params u v (t • theta)) r

theorem ground_plasmaComparisonTrace_contDiff_one {params : Parameters}
    (hp : OriginalSlice params) {u v : Profile params.N}
    (w : WeakRadialWitness u) (z : WeakRadialWitness v)
    (hu : IsGroundState params u) (hv : IsGroundState params v) :
    ContDiff ℝ 1 (plasmaComparisonTrace params u v) := by
  have hU := ground_potential_contDiff_one hp w hu
  have hV := ground_potential_contDiff_one hp z hv
  have hscale : ContDiff ℝ 1 (fun x : Space params.N =>
      centerMatchingDilation params u v • x) :=
    ContDiff.const_smul (centerMatchingDilation params u v) contDiff_id
  have hA : ContDiff ℝ 1 (fun x : Space params.N => centerMatchingAmplitude params u v *
      (potential params u (centerMatchingDilation params u v • x) - 1)) :=
    contDiff_const.mul ((hU.comp hscale).sub
      (contDiff_const : ContDiff ℝ 1 (fun _ : Space params.N => (1 : ℝ))))
  have hB : ContDiff ℝ 1 (fun x : Space params.N => potential params v x - 1) :=
    hV.sub (contDiff_const : ContDiff ℝ 1 (fun _ : Space params.N => (1 : ℝ)))
  exact hA.sub hB

theorem ground_plasmaComparisonSource_contDiff_one {params : Parameters}
    (hp : OriginalSlice params) {u v : Profile params.N}
    (w : WeakRadialWitness u) (z : WeakRadialWitness v)
    (hu : IsGroundState params u) (hv : IsGroundState params v) :
    ContDiff ℝ 1 (plasmaComparisonSource params u v) := by
  have hU := ground_potential_contDiff_one hp w hu
  have hV := ground_potential_contDiff_one hp z hv
  have hscale : ContDiff ℝ 1 (fun x : Space params.N =>
      centerMatchingDilation params u v • x) :=
    ContDiff.const_smul (centerMatchingDilation params u v) contDiff_id
  have hA : ContDiff ℝ 1 (fun x : Space params.N => centerMatchingAmplitude params u v *
      (potential params u (centerMatchingDilation params u v • x) - 1)) :=
    contDiff_const.mul ((hU.comp hscale).sub
      (contDiff_const : ContDiff ℝ 1 (fun _ : Space params.N => (1 : ℝ))))
  have hB : ContDiff ℝ 1 (fun x : Space params.N => potential params v x - 1) :=
    hV.sub (contDiff_const : ContDiff ℝ 1 (fun _ : Space params.N => (1 : ℝ)))
  have h := ((plasmaNonlinearity_contDiff_one hp.exponent_gt_one).comp hA).sub
    ((plasmaNonlinearity_contDiff_one hp.exponent_gt_one).comp hB)
  convert h using 1 <;> rfl

theorem plasmaComparisonLocalTerm_eq_source_mul_trace {params : Parameters}
    (hp : OriginalSlice params) (u v : Profile params.N) (x : Space params.N) :
    plasmaComparisonLocalTerm params u v x =
      plasmaComparisonSource params u v x * plasmaComparisonTrace params u v x / 2 := by
  have hfactor := plasmaComparisonCoefficient_mul_trace hp u v x
  unfold plasmaComparisonLocalTerm
  calc
    _ = (plasmaComparisonCoefficient params u v x * plasmaComparisonTrace params u v x) *
        plasmaComparisonTrace params u v x / 2 := by ring
    _ = _ := by rw [hfactor]

theorem ground_plasmaComparisonLocalTerm_contDiff_one {params : Parameters}
    (hp : OriginalSlice params) {u v : Profile params.N}
    (w : WeakRadialWitness u) (z : WeakRadialWitness v)
    (hu : IsGroundState params u) (hv : IsGroundState params v) :
    ContDiff ℝ 1 (plasmaComparisonLocalTerm params u v) := by
  have hfun : plasmaComparisonLocalTerm params u v =
      (fun x => plasmaComparisonSource params u v x * plasmaComparisonTrace params u v x / 2) :=
    funext fun x => plasmaComparisonLocalTerm_eq_source_mul_trace hp u v x
  rw [hfun]
  exact ((ground_plasmaComparisonSource_contDiff_one hp w z hu hv).mul
    (ground_plasmaComparisonTrace_contDiff_one hp w z hu hv)).div_const 2

private theorem factor_coefficient_hasDerivAt {f g a : ℝ → ℝ} {f' g' r : ℝ}
    (hf : HasDerivAt f f' r) (hg : HasDerivAt g g' r)
    (hfactor : ∀ t : ℝ, a t * g t = f t) (hgr : g r ≠ 0) :
    HasDerivAt a ((f' * g r - f r * g') / (g r) ^ 2) r := by
  have hq := hf.fun_div hg hgr
  have heq : a =ᶠ[𝓝 r] (fun t => f t / g t) := by
    filter_upwards [hg.continuousAt.eventually_ne hgr] with t ht
    exact (eq_div_iff ht).2 (hfactor t)
  exact hq.congr_of_eventuallyEq heq

private theorem factor_cancellation_nonpos {f g a : ℝ → ℝ} {f' g' r : ℝ}
    (hf : HasDerivAt f f' r) (hg : HasDerivAt g g' r)
    (hfactor : ∀ t : ℝ, a t * g t = f t)
    (ha : AntitoneOn a (Ici 0)) (hr : 0 < r) :
    f' * g r - f r * g' ≤ 0 := by
  by_cases hgr : g r = 0
  · have hfr : f r = 0 := by
      simpa only [hgr, mul_zero] using (hfactor r).symm
    simp only [hgr, hfr, mul_zero, zero_mul, sub_self, le_refl]
  · have hq := factor_coefficient_hasDerivAt hf hg hfactor hgr
    have hsign : derivWithin a (Ici 0) r ≤ 0 := ha.derivWithin_nonpos
    rw [derivWithin_of_mem_nhds (Ici_mem_nhds hr), hq.deriv] at hsign
    have hnum := (div_le_iff₀ (sq_pos_of_ne_zero hgr)).1 hsign
    simpa only [zero_mul] using hnum

set_option maxHeartbeats 3000000 in

theorem ground_plasmaComparisonCoefficient_hasDerivAt_of_trace_ne_zero {params : Parameters}
    (hp : OriginalSlice params) {u v : Profile params.N}
    (w : WeakRadialWitness u) (z : WeakRadialWitness v)
    (hu : IsGroundState params u) (hv : IsGroundState params v)
    (theta : Space params.N) (r : ℝ) (hwr : plasmaComparisonTrace params u v (r • theta) ≠ 0) :
    HasDerivAt (fun t : ℝ => plasmaComparisonCoefficient params u v (t • theta))
      (plasmaComparisonCancellation params u v theta r /
        (plasmaComparisonTrace params u v (r • theta)) ^ 2) r := by
  have hline : ContDiff ℝ 1 (fun t : ℝ => t • theta) := contDiff_id.smul_const theta
  have hF := (ground_plasmaComparisonSource_contDiff_one hp w z hu hv).comp hline
  have hW := (ground_plasmaComparisonTrace_contDiff_one hp w z hu hv).comp hline
  unfold plasmaComparisonCancellation
  exact factor_coefficient_hasDerivAt
    (a := fun t : ℝ => plasmaComparisonCoefficient params u v (t • theta))
    (f := fun t : ℝ => plasmaComparisonSource params u v (t • theta))
    (g := fun t : ℝ => plasmaComparisonTrace params u v (t • theta))
    (r := r)
    ((hF.differentiable one_ne_zero) r).hasDerivAt
    ((hW.differentiable one_ne_zero) r).hasDerivAt
    (fun t => plasmaComparisonCoefficient_mul_trace hp u v (t • theta)) hwr

theorem ground_plasmaComparisonCancellation_nonpos {params : Parameters}
    (hp : OriginalSlice params) {u v : Profile params.N}
    (w : WeakRadialWitness u) (z : WeakRadialWitness v)
    (hu : IsGroundState params u) (hv : IsGroundState params v)
    {theta : Space params.N} (htheta : ‖theta‖ = 1) {r : ℝ} (hr : 0 < r) :
    plasmaComparisonCancellation params u v theta r ≤ 0 := by
  have hline : ContDiff ℝ 1 (fun t : ℝ => t • theta) := contDiff_id.smul_const theta
  have hF := (ground_plasmaComparisonSource_contDiff_one hp w z hu hv).comp hline
  have hW := (ground_plasmaComparisonTrace_contDiff_one hp w z hu hv).comp hline
  exact factor_cancellation_nonpos
    ((hF.differentiable one_ne_zero) r).hasDerivAt
    ((hW.differentiable one_ne_zero) r).hasDerivAt
    (fun t => plasmaComparisonCoefficient_mul_trace hp u v (t • theta))
    (ground_plasmaComparisonCoefficient_antitoneOn hp w z hu hv htheta) hr

theorem ground_plasmaComparisonLocalTerm_hasDerivAt_ray {params : Parameters}
    (hp : OriginalSlice params) {u v : Profile params.N}
    (w : WeakRadialWitness u) (z : WeakRadialWitness v)
    (hu : IsGroundState params u) (hv : IsGroundState params v) (theta : Space params.N) (r : ℝ) :
    HasDerivAt (fun t : ℝ => plasmaComparisonLocalTerm params u v (t • theta))
      (plasmaComparisonSource params u v (r • theta) *
          deriv (fun t : ℝ => plasmaComparisonTrace params u v (t • theta)) r +
        plasmaComparisonCancellation params u v theta r / 2) r := by
  let F : ℝ → ℝ := fun t => plasmaComparisonSource params u v (t • theta)
  let W : ℝ → ℝ := fun t => plasmaComparisonTrace params u v (t • theta)
  have hline : ContDiff ℝ 1 (fun t : ℝ => t • theta) := contDiff_id.smul_const theta
  have hF : ContDiff ℝ 1 F := (ground_plasmaComparisonSource_contDiff_one hp w z hu hv).comp hline
  have hW : ContDiff ℝ 1 W := (ground_plasmaComparisonTrace_contDiff_one hp w z hu hv).comp hline
  have hraw := (((hF.differentiable one_ne_zero) r).hasDerivAt.mul
    ((hW.differentiable one_ne_zero) r).hasDerivAt).div_const 2
  have hvalue : (deriv F r * W r + F r * deriv W r) / 2 =
      plasmaComparisonSource params u v (r • theta) *
          deriv (fun t : ℝ => plasmaComparisonTrace params u v (t • theta)) r +
        plasmaComparisonCancellation params u v theta r / 2 := by
    change (deriv F r * W r + F r * deriv W r) / 2 =
      F r * deriv W r + (deriv F r * W r - F r * deriv W r) / 2
    ring
  have heq : (fun t : ℝ => plasmaComparisonLocalTerm params u v (t • theta)) =ᶠ[𝓝 r]
      (fun t : ℝ => F t * W t / 2) :=
    Eventually.of_forall fun t => plasmaComparisonLocalTerm_eq_source_mul_trace hp u v (t • theta)
  exact (hraw.congr_deriv hvalue).congr_of_eventuallyEq heq

end TfcTf000.P2Fractional
end

noncomputable section
open Set Filter MeasureTheory
open scoped Topology

namespace TfcTf000.P2Fractional

open RadialBoundary TfcTf000.NewtonRepresentation

def comparisonRayHeightBoundaryProduct {N : ℕ} (alpha : ℝ) (rho sigma : Profile N)
    (lambda mu : ℝ) (theta : Space N) (r y : ℝ) : ℝ :=
  y ^ (1 - alpha) *
    (comparisonRaySpatialDerivative alpha rho sigma lambda mu theta r y *
      comparisonRayHeightDerivative alpha rho sigma lambda mu theta r y)

def comparisonRayHeightBoundaryProductDerivative {N : ℕ} (alpha : ℝ) (rho sigma : Profile N)
    (lambda mu : ℝ) (theta : Space N) (r y : ℝ) : ℝ :=
  -(((N : ℝ) - 1) / r) * y ^ (1 - alpha) *
    (comparisonRaySpatialDerivative alpha rho sigma lambda mu theta r y) ^ 2 -
      comparisonRayEnergyRadialDerivative alpha rho sigma lambda mu theta r y / 2

private theorem positive_dilation_tendsto_zero_right {mu : ℝ} (hmu : 0 < mu) :
    Tendsto (fun y : ℝ => mu * y) (𝓝[>] 0) (𝓝[>] 0) := by
  apply tendsto_nhdsWithin_iff.mpr
  constructor
  · have h : Tendsto (fun y : ℝ => mu * y) (𝓝[>] 0) (𝓝 (mu * 0)) :=
      (continuous_const.mul continuous_id).continuousAt.tendsto.mono_left nhdsWithin_le_nhds
    simpa only [mul_zero] using h
  · filter_upwards [self_mem_nhdsWithin] with y hy
    exact mul_pos hmu (mem_Ioi.mp hy)

theorem ground_comparisonRaySpatialDerivative_hasDerivAt_height {params : Parameters}
    (hp : OriginalSlice params) {u v : Profile params.N}
    (w : WeakRadialWitness u) (z : WeakRadialWitness v)
    (hu : IsGroundState params u) (hv : IsGroundState params v)
    (theta : Space params.N) (r : ℝ) {y : ℝ} (hy : 0 < y) :
    HasDerivAt (comparisonRaySpatialDerivative params.alpha (plasmaDensity (params := params) w)
      (plasmaDensity (params := params) z) (centerMatchingAmplitude params u v)
      (centerMatchingDilation params u v) theta r)
      (deriv (fun t : ℝ => comparisonRayHeightDerivative params.alpha
        (plasmaDensity (params := params) w) (plasmaDensity (params := params) z)
        (centerMatchingAmplitude params u v) (centerMatchingDilation params u v) theta t y) r) y := by
  let lambda := centerMatchingAmplitude params u v
  let mu := centerMatchingDilation params u v
  have hmu : 0 < mu := centerMatchingDilation_pos hp w z hu hv
  have h1 := ground_rieszExtension_ray_mixed_hasDerivAt_height hp w hu theta (mu * r) (mul_pos hmu hy)
  have h2 := ground_rieszExtension_ray_mixed_hasDerivAt_height hp z hv theta r hy
  have hraw := ((h1.comp y ((hasDerivAt_id y).const_mul mu)).const_mul (lambda * mu)).sub h2
  have hDi := ground_comparisonRayHeightDerivative_deriv_scaled_radius hp w z hu hv theta r hy
  have hvalue : (lambda * mu) *
      (deriv (fun t : ℝ => rayHeightDerivative params.alpha (plasmaDensity (params := params) w)
        theta t (mu * y)) (mu * r) * (mu * 1)) -
      deriv (fun t : ℝ => rayHeightDerivative params.alpha (plasmaDensity (params := params) z)
        theta t y) r =
      deriv (fun t : ℝ => comparisonRayHeightDerivative params.alpha
        (plasmaDensity (params := params) w) (plasmaDensity (params := params) z)
        lambda mu theta t y) r := by
    calc
      _ = (lambda * mu ^ 2) *
        deriv (fun t : ℝ => rayHeightDerivative params.alpha (plasmaDensity (params := params) w)
          theta t (mu * y)) (mu * r) -
        deriv (fun t : ℝ => rayHeightDerivative params.alpha (plasmaDensity (params := params) z)
          theta t y) r := by ring
      _ = _ := hDi.symm
  have heq : comparisonRaySpatialDerivative params.alpha (plasmaDensity (params := params) w)
      (plasmaDensity (params := params) z) lambda mu theta r =ᶠ[𝓝 y]
      (fun a : ℝ => (lambda * mu) *
        raySpatialDerivative params.alpha (plasmaDensity (params := params) w) theta (mu * r) (mu * a) -
        raySpatialDerivative params.alpha (plasmaDensity (params := params) z) theta r a) := by
    filter_upwards [Ioi_mem_nhds hy] with a ha
    exact ground_comparisonRaySpatialDerivative_eq hp w z hu hv theta r (mem_Ioi.mp ha)
  have hd := (hraw.congr_deriv hvalue).congr_of_eventuallyEq heq
  rw [hasDerivAt_iff_hasFDerivAt]
  apply HasFDerivAt.of_isLittleOTVS
  exact hd.hasFDerivAt.isLittleOTVS.congr_left fun a => by
    simp only [lambda, mu, ContinuousLinearMap.toSpanSingleton_apply, smul_eq_mul]

theorem ground_comparisonRayHeightDerivative_hasDerivAt_height {params : Parameters}
    (hp : OriginalSlice params) {u v : Profile params.N}
    (w : WeakRadialWitness u) (z : WeakRadialWitness v)
    (hu : IsGroundState params u) (hv : IsGroundState params v)
    (theta : Space params.N) (r : ℝ) {y : ℝ} (hy : 0 < y) :
    HasDerivAt (comparisonRayHeightDerivative params.alpha (plasmaDensity (params := params) w)
      (plasmaDensity (params := params) z) (centerMatchingAmplitude params u v)
      (centerMatchingDilation params u v) theta r)
      (deriv (comparisonRayHeightDerivative params.alpha (plasmaDensity (params := params) w)
        (plasmaDensity (params := params) z) (centerMatchingAmplitude params u v)
        (centerMatchingDilation params u v) theta r) y) y := by
  let lambda := centerMatchingAmplitude params u v
  let mu := centerMatchingDilation params u v
  have hmu : 0 < mu := centerMatchingDilation_pos hp w z hu hv
  have h1 := (rieszExtension_deriv_hasDerivAt_height hp.isAdmissible.alpha_pos
    hp.isAdmissible.alpha_lt_N (plasmaDensity_integrable w hu hp.p_eq_two)
      ((mu * r) • theta) (mul_pos hmu hy)).2
  have h2 := (rieszExtension_deriv_hasDerivAt_height hp.isAdmissible.alpha_pos
    hp.isAdmissible.alpha_lt_N (plasmaDensity_integrable z hv hp.p_eq_two) (r • theta) hy).2
  have hraw := ((h1.comp y ((hasDerivAt_id y).const_mul mu)).const_mul (lambda * mu)).sub h2
  have heq : comparisonRayHeightDerivative params.alpha (plasmaDensity (params := params) w)
      (plasmaDensity (params := params) z) lambda mu theta r =ᶠ[𝓝 y]
      (fun a : ℝ => (lambda * mu) *
        rayHeightDerivative params.alpha (plasmaDensity (params := params) w) theta (mu * r) (mu * a) -
        rayHeightDerivative params.alpha (plasmaDensity (params := params) z) theta r a) := by
    filter_upwards [Ioi_mem_nhds hy] with a ha
    exact ground_comparisonRayHeightDerivative_eq hp w z hu hv theta r (mem_Ioi.mp ha)
  have hd := hraw.congr_of_eventuallyEq heq
  have hd' := hd.congr_deriv hd.deriv.symm
  rw [hasDerivAt_iff_hasFDerivAt]
  apply HasFDerivAt.of_isLittleOTVS
  exact hd'.hasFDerivAt.isLittleOTVS.congr_left fun a => by
    simp only [lambda, mu, ContinuousLinearMap.toSpanSingleton_apply, smul_eq_mul]

theorem ground_comparisonRayHeightBoundaryProduct_hasDerivAt_height {params : Parameters}
    (hp : OriginalSlice params) {u v : Profile params.N}
    (w : WeakRadialWitness u) (z : WeakRadialWitness v)
    (hu : IsGroundState params u) (hv : IsGroundState params v) (theta : UnitSphere params.N)
    {r y : ℝ} (hr : 0 < r) (hy : 0 < y) :
    HasDerivAt (comparisonRayHeightBoundaryProduct params.alpha (plasmaDensity (params := params) w)
      (plasmaDensity (params := params) z) (centerMatchingAmplitude params u v)
      (centerMatchingDilation params u v) theta.1 r)
      (comparisonRayHeightBoundaryProductDerivative params.alpha (plasmaDensity (params := params) w)
        (plasmaDensity (params := params) z) (centerMatchingAmplitude params u v)
        (centerMatchingDilation params u v) theta.1 r y) y := by
  let R := comparisonRaySpatialDerivative params.alpha (plasmaDensity (params := params) w)
    (plasmaDensity (params := params) z) (centerMatchingAmplitude params u v)
    (centerMatchingDilation params u v) theta.1
  let Y := comparisonRayHeightDerivative params.alpha (plasmaDensity (params := params) w)
    (plasmaDensity (params := params) z) (centerMatchingAmplitude params u v)
    (centerMatchingDilation params u v) theta.1
  have hR := ground_comparisonRaySpatialDerivative_hasDerivAt_height hp w z hu hv theta.1 r hy
  have hY := ground_comparisonRayHeightDerivative_hasDerivAt_height hp w z hu hv theta.1 r hy
  have hpow := Real.hasDerivAt_rpow_const (p := 1 - params.alpha) (Or.inl hy.ne')
  have hraw := hpow.mul (hR.mul hY)
  have hPDE := ground_centerMatchingComparison_radial_weighted_PDE hp w z hu hv theta hr hy
  change deriv (fun t : ℝ => R t y) r + ((params.N : ℝ) - 1) / r * R r y +
    deriv (Y r) y + (1 - params.alpha) / y * Y r y = 0 at hPDE
  have hsecond : deriv (Y r) y = -deriv (fun t : ℝ => R t y) r -
      ((params.N : ℝ) - 1) / r * R r y - (1 - params.alpha) / y * Y r y := by linarith [hPDE]
  have hvalue : (1 - params.alpha) * y ^ (1 - params.alpha - 1) * (R r y * Y r y) +
      y ^ (1 - params.alpha) *
        (deriv (fun t : ℝ => Y t y) r * Y r y + R r y * deriv (Y r) y) =
      comparisonRayHeightBoundaryProductDerivative params.alpha (plasmaDensity (params := params) w)
        (plasmaDensity (params := params) z) (centerMatchingAmplitude params u v)
        (centerMatchingDilation params u v) theta.1 r y := by
    rw [hsecond, Real.rpow_sub_one hy.ne']
    dsimp only [comparisonRayHeightBoundaryProductDerivative, comparisonRayEnergyRadialDerivative, R, Y]
    field_simp
    <;> ring
  rw [hasDerivAt_iff_hasFDerivAt]
  apply HasFDerivAt.of_isLittleOTVS
  have hd := hraw.congr_deriv (g' := comparisonRayHeightBoundaryProductDerivative params.alpha
      (plasmaDensity (params := params) w) (plasmaDensity (params := params) z)
      (centerMatchingAmplitude params u v) (centerMatchingDilation params u v) theta.1 r y)
    (by simpa only [R, Y, Pi.mul_apply] using hvalue)
  exact hd.hasFDerivAt.isLittleOTVS.congr_left fun a => by
    simp only [comparisonRayHeightBoundaryProduct, Pi.mul_apply,
      ContinuousLinearMap.toSpanSingleton_apply, smul_eq_mul]

theorem ground_comparisonRayHeightBoundaryProductDerivative_height_integrable {params : Parameters}
    (hp : OriginalSlice params) {u v : Profile params.N}
    (w : WeakRadialWitness u) (z : WeakRadialWitness v)
    (hu : IsGroundState params u) (hv : IsGroundState params v)
    {theta : Space params.N} (htheta : ‖theta‖ = 1) (r : ℝ) :
    IntegrableOn (comparisonRayHeightBoundaryProductDerivative params.alpha
      (plasmaDensity (params := params) w) (plasmaDensity (params := params) z)
      (centerMatchingAmplitude params u v) (centerMatchingDilation params u v) theta r) (Ioi 0) := by
  have hR := (ground_comparisonRayEnergy_height_integrable hp w z hu hv htheta r).1
  have hE := ground_comparisonRayEnergy_radialDerivative_height_integrable hp w z hu hv htheta r
  apply IntegrableOn.congr_fun
    ((hR.const_mul (-(((params.N : ℝ) - 1) / r))).sub (hE.const_mul (1 / 2)))
    _ measurableSet_Ioi
  intro y hy
  simp only [Pi.sub_apply, comparisonRayHeightBoundaryProductDerivative]
  ring

theorem ground_comparisonRaySpatialDerivative_tendsto_trace_deriv {params : Parameters}
    (hp : OriginalSlice params) {u v : Profile params.N}
    (w : WeakRadialWitness u) (z : WeakRadialWitness v)
    (hu : IsGroundState params u) (hv : IsGroundState params v) (theta : Space params.N) (r : ℝ) :
    Tendsto (comparisonRaySpatialDerivative params.alpha (plasmaDensity (params := params) w)
      (plasmaDensity (params := params) z) (centerMatchingAmplitude params u v)
      (centerMatchingDilation params u v) theta r) (𝓝[>] 0)
      (𝓝 (deriv (fun t : ℝ => plasmaComparisonTrace params u v (t • theta)) r)) := by
  let lambda := centerMatchingAmplitude params u v
  let mu := centerMatchingDilation params u v
  have hmu : 0 < mu := centerMatchingDilation_pos hp w z hu hv
  have hline : ContDiff ℝ 1 (fun t : ℝ => t • theta) := contDiff_id.smul_const theta
  have hU := (((ground_potential_contDiff_one hp w hu).comp hline).differentiable one_ne_zero (mu * r)).hasDerivAt
  have hV := (((ground_potential_contDiff_one hp z hv).comp hline).differentiable one_ne_zero r).hasDerivAt
  have hraw := ((((hU.comp r ((hasDerivAt_id r).const_mul mu)).sub_const 1).const_mul lambda).sub
    (hV.sub_const 1))
  have hvalue : lambda * (deriv (fun t : ℝ => potential params u (t • theta)) (mu * r) * (mu * 1)) -
      deriv (fun t : ℝ => potential params v (t • theta)) r =
      (lambda * mu) * deriv (fun t : ℝ => potential params u (t • theta)) (mu * r) -
        deriv (fun t : ℝ => potential params v (t • theta)) r := by ring
  have hd : HasDerivAt (fun t : ℝ => plasmaComparisonTrace params u v (t • theta))
      ((lambda * mu) * deriv (fun t : ℝ => potential params u (t • theta)) (mu * r) -
        deriv (fun t : ℝ => potential params v (t • theta)) r) r := by
    rw [hasDerivAt_iff_hasFDerivAt]
    apply HasFDerivAt.of_isLittleOTVS
    exact (hraw.congr_deriv hvalue).hasFDerivAt.isLittleOTVS.congr_left fun t => by
      simp only [plasmaComparisonTrace, lambda, mu, smul_smul, Function.comp_apply, Pi.sub_apply,
        ContinuousLinearMap.toSpanSingleton_apply, smul_eq_mul]
  rw [hd.deriv]
  have h1 := (ground_rieszExtension_ray_deriv_tendsto_potential hp w hu theta (mu * r)).comp
    (positive_dilation_tendsto_zero_right hmu)
  have h2 := ground_rieszExtension_ray_deriv_tendsto_potential hp z hv theta r
  apply Filter.Tendsto.congr' _ ((h1.const_mul (lambda * mu)).sub h2)
  filter_upwards [self_mem_nhdsWithin] with y hy
  exact (ground_comparisonRaySpatialDerivative_eq hp w z hu hv theta r (mem_Ioi.mp hy)).symm

theorem ground_comparisonRayHeightBoundaryProduct_tendsto_normalized_boundary {params : Parameters}
    (hp : OriginalSlice params) {u v : Profile params.N}
    (w : WeakRadialWitness u) (z : WeakRadialWitness v)
    (hu : IsGroundState params u) (hv : IsGroundState params v) (theta : Space params.N) (r : ℝ) :
    Tendsto (fun y : ℝ => -extensionConstant (fractionalOrder params.alpha) *
      comparisonRayHeightBoundaryProduct params.alpha (plasmaDensity (params := params) w)
        (plasmaDensity (params := params) z) (centerMatchingAmplitude params u v)
        (centerMatchingDilation params u v) theta r y) (𝓝[>] 0)
      (𝓝 (deriv (fun t : ℝ => plasmaComparisonTrace params u v (t • theta)) r *
        plasmaComparisonSource params u v (r • theta))) := by
  have hR := ground_comparisonRaySpatialDerivative_tendsto_trace_deriv hp w z hu hv theta r
  have hY := ground_centerMatchingComparison_tendsto_normalized_flux hp w z hu hv (r • theta)
  apply Filter.Tendsto.congr' _ (hR.mul hY)
  exact Eventually.of_forall fun y => by
    simp only [comparisonRayHeightBoundaryProduct, comparisonRayHeightDerivative]
    ring

theorem ground_comparisonRayHeightBoundaryProduct_tendsto_zero_atTop {params : Parameters}
    (hp : OriginalSlice params) {u v : Profile params.N}
    (w : WeakRadialWitness u) (z : WeakRadialWitness v)
    (hu : IsGroundState params u) (hv : IsGroundState params v)
    {theta : Space params.N} (htheta : ‖theta‖ = 1) (r : ℝ) :
    Tendsto (comparisonRayHeightBoundaryProduct params.alpha (plasmaDensity (params := params) w)
      (plasmaDensity (params := params) z) (centerMatchingAmplitude params u v)
      (centerMatchingDilation params u v) theta r) atTop (𝓝 0) := by
  obtain ⟨C, D, B, H, K, hC, hD, hB, hH, hK, hbound⟩ :=
    ground_comparisonRay_fields_bounds hp w z hu hv (abs_nonneg r)
  have hN : 0 < (params.N : ℝ) := Nat.cast_pos.mpr (Nat.lt_of_lt_of_le Nat.zero_lt_one hp.1)
  have hpow : Tendsto (fun y : ℝ => y ^ (params.alpha - 2 * (params.N : ℝ) - 1)) atTop (𝓝 0) := by
    simpa only [neg_neg] using tendsto_rpow_neg_atTop
      (show 0 < -(params.alpha - 2 * (params.N : ℝ) - 1) by linarith [hp.isAdmissible.alpha_lt_N])
  have hlim : Tendsto (fun y : ℝ => (K * K) *
      y ^ (params.alpha - 2 * (params.N : ℝ) - 1)) atTop (𝓝 0) := by
    simpa only [mul_zero] using hpow.const_mul (K * K)
  apply squeeze_zero_norm' _ hlim
  filter_upwards [Ioi_mem_atTop (0 : ℝ)] with y hy
  obtain ⟨hRn, hSn, hYn, hDn, hR, hS, hY⟩ := hbound theta htheta r le_rfl y hy
  calc
    _ = y ^ (1 - params.alpha) *
      (|comparisonRaySpatialDerivative params.alpha (plasmaDensity (params := params) w)
          (plasmaDensity (params := params) z) (centerMatchingAmplitude params u v)
          (centerMatchingDilation params u v) theta r y| *
        |comparisonRayHeightDerivative params.alpha (plasmaDensity (params := params) w)
          (plasmaDensity (params := params) z) (centerMatchingAmplitude params u v)
          (centerMatchingDilation params u v) theta r y|) := by
      rw [comparisonRayHeightBoundaryProduct, norm_mul, norm_mul,
        Real.norm_of_nonneg (Real.rpow_nonneg hy.le _), Real.norm_eq_abs, Real.norm_eq_abs]
    _ ≤ y ^ (1 - params.alpha) *
      ((K * y ^ (params.alpha - (params.N : ℝ) - 1)) *
        (K * y ^ (params.alpha - (params.N : ℝ) - 1))) :=
      mul_le_mul_of_nonneg_left
        (mul_le_mul hR hY (abs_nonneg _) (mul_nonneg hK (Real.rpow_nonneg hy.le _)))
        (Real.rpow_nonneg hy.le _)
    _ = K * K * y ^ (params.alpha - 2 * (params.N : ℝ) - 1) := by
      rw [show y ^ (1 - params.alpha) *
        ((K * y ^ (params.alpha - (params.N : ℝ) - 1)) *
          (K * y ^ (params.alpha - (params.N : ℝ) - 1))) =
        K * K * ((y ^ (1 - params.alpha) * y ^ (params.alpha - (params.N : ℝ) - 1)) *
          y ^ (params.alpha - (params.N : ℝ) - 1)) by ring]
      rw [← Real.rpow_add hy, ← Real.rpow_add hy]
      congr 2
      ring

end TfcTf000.P2Fractional
end

noncomputable section
open Set Filter MeasureTheory
open scoped Topology

namespace TfcTf000.P2Fractional

open RadialBoundary TfcTf000.NewtonRepresentation

theorem ground_comparisonRayHeightBoundaryProductDerivative_normalized_integral {params : Parameters}
    (hp : OriginalSlice params) {u v : Profile params.N}
    (w : WeakRadialWitness u) (z : WeakRadialWitness v)
    (hu : IsGroundState params u) (hv : IsGroundState params v) (theta : UnitSphere params.N) {r : ℝ} (hr : 0 < r) :
    (∫ y : ℝ in Ioi 0, -extensionConstant (fractionalOrder params.alpha) *
      comparisonRayHeightBoundaryProductDerivative params.alpha
        (plasmaDensity (params := params) w) (plasmaDensity (params := params) z)
        (centerMatchingAmplitude params u v) (centerMatchingDilation params u v) theta.1 r y) =
      -(deriv (fun t : ℝ => plasmaComparisonTrace params u v (t • theta.1)) r *
        plasmaComparisonSource params u v (r • theta.1)) := by
  have htheta : ‖theta.1‖ = 1 := by
    simpa only [Metric.mem_sphere, dist_zero_right] using theta.2
  let J : ℝ → ℝ := comparisonRayHeightBoundaryProduct params.alpha
    (plasmaDensity (params := params) w) (plasmaDensity (params := params) z)
        (centerMatchingAmplitude params u v) (centerMatchingDilation params u v) theta.1 r
  let J' : ℝ → ℝ := comparisonRayHeightBoundaryProductDerivative params.alpha
    (plasmaDensity (params := params) w) (plasmaDensity (params := params) z)
        (centerMatchingAmplitude params u v) (centerMatchingDilation params u v) theta.1 r
  let c : ℝ := -extensionConstant (fractionalOrder params.alpha)
  have hd : ∀ y ∈ Ioi (0 : ℝ), HasDerivAt (fun t : ℝ => c * J t) (c * J' y) y := by
    intro y hy
    have hraw := (ground_comparisonRayHeightBoundaryProduct_hasDerivAt_height hp w z hu hv theta
      hr (mem_Ioi.mp hy)).const_mul c
    rw [hasDerivAt_iff_hasFDerivAt]
    apply HasFDerivAt.of_isLittleOTVS
    exact hraw.hasFDerivAt.isLittleOTVS.congr_left fun t => by
      simp only [J, J', ContinuousLinearMap.toSpanSingleton_apply, smul_eq_mul]
  have h1 : ∀ y ∈ Ioi (0 : ℝ), HasDerivAt (fun _ : ℝ => (1 : ℝ)) 0 y := by
    intro y hy
    exact hasDerivAt_const y (1 : ℝ)
  have hint : IntegrableOn
      (fun y : ℝ => (c * J' y) * 1 + (c * J y) * 0) (Ioi 0) := by
    apply IntegrableOn.congr_fun
      ((ground_comparisonRayHeightBoundaryProductDerivative_height_integrable hp w z hu hv htheta r).const_mul c)
      _ measurableSet_Ioi
    intro y hy
    simp only [J', mul_one, mul_zero, add_zero]
  have hzero : Tendsto ((fun y : ℝ => c * J y) * (fun _ : ℝ => (1 : ℝ)))
      (𝓝[>] 0)
      (𝓝 (deriv (fun t : ℝ => plasmaComparisonTrace params u v (t • theta.1)) r *
        plasmaComparisonSource params u v (r • theta.1))) := by
    apply Filter.Tendsto.congr' _
      (ground_comparisonRayHeightBoundaryProduct_tendsto_normalized_boundary hp w z hu hv theta.1 r)
    exact Eventually.of_forall fun y => by simp only [c, J, Pi.mul_apply, mul_one]
  have htop : Tendsto ((fun y : ℝ => c * J y) * (fun _ : ℝ => (1 : ℝ)))
      atTop (𝓝 (0 : ℝ)) := by
    have ht := (ground_comparisonRayHeightBoundaryProduct_tendsto_zero_atTop hp w z hu hv htheta r).const_mul c
    apply Filter.Tendsto.congr' _ (show Tendsto (fun y : ℝ => c * J y) atTop (𝓝 (0 : ℝ)) by
      simpa only [J, mul_zero] using ht)
    exact Eventually.of_forall fun y => by simp only [Pi.mul_apply, mul_one]
  have hFTC := MeasureTheory.integral_Ioi_deriv_mul_eq_sub
    (u := fun y : ℝ => c * J y) (u' := fun y : ℝ => c * J' y)
    (v := fun _ : ℝ => (1 : ℝ)) (v' := fun _ : ℝ => (0 : ℝ))
    hd h1 hint hzero htop
  simpa only [c, J', mul_one, mul_zero, add_zero, zero_sub] using hFTC

theorem ground_comparisonRayKineticHamiltonian_hasDerivAt_identity {params : Parameters}
    (hp : OriginalSlice params) {u v : Profile params.N}
    (w : WeakRadialWitness u) (z : WeakRadialWitness v)
    (hu : IsGroundState params u) (hv : IsGroundState params v) (theta : UnitSphere params.N) {r : ℝ} (hr : 0 < r) :
    HasDerivAt
      (comparisonRayKineticHamiltonian params.alpha (plasmaDensity (params := params) w) (plasmaDensity (params := params) z)
        (centerMatchingAmplitude params u v) (centerMatchingDilation params u v) theta.1)
      (-extensionConstant (fractionalOrder params.alpha) * ((params.N : ℝ) - 1) / r *
          (∫ y : ℝ in Ioi 0, y ^ (1 - params.alpha) *
            (comparisonRaySpatialDerivative params.alpha (plasmaDensity (params := params) w) (plasmaDensity (params := params) z)
        (centerMatchingAmplitude params u v) (centerMatchingDilation params u v) theta.1 r y) ^ 2) -
        deriv (fun t : ℝ => plasmaComparisonTrace params u v (t • theta.1)) r *
          plasmaComparisonSource params u v (r • theta.1)) r := by
  have htheta : ‖theta.1‖ = 1 := by
    simpa only [Metric.mem_sphere, dist_zero_right] using theta.2
  let F : ℝ → ℝ := fun y => y ^ (1 - params.alpha) *
    (comparisonRaySpatialDerivative params.alpha (plasmaDensity (params := params) w) (plasmaDensity (params := params) z)
        (centerMatchingAmplitude params u v) (centerMatchingDilation params u v) theta.1 r y) ^ 2
  let G : ℝ → ℝ := comparisonRayEnergyRadialDerivative params.alpha
    (plasmaDensity (params := params) w) (plasmaDensity (params := params) z)
        (centerMatchingAmplitude params u v) (centerMatchingDilation params u v) theta.1 r
  let ds : ℝ := extensionConstant (fractionalOrder params.alpha)
  let a : ℝ := ((params.N : ℝ) - 1) / r
  have hF : IntegrableOn F (Ioi 0) := (ground_comparisonRayEnergy_height_integrable hp w z hu hv htheta r).1
  have hG : IntegrableOn G (Ioi 0) :=
    ground_comparisonRayEnergy_radialDerivative_height_integrable hp w z hu hv htheta r
  have heq :
      (∫ y : ℝ in Ioi 0, -ds * comparisonRayHeightBoundaryProductDerivative params.alpha
        (plasmaDensity (params := params) w) (plasmaDensity (params := params) z)
        (centerMatchingAmplitude params u v) (centerMatchingDilation params u v) theta.1 r y) =
      (ds * a) * (∫ y : ℝ in Ioi 0, F y) +
        (ds / 2) * (∫ y : ℝ in Ioi 0, G y) := by
    calc
      _ = ∫ y : ℝ in Ioi 0,
          ((fun t : ℝ => (ds * a) * F t) + (fun t : ℝ => (ds / 2) * G t)) y := by
        apply integral_congr_ae
        exact Eventually.of_forall fun y => by
          simp only [Pi.add_apply, comparisonRayHeightBoundaryProductDerivative, F, G, a]
          ring
      _ = (∫ y : ℝ in Ioi 0, (ds * a) * F y) +
          (∫ y : ℝ in Ioi 0, (ds / 2) * G y) :=
        integral_add (hF.const_mul (ds * a)) (hG.const_mul (ds / 2))
      _ = _ := by rw [integral_const_mul, integral_const_mul]
  have hb := ground_comparisonRayHeightBoundaryProductDerivative_normalized_integral hp w z hu hv theta hr
  have hvalue :
      -extensionConstant (fractionalOrder params.alpha) * ((params.N : ℝ) - 1) / r *
          (∫ y : ℝ in Ioi 0, F y) -
        deriv (fun t : ℝ => plasmaComparisonTrace params u v (t • theta.1)) r *
          plasmaComparisonSource params u v (r • theta.1) =
      (ds / 2) * (∫ y : ℝ in Ioi 0, G y) := by
    change (∫ y : ℝ in Ioi 0, -ds * comparisonRayHeightBoundaryProductDerivative params.alpha
      (plasmaDensity (params := params) w) (plasmaDensity (params := params) z)
        (centerMatchingAmplitude params u v) (centerMatchingDilation params u v) theta.1 r y) = _ at hb
    rw [heq] at hb
    have hc : -extensionConstant (fractionalOrder params.alpha) * ((params.N : ℝ) - 1) / r =
        -(ds * a) := by dsimp only [ds, a]; ring
    rw [hc]
    linarith [hb]
  exact (ground_comparisonRayKineticHamiltonian_hasDerivAt_radius hp w z hu hv htheta r).congr_deriv hvalue.symm

end TfcTf000.P2Fractional
end

noncomputable section
open Set Filter MeasureTheory
open scoped Topology

namespace TfcTf000.P2Fractional

open RadialBoundary TfcTf000.NewtonRepresentation

def comparisonRayHamiltonian (params : Parameters) (u v : Profile params.N)
    (w : WeakRadialWitness u) (z : WeakRadialWitness v)
    (theta : Space params.N) (r : ℝ) : ℝ :=
  comparisonRayKineticHamiltonian params.alpha (plasmaDensity (params := params) w)
    (plasmaDensity (params := params) z) (centerMatchingAmplitude params u v)
    (centerMatchingDilation params u v) theta r +
      plasmaComparisonLocalTerm params u v (r • theta)

theorem ground_comparisonRayHamiltonian_continuous {params : Parameters}
    (hp : OriginalSlice params) {u v : Profile params.N}
    (w : WeakRadialWitness u) (z : WeakRadialWitness v)
    (hu : IsGroundState params u) (hv : IsGroundState params v)
    {theta : Space params.N} (htheta : ‖theta‖ = 1) :
    Continuous (comparisonRayHamiltonian params u v w z theta) := by
  have hK : Continuous (comparisonRayKineticHamiltonian params.alpha
      (plasmaDensity (params := params) w) (plasmaDensity (params := params) z)
      (centerMatchingAmplitude params u v) (centerMatchingDilation params u v) theta) :=
    continuous_iff_continuousAt.mpr fun r =>
      (ground_comparisonRayKineticHamiltonian_hasDerivAt_radius hp w z hu hv htheta r).continuousAt
  have hline : Continuous (fun r : ℝ => r • theta) := continuous_id.smul continuous_const
  have hL := (ground_plasmaComparisonLocalTerm_contDiff_one hp w z hu hv).continuous.comp hline
  change Continuous (fun r : ℝ =>
    comparisonRayKineticHamiltonian params.alpha (plasmaDensity (params := params) w)
      (plasmaDensity (params := params) z) (centerMatchingAmplitude params u v)
      (centerMatchingDilation params u v) theta r + plasmaComparisonLocalTerm params u v (r • theta))
  exact hK.add hL

theorem ground_comparisonRayHamiltonian_hasDerivAt_identity {params : Parameters}
    (hp : OriginalSlice params) {u v : Profile params.N}
    (w : WeakRadialWitness u) (z : WeakRadialWitness v)
    (hu : IsGroundState params u) (hv : IsGroundState params v)
    (theta : UnitSphere params.N) {r : ℝ} (hr : 0 < r) :
    HasDerivAt (comparisonRayHamiltonian params u v w z theta.1)
      (-extensionConstant (fractionalOrder params.alpha) * ((params.N : ℝ) - 1) / r *
        (∫ y : ℝ in Ioi 0, y ^ (1 - params.alpha) *
          (comparisonRaySpatialDerivative params.alpha (plasmaDensity (params := params) w)
            (plasmaDensity (params := params) z) (centerMatchingAmplitude params u v)
            (centerMatchingDilation params u v) theta.1 r y) ^ 2) +
        plasmaComparisonCancellation params u v theta.1 r / 2) r := by
  have hK := ground_comparisonRayKineticHamiltonian_hasDerivAt_identity hp w z hu hv theta hr
  have hL := ground_plasmaComparisonLocalTerm_hasDerivAt_ray hp w z hu hv theta.1 r
  have hd := (hK.add hL).congr_deriv
    (g' := -extensionConstant (fractionalOrder params.alpha) * ((params.N : ℝ) - 1) / r *
      (∫ y : ℝ in Ioi 0, y ^ (1 - params.alpha) *
        (comparisonRaySpatialDerivative params.alpha (plasmaDensity (params := params) w)
          (plasmaDensity (params := params) z) (centerMatchingAmplitude params u v)
          (centerMatchingDilation params u v) theta.1 r y) ^ 2) +
      plasmaComparisonCancellation params u v theta.1 r / 2) (by ring)
  rw [hasDerivAt_iff_hasFDerivAt]
  apply HasFDerivAt.of_isLittleOTVS
  exact hd.hasFDerivAt.isLittleOTVS.congr_left fun t => by
    simp only [comparisonRayHamiltonian, Pi.add_apply,
      ContinuousLinearMap.toSpanSingleton_apply, smul_eq_mul]

theorem ground_comparisonRayHamiltonian_deriv_identity {params : Parameters}
    (hp : OriginalSlice params) {u v : Profile params.N}
    (w : WeakRadialWitness u) (z : WeakRadialWitness v)
    (hu : IsGroundState params u) (hv : IsGroundState params v)
    (theta : UnitSphere params.N) {r : ℝ} (hr : 0 < r) :
    deriv (comparisonRayHamiltonian params u v w z theta.1) r =
      -extensionConstant (fractionalOrder params.alpha) * ((params.N : ℝ) - 1) / r *
        (∫ y : ℝ in Ioi 0, y ^ (1 - params.alpha) *
          (comparisonRaySpatialDerivative params.alpha (plasmaDensity (params := params) w)
            (plasmaDensity (params := params) z) (centerMatchingAmplitude params u v)
            (centerMatchingDilation params u v) theta.1 r y) ^ 2) +
        plasmaComparisonCancellation params u v theta.1 r / 2 :=
  (ground_comparisonRayHamiltonian_hasDerivAt_identity hp w z hu hv theta hr).deriv

theorem ground_comparisonRayHamiltonian_deriv_nonpos {params : Parameters}
    (hp : OriginalSlice params) {u v : Profile params.N}
    (w : WeakRadialWitness u) (z : WeakRadialWitness v)
    (hu : IsGroundState params u) (hv : IsGroundState params v)
    (theta : UnitSphere params.N) {r : ℝ} (hr : 0 < r) :
    deriv (comparisonRayHamiltonian params u v w z theta.1) r ≤ 0 := by
  have htheta : ‖theta.1‖ = 1 := by
    simpa only [Metric.mem_sphere, dist_zero_right] using theta.2
  have hds : 0 < extensionConstant (fractionalOrder params.alpha) :=
    extensionConstant_pos hp.order_pos_lt_one.1 hp.order_pos_lt_one.2
  have hN : 0 ≤ (params.N : ℝ) - 1 := by
    have h : (1 : ℝ) ≤ (params.N : ℝ) := by exact_mod_cast hp.1
    linarith
  have hA : 0 ≤ extensionConstant (fractionalOrder params.alpha) * ((params.N : ℝ) - 1) / r :=
    div_nonneg (mul_nonneg hds.le hN) hr.le
  have hI : 0 ≤ ∫ y : ℝ in Ioi 0, y ^ (1 - params.alpha) *
      (comparisonRaySpatialDerivative params.alpha (plasmaDensity (params := params) w)
        (plasmaDensity (params := params) z) (centerMatchingAmplitude params u v)
        (centerMatchingDilation params u v) theta.1 r y) ^ 2 := by
    apply integral_nonneg_of_ae
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with y hy
    exact mul_nonneg (Real.rpow_nonneg (mem_Ioi.mp hy).le _) (sq_nonneg _)
  have hG := ground_plasmaComparisonCancellation_nonpos hp w z hu hv htheta hr
  rw [ground_comparisonRayHamiltonian_deriv_identity hp w z hu hv theta hr]
  have hgeom : -extensionConstant (fractionalOrder params.alpha) * ((params.N : ℝ) - 1) / r *
      (∫ y : ℝ in Ioi 0, y ^ (1 - params.alpha) *
        (comparisonRaySpatialDerivative params.alpha (plasmaDensity (params := params) w)
          (plasmaDensity (params := params) z) (centerMatchingAmplitude params u v)
          (centerMatchingDilation params u v) theta.1 r y) ^ 2) ≤ 0 := by
    calc
      _ = -(extensionConstant (fractionalOrder params.alpha) * ((params.N : ℝ) - 1) / r *
        (∫ y : ℝ in Ioi 0, y ^ (1 - params.alpha) *
          (comparisonRaySpatialDerivative params.alpha (plasmaDensity (params := params) w)
            (plasmaDensity (params := params) z) (centerMatchingAmplitude params u v)
            (centerMatchingDilation params u v) theta.1 r y) ^ 2)) := by ring
      _ ≤ 0 := neg_nonpos.mpr (mul_nonneg hA hI)
  linarith

theorem ground_comparisonRayHamiltonian_antitoneOn {params : Parameters}
    (hp : OriginalSlice params) {u v : Profile params.N}
    (w : WeakRadialWitness u) (z : WeakRadialWitness v)
    (hu : IsGroundState params u) (hv : IsGroundState params v)
    (theta : UnitSphere params.N) :
    AntitoneOn (comparisonRayHamiltonian params u v w z theta.1) (Ici 0) := by
  have htheta : ‖theta.1‖ = 1 := by
    simpa only [Metric.mem_sphere, dist_zero_right] using theta.2
  apply antitoneOn_of_deriv_nonpos (convex_Ici (0 : ℝ))
    (ground_comparisonRayHamiltonian_continuous hp w z hu hv htheta).continuousOn
  · intro r hr
    have hpos : 0 < r := by simpa only [interior_Ici, mem_Ioi] using hr
    exact (ground_comparisonRayHamiltonian_hasDerivAt_identity hp w z hu hv theta hpos).differentiableAt.differentiableWithinAt
  · intro r hr
    have hpos : 0 < r := by simpa only [interior_Ici, mem_Ioi] using hr
    exact ground_comparisonRayHamiltonian_deriv_nonpos hp w z hu hv theta hpos

theorem ground_comparisonRayHamiltonian_origin_identity {params : Parameters}
    (hp : OriginalSlice params) {u v : Profile params.N}
    (w : WeakRadialWitness u) (z : WeakRadialWitness v)
    (hu : IsGroundState params u) (hv : IsGroundState params v)
    {theta : Space params.N} (htheta : ‖theta‖ = 1) :
    comparisonRayHamiltonian params u v w z theta 0 =
      -(extensionConstant (fractionalOrder params.alpha) / 2) *
        ∫ y : ℝ in Ioi 0, y ^ (1 - params.alpha) *
          (comparisonRayHeightDerivative params.alpha (plasmaDensity (params := params) w)
            (plasmaDensity (params := params) z) (centerMatchingAmplitude params u v)
            (centerMatchingDilation params u v) theta 0 y) ^ 2 := by
  have htrace := plasmaComparisonTrace_origin hp w z hu hv
  have hlocal : plasmaComparisonLocalTerm params u v 0 = 0 := by
    rw [plasmaComparisonLocalTerm, htrace]
    simp
  have hR : ∀ y : ℝ, 0 < y → comparisonRaySpatialDerivative params.alpha
      (plasmaDensity (params := params) w) (plasmaDensity (params := params) z)
      (centerMatchingAmplitude params u v) (centerMatchingDilation params u v) theta 0 y = 0 := by
    intro y hy
    exact ground_centerMatchingComparison_deriv_ray_origin hp w z hu hv theta hy
  have hfinite := ground_comparisonRayEnergy_height_integrable hp w z hu hv htheta 0
  have heq :
      (∫ y : ℝ in Ioi 0, comparisonRayEnergyHeightIntegrand params.alpha
        (plasmaDensity (params := params) w) (plasmaDensity (params := params) z)
        (centerMatchingAmplitude params u v) (centerMatchingDilation params u v) theta 0 y) =
      -(∫ y : ℝ in Ioi 0, y ^ (1 - params.alpha) *
        (comparisonRayHeightDerivative params.alpha (plasmaDensity (params := params) w)
          (plasmaDensity (params := params) z) (centerMatchingAmplitude params u v)
          (centerMatchingDilation params u v) theta 0 y) ^ 2) := by
    calc
      _ = ∫ y : ℝ in Ioi 0, -(y ^ (1 - params.alpha) *
          (comparisonRayHeightDerivative params.alpha (plasmaDensity (params := params) w)
            (plasmaDensity (params := params) z) (centerMatchingAmplitude params u v)
            (centerMatchingDilation params u v) theta 0 y) ^ 2) := by
        apply integral_congr_ae
        filter_upwards [ae_restrict_mem measurableSet_Ioi] with y hy
        simp only [comparisonRayEnergyHeightIntegrand, hR y (mem_Ioi.mp hy), zero_pow (by norm_num : 2 ≠ 0)]
        ring
      _ = _ := integral_neg _
  simp only [comparisonRayHamiltonian, zero_smul, hlocal, add_zero,
    comparisonRayKineticHamiltonian, comparisonRayHeightEnergyIntegral]
  rw [heq]
  ring

theorem ground_comparisonRayHamiltonian_origin_nonpos {params : Parameters}
    (hp : OriginalSlice params) {u v : Profile params.N}
    (w : WeakRadialWitness u) (z : WeakRadialWitness v)
    (hu : IsGroundState params u) (hv : IsGroundState params v)
    {theta : Space params.N} (htheta : ‖theta‖ = 1) :
    comparisonRayHamiltonian params u v w z theta 0 ≤ 0 := by
  rw [ground_comparisonRayHamiltonian_origin_identity hp w z hu hv htheta]
  have hds : 0 < extensionConstant (fractionalOrder params.alpha) :=
    extensionConstant_pos hp.order_pos_lt_one.1 hp.order_pos_lt_one.2
  have hI : 0 ≤ ∫ y : ℝ in Ioi 0, y ^ (1 - params.alpha) *
      (comparisonRayHeightDerivative params.alpha (plasmaDensity (params := params) w)
        (plasmaDensity (params := params) z) (centerMatchingAmplitude params u v)
        (centerMatchingDilation params u v) theta 0 y) ^ 2 := by
    apply integral_nonneg_of_ae
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with y hy
    exact mul_nonneg (Real.rpow_nonneg (mem_Ioi.mp hy).le _) (sq_nonneg _)
  exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (div_nonneg hds.le (by norm_num))) hI

theorem ground_comparisonRayHamiltonian_nonpos {params : Parameters}
    (hp : OriginalSlice params) {u v : Profile params.N}
    (w : WeakRadialWitness u) (z : WeakRadialWitness v)
    (hu : IsGroundState params u) (hv : IsGroundState params v)
    (theta : UnitSphere params.N) {r : ℝ} (hr : 0 ≤ r) :
    comparisonRayHamiltonian params u v w z theta.1 r ≤ 0 := by
  have htheta : ‖theta.1‖ = 1 := by
    simpa only [Metric.mem_sphere, dist_zero_right] using theta.2
  exact le_trans ((ground_comparisonRayHamiltonian_antitoneOn hp w z hu hv theta)
    (show (0 : ℝ) ∈ Ici 0 from mem_Ici.mpr (le_refl (0 : ℝ))) (show r ∈ Ici 0 from hr) hr)
    (ground_comparisonRayHamiltonian_origin_nonpos hp w z hu hv htheta)

end TfcTf000.P2Fractional
end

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
end

noncomputable section
open Set Filter MeasureTheory
open scoped Topology

namespace TfcTf000.P2Fractional

open RadialBoundary TfcTf000.NewtonRepresentation

theorem ground_plasmaComparisonLocalTerm_eq_zero_outside {params : Parameters}
    (hp : OriginalSlice params) {u v : Profile params.N}
    (w : WeakRadialWitness u) (z : WeakRadialWitness v)
    (hu : IsGroundState params u) (hv : IsGroundState params v)
    {theta : Space params.N} (htheta : ‖theta‖ = 1) :
    ∃ L : ℝ, 0 < L ∧ ∀ r : ℝ, L ≤ r →
      plasmaComparisonLocalTerm params u v (r • theta) = 0 := by
  let mu := centerMatchingDilation params u v
  let L := max (max (w.supportRadius / mu) z.supportRadius) 0 + 1
  have hmu : 0 < mu := centerMatchingDilation_pos hp w z hu hv
  have hlambda : 0 < centerMatchingAmplitude params u v :=
    centerMatchingAmplitude_pos hp w z hu hv
  have hLpos : 0 < L := by
    dsimp only [L]
    linarith [le_max_right (max (w.supportRadius / mu) z.supportRadius) (0 : ℝ)]
  refine ⟨L, hLpos, ?_⟩
  intro r hr
  have hrpos : 0 < r := lt_of_lt_of_le hLpos hr
  have hwR : w.supportRadius / mu < r := by
    have hle := le_trans (le_max_left (w.supportRadius / mu) z.supportRadius)
      (le_max_left (max (w.supportRadius / mu) z.supportRadius) (0 : ℝ))
    dsimp only [L] at hr
    linarith
  have hzR : z.supportRadius < r := by
    have hle := le_trans (le_max_right (w.supportRadius / mu) z.supportRadius)
      (le_max_left (max (w.supportRadius / mu) z.supportRadius) (0 : ℝ))
    dsimp only [L] at hr
    linarith
  have hwNorm : w.supportRadius < ‖mu • (r • theta)‖ := by
    rw [smul_smul, norm_smul, Real.norm_of_nonneg (mul_nonneg hmu.le hrpos.le),
      htheta, mul_one]
    simpa only [mul_comm] using (div_lt_iff₀ hmu).mp hwR
  have hzNorm : z.supportRadius < ‖r • theta‖ := by
    simpa only [norm_smul, Real.norm_of_nonneg hrpos.le, htheta, mul_one] using hzR
  have hU := ground_potential_lt_one_outside w hu hp.p_eq_two hwNorm
  have hV := ground_potential_lt_one_outside z hv hp.p_eq_two hzNorm
  have hzero := plasmaDividedDifference_eq_zero_of_nonpos hp.exponent_gt_one
    (mul_nonpos_of_nonneg_of_nonpos hlambda.le (sub_nonpos.mpr hU.le))
    (sub_nonpos.mpr hV.le)
  unfold plasmaComparisonLocalTerm plasmaComparisonCoefficient
  change plasmaDividedDifference (plasmaExponent params.q)
    (centerMatchingAmplitude params u v * (potential params u (mu • (r • theta)) - 1))
    (potential params v (r • theta) - 1) * (plasmaComparisonTrace params u v (r • theta)) ^ 2 / 2 = 0
  rw [hzero, zero_mul, zero_div]

theorem ground_plasmaComparisonLocalTerm_at_norm_integrable {params : Parameters}
    (hp : OriginalSlice params) {u v : Profile params.N}
    (w : WeakRadialWitness u) (z : WeakRadialWitness v)
    (hu : IsGroundState params u) (hv : IsGroundState params v)
    {theta : Space params.N} (htheta : ‖theta‖ = 1) :
    Integrable (fun x : Space params.N =>
      plasmaComparisonLocalTerm params u v (‖x‖ • theta)) (lebesgue params.N) := by
  letI : IsFiniteMeasureOnCompacts (lebesgue params.N) := by unfold lebesgue; infer_instance
  let Lfun : Space params.N → ℝ := fun x => plasmaComparisonLocalTerm params u v (‖x‖ • theta)
  have hc : Continuous Lfun :=
    (ground_plasmaComparisonLocalTerm_contDiff_one hp w z hu hv).continuous.comp
      (continuous_norm.smul continuous_const)
  obtain ⟨L, hL, hout⟩ := ground_plasmaComparisonLocalTerm_eq_zero_outside hp w z hu hv htheta
  have hsupport : HasCompactSupport Lfun := by
    apply HasCompactSupport.intro (K := Metric.closedBall (0 : Space params.N) L)
      (isCompact_closedBall (0 : Space params.N) L)
    intro x hx
    have hxL : L < ‖x‖ := by
      simpa only [Metric.mem_closedBall, dist_zero_right, not_le] using hx
    exact hout ‖x‖ hxL.le
  exact hc.integrable_of_hasCompactSupport hsupport

theorem ground_comparisonRayKineticHamiltonian_norm_le_total_energy {params : Parameters}
    (hp : OriginalSlice params) {u v : Profile params.N}
    (w : WeakRadialWitness u) (z : WeakRadialWitness v)
    (hu : IsGroundState params u) (hv : IsGroundState params v)
    {theta : Space params.N} (htheta : ‖theta‖ = 1) (r : ℝ) :
    ‖comparisonRayKineticHamiltonian params.alpha (plasmaDensity (params := params) w)
      (plasmaDensity (params := params) z) (centerMatchingAmplitude params u v)
      (centerMatchingDilation params u v) theta r‖ ≤
      (extensionConstant (fractionalOrder params.alpha) / 2) *
        ∫ y : ℝ in Ioi 0, comparisonRayTotalEnergyHeightIntegrand params.alpha
          (plasmaDensity (params := params) w) (plasmaDensity (params := params) z)
          (centerMatchingAmplitude params u v) (centerMatchingDilation params u v) theta r y := by
  let E : ℝ → ℝ := comparisonRayEnergyHeightIntegrand params.alpha
    (plasmaDensity (params := params) w) (plasmaDensity (params := params) z)
    (centerMatchingAmplitude params u v) (centerMatchingDilation params u v) theta r
  let T : ℝ → ℝ := comparisonRayTotalEnergyHeightIntegrand params.alpha
    (plasmaDensity (params := params) w) (plasmaDensity (params := params) z)
    (centerMatchingAmplitude params u v) (centerMatchingDilation params u v) theta r
  have hE : IntegrableOn E (Ioi 0) :=
    (ground_comparisonRayEnergy_height_integrable hp w z hu hv htheta r).2.2
  have hT : IntegrableOn T (Ioi 0) :=
    ground_comparisonRayTotalEnergy_height_integrable hp w z hu hv htheta r
  have hbound : ∀ y : ℝ, 0 < y → ‖E y‖ ≤ T y := by
    intro y hy
    let R := comparisonRaySpatialDerivative params.alpha (plasmaDensity (params := params) w)
      (plasmaDensity (params := params) z) (centerMatchingAmplitude params u v)
      (centerMatchingDilation params u v) theta r y
    let Y := comparisonRayHeightDerivative params.alpha (plasmaDensity (params := params) w)
      (plasmaDensity (params := params) z) (centerMatchingAmplitude params u v)
      (centerMatchingDilation params u v) theta r y
    have hdiff : ‖R ^ 2 - Y ^ 2‖ ≤ R ^ 2 + Y ^ 2 := by
      calc
        _ ≤ ‖R ^ 2‖ + ‖Y ^ 2‖ := norm_sub_le _ _
        _ = _ := by rw [Real.norm_of_nonneg (sq_nonneg R), Real.norm_of_nonneg (sq_nonneg Y)]
    change ‖y ^ (1 - params.alpha) * (R ^ 2 - Y ^ 2)‖ ≤
      y ^ (1 - params.alpha) * (R ^ 2 + Y ^ 2)
    rw [norm_mul, Real.norm_of_nonneg (Real.rpow_nonneg hy.le _)]
    exact mul_le_mul_of_nonneg_left hdiff (Real.rpow_nonneg hy.le _)
  have hI : ‖∫ y : ℝ in Ioi 0, E y‖ ≤ ∫ y : ℝ in Ioi 0, T y := by
    calc
      _ ≤ ∫ y : ℝ in Ioi 0, ‖E y‖ := norm_integral_le_integral_norm E
      _ ≤ _ := integral_mono_ae hE.norm hT (by
        filter_upwards [ae_restrict_mem measurableSet_Ioi] with y hy
        exact hbound y (mem_Ioi.mp hy))
  have hc : 0 ≤ extensionConstant (fractionalOrder params.alpha) / 2 :=
    div_nonneg (extensionConstant_pos hp.order_pos_lt_one.1 hp.order_pos_lt_one.2).le (by norm_num)
  unfold comparisonRayKineticHamiltonian comparisonRayHeightEnergyIntegral
  rw [norm_mul, Real.norm_of_nonneg hc]
  exact mul_le_mul_of_nonneg_left hI hc

theorem ground_comparisonRayHamiltonian_at_norm_integrable {params : Parameters}
    (hp : OriginalSlice params) {u v : Profile params.N}
    (w : WeakRadialWitness u) (z : WeakRadialWitness v)
    (hu : IsGroundState params u) (hv : IsGroundState params v)
    {theta : Space params.N} (htheta : ‖theta‖ = 1) :
    Integrable (fun x : Space params.N => comparisonRayHamiltonian params u v w z theta ‖x‖)
      (lebesgue params.N) := by
  let F : Space params.N × ℝ → ℝ := weightedComparisonGradientEnergy params.alpha
    (plasmaDensity (params := params) w) (plasmaDensity (params := params) z)
    (centerMatchingAmplitude params u v) (centerMatchingDilation params u v)
  let G : Space params.N → ℝ := fun x => ∫ y : ℝ in Ioi 0, F (x, y)
  let L : Space params.N → ℝ := fun x => plasmaComparisonLocalTerm params u v (‖x‖ • theta)
  let c := extensionConstant (fractionalOrder params.alpha) / 2
  letI : SFinite (lebesgue params.N) := by unfold lebesgue; infer_instance
  have hF : Integrable F ((lebesgue params.N).prod (volume.restrict (Ioi (0 : ℝ)))) :=
    ground_centerMatchingComparison_gradientEnergy_integrable hp w z hu hv
  have hG : Integrable G (lebesgue params.N) := hF.integral_prod_left
  have hL : Integrable L (lebesgue params.N) :=
    ground_plasmaComparisonLocalTerm_at_norm_integrable hp w z hu hv htheta
  have hmajorant : Integrable (fun x => c * G x + ‖L x‖) (lebesgue params.N) := by
    convert (hG.const_mul c).add hL.norm using 1 <;> rfl
  have hc : 0 ≤ c :=
    div_nonneg (extensionConstant_pos hp.order_pos_lt_one.1 hp.order_pos_lt_one.2).le (by norm_num)
  have hcont : Continuous (fun x : Space params.N =>
      comparisonRayHamiltonian params u v w z theta ‖x‖) :=
    (ground_comparisonRayHamiltonian_continuous hp w z hu hv htheta).comp continuous_norm
  apply hmajorant.mono' hcont.aestronglyMeasurable
  filter_upwards [hF.prod_right_ae] with x hx
  have hT := ground_comparisonRayTotalEnergy_height_integrable hp w z hu hv htheta ‖x‖
  have hTG : (∫ y : ℝ in Ioi 0, comparisonRayTotalEnergyHeightIntegrand params.alpha
      (plasmaDensity (params := params) w) (plasmaDensity (params := params) z)
      (centerMatchingAmplitude params u v) (centerMatchingDilation params u v) theta ‖x‖ y) ≤ G x := by
    apply integral_mono_ae hT hx
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with y hy
    exact ground_comparisonRayTotalEnergy_at_norm_le_physical hp w z hu hv htheta x (mem_Ioi.mp hy)
  have hK := ground_comparisonRayKineticHamiltonian_norm_le_total_energy hp w z hu hv htheta ‖x‖
  unfold comparisonRayHamiltonian
  calc
    _ ≤ ‖comparisonRayKineticHamiltonian params.alpha (plasmaDensity (params := params) w)
      (plasmaDensity (params := params) z) (centerMatchingAmplitude params u v)
      (centerMatchingDilation params u v) theta ‖x‖‖ + ‖L x‖ := norm_add_le _ _
    _ ≤ c * (∫ y : ℝ in Ioi 0, comparisonRayTotalEnergyHeightIntegrand params.alpha
      (plasmaDensity (params := params) w) (plasmaDensity (params := params) z)
      (centerMatchingAmplitude params u v) (centerMatchingDilation params u v) theta ‖x‖ y) + ‖L x‖ :=
        (add_le_add hK (le_refl _))
    _ ≤ _ := add_le_add (mul_le_mul_of_nonneg_left hTG hc) (le_refl _)

theorem ground_comparisonRayHamiltonian_radial_weight_integrable {params : Parameters}
    (hp : OriginalSlice params) {u v : Profile params.N}
    (w : WeakRadialWitness u) (z : WeakRadialWitness v)
    (hu : IsGroundState params u) (hv : IsGroundState params v)
    {theta : Space params.N} (htheta : ‖theta‖ = 1) :
    IntegrableOn (fun r : ℝ => r ^ (params.N - 1) *
      comparisonRayHamiltonian params u v w z theta r) (Ioi 0) volume := by
  letI : (lebesgue params.N).IsAddHaarMeasure := by unfold lebesgue; infer_instance
  letI : Nonempty (Fin params.N) :=
    ⟨⟨0, Nat.lt_of_lt_of_le Nat.zero_lt_one hp.1⟩⟩
  have hwhole := ground_comparisonRayHamiltonian_at_norm_integrable hp w z hu hv htheta
  have hradial := (integrable_fun_norm_addHaar (lebesgue params.N)).1 hwhole
  simpa [Space, smul_eq_mul] using hradial

theorem ground_comparisonRayHamiltonian_tail_integrable {params : Parameters}
    (hp : OriginalSlice params) {u v : Profile params.N}
    (w : WeakRadialWitness u) (z : WeakRadialWitness v)
    (hu : IsGroundState params u) (hv : IsGroundState params v)
    {theta : Space params.N} (htheta : ‖theta‖ = 1) :
    IntegrableOn (comparisonRayHamiltonian params u v w z theta) (Ioi 1) volume := by
  have hw := (ground_comparisonRayHamiltonian_radial_weight_integrable hp w z hu hv htheta).mono_set
    (Ioi_subset_Ioi (by norm_num : (0 : ℝ) ≤ 1))
  have hc := ground_comparisonRayHamiltonian_continuous hp w z hu hv htheta
  apply MeasureTheory.Integrable.mono hw hc.aestronglyMeasurable
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr
  have hpow : 1 ≤ r ^ (params.N - 1) := one_le_pow₀ (mem_Ioi.mp hr).le
  have hpos : 0 ≤ r ^ (params.N - 1) := le_trans zero_le_one hpow
  rw [norm_mul, Real.norm_of_nonneg hpos]
  calc
    _ = 1 * ‖comparisonRayHamiltonian params u v w z theta r‖ := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right hpow (norm_nonneg _)

end TfcTf000.P2Fractional
end

noncomputable section
open Set Filter MeasureTheory
open scoped Topology ENNReal

namespace TfcTf000.P2Fractional

open RadialBoundary TfcTf000.NewtonRepresentation

theorem ground_comparisonRayHamiltonian_eq_zero {params : Parameters}
    (hp : OriginalSlice params) {u v : Profile params.N}
    (w : WeakRadialWitness u) (z : WeakRadialWitness v)
    (hu : IsGroundState params u) (hv : IsGroundState params v)
    (theta : UnitSphere params.N) {r : ℝ} (hr : 0 ≤ r) :
    comparisonRayHamiltonian params u v w z theta.1 r = 0 := by
  have htheta : ‖theta.1‖ = 1 := by
    simpa only [Metric.mem_sphere, dist_zero_right] using theta.2
  have hnonpos := ground_comparisonRayHamiltonian_nonpos hp w z hu hv theta hr
  apply le_antisymm hnonpos
  by_contra hn
  have hnegative : comparisonRayHamiltonian params u v w z theta.1 r < 0 := lt_of_not_ge hn
  let R : ℝ := max 1 r
  let c : ℝ := -comparisonRayHamiltonian params u v w z theta.1 r
  have hc : 0 < c := neg_pos.mpr hnegative
  have htail : IntegrableOn (comparisonRayHamiltonian params u v w z theta.1) (Ioi R) volume :=
    (ground_comparisonRayHamiltonian_tail_integrable hp w z hu hv htheta).mono_set
      (Ioi_subset_Ioi (le_max_left 1 r))
  have hconstant : IntegrableOn (fun _ : ℝ => c) (Ioi R) volume := by
    apply htail.norm.mono' aestronglyMeasurable_const
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    have hrt : r ≤ t := le_trans (le_max_right 1 r) (mem_Ioi.mp ht).le
    have htpos : 0 ≤ t := le_trans (by norm_num : (0 : ℝ) ≤ 1)
      (le_trans (le_max_left 1 r) (mem_Ioi.mp ht).le)
    have htPhi := (ground_comparisonRayHamiltonian_antitoneOn hp w z hu hv theta)
      (mem_Ici.mpr hr) (mem_Ici.mpr htpos) hrt
    have htNonpos := ground_comparisonRayHamiltonian_nonpos hp w z hu hv theta htpos
    rw [Real.norm_of_nonneg hc.le, Real.norm_eq_abs, abs_of_nonpos htNonpos]
    dsimp only [c]
    linarith
  rcases (integrableOn_const_iff (C := c) (μ := volume) (s := Ioi R)).1 hconstant with hc0 | hfinite
  · have hz : c = 0 := by simpa only [enorm_eq_zero] using hc0
    exact hc.ne' hz
  · rw [Real.volume_Ioi] at hfinite
    exact (lt_irrefl (⊤ : ℝ≥0∞)) hfinite

theorem ground_plasmaComparisonCancellation_eq_zero {params : Parameters}
    (hp : OriginalSlice params) {u v : Profile params.N}
    (w : WeakRadialWitness u) (z : WeakRadialWitness v)
    (hu : IsGroundState params u) (hv : IsGroundState params v)
    (theta : UnitSphere params.N) {r : ℝ} (hr : 0 < r) :
    plasmaComparisonCancellation params u v theta.1 r = 0 := by
  have heq : comparisonRayHamiltonian params u v w z theta.1 =ᶠ[𝓝 r] (fun _ : ℝ => 0) := by
    filter_upwards [Ioi_mem_nhds hr] with t ht
    exact ground_comparisonRayHamiltonian_eq_zero hp w z hu hv theta (mem_Ioi.mp ht).le
  have hd : deriv (comparisonRayHamiltonian params u v w z theta.1) r = 0 := by
    simpa only [deriv_const] using heq.deriv_eq
  have hid := ground_comparisonRayHamiltonian_deriv_identity hp w z hu hv theta hr
  have htheta : ‖theta.1‖ = 1 := by
    simpa only [Metric.mem_sphere, dist_zero_right] using theta.2
  have hGamma := ground_plasmaComparisonCancellation_nonpos hp w z hu hv htheta hr
  have hds : 0 < extensionConstant (fractionalOrder params.alpha) :=
    extensionConstant_pos hp.order_pos_lt_one.1 hp.order_pos_lt_one.2
  have hN : 0 ≤ (params.N : ℝ) - 1 := by
    have hNreal : (1 : ℝ) ≤ (params.N : ℝ) := by exact_mod_cast hp.1
    linarith
  have hI : 0 ≤ ∫ y : ℝ in Ioi 0, y ^ (1 - params.alpha) *
      (comparisonRaySpatialDerivative params.alpha (plasmaDensity (params := params) w)
        (plasmaDensity (params := params) z) (centerMatchingAmplitude params u v)
        (centerMatchingDilation params u v) theta.1 r y) ^ 2 := by
    apply integral_nonneg_of_ae
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with y hy
    exact mul_nonneg (Real.rpow_nonneg (mem_Ioi.mp hy).le _) (sq_nonneg _)
  have hgeometry : -extensionConstant (fractionalOrder params.alpha) * ((params.N : ℝ) - 1) / r *
      (∫ y : ℝ in Ioi 0, y ^ (1 - params.alpha) *
        (comparisonRaySpatialDerivative params.alpha (plasmaDensity (params := params) w)
          (plasmaDensity (params := params) z) (centerMatchingAmplitude params u v)
          (centerMatchingDilation params u v) theta.1 r y) ^ 2) ≤ 0 :=
    mul_nonpos_of_nonpos_of_nonneg
      (div_nonpos_of_nonpos_of_nonneg
        (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hds.le) hN) hr.le) hI
  rw [hd] at hid
  linarith

end TfcTf000.P2Fractional
end

noncomputable section
open Set Filter MeasureTheory
open scoped Topology

namespace TfcTf000.P2Fractional

open RadialBoundary TfcTf000.NewtonRepresentation

theorem ground_plasmaComparisonTrace_eq_zero_of_active {params : Parameters}
    (hp : OriginalSlice params) {u v : Profile params.N}
    (w : WeakRadialWitness u) (z : WeakRadialWitness v)
    (hu : IsGroundState params u) (hv : IsGroundState params v)
    (theta : UnitSphere params.N) {r : ℝ} (hr : 0 < r)
    (hactive : 0 < centerMatchingAmplitude params u v *
        (potential params u (centerMatchingDilation params u v • (r • theta.1)) - 1) ∨
      0 < potential params v (r • theta.1) - 1) :
    plasmaComparisonTrace params u v (r • theta.1) = 0 := by
  by_contra hwr
  have htheta : ‖theta.1‖ = 1 := by
    simpa only [Metric.mem_sphere, dist_zero_right] using theta.2
  have hc : Continuous (fun t : ℝ => plasmaComparisonTrace params u v (t • theta.1)) :=
    (ground_plasmaComparisonTrace_contDiff_one hp w z hu hv).continuous.comp
      (continuous_id.smul continuous_const)
  have hnear : {t : ℝ | 0 < t ∧ plasmaComparisonTrace params u v (t • theta.1) ≠ 0} ∈ 𝓝 r := by
    filter_upwards [Ioi_mem_nhds hr, hc.continuousAt.eventually_ne hwr] with t ht hnt
    exact ⟨mem_Ioi.mp ht, hnt⟩
  obtain ⟨a, b, hrab, hsub⟩ := mem_nhds_iff_exists_Ioo_subset.mp hnear
  let A : ℝ → ℝ := fun t => plasmaComparisonCoefficient params u v (t • theta.1)
  have hA : ∀ t ∈ Ioo a b, HasDerivAt A 0 t := by
    intro t ht
    have htpos : 0 < t := (hsub ht).1
    have hnt : plasmaComparisonTrace params u v (t • theta.1) ≠ 0 := (hsub ht).2
    have hd := ground_plasmaComparisonCoefficient_hasDerivAt_of_trace_ne_zero
      hp w z hu hv theta.1 t hnt
    rw [ground_plasmaComparisonCancellation_eq_zero hp w z hu hv theta htpos, zero_div] at hd
    exact hd
  have hdiff : DifferentiableOn ℝ A (Ioo a b) :=
    fun t ht => (hA t ht).differentiableAt.differentiableWithinAt
  have hzero : (Ioo a b).EqOn (deriv A) 0 := fun t ht => (hA t ht).deriv
  obtain ⟨c, hconst⟩ := isOpen_Ioo.exists_is_const_of_deriv_eq_zero
    (convex_Ioo (𝕜 := ℝ) a b).isPreconnected hdiff hzero
  let a1 : ℝ := (a + r) / 2
  have ha1 : a1 ∈ Ioo a b := by
    constructor <;> dsimp only [a1] <;> linarith [hrab.1, hrab.2]
  have ha1pos : 0 < a1 := (hsub ha1).1
  have ha1r : a1 < r := by dsimp only [a1]; linarith [hrab.1]
  have hstrict := ground_plasmaComparisonCoefficient_lt_of_active hp w z hu hv htheta
    ha1pos.le hr.le ha1r hactive
  have hequal : plasmaComparisonCoefficient params u v (r • theta.1) =
      plasmaComparisonCoefficient params u v (a1 • theta.1) :=
    (hconst r hrab).trans (hconst a1 ha1).symm
  exact (ne_of_lt hstrict) hequal

theorem ground_plasmaComparisonSource_eq_zero_on_unit_ray {params : Parameters}
    (hp : OriginalSlice params) {u v : Profile params.N}
    (w : WeakRadialWitness u) (z : WeakRadialWitness v)
    (hu : IsGroundState params u) (hv : IsGroundState params v)
    (theta : UnitSphere params.N) {r : ℝ} (hr : 0 < r) :
    plasmaComparisonSource params u v (r • theta.1) = 0 := by
  by_cases hactive : 0 < centerMatchingAmplitude params u v *
        (potential params u (centerMatchingDilation params u v • (r • theta.1)) - 1) ∨
      0 < potential params v (r • theta.1) - 1
  · have htrace := ground_plasmaComparisonTrace_eq_zero_of_active hp w z hu hv theta hr hactive
    have hfactor := plasmaComparisonCoefficient_mul_trace hp u v (r • theta.1)
    rw [htrace, mul_zero] at hfactor
    exact hfactor.symm
  · have hA : centerMatchingAmplitude params u v *
        (potential params u (centerMatchingDilation params u v • (r • theta.1)) - 1) ≤ 0 :=
      le_of_not_gt (fun h => hactive (Or.inl h))
    have hB : potential params v (r • theta.1) - 1 ≤ 0 :=
      le_of_not_gt (fun h => hactive (Or.inr h))
    have hk : plasmaExponent params.q ≠ 0 := by linarith [hp.exponent_gt_one]
    simp only [plasmaComparisonSource, max_eq_right hA, max_eq_right hB,
      Real.zero_rpow hk, sub_self]

theorem ground_plasmaComparisonSource_eq_zero {params : Parameters}
    (hp : OriginalSlice params) {u v : Profile params.N}
    (w : WeakRadialWitness u) (z : WeakRadialWitness v)
    (hu : IsGroundState params u) (hv : IsGroundState params v) (x : Space params.N) :
    plasmaComparisonSource params u v x = 0 := by
  by_cases hx : x = 0
  · subst x
    have hfactor := plasmaComparisonCoefficient_mul_trace hp u v (0 : Space params.N)
    rw [plasmaComparisonTrace_origin hp w z hu hv, mul_zero] at hfactor
    exact hfactor.symm
  · have hxpos : 0 < ‖x‖ := norm_pos_iff.mpr hx
    let eta : Space params.N := ‖x‖⁻¹ • x
    have heta : ‖eta‖ = 1 := by
      dsimp only [eta]
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg x))]
      exact inv_mul_cancel₀ hxpos.ne'
    let theta : UnitSphere params.N := ⟨eta, by
      simpa only [Metric.mem_sphere, dist_zero_right] using heta⟩
    have hpoint : ‖x‖ • theta.1 = x := by
      change ‖x‖ • (‖x‖⁻¹ • x) = x
      rw [smul_smul, mul_inv_cancel₀ hxpos.ne', one_smul]
    have hz := ground_plasmaComparisonSource_eq_zero_on_unit_ray hp w z hu hv theta hxpos
    simpa only [hpoint] using hz

end TfcTf000.P2Fractional
end

noncomputable section
open Set Filter MeasureTheory
open scoped Topology

namespace TfcTf000.P2Fractional

open RadialBoundary TfcTf000.NewtonRepresentation

private theorem rpow_sub_nat_mul_pow {t : ℝ} (ht : 0 < t) (alpha : ℝ) (N : ℕ) :
    t ^ (alpha - (N : ℝ)) * t ^ N = t ^ alpha := by
  rw [← Real.rpow_natCast, ← Real.rpow_add ht]
  congr 1
  ring

theorem normalizedRiesz_density_row_scaled_integrable {N : ℕ} (alpha : ℝ) (rho : Profile N)
    {mu : ℝ} (hmu : 0 < mu) (x : Space N)
    (hrow : Integrable (fun y : Space N => rieszKernel N alpha (mu • x - y) * rho y) (lebesgue N)) :
    Integrable (fun y : Space N => rieszKernel N alpha (x - y) * rho (mu • y)) (lebesgue N) := by
  letI : (lebesgue N).IsAddHaarMeasure := by unfold lebesgue; infer_instance
  let B : Space N → ℝ := fun y => rieszKernel N alpha (x - y) * rho (mu • y)
  have hscaled : Integrable (fun y : Space N =>
      rieszKernel N alpha (mu • x - mu • y) * rho (mu • y)) (lebesgue N) := hrow.comp_smul hmu.ne'
  have hprod : Integrable (fun y : Space N => mu ^ (alpha - (N : ℝ)) * B y) (lebesgue N) := by
    apply hscaled.congr
    filter_upwards [] with y
    change rieszKernel N alpha (mu • x - mu • y) * rho (mu • y) =
      mu ^ (alpha - (N : ℝ)) * (rieszKernel N alpha (x - y) * rho (mu • y))
    rw [← smul_sub, rieszKernel_smul alpha hmu]
    ring
  exact (integrable_const_mul_iff
    (isUnit_iff_ne_zero.mpr (Real.rpow_pos_of_pos hmu (alpha - (N : ℝ))).ne') B).mp hprod

theorem normalizedRiesz_density_convolution_dilate_smul {N : ℕ} (alpha : ℝ) (rho : Profile N)
    {mu : ℝ} (hmu : 0 < mu) (x : Space N) :
    (∫ y : Space N, rieszKernel N alpha (mu • x - y) * rho y ∂lebesgue N) =
      mu ^ alpha * ∫ y : Space N, rieszKernel N alpha (x - y) * rho (mu • y) ∂lebesgue N := by
  have hscale (y : Space N) : mu • x - y = mu • (x - mu⁻¹ • y) := by
    rw [smul_sub, smul_smul, mul_inv_cancel₀ hmu.ne', one_smul]
  calc
    _ = ∫ y : Space N, mu ^ (alpha - (N : ℝ)) *
      (rieszKernel N alpha (x - mu⁻¹ • y) * rho y) ∂lebesgue N := by
        apply integral_congr_ae
        filter_upwards [] with y
        rw [hscale, rieszKernel_smul alpha hmu]
        ring
    _ = mu ^ (alpha - (N : ℝ)) * ∫ y : Space N,
      (fun t : Space N => rieszKernel N alpha (x - t) * rho (mu • t)) (mu⁻¹ • y) ∂lebesgue N := by
        rw [integral_const_mul]
        congr 1
        apply integral_congr_ae
        filter_upwards [] with y
        simp only [smul_smul, mul_inv_cancel₀ hmu.ne', one_smul]
    _ = mu ^ (alpha - (N : ℝ)) * (mu ^ N *
      ∫ y : Space N, rieszKernel N alpha (x - y) * rho (mu • y) ∂lebesgue N) := by
        congr 1
        simpa [lebesgue, smul_eq_mul] using
          (MeasureTheory.Measure.integral_comp_inv_smul_of_nonneg (volume : Measure (Space N))
            (fun t : Space N => rieszKernel N alpha (x - t) * rho (mu • t)) hmu.le)
    _ = _ := by rw [← mul_assoc, rpow_sub_nat_mul_pow hmu]

theorem ground_centerMatching_scaled_plasmaDensity_row_integrable {params : Parameters}
    (hp : OriginalSlice params) {u v : Profile params.N}
    (w : WeakRadialWitness u) (z : WeakRadialWitness v)
    (hu : IsGroundState params u) (hv : IsGroundState params v) (x : Space params.N) :
    Integrable (fun y : Space params.N => rieszKernel params.N params.alpha (x - y) *
      plasmaDensity (params := params) w (centerMatchingDilation params u v • y)) (lebesgue params.N) := by
  exact normalizedRiesz_density_row_scaled_integrable params.alpha (plasmaDensity (params := params) w)
    (centerMatchingDilation_pos hp w z hu hv) x
    (ground_potential_row_plasmaDensity w hu hp.p_eq_two (centerMatchingDilation params u v • x))

theorem ground_centerMatching_scaled_potentials_eq {params : Parameters}
    (hp : OriginalSlice params) {u v : Profile params.N}
    (w : WeakRadialWitness u) (z : WeakRadialWitness v)
    (hu : IsGroundState params u) (hv : IsGroundState params v) (x : Space params.N) :
    centerMatchingAmplitude params u v *
      potential params u (centerMatchingDilation params u v • x) = potential params v x := by
  let lambda := centerMatchingAmplitude params u v
  let mu := centerMatchingDilation params u v
  let I : ℝ := ∫ y : Space params.N, rieszKernel params.N params.alpha (x - y) *
    plasmaDensity (params := params) w (mu • y) ∂lebesgue params.N
  have hmu : 0 < mu := centerMatchingDilation_pos hp w z hu hv
  have hfinite : Integrable (fun y : Space params.N => rieszKernel params.N params.alpha (x - y) *
      plasmaDensity (params := params) w (mu • y)) (lebesgue params.N) :=
    ground_centerMatching_scaled_plasmaDensity_row_integrable hp w z hu hv x
  have hU : potential params u (mu • x) = mu ^ params.alpha * I := by
    rw [ground_potential_eq_plasmaDensity_convolution w hu hp.p_eq_two (mu • x)]
    exact normalizedRiesz_density_convolution_dilate_smul params.alpha
      (plasmaDensity (params := params) w) hmu x
  have hsource : ∀ y : Space params.N,
      (lambda * mu ^ params.alpha) * plasmaDensity (params := params) w (mu • y) =
        plasmaDensity (params := params) z y := by
    intro y
    have h := centerMatching_scaled_density_eq_source hp w z hu hv y
    rw [ground_plasmaComparisonSource_eq_zero hp w z hu hv y] at h
    exact sub_eq_zero.mp h
  calc
    lambda * potential params u (mu • x) = (lambda * mu ^ params.alpha) * I := by rw [hU]; ring
    _ = ∫ y : Space params.N, (lambda * mu ^ params.alpha) *
      (rieszKernel params.N params.alpha (x - y) * plasmaDensity (params := params) w (mu • y))
      ∂lebesgue params.N := (integral_const_mul _ _).symm
    _ = ∫ y : Space params.N, rieszKernel params.N params.alpha (x - y) *
      ((lambda * mu ^ params.alpha) * plasmaDensity (params := params) w (mu • y)) ∂lebesgue params.N := by
        apply integral_congr_ae
        filter_upwards [] with y
        ring
    _ = ∫ y : Space params.N, rieszKernel params.N params.alpha (x - y) *
      plasmaDensity (params := params) z y ∂lebesgue params.N := by
        apply integral_congr_ae
        filter_upwards [] with y
        rw [hsource]
    _ = potential params v x := (ground_potential_eq_plasmaDensity_convolution z hv hp.p_eq_two x).symm

end TfcTf000.P2Fractional
end

noncomputable section
open Set Filter MeasureTheory
open scoped Topology

namespace TfcTf000.P2Fractional

open RadialBoundary OriginalSymmetry

theorem ground_centerMatchingAmplitude_eq_one {params : Parameters}
    (hp : OriginalSlice params) {u v : Profile params.N}
    (w : WeakRadialWitness u) (z : WeakRadialWitness v)
    (hu : IsGroundState params u) (hv : IsGroundState params v) :
    centerMatchingAmplitude params u v = 1 := by
  have hpot := ground_centerMatching_scaled_potentials_eq hp w z hu hv (0 : Space params.N)
  simp only [smul_zero] at hpot
  have hmatch := plasmaComparisonTrace_origin hp w z hu hv
  simp only [plasmaComparisonTrace, smul_zero] at hmatch
  nlinarith

theorem ground_centerMatchingDilation_eq_one {params : Parameters}
    (hp : OriginalSlice params) {u v : Profile params.N}
    (w : WeakRadialWitness u) (z : WeakRadialWitness v)
    (hu : IsGroundState params u) (hv : IsGroundState params v) :
    centerMatchingDilation params u v = 1 := by
  unfold centerMatchingDilation
  rw [ground_centerMatchingAmplitude_eq_one hp w z hu hv, Real.one_rpow]

theorem original_centered_fractional_p2_potentials_eq {params : Parameters}
    (hp : OriginalSlice params) {u v : Profile params.N}
    (w : WeakRadialWitness u) (z : WeakRadialWitness v)
    (hu : IsGroundState params u) (hv : IsGroundState params v) (x : Space params.N) :
    potential params u x = potential params v x := by
  have h := ground_centerMatching_scaled_potentials_eq hp w z hu hv x
  rw [ground_centerMatchingAmplitude_eq_one hp w z hu hv,
    ground_centerMatchingDilation_eq_one hp w z hu hv, one_smul, one_mul] at h
  exact h

theorem original_centered_fractional_p2_ground_ae_eq {params : Parameters}
    (hp : OriginalSlice params) {u v : Profile params.N}
    (w : WeakRadialWitness u) (z : WeakRadialWitness v)
    (hu : IsGroundState params u) (hv : IsGroundState params v) :
    u =ᵐ[lebesgue params.N] v := by
  filter_upwards [ground_ae_global_inverse w hu hp.p_eq_two,
    ground_ae_global_inverse z hv hp.p_eq_two] with x hx hy
  rw [hx, hy, original_centered_fractional_p2_potentials_eq hp w z hu hv x]

theorem original_fractional_p2_groundStateUniqueness {params : Parameters}
    (hp : OriginalSlice params) : GroundStateUniqueness params := by
  intro u v hu hv
  obtain ⟨u0, hu0, htu, hwu⟩ := original_ground_has_translated_weakRadialWitness hu
  obtain ⟨v0, hv0, htv, hwv⟩ := original_ground_has_translated_weakRadialWitness hv
  obtain ⟨wu⟩ := hwu
  obtain ⟨wv⟩ := hwv
  have heq := original_centered_fractional_p2_ground_ae_eq hp wu wv hu0 hv0
  have hcenter : TranslationEquivalent u0 v0 := by
    refine ⟨0, ?_⟩
    simpa only [translate_zero] using heq
  exact htu.trans (hcenter.trans htv.symm)

end TfcTf000.P2Fractional
end
