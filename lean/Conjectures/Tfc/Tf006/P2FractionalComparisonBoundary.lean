import Conjectures.Tfc.Tf006.P2FractionalRadialPDE
import Conjectures.Tfc.Tf006.P2FractionalConormalFlux
import Conjectures.Tfc.Tf006.P2FractionalRieszTrace
import Mathlib.Tactic

-- Ported from the official TFC Apache-2.0 4.32.1 reference archive
-- (commit 243c7a8980cd5688cb28803d8a461ec88d290945) to the 4.36.0 toolchain.

/-!
# Actual center-matched boundary trace and normalized source flux

F044 / TF006, original consumer Sections5-6 and CGHMV Section3.
The literal comparison retains its constant tail. Positive dilation transports
the genuine every-point trace and genuine normalized conormal flux. The actual
center-matching real powers pay lambda*mu^alpha=lambda^kappa, so the limit
is the original nonlinear divided-difference source, not an assumed flux.
-/

noncomputable section
open MeasureTheory Set Filter
open scoped Topology

namespace TfcTf000.P2Fractional

open RadialBoundary

def plasmaComparisonTrace (params : Parameters) (u v : Profile params.N)
    (x : Space params.N) : ℝ :=
  centerMatchingAmplitude params u v *
    (potential params u (centerMatchingDilation params u v • x) - 1) -
      (potential params v x - 1)

def plasmaComparisonSource (params : Parameters) (u v : Profile params.N)
    (x : Space params.N) : ℝ :=
  max (centerMatchingAmplitude params u v *
      (potential params u (centerMatchingDilation params u v • x) - 1)) 0 ^ plasmaExponent params.q -
    max (potential params v x - 1) 0 ^ plasmaExponent params.q

private theorem positive_dilation_tendsto_zero_right {mu : ℝ} (hmu : 0 < mu) :
    Tendsto (fun y : ℝ => mu * y) (𝓝[>] 0) (𝓝[>] 0) := by
  apply tendsto_nhdsWithin_iff.mpr
  constructor
  · have h : Tendsto (fun y : ℝ => mu * y) (𝓝[>] 0) (𝓝 (mu * 0)) :=
      (continuous_const.mul continuous_id).continuousAt.tendsto.mono_left nhdsWithin_le_nhds
    simpa only [mul_zero] using h
  · filter_upwards [self_mem_nhdsWithin] with y hy
    exact mul_pos hmu (mem_Ioi.mp hy)

/-- Both exponents are arbitrary real exponents, with a genuinely positive base. -/
theorem centerMatchingDilation_rpow_alpha {params : Parameters}
    (hp : OriginalSlice params) {u v : Profile params.N}
    (w : WeakRadialWitness u) (z : WeakRadialWitness v)
    (hu : IsGroundState params u) (hv : IsGroundState params v) :
    centerMatchingDilation params u v ^ params.alpha =
      centerMatchingAmplitude params u v ^ (plasmaExponent params.q - 1) := by
  have hl := centerMatchingAmplitude_pos hp w z hu hv
  unfold centerMatchingDilation
  rw [← Real.rpow_mul hl.le]
  congr 1
  exact div_mul_cancel₀ _ hp.isAdmissible.alpha_pos.ne'

theorem centerMatching_flux_coefficient {params : Parameters}
    (hp : OriginalSlice params) {u v : Profile params.N}
    (w : WeakRadialWitness u) (z : WeakRadialWitness v)
    (hu : IsGroundState params u) (hv : IsGroundState params v) :
    centerMatchingAmplitude params u v * centerMatchingDilation params u v ^ params.alpha =
      centerMatchingAmplitude params u v ^ plasmaExponent params.q := by
  have hl := centerMatchingAmplitude_pos hp w z hu hv
  calc
    _ = centerMatchingAmplitude params u v ^ (1 : ℝ) *
        centerMatchingAmplitude params u v ^ (plasmaExponent params.q - 1) := by
      rw [Real.rpow_one, centerMatchingDilation_rpow_alpha hp w z hu hv]
    _ = centerMatchingAmplitude params u v ^ ((1 : ℝ) + (plasmaExponent params.q - 1)) :=
      (Real.rpow_add hl 1 (plasmaExponent params.q - 1)).symm
    _ = _ := by congr 1; ring

private theorem positivePart_rpow_mul {lambda : ℝ} (hl : 0 ≤ lambda) (t kappa : ℝ) :
    max (lambda * t) 0 ^ kappa = lambda ^ kappa * max t 0 ^ kappa := by
  have hm : max (lambda * t) 0 = lambda * max t 0 := by
    rw [mul_max_of_nonneg t 0 hl, mul_zero]
  rw [hm, Real.mul_rpow hl (le_max_right _ _)]

/-- The genuine source scale is the original positive-part plasma response. -/
theorem centerMatching_scaled_density_eq_source {params : Parameters}
    (hp : OriginalSlice params) {u v : Profile params.N}
    (w : WeakRadialWitness u) (z : WeakRadialWitness v)
    (hu : IsGroundState params u) (hv : IsGroundState params v) (x : Space params.N) :
    (centerMatchingAmplitude params u v * centerMatchingDilation params u v ^ params.alpha) *
      plasmaDensity (params := params) w (centerMatchingDilation params u v • x) -
        plasmaDensity (params := params) z x = plasmaComparisonSource params u v x := by
  rw [centerMatching_flux_coefficient hp w z hu hv,
    plasmaDensity_eq_positivePart w hu hp.p_eq_two,
    plasmaDensity_eq_positivePart z hv hp.p_eq_two]
  unfold plasmaComparisonSource
  rw [positivePart_rpow_mul (centerMatchingAmplitude_pos hp w z hu hv).le]

/-- Every-point trace of the actual constant-tail comparison. -/
theorem ground_centerMatchingComparison_tendsto_trace {params : Parameters}
    (hp : OriginalSlice params) {u v : Profile params.N}
    (w : WeakRadialWitness u) (z : WeakRadialWitness v)
    (hu : IsGroundState params u) (hv : IsGroundState params v) (x : Space params.N) :
    Tendsto (fun y : ℝ =>
      plasmaComparisonExtension params.alpha (plasmaDensity (params := params) w)
        (plasmaDensity (params := params) z) (centerMatchingAmplitude params u v)
        (centerMatchingDilation params u v) x y)
      (𝓝[>] 0) (𝓝 (plasmaComparisonTrace params u v x)) := by
  let lambda := centerMatchingAmplitude params u v
  let mu := centerMatchingDilation params u v
  have hmu : 0 < mu := centerMatchingDilation_pos hp w z hu hv
  have ht := positive_dilation_tendsto_zero_right hmu
  have h1 := (ground_rieszExtension_tendsto_potential w hu hp.p_eq_two (mu • x)).comp ht
  have h2 := ground_rieszExtension_tendsto_potential z hv hp.p_eq_two x
  have h := Filter.Tendsto.add_const (1 - lambda) ((Filter.Tendsto.const_mul lambda h1).sub h2)
  have hc : lambda * potential params u (mu • x) - potential params v x + (1 - lambda) =
      plasmaComparisonTrace params u v x := by
    dsimp [lambda, mu, plasmaComparisonTrace]
    ring
  rw [hc] at h
  exact h

/-- The origin matching uses the actual strictly positive central denominator. -/
theorem plasmaComparisonTrace_origin {params : Parameters}
    (hp : OriginalSlice params) {u v : Profile params.N}
    (w : WeakRadialWitness u) (z : WeakRadialWitness v)
    (hu : IsGroundState params u) (hv : IsGroundState params v) :
    plasmaComparisonTrace params u v 0 = 0 := by
  have hpos : 0 < potential params u 0 - 1 := by
    have hs := (OriginalPositiveInverse.ground_support_p_eq_two w hu hp.p_eq_two).1
    have hg := (ground_potential_gt_one_iff w hu hp.p_eq_two 0).2
      (by simpa only [norm_zero] using hs)
    exact sub_pos.mpr hg
  unfold plasmaComparisonTrace centerMatchingAmplitude
  rw [smul_zero, div_mul_cancel₀ _ hpos.ne', sub_self]

private theorem comparison_normalized_flux_scaling {N : ℕ} {alpha : ℝ}
    (ha : 0 < alpha) (haN : alpha < (N : ℝ)) {rho sigma : Profile N}
    (hrho : Integrable rho (lebesgue N)) (hsigma : Integrable sigma (lebesgue N))
    (lambda d : ℝ) {mu : ℝ} (hmu : 0 < mu) (x : Space N) {y : ℝ} (hy : 0 < y) :
    -d * y ^ (1 - alpha) *
        deriv (fun t : ℝ => plasmaComparisonExtension alpha rho sigma lambda mu x t) y =
      (lambda * mu ^ alpha) * (-d * (mu * y) ^ (1 - alpha) *
        deriv (fun t : ℝ => rieszExtension alpha rho (mu • x) t) (mu * y)) -
      (-d * y ^ (1 - alpha) * deriv (fun t : ℝ => rieszExtension alpha sigma x t) y) := by
  have hpow : mu ^ alpha * mu ^ (1 - alpha) = mu := by
    rw [← Real.rpow_add hmu, show alpha + (1 - alpha) = 1 by ring, Real.rpow_one]
  have hf : (lambda * mu ^ alpha) * (-d * (mu * y) ^ (1 - alpha) *
      deriv (fun t : ℝ => rieszExtension alpha rho (mu • x) t) (mu * y)) =
      (lambda * mu) * (-d * y ^ (1 - alpha) *
        deriv (fun t : ℝ => rieszExtension alpha rho (mu • x) t) (mu * y)) := by
    rw [Real.mul_rpow hmu.le hy.le]
    calc
      _ = lambda * (mu ^ alpha * mu ^ (1 - alpha)) *
          (-d * y ^ (1 - alpha) *
            deriv (fun t : ℝ => rieszExtension alpha rho (mu • x) t) (mu * y)) := by ring
      _ = _ := by rw [hpow]
  rw [plasmaComparisonExtension_deriv_height ha haN hrho hsigma lambda hmu x hy, hf]
  ring

/-- Literal normalized flux is the true nonlinear difference at every original point. -/
theorem ground_centerMatchingComparison_tendsto_normalized_flux {params : Parameters}
    (hp : OriginalSlice params) {u v : Profile params.N}
    (w : WeakRadialWitness u) (z : WeakRadialWitness v)
    (hu : IsGroundState params u) (hv : IsGroundState params v) (x : Space params.N) :
    Tendsto (fun y : ℝ => -extensionConstant (fractionalOrder params.alpha) * y ^ (1 - params.alpha) *
      deriv (fun t : ℝ =>
        plasmaComparisonExtension params.alpha (plasmaDensity (params := params) w)
          (plasmaDensity (params := params) z) (centerMatchingAmplitude params u v)
          (centerMatchingDilation params u v) x t) y)
      (𝓝[>] 0) (𝓝 (plasmaComparisonSource params u v x)) := by
  let lambda := centerMatchingAmplitude params u v
  let mu := centerMatchingDilation params u v
  have hmu : 0 < mu := centerMatchingDilation_pos hp w z hu hv
  have ht := positive_dilation_tendsto_zero_right hmu
  have h1 := (ground_rieszExtension_tendsto_normalized_flux hp w hu (mu • x)).comp ht
  have h2 := ground_rieszExtension_tendsto_normalized_flux hp z hv x
  have h := (Filter.Tendsto.const_mul (lambda * mu ^ params.alpha) h1).sub h2
  have hactual : Tendsto (fun y : ℝ => -extensionConstant (fractionalOrder params.alpha) *
      y ^ (1 - params.alpha) * deriv (fun t : ℝ =>
        plasmaComparisonExtension params.alpha (plasmaDensity (params := params) w)
          (plasmaDensity (params := params) z) lambda mu x t) y)
      (𝓝[>] 0) (𝓝 ((lambda * mu ^ params.alpha) * plasmaDensity (params := params) w (mu • x) -
        plasmaDensity (params := params) z x)) := by
    apply h.congr'
    filter_upwards [self_mem_nhdsWithin] with y hy
    exact (comparison_normalized_flux_scaling hp.isAdmissible.alpha_pos hp.isAdmissible.alpha_lt_N
      (plasmaDensity_integrable w hu hp.p_eq_two) (plasmaDensity_integrable z hv hp.p_eq_two)
      lambda (extensionConstant (fractionalOrder params.alpha)) hmu x (mem_Ioi.mp hy)).symm
  have hs : (lambda * mu ^ params.alpha) * plasmaDensity (params := params) w (mu • x) -
      plasmaDensity (params := params) z x = plasmaComparisonSource params u v x :=
    centerMatching_scaled_density_eq_source hp w z hu hv x
  rw [hs] at hactual
  exact hactual

end TfcTf000.P2Fractional
