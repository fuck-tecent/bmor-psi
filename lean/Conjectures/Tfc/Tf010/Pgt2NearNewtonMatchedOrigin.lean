import Conjectures.Tfc.Tf010.NewtonReaction
import Conjectures.Tfc.Tf010.Pgt2NearNewtonMatchedRadialField
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Tactic
import Mathlib.Topology.Order.LeftRight

-- Adapted from the Goldbach Proofs TFC v4.32.1 reference archive.

section

noncomputable section
open MeasureTheory Set Filter
open scoped Topology ENNReal ContDiff
namespace TfcTf000.Pgt2NearNewton
open TfcTf000.RadialBoundary TfcTf000.BoundaryScalar TfcTf000.OriginalPositiveInverse
open TfcTf000.NewtonRepresentation TfcTf000.NewtonDifferentiation TfcTf000.NewtonInterior
open TfcTf000.NewtonCompact TfcTf000.NewtonReaction TfcTf000.NewtonRadial

def matchedJacobiCoefficient {params : Parameters} {u : Profile params.N}
    (w : WeakRadialWitness u) (theta : UnitSphere params.N) (r : ℝ) : ℝ :=
  deriv (trialDensity params.p params.q) (potential params u (r • theta.1))

def matchedNewtonFirstDerivative {params : Parameters} {u : Profile params.N}
    (w : WeakRadialWitness u) (eta : Profile params.N)
    (theta : UnitSphere params.N) (r : ℝ) : ℝ :=
  (params.N : ℝ) *
      profileRadiusLogJet params.N params.alpha params.p
        (interiorProfile (params := params) w) eta theta.1 *
      deriv (fun s : ℝ => potential params u (s • theta.1)) r +
    params.p * (jumpValue params.p params.q) ^ params.p * w.supportRadius *
      deriv (perturbationNewtonRay (params := params) w eta theta) (r / w.supportRadius) +
    profileRadiusLogJet params.N params.alpha params.p
      (interiorProfile (params := params) w) eta theta.1 * r *
      trialDensity params.p params.q (potential params u (r • theta.1))

private theorem newtonSourceReaction_eq_trialDensity {params : Parameters}
    (hp : 2 < params.p) (hpq : params.p < params.q) {t : ℝ}
    (ht : jumpLevel params.p params.q ≤ t) :
    sourceReaction params t = trialDensity params.p params.q t := by
  have hNotLt : ¬ params.p < 2 := not_lt.mpr hp.le
  have hNotEq : params.p ≠ 2 := ne_of_gt hp
  simp only [sourceReaction, if_neg hNotLt, if_neg hNotEq, trialDensity, branchDensity]
  exact congrArg (fun s : ℝ => s ^ params.p)
    (trialInverse_eq_jumpInverse hp hpq ht).symm

theorem newtonSourceReaction_deriv_eq_trialDensity {params : Parameters}
    (hp : 2 < params.p) (hpq : params.p < params.q) {t : ℝ}
    (ht : jumpLevel params.p params.q < t) :
    deriv (sourceReaction params) t = deriv (trialDensity params.p params.q) t := by
  have heq : sourceReaction params =ᶠ[𝓝 t] trialDensity params.p params.q := by
    filter_upwards [eventually_gt_nhds ht] with s hs
    exact newtonSourceReaction_eq_trialDensity hp hpq hs.le
  exact heq.deriv_eq

theorem original_trialDensity_hasDerivAt_ray {params : Parameters} {u : Profile params.N}
    (w : WeakRadialWitness u) (hu : IsGroundState params u) (hp : 2 < params.p)
    (hN : 3 ≤ params.N) (ha : params.alpha = 2)
    (theta : UnitSphere params.N) {r : ℝ} (hr : 0 < r) (hi : r < w.supportRadius) :
    HasDerivAt (fun s : ℝ => trialDensity params.p params.q (potential params u (s • theta.1)))
      (matchedJacobiCoefficient (params := params) w theta r *
        deriv (fun s : ℝ => potential params u (s • theta.1)) r) r := by
  let V : ℝ → ℝ := fun s => potential params u (s • theta.1)
  have hBeta : jumpLevel params.p params.q < V r := by
    have h := ground_potential_above_sourceLevel hu hN ha w theta hr (Or.inr hi)
    have hNotLt : ¬ params.p < 2 := not_lt.mpr hp.le
    have hNotEq : params.p ≠ 2 := ne_of_gt hp
    simpa only [sourceLevel, compactLevel, if_neg hNotLt, if_neg hNotEq, jumpLevel, V] using h
  have hCut := (trialCutoff_lt_beta hp hu.isAdmissible.q_gt_p).trans hBeta
  have hGraw := (trialDensity_contDiffAt hp hu.isAdmissible.q_gt_p hCut).differentiableAt
    (by simp) |>.hasDerivAt
  have hG : HasDerivAt (trialDensity params.p params.q)
      (deriv (trialDensity params.p params.q) (V r)) (V r) := by
    rw [hasDerivAt_iff_hasFDerivAt]
    exact HasFDerivAt.of_isLittleOTVS hGraw.hasFDerivAt.isLittleOTVS
  have hVraw := solution_potential_hasDerivAt hu.isSolution hu.isAdmissible hN ha w theta hr
  have hV : HasDerivAt V (deriv V r) r := by
    rw [hasDerivAt_iff_hasFDerivAt]
    exact HasFDerivAt.of_isLittleOTVS
      (hVraw.congr_deriv hVraw.deriv.symm).hasFDerivAt.isLittleOTVS
  have hRaw := hG.comp (h := V) r hV
  rw [hasDerivAt_iff_hasFDerivAt]
  apply HasFDerivAt.of_isLittleOTVS
  exact hRaw.hasFDerivAt.isLittleOTVS.congr_left fun s => by
    simp only [matchedJacobiCoefficient, V, Function.comp_apply,
      ContinuousLinearMap.toSpanSingleton_apply, smul_eq_mul]

theorem original_matchedNewtonRay_hasDerivAt_interior {params : Parameters} {u : Profile params.N}
    (w : WeakRadialWitness u) (hu : IsGroundState params u) (hp : 2 < params.p)
    (hN : 3 ≤ params.N) (ha : params.alpha = 2)
    {eta : Profile params.N}
    (hEta : ContinuousOn eta (Metric.closedBall (0 : Space params.N) 1))
    (hRad : ∀ x y : Space params.N, ‖x‖ ≤ 1 → ‖y‖ ≤ 1 → ‖x‖ = ‖y‖ → eta x = eta y)
    (theta : UnitSphere params.N) {r : ℝ} (hr : 0 < r) (hi : r < w.supportRadius) :
    HasDerivAt (matchedNewtonRay (params := params) w eta theta)
      (matchedNewtonFirstDerivative (params := params) w eta theta r) r := by
  let R : ℝ := w.supportRadius
  let Lp : ℝ := (jumpValue params.p params.q) ^ params.p
  let d : ℝ := profileRadiusLogJet params.N params.alpha params.p
    (interiorProfile (params := params) w) eta theta.1
  let V : ℝ → ℝ := fun s => potential params u (s • theta.1)
  let P : ℝ → ℝ := perturbationNewtonRay (params := params) w eta theta
  let G : ℝ → ℝ := trialDensity params.p params.q
  let Z : ℝ → ℝ := matchedNewtonRay (params := params) w eta theta
  let H : ℝ → ℝ := matchedNewtonFirstDerivative (params := params) w eta theta
  let b : ℝ := -((params.N : ℝ) - 1) / r * deriv V r - G (V r)
  let E : ℝ → ℝ := fun s => 2 * d * V s + params.p * Lp * R ^ 2 * P (s / R) -
    d * s * deriv V s
  have hR : 0 < R := w.supportRadius_pos hu.isAdmissible hu.isSolution hp
  have hScaled : 0 < r / R := div_pos hr hR
  have hNorm : ‖r • theta.1‖ = r :=
    TfcTf000.NewtonRepresentation.norm_positive_smul_sphere theta hr
  have hLevel : jumpLevel params.p params.q ≤ V r :=
    ground_potential_ge_level_closed w hu hp (by rw [hNorm]; exact hi.le)
  have hReaction : sourceReaction params (V r) = G (V r) :=
    newtonSourceReaction_eq_trialDensity hp hu.isAdmissible.q_gt_p hLevel
  have hVraw := solution_potential_hasDerivAt hu.isSolution hu.isAdmissible hN ha w theta hr
  have hV : HasDerivAt V (deriv V r) r := by
    rw [hasDerivAt_iff_hasFDerivAt]
    exact HasFDerivAt.of_isLittleOTVS
      (hVraw.congr_deriv hVraw.deriv.symm).hasFDerivAt.isLittleOTVS
  have hVpraw := ground_hasDerivAt_deriv_reaction hu hN ha w theta hr (Or.inr hi)
  have hVp : HasDerivAt (deriv V) b r := by
    rw [hasDerivAt_iff_hasFDerivAt]
    apply HasFDerivAt.of_isLittleOTVS
    have hCoef : -((params.N : ℝ) - 1) / r * deriv V r - sourceReaction params (V r) = b := by
      rw [hReaction]
    exact (hVpraw.congr_deriv hCoef).hasFDerivAt.isLittleOTVS
  have hPraw := original_perturbationNewtonRay_hasDerivAt w hu hp hN hEta hRad theta hScaled
  have hP : HasDerivAt P (deriv P (r / R)) (r / R) := by
    rw [hasDerivAt_iff_hasFDerivAt]
    exact HasFDerivAt.of_isLittleOTVS
      (hPraw.congr_deriv hPraw.deriv.symm).hasFDerivAt.isLittleOTVS
  have hScale : HasDerivAt (fun s : ℝ => s / R) R⁻¹ r := by
    have hRaw := (hasDerivAt_id r).div_const R
    have hScaleCoefficient : (1 : ℝ) / R = R⁻¹ := by simp only [one_div]
    rw [hasDerivAt_iff_hasFDerivAt]
    apply HasFDerivAt.of_isLittleOTVS
    exact (hRaw.congr_deriv hScaleCoefficient).hasFDerivAt.isLittleOTVS.congr_left
      fun s => by simp only [id_def]
  have hPComp := hP.comp (h := fun s : ℝ => s / R) r hScale
  have hRaw := ((hV.const_mul (2 * d)).add
    (hPComp.const_mul (params.p * Lp * R ^ 2))).sub
    (((hasDerivAt_id r).mul hVp).const_mul d)
  have hCoefficient : 2 * d * deriv V r +
      params.p * Lp * R ^ 2 * (deriv P (r / R) * R⁻¹) -
      d * (1 * deriv V r + r * b) = H r := by
    change _ = (params.N : ℝ) * d * deriv V r +
      params.p * Lp * R * deriv P (r / R) + d * r * G (V r)
    dsimp only [b]
    field_simp [hr.ne', hR.ne']
    <;> ring
  have hE : HasDerivAt E (H r) r := by
    rw [hasDerivAt_iff_hasFDerivAt]
    apply HasFDerivAt.of_isLittleOTVS
    exact (hRaw.congr_deriv hCoefficient).hasFDerivAt.isLittleOTVS.congr_left fun s => by
      simp only [E, Pi.add_apply, Pi.sub_apply, Pi.mul_apply, Function.comp_apply,
        ContinuousLinearMap.toSpanSingleton_apply, smul_eq_mul, id_def]
      <;> ring
  have heq : Z =ᶠ[𝓝 r] E := by
    filter_upwards [eventually_gt_nhds hr] with s hs
    exact original_matchedNewtonRay_expression w hu hp hN ha hEta theta hs.le
  have hTransport := hE.congr_of_eventuallyEq heq
  rw [hasDerivAt_iff_hasFDerivAt]
  exact HasFDerivAt.of_isLittleOTVS hTransport.hasFDerivAt.isLittleOTVS

theorem original_matchedNewtonFirstDerivative_hasDerivAt {params : Parameters} {u : Profile params.N}
    (w : WeakRadialWitness u) (hu : IsGroundState params u) (hp : 2 < params.p)
    (hN : 3 ≤ params.N) (ha : params.alpha = 2)
    {eta : Profile params.N}
    (hEta : ContinuousOn eta (Metric.closedBall (0 : Space params.N) 1))
    (hRad : ∀ x y : Space params.N, ‖x‖ ≤ 1 → ‖y‖ ≤ 1 → ‖x‖ = ‖y‖ → eta x = eta y)
    (theta : UnitSphere params.N) (hZero : eta theta.1 = 0)
    (hKernel : EqOn eta (matchedProfileDerivative (params := params) w eta theta.1)
      (Metric.closedBall (0 : Space params.N) 1))
    {r : ℝ} (hr : 0 < r) (hi : r < w.supportRadius) :
    HasDerivAt (matchedNewtonFirstDerivative (params := params) w eta theta)
      (-((params.N : ℝ) - 1) / r *
          matchedNewtonFirstDerivative (params := params) w eta theta r -
        matchedJacobiCoefficient (params := params) w theta r *
          matchedNewtonRay (params := params) w eta theta r) r := by
  let R : ℝ := w.supportRadius
  let Lp : ℝ := (jumpValue params.p params.q) ^ params.p
  let d : ℝ := profileRadiusLogJet params.N params.alpha params.p
    (interiorProfile (params := params) w) eta theta.1
  let V : ℝ → ℝ := fun s => potential params u (s • theta.1)
  let P : ℝ → ℝ := perturbationNewtonRay (params := params) w eta theta
  let G : ℝ → ℝ := trialDensity params.p params.q
  let a : ℝ → ℝ := matchedJacobiCoefficient (params := params) w theta
  let Z : ℝ → ℝ := matchedNewtonRay (params := params) w eta theta
  let H : ℝ → ℝ := matchedNewtonFirstDerivative (params := params) w eta theta
  let rho : ℝ → ℝ := radialPerturbationDensity (params := params) w eta theta
  let bv : ℝ := -((params.N : ℝ) - 1) / r * deriv V r - G (V r)
  let bp : ℝ := -((params.N : ℝ) - 1) / (r / R) * deriv P (r / R) - rho (r / R)
  have hR : 0 < R := w.supportRadius_pos hu.isAdmissible hu.isSolution hp
  have hL : 0 < jumpValue params.p params.q := TfcTf000.Endpoint.jumpValue_pos hp hu.isAdmissible.q_gt_p
  have hLp : 0 < Lp := Real.rpow_pos_of_pos hL _
  have hs : 0 < r / R := div_pos hr hR
  have hs1 : r / R < 1 := (div_lt_one hR).mpr hi
  have hNorm : ‖r • theta.1‖ = r :=
    TfcTf000.NewtonRepresentation.norm_positive_smul_sphere theta hr
  have hLevel : jumpLevel params.p params.q ≤ V r :=
    ground_potential_ge_level_closed w hu hp (by rw [hNorm]; exact hi.le)
  have hReaction : sourceReaction params (V r) = G (V r) :=
    newtonSourceReaction_eq_trialDensity hp hu.isAdmissible.q_gt_p hLevel
  have hVraw := ground_hasDerivAt_deriv_reaction hu hN ha w theta hr (Or.inr hi)
  have hVp : HasDerivAt (deriv V) bv r := by
    rw [hasDerivAt_iff_hasFDerivAt]
    apply HasFDerivAt.of_isLittleOTVS
    have hCoef : -((params.N : ℝ) - 1) / r * deriv V r - sourceReaction params (V r) = bv := by
      rw [hReaction]
    exact (hVraw.congr_deriv hCoef).hasFDerivAt.isLittleOTVS
  have hPraw := original_perturbationNewtonRay_second_deriv w hu hp hN hEta hRad theta hZero hs
  have hPp : HasDerivAt (deriv P) bp (r / R) := by
    rw [hasDerivAt_iff_hasFDerivAt]
    exact HasFDerivAt.of_isLittleOTVS hPraw.hasFDerivAt.isLittleOTVS
  have hScale : HasDerivAt (fun s : ℝ => s / R) R⁻¹ r := by
    have hRaw := (hasDerivAt_id r).div_const R
    have hScaleCoefficient : (1 : ℝ) / R = R⁻¹ := by simp only [one_div]
    rw [hasDerivAt_iff_hasFDerivAt]
    apply HasFDerivAt.of_isLittleOTVS
    exact (hRaw.congr_deriv hScaleCoefficient).hasFDerivAt.isLittleOTVS.congr_left
      fun s => by simp only [id_def]
  have hPComp := hPp.comp (h := fun s : ℝ => s / R) r hScale
  have hG : HasDerivAt (fun s : ℝ => G (V s)) (a r * deriv V r) r :=
    original_trialDensity_hasDerivAt_ray w hu hp hN ha theta hr hi
  let x : Space params.N := (r / R) • theta.1
  have hxNorm : ‖x‖ = r / R :=
    TfcTf000.NewtonRepresentation.norm_positive_smul_sphere theta hs
  have hx : ‖x‖ ≤ 1 := by rw [hxNorm]; exact hs1.le
  have hRs : R * (r / R) = r := by field_simp [hR.ne']
  have hRx : w.supportRadius • x = r • theta.1 := by
    change R • ((r / R) • theta.1) = _
    rw [smul_smul, hRs]
  have hDens : newtonInnerDensityDerivative (params := params) w theta (r / R) =
      R * a r * deriv V r / Lp := by
    dsimp only [newtonInnerDensityDerivative]
    rw [hRs]
    rfl
  have hShape : rho (r / R) =
      (interiorProfile (params := params) w x) ^ (params.p - 1) * eta x := by
    change (Metric.ball (0 : Space params.N) 1).indicator
      (fun y => (interiorProfile (params := params) w y) ^ (params.p - 1) * eta y) x = _
    have hxBall : x ∈ Metric.ball (0 : Space params.N) 1 := by
      rw [Metric.mem_ball, dist_zero_right, hxNorm]
      exact hs1
    exact indicator_of_mem hxBall _
  have hSource : a r * Z r = params.p * Lp * rho (r / R) - d * r * a r * deriv V r := by
    have hRaw := original_matched_kernel_density_source w hu hp hN ha theta hKernel hx
    rw [hRx, hxNorm] at hRaw
    change a r * Z r = Lp *
      (params.p * (interiorProfile (params := params) w x) ^ (params.p - 1) * eta x -
        d * (r / R) * newtonInnerDensityDerivative (params := params) w theta (r / R)) at hRaw
    calc
      a r * Z r = Lp * (params.p *
          ((interiorProfile (params := params) w x) ^ (params.p - 1) * eta x) -
          d * (r / R) * newtonInnerDensityDerivative (params := params) w theta (r / R)) := by
        convert hRaw using 1 <;> ring
      _ = params.p * Lp * rho (r / R) - d * r * a r * deriv V r := by
        rw [← hShape, hDens]
        field_simp [hR.ne', hLp.ne']
        <;> ring
  have hRaw := (((hVp.const_mul ((params.N : ℝ) * d)).add
    (hPComp.const_mul (params.p * Lp * R))).add
    (((hasDerivAt_id r).mul hG).const_mul d))
  have hCoefficient : (params.N : ℝ) * d * bv + params.p * Lp * R * (bp * R⁻¹) +
      d * (1 * G (V r) + r * (a r * deriv V r)) =
      -((params.N : ℝ) - 1) / r * H r - a r * Z r := by
    rw [hSource]
    change _ = -((params.N : ℝ) - 1) / r *
      ((params.N : ℝ) * d * deriv V r + params.p * Lp * R * deriv P (r / R) +
        d * r * G (V r)) - (params.p * Lp * rho (r / R) - d * r * a r * deriv V r)
    dsimp only [bv, bp]
    field_simp [hr.ne', hR.ne']
    <;> ring
  rw [hasDerivAt_iff_hasFDerivAt]
  apply HasFDerivAt.of_isLittleOTVS
  exact (hRaw.congr_deriv hCoefficient).hasFDerivAt.isLittleOTVS.congr_left fun s => by
    simp only [H, matchedNewtonFirstDerivative, Pi.add_apply, Pi.mul_apply,
      Function.comp_apply, ContinuousLinearMap.toSpanSingleton_apply, smul_eq_mul, id_def,
      d, V, P, G, R, Lp]
    <;> ring

theorem original_matchedNewtonRay_hasDerivAt_deriv_interior {params : Parameters} {u : Profile params.N}
    (w : WeakRadialWitness u) (hu : IsGroundState params u) (hp : 2 < params.p)
    (hN : 3 ≤ params.N) (ha : params.alpha = 2)
    {eta : Profile params.N}
    (hEta : ContinuousOn eta (Metric.closedBall (0 : Space params.N) 1))
    (hRad : ∀ x y : Space params.N, ‖x‖ ≤ 1 → ‖y‖ ≤ 1 → ‖x‖ = ‖y‖ → eta x = eta y)
    (theta : UnitSphere params.N) (hZero : eta theta.1 = 0)
    (hKernel : EqOn eta (matchedProfileDerivative (params := params) w eta theta.1)
      (Metric.closedBall (0 : Space params.N) 1))
    {r : ℝ} (hr : 0 < r) (hi : r < w.supportRadius) :
    HasDerivAt (deriv (matchedNewtonRay (params := params) w eta theta))
      (-((params.N : ℝ) - 1) / r *
          deriv (matchedNewtonRay (params := params) w eta theta) r -
        matchedJacobiCoefficient (params := params) w theta r *
          matchedNewtonRay (params := params) w eta theta r) r := by
  let Z : ℝ → ℝ := matchedNewtonRay (params := params) w eta theta
  let H : ℝ → ℝ := matchedNewtonFirstDerivative (params := params) w eta theta
  have heq : deriv Z =ᶠ[𝓝 r] H := by
    filter_upwards [eventually_gt_nhds hr, eventually_lt_nhds hi] with s hs hsr
    exact (original_matchedNewtonRay_hasDerivAt_interior w hu hp hN ha hEta hRad theta hs hsr).deriv
  have hValue : deriv Z r = H r :=
    (original_matchedNewtonRay_hasDerivAt_interior w hu hp hN ha hEta hRad theta hr hi).deriv
  have hRaw := original_matchedNewtonFirstDerivative_hasDerivAt w hu hp hN ha hEta hRad theta
    hZero hKernel hr hi
  have hTransport := hRaw.congr_of_eventuallyEq heq
  have hCoef : -((params.N : ℝ) - 1) / r * H r -
      matchedJacobiCoefficient (params := params) w theta r * Z r =
      -((params.N : ℝ) - 1) / r * deriv Z r -
      matchedJacobiCoefficient (params := params) w theta r * Z r := by
    rw [hValue]
  rw [hasDerivAt_iff_hasFDerivAt]
  exact HasFDerivAt.of_isLittleOTVS
    (hTransport.congr_deriv hCoef).hasFDerivAt.isLittleOTVS

theorem original_matchedNewtonRay_jacobi_interior {params : Parameters} {u : Profile params.N}
    (w : WeakRadialWitness u) (hu : IsGroundState params u) (hp : 2 < params.p)
    (hN : 3 ≤ params.N) (ha : params.alpha = 2)
    {eta : Profile params.N}
    (hEta : ContinuousOn eta (Metric.closedBall (0 : Space params.N) 1))
    (hRad : ∀ x y : Space params.N, ‖x‖ ≤ 1 → ‖y‖ ≤ 1 → ‖x‖ = ‖y‖ → eta x = eta y)
    (theta : UnitSphere params.N) (hZero : eta theta.1 = 0)
    (hKernel : EqOn eta (matchedProfileDerivative (params := params) w eta theta.1)
      (Metric.closedBall (0 : Space params.N) 1))
    {r : ℝ} (hr : 0 < r) (hi : r < w.supportRadius) :
    deriv (deriv (matchedNewtonRay (params := params) w eta theta)) r +
        ((params.N : ℝ) - 1) / r *
          deriv (matchedNewtonRay (params := params) w eta theta) r +
        matchedJacobiCoefficient (params := params) w theta r *
          matchedNewtonRay (params := params) w eta theta r = 0 := by
  rw [(original_matchedNewtonRay_hasDerivAt_deriv_interior w hu hp hN ha hEta hRad theta
    hZero hKernel hr hi).deriv]
  ring

theorem original_matchedJacobiCoefficient_continuousOn {params : Parameters}
    {u : Profile params.N} (w : WeakRadialWitness u) (hu : IsGroundState params u)
    (hp : 2 < params.p) (theta : UnitSphere params.N) :
    ContinuousOn (matchedJacobiCoefficient (params := params) w theta)
      (Icc (0 : ℝ) w.supportRadius) := by
  let V : ℝ → ℝ := fun s => potential params u (s • theta.1)
  let G : ℝ → ℝ := trialDensity params.p params.q
  have hV : Continuous V :=
    (hu.isSolution.potential_continuous hu.isAdmissible).comp (continuous_id.smul continuous_const)
  intro r hr
  have hThetaNorm : ‖theta.1‖ = 1 := by
    simpa only [Metric.mem_sphere, dist_zero_right] using theta.2
  have hNorm : ‖r • theta.1‖ = r := by
    simp only [norm_smul, Real.norm_eq_abs, abs_of_nonneg hr.1, hThetaNorm, mul_one]
  have hLevel : jumpLevel params.p params.q ≤ V r :=
    ground_potential_ge_level_closed w hu hp (by rw [hNorm]; exact hr.2)
  have hCut := (trialCutoff_lt_beta hp hu.isAdmissible.q_gt_p).trans_le hLevel
  have hSmooth : ContDiffAt ℝ ∞ G (V r) :=
    trialDensity_contDiffAt hp hu.isAdmissible.q_gt_p hCut
  have hA : ContinuousAt (deriv G) (V r) :=
    (hSmooth.derivWithin (m := 0) (by simp)).continuousAt
  have hComp : ContinuousAt (fun s : ℝ => deriv G (V s)) r := by
    have hFunction : (deriv G ∘ V) = (fun s : ℝ => deriv G (V s)) := rfl
    rw [← hFunction]
    exact hA.comp (f := V) (x := r) hV.continuousAt
  change ContinuousWithinAt (fun s : ℝ => deriv G (V s)) (Icc (0 : ℝ) w.supportRadius) r
  exact hComp.continuousWithinAt

end TfcTf000.Pgt2NearNewton
end
end


section

noncomputable section
open MeasureTheory Set Filter
open scoped Topology ENNReal ContDiff
namespace TfcTf000.Pgt2NearNewton
open TfcTf000.RadialBoundary TfcTf000.BoundaryScalar TfcTf000.OriginalPositiveInverse
open TfcTf000.NewtonRepresentation TfcTf000.NewtonDifferentiation TfcTf000.NewtonInterior
open TfcTf000.NewtonCompact TfcTf000.NewtonReaction TfcTf000.NewtonCenterSecond TfcTf000.NewtonRadial
open TfcTf000.NewtonKernelSpaces

private theorem perturbationNewtonRay_eq_evenProfile_original {params : Parameters} {u : Profile params.N}
    (w : WeakRadialWitness u) (hu : IsGroundState params u) (hp : 2 < params.p)
    (hN : 3 ≤ params.N) (ha : params.alpha = 2)
    {eta : Profile params.N}
    (hEta : ContinuousOn eta (Metric.closedBall (0 : Space params.N) 1))
    (hRad : ∀ x y : Space params.N, ‖x‖ ≤ 1 → ‖y‖ ≤ 1 → ‖x‖ = ‖y‖ → eta x = eta y)
    (theta : UnitSphere params.N) :
    perturbationNewtonRay (params := params) w eta theta =
      evenProfile (perturbationNewtonRay (params := params) w eta theta) := by
  have hTheta : ‖theta.1‖ = 1 := by
    simpa only [Metric.mem_sphere, dist_zero_right] using theta.2
  funext r
  by_cases hr : r = 0
  · subst r
    simp only [evenProfile, abs_zero]
  · have hn : ‖r • theta.1‖ = |r| := by
      simp only [norm_smul, Real.norm_eq_abs, hTheta, mul_one]
    have hnAbs : ‖|r| • theta.1‖ = |r| := by
      simp only [norm_smul, Real.norm_eq_abs, abs_abs, hTheta, mul_one]
    have hx : r • theta.1 ≠ 0 := by
      intro hx
      have hz := congrArg norm hx
      rw [hn, norm_zero] at hz
      exact hr (abs_eq_zero.mp hz)
    have hxAbs : |r| • theta.1 ≠ 0 := by
      intro hx
      have hz := congrArg norm hx
      rw [hnAbs, norm_zero] at hz
      exact hr (abs_eq_zero.mp hz)
    change TfcTf000.SmallSetInteraction.densityPotential params.N 2 (perturbationDensity (params := params) w eta)
        (r • theta.1) =
      TfcTf000.SmallSetInteraction.densityPotential params.N 2 (perturbationDensity (params := params) w eta)
        (|r| • theta.1)
    calc
      _ = radialPotential params.N
          (radialPerturbationDensity (params := params) w eta theta) ‖r • theta.1‖ :=
        (original_directionKernel_eq_densityPotential w hu hp hN hEta (r • theta.1)).symm.trans
          (original_directionKernel_eq_radialPotential w hu hp hN hEta hRad theta hx)
      _ = radialPotential params.N
          (radialPerturbationDensity (params := params) w eta theta) ‖|r| • theta.1‖ := by
        rw [hn, hnAbs]
      _ = _ := (original_directionKernel_eq_radialPotential w hu hp hN hEta hRad theta hxAbs).symm.trans
        (original_directionKernel_eq_densityPotential w hu hp hN hEta (|r| • theta.1))

private theorem matchedNewtonRay_even_original {params : Parameters} {u : Profile params.N}
    (w : WeakRadialWitness u) (hu : IsGroundState params u) (hp : 2 < params.p)
    (hN : 3 ≤ params.N) (ha : params.alpha = 2)
    {eta : Profile params.N}
    (hEta : ContinuousOn eta (Metric.closedBall (0 : Space params.N) 1))
    (hRad : ∀ x y : Space params.N, ‖x‖ ≤ 1 → ‖y‖ ≤ 1 → ‖x‖ = ‖y‖ → eta x = eta y)
    (theta : UnitSphere params.N) :
    ∀ r : ℝ, matchedNewtonRay (params := params) w eta theta (-r) =
      matchedNewtonRay (params := params) w eta theta r := by
  intro r
  change originalEulerianPotentialJet (params := params) w eta theta.1 ((-r) • theta.1) =
    originalEulerianPotentialJet (params := params) w eta theta.1 (r • theta.1)
  rw [original_eulerian_eq_matchedNewtonRay w hu hp hN ha hEta hRad theta ((-r) • theta.1),
    original_eulerian_eq_matchedNewtonRay w hu hp hN ha hEta hRad theta (r • theta.1)]
  simp only [norm_smul, Real.norm_eq_abs, abs_neg]

private theorem matchedNewtonFirstDerivative_center_data_original {params : Parameters} {u : Profile params.N}
    (w : WeakRadialWitness u) (hu : IsGroundState params u) (hp : 2 < params.p)
    (hN : 3 ≤ params.N) (ha : params.alpha = 2)
    {eta : Profile params.N}
    (hEta : ContinuousOn eta (Metric.closedBall (0 : Space params.N) 1))
    (hRad : ∀ x y : Space params.N, ‖x‖ ≤ 1 → ‖y‖ ≤ 1 → ‖x‖ = ‖y‖ → eta x = eta y)
    (theta : UnitSphere params.N) (hZero : eta theta.1 = 0) :
    matchedNewtonFirstDerivative (params := params) w eta theta 0 = 0 ∧
      HasDerivAt (matchedNewtonFirstDerivative (params := params) w eta theta)
        (-(params.p * (jumpValue params.p params.q) ^ params.p *
          radialPerturbationDensity (params := params) w eta theta 0) / (params.N : ℝ)) 0 := by
  let R : ℝ := w.supportRadius
  let Lp : ℝ := (jumpValue params.p params.q) ^ params.p
  let d : ℝ := profileRadiusLogJet params.N params.alpha params.p
    (interiorProfile (params := params) w) eta theta.1
  let V : ℝ → ℝ := fun r => potential params u (r • theta.1)
  let P : ℝ → ℝ := perturbationNewtonRay (params := params) w eta theta
  let G : ℝ → ℝ := trialDensity params.p params.q
  let H : ℝ → ℝ := matchedNewtonFirstDerivative (params := params) w eta theta
  let rho : ℝ → ℝ := radialPerturbationDensity (params := params) w eta theta
  have hR : 0 < R := w.supportRadius_pos hu.isAdmissible hu.isSolution hp
  have hNpos : (0 : ℝ) < params.N := by
    exact_mod_cast (by omega : 0 < params.N)
  have hVValue : V 0 = potential params u 0 := by simp only [V, zero_smul]
  have hLevel : jumpLevel params.p params.q ≤ V 0 := by
    have hx : ‖(0 : Space params.N)‖ ≤ w.supportRadius := by
      simpa only [norm_zero] using hR.le
    exact hVValue.symm ▸ ground_potential_ge_level_closed w hu hp hx
  -- Access adaptation of the frozen private Jacobi branch-value argument;
  -- its exact source/header/body binding is recorded in the delivery map.
  have hReaction : sourceReaction params (V 0) = G (V 0) := by
    have hNotLt : ¬ params.p < 2 := not_lt.mpr hp.le
    have hNotEq : params.p ≠ 2 := ne_of_gt hp
    simp only [G, sourceReaction, if_neg hNotLt, if_neg hNotEq, trialDensity, branchDensity]
    exact congrArg (fun s : ℝ => s ^ params.p)
      (trialInverse_eq_jumpInverse hp hu.isAdmissible.q_gt_p hLevel).symm
  have hVRaw := TfcTf000.NewtonCenter.solution_potential_hasDerivAt_zero
    hu.isSolution hu.isAdmissible hN ha w theta.1
  have hV : HasDerivAt V 0 0 := by
    rw [hasDerivAt_iff_hasFDerivAt]
    exact HasFDerivAt.of_isLittleOTVS hVRaw.hasFDerivAt.isLittleOTVS
  have hVpRaw := ground_hasDerivAt_deriv_center_reaction hu hN ha w theta
  have hVpCoefficient : -sourceReaction params (potential params u 0) / (params.N : ℝ) =
      -G (V 0) / (params.N : ℝ) := by
    rw [← hVValue, hReaction]
  have hVp : HasDerivAt (deriv V) (-G (V 0) / (params.N : ℝ)) 0 := by
    rw [hasDerivAt_iff_hasFDerivAt]
    exact HasFDerivAt.of_isLittleOTVS
      (hVpRaw.congr_deriv hVpCoefficient).hasFDerivAt.isLittleOTVS
  have hPeq : P = evenProfile P :=
    perturbationNewtonRay_eq_evenProfile_original w hu hp hN ha hEta hRad theta
  have hPData := original_perturbationNewtonRay_even_contDiffTwo
    w hu hp hN hEta hRad theta hZero
  have hP0Raw := hPData.2.1
  have hPP0Raw := hPData.2.2
  rw [← hPeq] at hP0Raw hPP0Raw
  have hP0 : HasDerivAt P 0 0 := by
    rw [hasDerivAt_iff_hasFDerivAt]
    exact HasFDerivAt.of_isLittleOTVS hP0Raw.hasFDerivAt.isLittleOTVS
  have hPP0 : HasDerivAt (deriv P) (-rho 0 / (params.N : ℝ)) (0 / R) := by
    rw [zero_div, hasDerivAt_iff_hasFDerivAt]
    exact HasFDerivAt.of_isLittleOTVS hPP0Raw.hasFDerivAt.isLittleOTVS
  have hCut := (trialCutoff_lt_beta hp hu.isAdmissible.q_gt_p).trans_le hLevel
  have hGRaw := (trialDensity_contDiffAt hp hu.isAdmissible.q_gt_p hCut).differentiableAt
    (by simp) |>.hasDerivAt
  have hG : HasDerivAt G (deriv G (V 0)) (V 0) := by
    rw [hasDerivAt_iff_hasFDerivAt]
    exact HasFDerivAt.of_isLittleOTVS hGRaw.hasFDerivAt.isLittleOTVS
  have hGComp := hG.comp (h := V) 0 hV
  have hScale : HasDerivAt (fun s : ℝ => s / R) R⁻¹ 0 := by
    have hRaw := (hasDerivAt_id (0 : ℝ)).div_const R
    have hCoefficient : (1 : ℝ) / R = R⁻¹ := by simp only [one_div]
    rw [hasDerivAt_iff_hasFDerivAt]
    apply HasFDerivAt.of_isLittleOTVS
    exact (hRaw.congr_deriv hCoefficient).hasFDerivAt.isLittleOTVS.congr_left
      fun s => by simp only [id_def]
  have hPPComp := hPP0.comp (h := fun s : ℝ => s / R) 0 hScale
  have hH0 : H 0 = 0 := by
    change (params.N : ℝ) * d * deriv V 0 +
      params.p * Lp * R * deriv P (0 / R) + d * 0 * G (V 0) = 0
    rw [zero_div, hV.deriv, hP0.deriv]
    ring
  have hRaw := ((hVp.const_mul ((params.N : ℝ) * d)).add
    (hPPComp.const_mul (params.p * Lp * R))).add
    (((hasDerivAt_id (0 : ℝ)).mul hGComp).const_mul d)
  have hCoefficient : (params.N : ℝ) * d * (-G (V 0) / (params.N : ℝ)) +
      params.p * Lp * R * ((-rho 0 / (params.N : ℝ)) * R⁻¹) +
      d * (1 * G (V 0) + 0 * (deriv G (V 0) * 0)) =
      -(params.p * Lp * rho 0) / (params.N : ℝ) := by
    field_simp [hNpos.ne', hR.ne']
    <;> ring
  have hHD : HasDerivAt H (-(params.p * Lp * rho 0) / (params.N : ℝ)) 0 := by
    rw [hasDerivAt_iff_hasFDerivAt]
    apply HasFDerivAt.of_isLittleOTVS
    exact (hRaw.congr_deriv hCoefficient).hasFDerivAt.isLittleOTVS.congr_left fun s => by
      simp only [H, matchedNewtonFirstDerivative, Pi.add_apply, Pi.mul_apply,
        Function.comp_apply, ContinuousLinearMap.toSpanSingleton_apply, smul_eq_mul, id_def,
        d, V, P, G, R, Lp]
      <;> ring
  exact ⟨hH0, hHD⟩

theorem original_matchedNewtonRay_regular_origin {params : Parameters} {u : Profile params.N}
    (w : WeakRadialWitness u) (hu : IsGroundState params u) (hp : 2 < params.p)
    (hN : 3 ≤ params.N) (ha : params.alpha = 2)
    {eta : Profile params.N}
    (hEta : ContinuousOn eta (Metric.closedBall (0 : Space params.N) 1))
    (hRad : ∀ x y : Space params.N, ‖x‖ ≤ 1 → ‖y‖ ≤ 1 → ‖x‖ = ‖y‖ → eta x = eta y)
    (theta : UnitSphere params.N) (hZero : eta theta.1 = 0)
    (hKernel : EqOn eta (matchedProfileDerivative (params := params) w eta theta.1)
      (Metric.closedBall (0 : Space params.N) 1)) :
    ContDiffOn ℝ 2 (matchedNewtonRay (params := params) w eta theta)
        (Ioo (-w.supportRadius) w.supportRadius) ∧
      HasDerivAt (deriv (matchedNewtonRay (params := params) w eta theta))
        (-(matchedJacobiCoefficient (params := params) w theta 0 *
          matchedNewtonRay (params := params) w eta theta 0) / (params.N : ℝ)) 0 := by
  let R : ℝ := w.supportRadius
  let Lp : ℝ := (jumpValue params.p params.q) ^ params.p
  let Z : ℝ → ℝ := matchedNewtonRay (params := params) w eta theta
  let H : ℝ → ℝ := matchedNewtonFirstDerivative (params := params) w eta theta
  let a : ℝ → ℝ := matchedJacobiCoefficient (params := params) w theta
  let rho : ℝ → ℝ := radialPerturbationDensity (params := params) w eta theta
  let V : ℝ → ℝ := fun r => potential params u (r • theta.1)
  let G : ℝ → ℝ := trialDensity params.p params.q
  let W : Profile params.N := interiorProfile (params := params) w
  let m : ℝ := -(params.p * Lp * rho 0) / (params.N : ℝ)
  let S : Set ℝ := Ioo (-R) R
  -- The positive-side second-derivative expression; it is not declared at R.
  let E : ℝ → ℝ := fun r => -((params.N : ℝ) - 1) * (H r / r) - a r * Z r
  have hR : 0 < R := w.supportRadius_pos hu.isAdmissible hu.isSolution hp
  have hNpos : (0 : ℝ) < params.N := by
    exact_mod_cast (by omega : 0 < params.N)
  have hEven : ∀ r : ℝ, Z (-r) = Z r :=
    matchedNewtonRay_even_original w hu hp hN ha hEta hRad theta
  have hCenterData : H 0 = 0 ∧ HasDerivAt H m 0 :=
    matchedNewtonFirstDerivative_center_data_original w hu hp hN ha hEta hRad theta hZero
  have hZCenter : HasDerivAt Z 0 0 :=
    original_matchedNewtonRay_hasDerivAt_zero w hu hp hN ha hEta hRad theta hZero
  have hZPrime0 : deriv Z 0 = 0 := hZCenter.deriv
  have hZCont : Continuous Z :=
    original_matchedNewtonRay_continuous w hu hp hN ha hEta theta
  have hPosFirst : ∀ r : ℝ, 0 < r → r < R → HasDerivAt Z (H r) r := by
    intro r hr hi
    exact original_matchedNewtonRay_hasDerivAt_interior w hu hp hN ha hEta hRad theta hr hi
  have hNegId : ∀ r : ℝ, HasDerivAt (fun s : ℝ => -s) (-1) r := by
    intro r
    have hRaw := (hasDerivAt_id r).neg
    rw [hasDerivAt_iff_hasFDerivAt]
    apply HasFDerivAt.of_isLittleOTVS
    exact hRaw.hasFDerivAt.isLittleOTVS.congr_left fun s => by
      simp only [Pi.neg_apply, id_def, ContinuousLinearMap.toSpanSingleton_apply, smul_eq_mul]
  have hNegFirst : ∀ r : ℝ, r < 0 → -R < r → HasDerivAt Z (-H (-r)) r := by
    intro r hr hi
    have hpR : -r < R := by linarith
    have hRaw := (hPosFirst (-r) (neg_pos.mpr hr) hpR).comp
      (h := fun s : ℝ => -s) r (hNegId r)
    have hCoefficient : H (-r) * (-1) = -H (-r) := by ring
    rw [hasDerivAt_iff_hasFDerivAt]
    apply HasFDerivAt.of_isLittleOTVS
    exact (hRaw.congr_deriv hCoefficient).hasFDerivAt.isLittleOTVS.congr_left fun s => by
      simp only [Function.comp_apply, ContinuousLinearMap.toSpanSingleton_apply, smul_eq_mul]
      rw [hEven s, hEven r]
  have hInterval : ∀ᶠ r in 𝓝 (0 : ℝ), r ∈ S := by
    apply isOpen_Ioo.mem_nhds
    exact ⟨by linarith, hR⟩
  have hRightRatio : Tendsto (fun r : ℝ => H r / r) (𝓝[>] (0 : ℝ)) (𝓝 m) := by
    have hRaw := hCenterData.2.tendsto_slope_zero_right
    have hFunction : (fun r : ℝ => r⁻¹ • (H (0 + r) - H 0)) =
        (fun r : ℝ => H r / r) := by
      funext r
      simp only [zero_add, hCenterData.1, sub_zero, smul_eq_mul, div_eq_mul_inv]
      ring
    rw [hFunction] at hRaw
    exact hRaw
  have hNegToRight : Tendsto (fun r : ℝ => -r)
      (𝓝[<] (0 : ℝ)) (𝓝[>] (0 : ℝ)) := by
    apply tendsto_nhdsWithin_iff.mpr
    constructor
    · have hNegCont : ContinuousAt (fun r : ℝ => -r) (0 : ℝ) := continuous_neg.continuousAt
      simpa only [neg_zero] using hNegCont.tendsto.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with r hr
      change r < 0 at hr
      change 0 < -r
      exact neg_pos.mpr hr
  -- Both slopes concern the literal derivative of the actual matched ray.
  have hSlopeRight : Tendsto (slope (deriv Z) (0 : ℝ))
      (𝓝[>] (0 : ℝ)) (𝓝 m) := by
    apply Tendsto.congr' _ hRightRatio
    filter_upwards [hInterval.filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin] with r hi hr
    change 0 < r at hr
    rw [slope_def_field, hZPrime0, sub_zero, sub_zero, (hPosFirst r hr hi.2).deriv]
  have hSlopeLeft : Tendsto (slope (deriv Z) (0 : ℝ))
      (𝓝[<] (0 : ℝ)) (𝓝 m) := by
    have hRaw := hRightRatio.comp hNegToRight
    apply Tendsto.congr' _ hRaw
    filter_upwards [hInterval.filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin] with r hi hr
    change r < 0 at hr
    simp only [Function.comp_apply]
    rw [slope_def_field, hZPrime0, sub_zero, sub_zero, (hNegFirst r hr hi.1).deriv]
    simp only [div_neg, neg_div]
  have hSecondCenterRaw : HasDerivAt (deriv Z) m 0 :=
    hasDerivAt_iff_tendsto_slope_left_right.mpr ⟨hSlopeLeft, hSlopeRight⟩
  have hSecondCenter : HasDerivAt (deriv Z) m 0 := by
    rw [hasDerivAt_iff_hasFDerivAt]
    exact HasFDerivAt.of_isLittleOTVS hSecondCenterRaw.hasFDerivAt.isLittleOTVS
  have hSecond0 : deriv (deriv Z) 0 = m := hSecondCenter.deriv
  -- The original kernel relation at the center pays the physical reaction coefficient.
  have hShape0 : rho 0 = (W 0) ^ (params.p - 1) * eta 0 := by
    change (Metric.ball (0 : Space params.N) 1).indicator
      (fun x => (W x) ^ (params.p - 1) * eta x) (0 • theta.1) = _
    rw [zero_smul]
    have hBall : (0 : Space params.N) ∈ Metric.ball (0 : Space params.N) 1 := by
      simp only [Metric.mem_ball, dist_self]
      norm_num
    exact indicator_of_mem hBall _
  have hSource0 : a 0 * Z 0 = params.p * Lp * rho 0 := by
    have hx : ‖(0 : Space params.N)‖ ≤ 1 := by simp only [norm_zero]; norm_num
    have hRaw := original_matched_kernel_density_source w hu hp hN ha theta hKernel hx
    calc
      a 0 * Z 0 = deriv G (potential params u 0) *
          originalEulerianPotentialJet (params := params) w eta theta.1 0 := by
        simp only [a, matchedJacobiCoefficient, Z, matchedNewtonRay, G, zero_smul]
      _ = Lp * (params.p * (W 0) ^ (params.p - 1) * eta 0) := by
        simpa only [zero_smul, smul_zero, norm_zero, mul_zero, zero_mul, sub_zero, Lp, W, G] using hRaw
      _ = params.p * Lp * rho 0 := by rw [hShape0]; ring
  have hFinalCoefficient : m = -(a 0 * Z 0) / (params.N : ℝ) := by
    rw [hSource0]
  -- Center continuity of a is derived from the actual interior potential level,
  -- not from continuity of the physical zero-exterior density at its jump.
  have hVCont : Continuous V :=
    (hu.isSolution.potential_continuous hu.isAdmissible).comp (continuous_id.smul continuous_const)
  have hCenterLevel : jumpLevel params.p params.q ≤ V 0 := by
    have hx : ‖(0 : Space params.N)‖ ≤ w.supportRadius := by
      simpa only [norm_zero] using hR.le
    have hRaw := ground_potential_ge_level_closed w hu hp hx
    simpa only [V, zero_smul] using hRaw
  have hCut := (trialCutoff_lt_beta hp hu.isAdmissible.q_gt_p).trans_le hCenterLevel
  have hSmooth : ContDiffAt ℝ ∞ G (V 0) :=
    trialDensity_contDiffAt hp hu.isAdmissible.q_gt_p hCut
  have hAGrad : ContinuousAt (deriv G) (V 0) :=
    (hSmooth.derivWithin (m := 0) (by simp)).continuousAt
  have hA0 : ContinuousAt a (0 : ℝ) := by
    have hFunction : deriv G ∘ V = (fun r : ℝ => deriv G (V r)) := rfl
    change ContinuousAt (fun r : ℝ => deriv G (V r)) 0
    rw [← hFunction]
    exact hAGrad.comp (f := V) (x := 0) hVCont.continuousAt
  have hEValue : -((params.N : ℝ) - 1) * m - a 0 * Z 0 = m := by
    rw [hSource0]
    dsimp only [m]
    field_simp [hNpos.ne']
    <;> ring
  have hERight : Tendsto E (𝓝[>] (0 : ℝ)) (𝓝 m) := by
    have hConst : Tendsto (fun _ : ℝ => -((params.N : ℝ) - 1))
        (𝓝[>] (0 : ℝ)) (𝓝 (-((params.N : ℝ) - 1))) := tendsto_const_nhds
    have hRaw := (hConst.mul hRightRatio).sub
      ((hA0.tendsto.mono_left nhdsWithin_le_nhds).mul
        (hZCont.continuousAt.tendsto.mono_left nhdsWithin_le_nhds))
    rw [hEValue] at hRaw
    exact hRaw
  have hPosSecond : ∀ r : ℝ, 0 < r → r < R → HasDerivAt (deriv Z) (E r) r := by
    intro r hr hi
    have hFirst := hPosFirst r hr hi
    have hRaw := original_matchedNewtonRay_hasDerivAt_deriv_interior
      w hu hp hN ha hEta hRad theta hZero hKernel hr hi
    have hCoefficient : -((params.N : ℝ) - 1) / r * deriv Z r - a r * Z r = E r := by
      rw [hFirst.deriv]
      dsimp only [E]
      ring
    rw [hasDerivAt_iff_hasFDerivAt]
    exact HasFDerivAt.of_isLittleOTVS
      (hRaw.congr_deriv hCoefficient).hasFDerivAt.isLittleOTVS
  have hNegSecond : ∀ r : ℝ, r < 0 → -R < r → HasDerivAt (deriv Z) (E (-r)) r := by
    intro r hr hi
    have hpR : -r < R := by linarith
    have hRaw := ((hPosSecond (-r) (neg_pos.mpr hr) hpR).comp
      (h := fun s : ℝ => -s) r (hNegId r)).neg
    have hCoefficient : -(E (-r) * (-1)) = E (-r) := by ring
    have hReflected : HasDerivAt (fun s : ℝ => -deriv Z (-s)) (E (-r)) r := by
      rw [hasDerivAt_iff_hasFDerivAt]
      apply HasFDerivAt.of_isLittleOTVS
      exact (hRaw.congr_deriv hCoefficient).hasFDerivAt.isLittleOTVS.congr_left fun s => by
        simp only [Pi.neg_apply, Function.comp_apply,
          ContinuousLinearMap.toSpanSingleton_apply, smul_eq_mul]
    have heq : deriv Z =ᶠ[𝓝 r] (fun s : ℝ => -deriv Z (-s)) := by
      filter_upwards [eventually_lt_nhds hr, eventually_gt_nhds hi] with s hs hsi
      rw [(hNegFirst s hs hsi).deriv,
        (hPosFirst (-s) (neg_pos.mpr hs) (by linarith)).deriv]
    have hTransport := hReflected.congr_of_eventuallyEq heq
    rw [hasDerivAt_iff_hasFDerivAt]
    exact HasFDerivAt.of_isLittleOTVS hTransport.hasFDerivAt.isLittleOTVS
  have hD2Right : Tendsto (deriv (deriv Z)) (𝓝[>] (0 : ℝ)) (𝓝 m) := by
    apply Tendsto.congr' _ hERight
    filter_upwards [hInterval.filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin] with r hi hr
    change 0 < r at hr
    exact (hPosSecond r hr hi.2).deriv.symm
  have hD2Left : Tendsto (deriv (deriv Z)) (𝓝[<] (0 : ℝ)) (𝓝 m) := by
    have hRaw := hD2Right.comp hNegToRight
    apply Tendsto.congr' _ hRaw
    filter_upwards [hInterval.filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin] with r hi hr
    change r < 0 at hr
    simp only [Function.comp_apply]
    rw [(hNegSecond r hr hi.1).deriv,
      (hPosSecond (-r) (neg_pos.mpr hr) (by linarith [hi.1] : -r < R)).deriv]
  have hD2CenterCont : ContinuousAt (deriv (deriv Z)) (0 : ℝ) := by
    apply continuousAt_iff_continuous_left'_right'.mpr
    constructor
    · change Tendsto (deriv (deriv Z)) (𝓝[<] (0 : ℝ)) (𝓝 (deriv (deriv Z) 0))
      rw [hSecond0]
      exact hD2Left
    · change Tendsto (deriv (deriv Z)) (𝓝[>] (0 : ℝ)) (𝓝 (deriv (deriv Z) 0))
      rw [hSecond0]
      exact hD2Right
  have hACont := original_matchedJacobiCoefficient_continuousOn w hu hp theta
  have hECont : ∀ r : ℝ, 0 < r → r < R → ContinuousAt E r := by
    intro r hr hi
    have hH : ContinuousAt H r :=
      (original_matchedNewtonFirstDerivative_hasDerivAt
        w hu hp hN ha hEta hRad theta hZero hKernel hr hi).continuousAt
    have hA : ContinuousAt a r := hACont.continuousAt (Icc_mem_nhds hr hi)
    exact (continuousAt_const.mul (hH.div continuousAt_id hr.ne')).sub
      (hA.mul hZCont.continuousAt)
  have hD2PosCont : ∀ r : ℝ, 0 < r → r < R → ContinuousAt (deriv (deriv Z)) r := by
    intro r hr hi
    apply (hECont r hr hi).congr_of_eventuallyEq
    filter_upwards [eventually_gt_nhds hr, eventually_lt_nhds hi] with s hs hsi
    exact (hPosSecond s hs hsi).deriv
  have hD2NegCont : ∀ r : ℝ, r < 0 → -R < r → ContinuousAt (deriv (deriv Z)) r := by
    intro r hr hi
    have hpR : -r < R := by linarith
    have hReflected : ContinuousAt ((deriv (deriv Z)) ∘ (fun s : ℝ => -s)) r :=
      (hD2PosCont (-r) (neg_pos.mpr hr) hpR).comp
        (f := fun s : ℝ => -s) (x := r) continuous_neg.continuousAt
    apply hReflected.congr_of_eventuallyEq
    filter_upwards [eventually_lt_nhds hr, eventually_gt_nhds hi] with s hs hsi
    simp only [Function.comp_apply]
    rw [(hNegSecond s hs hsi).deriv,
      (hPosSecond (-s) (neg_pos.mpr hs) (by linarith : -s < R)).deriv]
  have hD2Cont : ContinuousOn (deriv (deriv Z)) S := by
    apply continuousOn_of_forall_continuousAt
    intro r hr
    rcases lt_trichotomy r 0 with hn | hz | hpR
    · exact hD2NegCont r hn hr.1
    · subst r
      exact hD2CenterCont
    · exact hD2PosCont r hpR hr.2
  have hDiff : DifferentiableOn ℝ Z S := by
    intro r hr
    rcases lt_trichotomy r 0 with hn | hz | hpR
    · exact (hNegFirst r hn hr.1).differentiableAt.differentiableWithinAt
    · subst r
      exact hZCenter.differentiableAt.differentiableWithinAt
    · exact (hPosFirst r hpR hr.2).differentiableAt.differentiableWithinAt
  have hDiffPrime : DifferentiableOn ℝ (deriv Z) S := by
    intro r hr
    rcases lt_trichotomy r 0 with hn | hz | hpR
    · exact (hNegSecond r hn hr.1).differentiableAt.differentiableWithinAt
    · subst r
      exact hSecondCenter.differentiableAt.differentiableWithinAt
    · exact (hPosSecond r hpR hr.2).differentiableAt.differentiableWithinAt
  have hC1Prime : ContDiffOn ℝ 1 (deriv Z) S := by
    apply (contDiffOn_succ_iff_deriv_of_isOpen (n := 0) isOpen_Ioo).mpr
    exact ⟨hDiffPrime, by simp, contDiffOn_zero.mpr hD2Cont⟩
  have hC2 : ContDiffOn ℝ 2 Z S := by
    apply (contDiffOn_succ_iff_deriv_of_isOpen (n := 1) isOpen_Ioo).mpr
    exact ⟨hDiff, by simp, hC1Prime⟩
  have hFinal : HasDerivAt (deriv Z) (-(a 0 * Z 0) / (params.N : ℝ)) 0 := by
    rw [hasDerivAt_iff_hasFDerivAt]
    exact HasFDerivAt.of_isLittleOTVS
      (hSecondCenter.congr_deriv hFinalCoefficient).hasFDerivAt.isLittleOTVS
  exact ⟨hC2, hFinal⟩

end TfcTf000.Pgt2NearNewton
end
end
