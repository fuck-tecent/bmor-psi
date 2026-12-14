import Conjectures.Tfc.Tf010.NewtonCompactPohozaev
import Conjectures.Tfc.Tf010.NewtonKernelCenterEndpoint
import Conjectures.Tfc.Tf010.NewtonKernelSign
import Conjectures.Tfc.Tf010.Pgt2NearNewtonMatchedInverse
import Mathlib.Tactic

-- Adapted from the Goldbach Proofs TFC v4.32.1 reference archive.

section

noncomputable section
open MeasureTheory Set Filter
open scoped Topology ENNReal ContDiff NNReal

namespace TfcTf000.Pgt2NearNewton

open TfcTf000.RadialBoundary TfcTf000.BoundaryScalar TfcTf000.OriginalPositiveInverse
open TfcTf000.NewtonRepresentation TfcTf000.NewtonDifferentiation TfcTf000.NewtonInterior
open TfcTf000.NewtonCompact TfcTf000.NewtonReaction TfcTf000.NewtonCenterSecond TfcTf000.NewtonRadial
open TfcTf000.NewtonInverseRadius TfcTf000.NewtonInverseEquation TfcTf000.NewtonInverseEndpoint
open TfcTf000.NewtonPrimitive TfcTf000.NewtonLevelPohozaev TfcTf000.NewtonPohozaev
open TfcTf000.NewtonSourceSigns TfcTf000.NewtonCompactPohozaev TfcTf000.NewtonKernelCenterEndpoint
open TfcTf000.NewtonKernelInverse TfcTf000.NewtonKernelPohozaev

private theorem original_pgt2_radialJ_scaled_tendsto_center {params : Parameters} {u : Profile params.N}
    (w : WeakRadialWitness u) (hu : IsGroundState params u) (hp : 2 < params.p)
    (hN : 3 ≤ params.N) (ha : params.alpha = 2)
    (theta : UnitSphere params.N) :
    Tendsto (fun r : ℝ => actualRadialJ params u theta r / r ^ ((params.N : ℝ) + 2))
      (𝓝[>] 0) (𝓝 ((sourceReaction params (potential params u 0)) ^ 2 *
        sourcePhi params (potential params u 0) / ((params.N : ℝ) * ((params.N : ℝ) + 2)))) := by
  have hn := hu.isAdmissible.N_pos_real
  have hSupport : 0 < w.supportRadius := w.supportRadius_pos hu.isAdmissible hu.isSolution hp
  have hInside : ∀ᶠ r : ℝ in 𝓝[>] 0, r < w.supportRadius :=
    (eventually_lt_nhds hSupport).filter_mono nhdsWithin_le_nhds
  have hA := ground_center_above_sourceLevel hu hN ha w theta
  have hray : Continuous (fun r : ℝ => r • theta.1) := by fun_prop
  have hV : Tendsto (rayPotential params u theta) (𝓝[>] (0 : ℝ))
      (𝓝 (potential params u 0)) := by
    change Tendsto (fun r : ℝ => potential params u (r • theta.1)) (𝓝[>] 0)
      (𝓝 (potential params u 0))
    have hc : ContinuousAt (fun r : ℝ => potential params u (r • theta.1)) 0 :=
      ((hu.isSolution.potential_continuous hu.isAdmissible).comp hray).continuousAt
    simpa only [zero_smul] using hc.tendsto.mono_left nhdsWithin_le_nhds
  have hPhi := (sourcePhi_continuousAt hu.isAdmissible hA).tendsto.comp hV
  have hwr : Tendsto (fun r : ℝ => radialSpeed params u theta r / r) (𝓝[>] 0)
      (𝓝 (sourceReaction params (potential params u 0) / (params.N : ℝ))) := by
    change Tendsto (fun r : ℝ => -deriv (fun t : ℝ => potential params u (t • theta.1)) r / r)
      (𝓝[>] 0) (𝓝 (sourceReaction params (potential params u 0) / (params.N : ℝ)))
    simpa only [neg_div, neg_neg] using (ground_deriv_div_tendsto_center_reaction hu hN ha w theta).neg
  have hdiv := ((hwr.pow 2).mul hPhi).const_mul
    ((params.N : ℝ) / ((params.N : ℝ) + 2))
  have hcoeff : (params.N : ℝ) / ((params.N : ℝ) + 2) *
      ((sourceReaction params (potential params u 0) / (params.N : ℝ)) ^ 2 *
        sourcePhi params (potential params u 0)) =
      (sourceReaction params (potential params u 0)) ^ 2 * sourcePhi params (potential params u 0) /
        ((params.N : ℝ) * ((params.N : ℝ) + 2)) := by
    field_simp [hn.ne', (by linarith : (params.N : ℝ) + 2 ≠ 0)] <;> ring
  rw [hcoeff] at hdiv
  have hratio : Tendsto (fun r : ℝ =>
      ((params.N : ℝ) * r ^ ((params.N : ℝ) - 1) * (radialSpeed params u theta r) ^ 2 *
        sourcePhi params (rayPotential params u theta r)) /
      (((params.N : ℝ) + 2) * r ^ ((params.N : ℝ) + 1))) (𝓝[>] 0)
      (𝓝 ((sourceReaction params (potential params u 0)) ^ 2 *
        sourcePhi params (potential params u 0) / ((params.N : ℝ) * ((params.N : ℝ) + 2)))) := by
    apply hdiv.congr'
    filter_upwards [self_mem_nhdsWithin] with r hr
    replace hr : 0 < r := mem_Ioi.mp hr
    dsimp only [Function.comp_apply]
    have hp : r ^ ((params.N : ℝ) + 1) = r ^ ((params.N : ℝ) - 1) * r ^ (2 : ℕ) := by
      rw [← Real.rpow_natCast r 2, ← Real.rpow_add hr]
      congr 1
      ring
    rw [hp]
    field_simp [hr.ne', hn.ne', (by linarith : (params.N : ℝ) + 2 ≠ 0),
      (Real.rpow_pos_of_pos hr ((params.N : ℝ) - 1)).ne'] <;> ring
  have hJ : Tendsto (actualRadialJ params u theta) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    simpa only [ground_radialJ_center hu hN theta] using
      (ground_radialJ_continuousAt_center hu hN ha w theta).tendsto.mono_left nhdsWithin_le_nhds
  have hg : Tendsto (fun r : ℝ => r ^ ((params.N : ℝ) + 2)) (𝓝[>] 0) (𝓝 0) := by
    have hc : ContinuousAt (fun r : ℝ => r ^ ((params.N : ℝ) + 2)) 0 :=
      continuousAt_id.rpow_const (Or.inr (by linarith : 0 ≤ (params.N : ℝ) + 2))
    simpa only [Real.zero_rpow (by linarith : (params.N : ℝ) + 2 ≠ 0)] using
      hc.tendsto.mono_left nhdsWithin_le_nhds
  apply HasDerivAt.lhopital_zero_nhdsGT _ _ _ hJ hg hratio
  · filter_upwards [self_mem_nhdsWithin, hInside] with r hr hi
    exact ground_radialJ_hasDerivAt hu hN ha w theta (mem_Ioi.mp hr) (Or.inr hi)
  · filter_upwards [self_mem_nhdsWithin] with r hr
    replace hr : 0 < r := mem_Ioi.mp hr
    simpa only [show ((params.N : ℝ) + 2) - 1 = (params.N : ℝ) + 1 by ring] using
      Real.hasDerivAt_rpow_const (x := r) (p := (params.N : ℝ) + 2) (Or.inl hr.ne')
  · filter_upwards [self_mem_nhdsWithin] with r hr
    exact mul_ne_zero (by linarith : (params.N : ℝ) + 2 ≠ 0)
      (Real.rpow_pos_of_pos hr _).ne'

private theorem original_pgt2_inverseY_scaled_tendsto_center {params : Parameters} {u : Profile params.N}
    (w : WeakRadialWitness u) (hu : IsGroundState params u) (hp : 2 < params.p)
    (hN : 3 ≤ params.N) (ha : params.alpha = 2)
    (theta : UnitSphere params.N) :
    Tendsto (fun t : ℝ => actualInverseY params u theta t /
      (inverseRadius params u theta t) ^ 2)
      (𝓝[<] potential params u 0) (𝓝 (sourceReaction params (potential params u 0) *
        sourcePhi params (potential params u 0) / ((params.N : ℝ) + 2))) := by
  have hn := hu.isAdmissible.N_pos_real
  have hA := ground_center_above_sourceLevel hu hN ha w theta
  have hF := sourceReaction_pos hu.isAdmissible hA
  have hRight : Tendsto (inverseRadius params u theta)
      (𝓝[<] potential params u 0) (𝓝[>] (0 : ℝ)) := by
    apply tendsto_nhdsWithin_iff.mpr
    refine ⟨ground_inverseRadius_tendsto_center hu hN ha w theta, ?_⟩
    have hAp := hu.isSolution.potential_pos hu.isAdmissible (0 : Space params.N)
    filter_upwards [self_mem_nhdsWithin,
      (eventually_gt_nhds hAp).filter_mono nhdsWithin_le_nhds] with t ht ht0
    exact ground_inverseRadius_pos hu w theta ht0 (mem_Iio.mp ht)
  have hd := ((original_pgt2_radialJ_scaled_tendsto_center w hu hp hN ha theta).comp
    (hRight)).div
    (ground_inverseSpeed_div_radius_tendsto_center hu hN ha w theta) (div_pos hF hn).ne'
  have hcoeff : ((sourceReaction params (potential params u 0)) ^ 2 *
      sourcePhi params (potential params u 0) / ((params.N : ℝ) * ((params.N : ℝ) + 2))) /
      (sourceReaction params (potential params u 0) / (params.N : ℝ)) =
      sourceReaction params (potential params u 0) * sourcePhi params (potential params u 0) /
        ((params.N : ℝ) + 2) := by
    field_simp [hF.ne', hn.ne', (by linarith : (params.N : ℝ) + 2 ≠ 0)] <;> ring
  rw [hcoeff] at hd
  apply hd.congr'
  have hAp := hu.isSolution.potential_pos hu.isAdmissible (0 : Space params.N)
  filter_upwards [self_mem_nhdsWithin,
    (eventually_gt_nhds hAp).filter_mono nhdsWithin_le_nhds,
    (eventually_gt_nhds hA).filter_mono nhdsWithin_le_nhds] with t ht ht0 hsl
  have hr := (ground_inverseRadius_pos hu w theta ht0 ht).ne'
  have hw := (ground_inverseSpeed_pos hu hN ha w theta ht0 ht).ne'
  rw [← ground_inverseJ_div_mass hu hN ha w theta hsl ht]
  change (actualRadialJ params u theta (inverseRadius params u theta t) /
      (inverseRadius params u theta t) ^ ((params.N : ℝ) + 2)) /
      (inverseSpeed params u theta t / inverseRadius params u theta t) =
    (actualRadialJ params u theta (inverseRadius params u theta t) /
      ((inverseRadius params u theta t) ^ ((params.N : ℝ) - 1) * inverseSpeed params u theta t)) /
      (inverseRadius params u theta t) ^ 2
  have hp : (inverseRadius params u theta t) ^ ((params.N : ℝ) + 2) =
      (inverseRadius params u theta t) ^ ((params.N : ℝ) - 1) *
        (inverseRadius params u theta t) ^ (3 : ℕ) := by
    rw [← Real.rpow_natCast _ 3, ← Real.rpow_add (ground_inverseRadius_pos hu w theta ht0 ht)]
    congr 1
    ring
  rw [hp]
  field_simp [hr, hw, (Real.rpow_pos_of_pos (ground_inverseRadius_pos hu w theta ht0 ht) _).ne'] <;> ring

theorem original_normalizedMatchedNewtonRay_deriv_div_tendsto_center {params : Parameters} {u : Profile params.N}
    (w : WeakRadialWitness u) (hu : IsGroundState params u) (hp : 2 < params.p)
    (hN : 3 ≤ params.N) (ha : params.alpha = 2)
    {eta : Profile params.N}
    (hEta : ContinuousOn eta (Metric.closedBall (0 : Space params.N) 1))
    (hRad : ∀ x y : Space params.N, ‖x‖ ≤ 1 → ‖y‖ ≤ 1 → ‖x‖ = ‖y‖ → eta x = eta y)
    (theta : UnitSphere params.N) (hZero : eta theta.1 = 0)
    (hKernel : EqOn eta (matchedProfileDerivative (params := params) w eta theta.1)
      (Metric.closedBall (0 : Space params.N) 1))
    (hCenter : matchedNewtonRay (params := params) w eta theta 0 ≠ 0) :
    Tendsto (fun r : ℝ => deriv (normalizedMatchedNewtonRay (params := params) w eta theta) r / r)
      (𝓝[>] 0) (𝓝 (-deriv (sourceReaction params) (potential params u 0) / (params.N : ℝ))) := by
  let z : ℝ → ℝ := normalizedMatchedNewtonRay (params := params) w eta theta
  have hData := original_normalizedMatchedNewtonRay_data
    w hu hp hN ha hEta hRad theta hZero hKernel hCenter
  have hFirst : HasDerivAt z 0 0 := hData.2.2.2.1
  have hSecond : HasDerivAt (deriv z)
      (-matchedJacobiCoefficient (params := params) w theta 0 / (params.N : ℝ)) 0 :=
    hData.2.2.2.2
  have hAtZero : deriv z 0 = 0 := hFirst.deriv
  have hAbove := ground_center_above_sourceLevel hu hN ha w theta
  have hJump : jumpLevel params.p params.q < potential params u 0 := by
    simpa only [sourceLevel, compactLevel, if_neg (not_lt.mpr hp.le),
      if_neg (ne_of_gt hp), jumpLevel] using hAbove
  have hCoefficient : matchedJacobiCoefficient (params := params) w theta 0 =
      deriv (sourceReaction params) (potential params u 0) := by
    simp only [matchedJacobiCoefficient, zero_smul]
    exact (newtonSourceReaction_deriv_eq_trialDensity hp hu.isAdmissible.q_gt_p hJump).symm
  have hSlope := hSecond.tendsto_slope_zero_right
  have hFunction : (fun r : ℝ => r⁻¹ • (deriv z (0 + r) - deriv z 0)) =
      (fun r : ℝ => deriv z r / r) := by
    funext r
    simp only [zero_add, hAtZero, sub_zero, smul_eq_mul, div_eq_mul_inv, mul_comm]
  rw [hFunction, hCoefficient] at hSlope
  exact hSlope

theorem original_matchedInverseVariationSlope_scaled_tendsto_center {params : Parameters} {u : Profile params.N}
    (w : WeakRadialWitness u) (hu : IsGroundState params u) (hp : 2 < params.p)
    (hN : 3 ≤ params.N) (ha : params.alpha = 2)
    {eta : Profile params.N}
    (hEta : ContinuousOn eta (Metric.closedBall (0 : Space params.N) 1))
    (hRad : ∀ x y : Space params.N, ‖x‖ ≤ 1 → ‖y‖ ≤ 1 → ‖x‖ = ‖y‖ → eta x = eta y)
    (theta : UnitSphere params.N) (hZero : eta theta.1 = 0)
    (hKernel : EqOn eta (matchedProfileDerivative (params := params) w eta theta.1)
      (Metric.closedBall (0 : Space params.N) 1))
    (hCenter : matchedNewtonRay (params := params) w eta theta 0 ≠ 0) :
    Tendsto (fun t : ℝ => (inverseRadius params u theta t) ^ 3 *
      matchedInverseVariationSlope (params := params) w eta theta t)
      (𝓝[<] potential params u 0)
      (𝓝 ((params.N : ℝ) ^ 2 / (sourceReaction params (potential params u 0)) ^ 2)) := by
  let A : ℝ := potential params u 0
  let R : ℝ → ℝ := inverseRadius params u theta
  let W : ℝ → ℝ := inverseSpeed params u theta
  let F : ℝ → ℝ := sourceReaction params
  let z : ℝ → ℝ := normalizedMatchedNewtonRay (params := params) w eta theta
  let Z : ℝ → ℝ := fun t => z (R t)
  let D : ℝ → ℝ := fun t => normalizedMatchedNewtonInnerDerivative (params := params) w eta theta (R t)
  have hData := original_normalizedMatchedNewtonRay_data
    w hu hp hN ha hEta hRad theta hZero hKernel hCenter
  have hInner := original_normalizedMatchedNewtonInnerDerivative_data
    w hu hp hN ha hEta hRad theta hZero hKernel hCenter
  have hn := hu.isAdmissible.N_pos_real
  have hAbove := ground_center_above_sourceLevel hu hN ha w theta
  have hFA : 0 < F A := sourceReaction_pos hu.isAdmissible hAbove
  have hR := ground_inverseRadius_tendsto_center hu hN ha w theta
  have hLevel : sourceLevel params = compactLevel params := by
    simp only [sourceLevel, if_neg (not_lt.mpr hp.le)]
  have hInnerEq : ∀ᶠ t in 𝓝[<] A, D t = deriv z (R t) := by
    have hAp := hu.isSolution.potential_pos hu.isAdmissible (0 : Space params.N)
    filter_upwards [self_mem_nhdsWithin,
      (eventually_gt_nhds hAp).filter_mono nhdsWithin_le_nhds,
      (eventually_gt_nhds hAbove).filter_mono nhdsWithin_le_nhds] with t ht ht0 hts
    have hr : 0 < R t := ground_inverseRadius_pos hu w theta ht0 (mem_Iio.mp ht)
    have hi : R t < w.supportRadius := ground_inverseRadius_lt_support hu hN ha w hp.le theta
      (hLevel ▸ hts) (mem_Iio.mp ht)
    exact hInner.2.1 (R t) ⟨hr, hi⟩
  have hZ : Tendsto Z (𝓝[<] A) (𝓝 1) := by
    simpa only [hData.2.2.1, Function.comp_def] using hData.1.continuousAt.tendsto.comp hR
  have hDeriv : Tendsto (fun t : ℝ => deriv z (R t)) (𝓝[<] A) (𝓝 0) := by
    have hAtZero : deriv z 0 = 0 := hData.2.2.2.1.deriv
    have hLimit : Tendsto (fun t : ℝ => deriv z (R t)) (𝓝[<] A) (𝓝 (deriv z 0)) :=
      hData.2.2.2.2.continuousAt.tendsto.comp hR
    rw [hAtZero] at hLimit
    exact hLimit
  have hD : Tendsto D (𝓝[<] A) (𝓝 0) := by
    apply hDeriv.congr'
    filter_upwards [hInnerEq] with t ht
    exact ht.symm
  have hFl : Tendsto F (𝓝[<] A) (𝓝 (F A)) :=
    (sourceReaction_hasDerivAt hu.isAdmissible hAbove).continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  have hRW := (ground_inverseSpeed_div_radius_tendsto_center hu hN ha w theta).inv₀
    (div_pos hFA hn).ne'
  simp only [inv_div] at hRW
  change Tendsto (fun t : ℝ => R t / W t) (𝓝[<] A) (𝓝 ((params.N : ℝ) / F A)) at hRW
  have hd := ((((hR.mul hD).neg).mul (hRW.pow 2)).sub
    ((hZ.mul (hRW.pow 2)).const_mul ((params.N : ℝ) - 1))).add
      ((hFl.mul hZ).mul (hRW.pow 3))
  have hc : -(0 * 0) * ((params.N : ℝ) / F A) ^ 2 -
      ((params.N : ℝ) - 1) * (1 * ((params.N : ℝ) / F A) ^ 2) +
      (F A * 1) * ((params.N : ℝ) / F A) ^ 3 = (params.N : ℝ) ^ 2 / (F A) ^ 2 := by
    field_simp [hFA.ne'] <;> ring
  change Tendsto _ (𝓝[<] A) (𝓝 (-(0 * 0) * ((params.N : ℝ) / F A) ^ 2 -
    ((params.N : ℝ) - 1) * (1 * ((params.N : ℝ) / F A) ^ 2) +
    (F A * 1) * ((params.N : ℝ) / F A) ^ 3)) at hd
  rw [hc] at hd
  apply hd.congr'
  have hAp := hu.isSolution.potential_pos hu.isAdmissible (0 : Space params.N)
  filter_upwards [self_mem_nhdsWithin,
    (eventually_gt_nhds hAp).filter_mono nhdsWithin_le_nhds] with t ht ht0
  have hr : R t ≠ 0 := (ground_inverseRadius_pos hu w theta ht0 (mem_Iio.mp ht)).ne'
  have hw : W t ≠ 0 := (ground_inverseSpeed_pos hu hN ha w theta ht0 (mem_Iio.mp ht)).ne'
  change -(R t * D t) * (R t / W t) ^ 2 -
      ((params.N : ℝ) - 1) * (Z t * (R t / W t) ^ 2) +
      (F t * Z t) * (R t / W t) ^ 3 =
    (R t) ^ 3 * inverseJacobiSlope (params.N : ℝ) R W F Z D t
  dsimp only [inverseJacobiSlope]
  field_simp [hr, hw] <;> ring

theorem original_matchedInverseVariationPohozaev_tendsto_center {params : Parameters} {u : Profile params.N}
    (w : WeakRadialWitness u) (hu : IsGroundState params u) (hp : 2 < params.p)
    (hN : 3 ≤ params.N) (ha : params.alpha = 2)
    {eta : Profile params.N}
    (hEta : ContinuousOn eta (Metric.closedBall (0 : Space params.N) 1))
    (hRad : ∀ x y : Space params.N, ‖x‖ ≤ 1 → ‖y‖ ≤ 1 → ‖x‖ = ‖y‖ → eta x = eta y)
    (theta : UnitSphere params.N) (hZero : eta theta.1 = 0)
    (hKernel : EqOn eta (matchedProfileDerivative (params := params) w eta theta.1)
      (Metric.closedBall (0 : Space params.N) 1))
    (hCenter : matchedNewtonRay (params := params) w eta theta 0 ≠ 0) :
    Tendsto (matchedInverseVariationPohozaev (params := params) w eta theta)
      (𝓝[<] potential params u 0)
      (𝓝 (2 * (params.N : ℝ) / ((params.N : ℝ) + 2) *
        sourcePhi params (potential params u 0))) := by
  let A : ℝ := potential params u 0
  let R : ℝ → ℝ := inverseRadius params u theta
  let W : ℝ → ℝ := inverseSpeed params u theta
  let F : ℝ → ℝ := sourceReaction params
  let K : ℝ → ℝ := sourceRatio params
  let z : ℝ → ℝ := normalizedMatchedNewtonRay (params := params) w eta theta
  let Z : ℝ → ℝ := fun t => z (R t)
  let D : ℝ → ℝ := fun t => normalizedMatchedNewtonInnerDerivative (params := params) w eta theta (R t)
  have hData := original_normalizedMatchedNewtonRay_data
    w hu hp hN ha hEta hRad theta hZero hKernel hCenter
  have hInner := original_normalizedMatchedNewtonInnerDerivative_data
    w hu hp hN ha hEta hRad theta hZero hKernel hCenter
  have hn := hu.isAdmissible.N_pos_real
  have hAbove := ground_center_above_sourceLevel hu hN ha w theta
  have hF := sourceReaction_pos hu.isAdmissible hAbove
  have hR := ground_inverseRadius_tendsto_center hu hN ha w theta
  have hW := ground_inverseSpeed_div_radius_tendsto_center hu hN ha w theta
  have hRW := hW.inv₀ (div_pos hF hn).ne'
  simp only [inv_div] at hRW
  have hLevel : sourceLevel params = compactLevel params := by
    simp only [sourceLevel, if_neg (not_lt.mpr hp.le)]
  have hInnerEq : ∀ᶠ t in 𝓝[<] A, D t = deriv z (R t) := by
    have hAp := hu.isSolution.potential_pos hu.isAdmissible (0 : Space params.N)
    filter_upwards [self_mem_nhdsWithin,
      (eventually_gt_nhds hAp).filter_mono nhdsWithin_le_nhds,
      (eventually_gt_nhds hAbove).filter_mono nhdsWithin_le_nhds] with t ht ht0 hts
    have hr : 0 < R t := ground_inverseRadius_pos hu w theta ht0 (mem_Iio.mp ht)
    have hi : R t < w.supportRadius := ground_inverseRadius_lt_support hu hN ha w hp.le theta
      (hLevel ▸ hts) (mem_Iio.mp ht)
    exact hInner.2.1 (R t) ⟨hr, hi⟩
  have hRight : Tendsto R (𝓝[<] A) (𝓝[>] (0 : ℝ)) := by
    apply tendsto_nhdsWithin_iff.mpr
    refine ⟨hR, ?_⟩
    have hAp := hu.isSolution.potential_pos hu.isAdmissible (0 : Space params.N)
    filter_upwards [self_mem_nhdsWithin,
      (eventually_gt_nhds hAp).filter_mono nhdsWithin_le_nhds] with t ht ht0
    exact ground_inverseRadius_pos hu w theta ht0 (mem_Iio.mp ht)
  have hZ : Tendsto Z (𝓝[<] A) (𝓝 1) := by
    simpa only [hData.2.2.1, Function.comp_def] using hData.1.continuousAt.tendsto.comp hR
  have hDeriv : Tendsto (fun t : ℝ => deriv z (R t)) (𝓝[<] A) (𝓝 0) := by
    have hAtZero : deriv z 0 = 0 := hData.2.2.2.1.deriv
    have hLimit : Tendsto (fun t : ℝ => deriv z (R t)) (𝓝[<] A) (𝓝 (deriv z 0)) :=
      hData.2.2.2.2.continuousAt.tendsto.comp hR
    rw [hAtZero] at hLimit
    exact hLimit
  have hD : Tendsto D (𝓝[<] A) (𝓝 0) := by
    apply hDeriv.congr'
    filter_upwards [hInnerEq] with t ht
    exact ht.symm
  have hDr := (original_normalizedMatchedNewtonRay_deriv_div_tendsto_center
    w hu hp hN ha hEta hRad theta hZero hKernel hCenter).comp hRight
  have hDW := hDr.div hW (div_pos hF hn).ne'
  have hDWcoeff : (-deriv F A / (params.N : ℝ)) / (F A / (params.N : ℝ)) =
      -deriv F A / F A := by
    field_simp [hF.ne', hn.ne'] <;> ring
  change Tendsto _ _ (𝓝 ((-deriv F A / (params.N : ℝ)) / (F A / (params.N : ℝ)))) at hDW
  rw [hDWcoeff] at hDW
  have hDoverW : Tendsto (fun t => D t / W t) (𝓝[<] A) (𝓝 (-deriv F A / F A)) := by
    apply hDW.congr'
    have hAp := hu.isSolution.potential_pos hu.isAdmissible (0 : Space params.N)
    filter_upwards [hInnerEq, self_mem_nhdsWithin,
      (eventually_gt_nhds hAp).filter_mono nhdsWithin_le_nhds] with t he ht ht0
    change (deriv z (R t) / R t) / (W t / R t) = D t / W t
    rw [he]
    have hr : R t ≠ 0 := (ground_inverseRadius_pos hu w theta ht0 (mem_Iio.mp ht)).ne'
    have hw : W t ≠ 0 := (ground_inverseSpeed_pos hu hN ha w theta ht0 (mem_Iio.mp ht)).ne'
    field_simp [hr, hw] <;> ring
  have hFl : Tendsto F (𝓝[<] A) (𝓝 (F A)) :=
    (sourceReaction_hasDerivAt hu.isAdmissible hAbove).continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  have hKl : Tendsto K (𝓝[<] A) (𝓝 (K A)) :=
    (sourceRatio_hasDerivAt hu.isAdmissible hAbove).continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  have hPhi : Tendsto (sourcePhi params) (𝓝[<] A) (𝓝 (sourcePhi params A)) :=
    (sourcePhi_continuousAt hu.isAdmissible hAbove).tendsto.mono_left nhdsWithin_le_nhds
  have hKprimeFunction :
      (fun t : ℝ => sourcePhi params t + ((params.N : ℝ) - 2) / (2 * (params.N : ℝ))) =
        deriv K := by
    funext t
    dsimp only [sourcePhi, K]
    ring
  have hKprimeValue : sourcePhi params A + ((params.N : ℝ) - 2) / (2 * (params.N : ℝ)) =
      deriv K A := congrFun hKprimeFunction A
  have hKpl : Tendsto (deriv K) (𝓝[<] A) (𝓝 (deriv K A)) := by
    have ht := hPhi.add (tendsto_const_nhds : Tendsto
      (fun _ : ℝ => ((params.N : ℝ) - 2) / (2 * (params.N : ℝ)))
      (𝓝[<] A) (𝓝 (((params.N : ℝ) - 2) / (2 * (params.N : ℝ)))))
    change Tendsto (fun t : ℝ => sourcePhi params t + ((params.N : ℝ) - 2) / (2 * (params.N : ℝ)))
      (𝓝[<] A) (𝓝 (sourcePhi params A + ((params.N : ℝ) - 2) / (2 * (params.N : ℝ)))) at ht
    rw [hKprimeFunction, hKprimeValue] at ht
    exact ht
  have hphys := ((((hR.mul hD).neg).add ((hRW.mul hFl).mul hZ)).add
    ((hDoverW.mul hKl).const_mul (params.N : ℝ))).sub
    ((hKpl.mul hZ).const_mul (params.N : ℝ))
  have hphyscoeff : -(0 * 0) + ((params.N : ℝ) / F A * F A) * 1 +
      (params.N : ℝ) * (-deriv F A / F A * K A) - (params.N : ℝ) * (deriv K A * 1) = 0 := by
    have he := (sourceRatio_hasDerivAt hu.isAdmissible hAbove).deriv
    change deriv K A = 1 - sourcePrimitive params A * deriv F A / (F A) ^ 2 at he
    have hFA : F A ≠ 0 := hF.ne'
    have hKAt : K A = sourcePrimitive params A / F A := rfl
    rw [he, hKAt]
    field_simp [hFA] <;> ring
  rw [hphyscoeff] at hphys
  have hfactor := ((hFl.mul hZ).div (hW.pow 2) (pow_ne_zero 2 (div_pos hF hn).ne')).sub
    ((hR.pow 2).mul hDoverW)
  have hfactorcoeff : F A * 1 / (F A / (params.N : ℝ)) ^ 2 - 0 ^ 2 * (-deriv F A / F A) =
      (params.N : ℝ) ^ 2 / F A := by
    field_simp [hF.ne', hn.ne'] <;> ring
  rw [hfactorcoeff] at hfactor
  have hY := original_pgt2_inverseY_scaled_tendsto_center w hu hp hN ha theta
  have hd := (hphys.add ((hPhi.mul hZ).const_mul (params.N : ℝ))).sub (hfactor.mul hY)
  have hfinal : 0 + (params.N : ℝ) * (sourcePhi params A * 1) -
      ((params.N : ℝ) ^ 2 / F A) * (F A * sourcePhi params A / ((params.N : ℝ) + 2)) =
      2 * (params.N : ℝ) / ((params.N : ℝ) + 2) * sourcePhi params A := by
    have hFA : F A ≠ 0 := hF.ne'
    field_simp [hFA, (by linarith : (params.N : ℝ) + 2 ≠ 0)] <;> ring
  change Tendsto _ _ (𝓝 (0 + (params.N : ℝ) * (sourcePhi params A * 1) -
    ((params.N : ℝ) ^ 2 / F A) * (F A * sourcePhi params A / ((params.N : ℝ) + 2)))) at hd
  rw [hfinal] at hd
  apply hd.congr'
  have hAp := hu.isSolution.potential_pos hu.isAdmissible (0 : Space params.N)
  filter_upwards [self_mem_nhdsWithin,
    (eventually_gt_nhds hAp).filter_mono nhdsWithin_le_nhds,
    (eventually_gt_nhds hAbove).filter_mono nhdsWithin_le_nhds] with t ht ht0 hsl
  have hr := (ground_inverseRadius_pos hu w theta ht0 (mem_Iio.mp ht)).ne'
  have hw := (ground_inverseSpeed_pos hu hN ha w theta ht0 (mem_Iio.mp ht)).ne'
  have hHK : sourcePrimitive params t = F t * K t := by
    dsimp only [F, K, sourceRatio]
    field_simp [(sourceReaction_pos hu.isAdmissible hsl).ne'] <;> ring
  have he := levelJacobiPohozaev_eq_physical_decomposition (n := (params.N : ℝ))
    (R := R) (W := W) (F := F) (H := sourcePrimitive params) (K := K) (Z := Z) (D := D)
    (Kp := deriv K t) hn.ne' hr hw hHK
  change _ = levelJacobiPohozaev R W (sourcePrimitive params) (fun s => Z s / W s)
    (inverseJacobiSlope (params.N : ℝ) R W F Z D) t
  rw [he]
  have hPhiAt : sourcePhi params t = deriv K t - ((params.N : ℝ) - 2) / (2 * (params.N : ℝ)) := rfl
  have hYAt : actualInverseY params u theta t =
      levelY (params.N : ℝ) R W (sourcePrimitive params) K t := rfl
  rw [hPhiAt, hYAt]
  dsimp only [levelY, R, W,
    Pi.div_apply, Pi.mul_apply, Pi.sub_apply, Pi.add_apply, Pi.neg_apply, Pi.pow_apply]
  field_simp [hr, hw, hn.ne'] <;> ring

theorem original_matchedInverseVariation_eventually_pos_center {params : Parameters} {u : Profile params.N}
    (w : WeakRadialWitness u) (hu : IsGroundState params u) (hp : 2 < params.p)
    (hN : 3 ≤ params.N) (ha : params.alpha = 2)
    {eta : Profile params.N}
    (hEta : ContinuousOn eta (Metric.closedBall (0 : Space params.N) 1))
    (hRad : ∀ x y : Space params.N, ‖x‖ ≤ 1 → ‖y‖ ≤ 1 → ‖x‖ = ‖y‖ → eta x = eta y)
    (theta : UnitSphere params.N) (hZero : eta theta.1 = 0)
    (hKernel : EqOn eta (matchedProfileDerivative (params := params) w eta theta.1)
      (Metric.closedBall (0 : Space params.N) 1))
    (hCenter : matchedNewtonRay (params := params) w eta theta 0 ≠ 0) :
    ∀ᶠ t in 𝓝[<] potential params u 0,
      compactLevel params < t ∧
        0 < matchedInverseVariation (params := params) w eta theta t ∧
        0 < matchedInverseVariationSlope (params := params) w eta theta t ∧
        0 < matchedInverseVariationPohozaev (params := params) w eta theta t := by
  let A : ℝ := potential params u 0
  let z : ℝ → ℝ := normalizedMatchedNewtonRay (params := params) w eta theta
  have hn := hu.isAdmissible.N_pos_real
  have hAbove := ground_center_above_sourceLevel hu hN ha w theta
  have hF := sourceReaction_pos hu.isAdmissible hAbove
  have hPhi := sourcePhi_compact_pos hu.isAdmissible ha hp.le hAbove
  have hData := original_normalizedMatchedNewtonRay_data
    w hu hp hN ha hEta hRad theta hZero hKernel hCenter
  have hZ : Tendsto (fun t : ℝ => z (inverseRadius params u theta t))
      (𝓝[<] A) (𝓝 1) := by
    simpa only [hData.2.2.1, Function.comp_def] using hData.1.continuousAt.tendsto.comp
      (ground_inverseRadius_tendsto_center hu hN ha w theta)
  have hScaled := (original_matchedInverseVariationSlope_scaled_tendsto_center
    w hu hp hN ha hEta hRad theta hZero hKernel hCenter).eventually
      (Ioi_mem_nhds (div_pos (pow_pos hn 2) (pow_pos hF 2)))
  have hTpositive : 0 < 2 * (params.N : ℝ) / ((params.N : ℝ) + 2) * sourcePhi params A :=
    mul_pos (div_pos (mul_pos (by norm_num : (0 : ℝ) < 2) hn) (by linarith)) hPhi
  have hT := (original_matchedInverseVariationPohozaev_tendsto_center
    w hu hp hN ha hEta hRad theta hZero hKernel hCenter).eventually (Ioi_mem_nhds hTpositive)
  have hAp := hu.isSolution.potential_pos hu.isAdmissible (0 : Space params.N)
  have hLevel : sourceLevel params = compactLevel params := by
    simp only [sourceLevel, if_neg (not_lt.mpr hp.le)]
  filter_upwards [hScaled, hT, hZ.eventually (Ioi_mem_nhds (by norm_num : (0 : ℝ) < 1)),
    self_mem_nhdsWithin, (eventually_gt_nhds hAp).filter_mono nhdsWithin_le_nhds,
    (eventually_gt_nhds hAbove).filter_mono nhdsWithin_le_nhds] with t hS hTt hZt ht ht0 hsl
  have hr := ground_inverseRadius_pos hu w theta ht0 (mem_Iio.mp ht)
  have hw := ground_inverseSpeed_pos hu hN ha w theta ht0 (mem_Iio.mp ht)
  refine ⟨hLevel ▸ hsl, ?_, ?_, hTt⟩
  · change 0 < z (inverseRadius params u theta t) / inverseSpeed params u theta t
    exact div_pos hZt hw
  · exact (mul_pos_iff_of_pos_left (pow_pos hr 3)).mp hS

end TfcTf000.Pgt2NearNewton
end
end


section

noncomputable section
open MeasureTheory Set Filter
open scoped Topology ENNReal ContDiff NNReal

namespace TfcTf000.Pgt2NearNewton

open TfcTf000.RadialBoundary TfcTf000.BoundaryScalar TfcTf000.OriginalPositiveInverse
open TfcTf000.NewtonRepresentation TfcTf000.NewtonDifferentiation TfcTf000.NewtonInterior
open TfcTf000.NewtonCompact TfcTf000.NewtonReaction TfcTf000.NewtonCenterSecond TfcTf000.NewtonRadial
open TfcTf000.NewtonInverseRadius TfcTf000.NewtonInverseEquation TfcTf000.NewtonInverseEndpoint
open TfcTf000.NewtonPrimitive TfcTf000.NewtonLevelPohozaev TfcTf000.NewtonPohozaev
open TfcTf000.NewtonSourceSigns TfcTf000.NewtonCompactPohozaev TfcTf000.NewtonKernelCenterEndpoint
open TfcTf000.NewtonKernelInverse TfcTf000.NewtonKernelPohozaev

private theorem matched_positive_of_linear_forcing {f A B : ℝ → ℝ} {a b : ℝ}
    (hab : a < b) (hA : ContinuousOn A (Icc a b)) (hf : ContinuousOn f (Icc a b))
    (hd : ∀ x ∈ Ioo a b, HasDerivAt f (A x * f x + B x) x)
    (hB : ∀ x ∈ Ioo a b, 0 < B x) (ha : 0 ≤ f a) : 0 < f b := by
  let P : ℝ → ℝ := fun x => ∫ s in a..x, A s
  let weight : ℝ → ℝ := fun x => Real.exp (-P x)
  have hi : IntervalIntegrable A volume a b := hA.intervalIntegrable_of_Icc hab.le
  have hP : ContinuousOn P (Icc a b) := by
    simpa only [uIcc_of_le hab.le] using
      intervalIntegral.continuousOn_primitive_interval' hi left_mem_uIcc
  have hweight : ContinuousOn weight (Icc a b) := by
    simpa only [weight, Function.comp_def, Pi.neg_apply] using Real.continuous_exp.comp_continuousOn hP.neg
  have hweighted : ∀ x ∈ Ioo a b,
      HasDerivAt (fun s : ℝ => weight s * f s) (weight x * B x) x := by
    intro x hx
    have hix : IntervalIntegrable A volume a x :=
      (hA.mono (Icc_subset_Icc le_rfl hx.2.le)).intervalIntegrable_of_Icc hx.1.le
    have hdx : HasDerivAt P (A x) x := intervalIntegral.integral_hasDerivAt_right hix
      ⟨Icc a b, Icc_mem_nhds hx.1 hx.2, hA.integrableOn_Icc.aestronglyMeasurable⟩
      ((hA x ⟨hx.1.le, hx.2.le⟩).continuousAt (Icc_mem_nhds hx.1 hx.2))
    apply (hdx.neg.exp.mul (hd x hx)).congr_deriv
    dsimp only [weight, Pi.neg_apply]
    ring
  have hm : StrictMonoOn (fun x : ℝ => weight x * f x) (Icc a b) := by
    apply strictMonoOn_of_deriv_pos (convex_Icc _ _) (hweight.mul hf)
    intro x hx
    have hxi : x ∈ Ioo a b := by simpa only [interior_Icc] using hx
    change 0 < deriv (fun s : ℝ => weight s * f s) x
    rw [(hweighted x hxi).deriv]
    exact mul_pos (Real.exp_pos _) (hB x hxi)
  have hg : 0 < weight b * f b :=
    (mul_nonneg (Real.exp_pos (-P a)).le ha).trans_lt
      (hm ⟨le_rfl, hab.le⟩ ⟨hab.le, le_rfl⟩ hab)
  exact (mul_pos_iff_of_pos_left (Real.exp_pos (-P b))).mp hg

private theorem matched_last_zero_before_negative_endpoint {g : ℝ → ℝ} {a b c : ℝ}
    (hc : c ∈ Ioo a b) (hcont : ContinuousOn g (Ioo a b))
    (hneg : ∀ᶠ t in 𝓝[<] b, g t < 0) (hzero : g c = 0) :
    ∃ z ∈ Ioo a b, g z = 0 ∧ ∀ t ∈ Ioo z b, g t < 0 := by
  obtain ⟨l, hl, hln⟩ := (mem_nhdsLT_iff_exists_mem_Ico_Ioo_subset hc.2).mp hneg
  obtain ⟨s, hls, hsb⟩ := exists_between hl.2
  have hcs : c < s := hl.1.trans_lt hls
  have hgs : g s < 0 := hln ⟨hls, hsb⟩
  have hseg : ContinuousOn g (Icc c s) := hcont.mono
    (fun _ ht => ⟨hc.1.trans_le ht.1, ht.2.trans_lt hsb⟩)
  let Z : Set ℝ := Icc c s ∩ g ⁻¹' {0}
  have hZclosed : IsClosed Z := hseg.preimage_isClosed_of_isClosed isClosed_Icc isClosed_singleton
  have hZcompact : IsCompact Z := isCompact_Icc.of_isClosed_subset hZclosed inter_subset_left
  have hcZ : c ∈ Z := ⟨⟨le_rfl, hcs.le⟩, mem_singleton_iff.mpr hzero⟩
  obtain ⟨z, hz, hmax⟩ := hZcompact.exists_isMaxOn ⟨c, hcZ⟩ continuous_id.continuousOn
  have hzc : c ≤ z := hz.1.1
  have hzs : z ≤ s := hz.1.2
  have hgzero : g z = 0 := mem_singleton_iff.mp hz.2
  refine ⟨z, ⟨hc.1.trans_le hzc, hzs.trans_lt hsb⟩, hgzero, ?_⟩
  intro t ht
  by_cases hts : t ≤ s
  · by_contra hnt
    have hgt : 0 ≤ g t := le_of_not_gt hnt
    have htseg : ContinuousOn g (Icc t s) := hcont.mono
      (fun _ hu => ⟨(hc.1.trans_le hzc).trans_le (ht.1.le.trans hu.1), hu.2.trans_lt hsb⟩)
    obtain ⟨k, hk, hgk⟩ := intermediate_value_Icc' hts htseg ⟨hgs.le, hgt⟩
    have hkZ : k ∈ Z := ⟨⟨hzc.trans (ht.1.le.trans hk.1), hk.2⟩, mem_singleton_iff.mpr hgk⟩
    have hkz : k ≤ z := hmax hkZ
    exact (ht.1.trans_le hk.1).not_ge hkz
  · exact hln ⟨hls.trans (lt_of_not_ge hts), ht.2⟩

private theorem matched_derivative_nonpos_of_negative_on_right {g : ℝ → ℝ} {c b k : ℝ}
    (hcb : c < b) (hd : HasDerivAt g k c) (hzero : g c = 0)
    (hneg : ∀ t ∈ Ioo c b, g t < 0) : k ≤ 0 := by
  have ht := (hasDerivAt_iff_tendsto_slope_left_right.mp hd).2
  apply le_of_tendsto ht
  filter_upwards [self_mem_nhdsWithin,
    (eventually_lt_nhds hcb).filter_mono nhdsWithin_le_nhds] with t htc htb
  have hct : c < t := mem_Ioi.mp htc
  rw [slope_def_field, hzero, sub_zero]
  exact (div_neg_of_neg_of_pos (hneg t ⟨hct, htb⟩) (sub_pos.mpr hct)).le

private theorem matched_pohozaev_pos_before_positive_center {S T E C : ℝ → ℝ} {a b : ℝ}
    (ha : a ∈ Ioo 0 b) (hE : ContinuousOn E (Ioo 0 b)) (hT : ContinuousOn T (Ioo 0 b))
    (hd : ∀ x ∈ Ioo 0 b, HasDerivAt T (E x * T x - C x * S x) x)
    (hC : ∀ x ∈ Ioo 0 b, 0 < C x)
    (hS : ∀ x ∈ Ioo a b, 0 < S x) (hcenter : ∀ᶠ t in 𝓝[<] b, 0 < T t) :
    0 < T a := by
  by_contra hnot
  have hnonpos : T a ≤ 0 := le_of_not_gt hnot
  obtain ⟨l, hl, hln⟩ := (mem_nhdsLT_iff_exists_mem_Ico_Ioo_subset ha.2).mp hcenter
  obtain ⟨s, hls, hsb⟩ := exists_between hl.2
  have has : a < s := hl.1.trans_lt hls
  have hpos : 0 < T s := hln ⟨hls, hsb⟩
  have hEseg : ContinuousOn E (Icc a s) := hE.mono
    (fun _ hx => ⟨ha.1.trans_le hx.1, hx.2.trans_lt hsb⟩)
  have hTseg : ContinuousOn (fun t : ℝ => -T t) (Icc a s) := hT.neg.mono
    (fun _ hx => ⟨ha.1.trans_le hx.1, hx.2.trans_lt hsb⟩)
  have hneg : 0 < -T s := matched_positive_of_linear_forcing (f := fun t : ℝ => -T t)
    (A := E) (B := fun t : ℝ => C t * S t) has hEseg hTseg
    (by
      intro x hx
      have hxi : x ∈ Ioo 0 b := ⟨ha.1.trans hx.1, hx.2.trans hsb⟩
      apply (hd x hxi).neg.congr_deriv
      ring)
    (by
      intro x hx
      exact mul_pos (hC x ⟨ha.1.trans hx.1, hx.2.trans hsb⟩)
        (hS x ⟨hx.1, hx.2.trans hsb⟩))
    (neg_nonneg.mpr hnonpos)
  linarith

private theorem matched_slope_pos_of_source_comparison {h S T E B C : ℝ → ℝ} {b : ℝ}
    (hSc : ContinuousOn S (Ioo 0 b)) (hEc : ContinuousOn E (Ioo 0 b))
    (hTc : ContinuousOn T (Ioo 0 b))
    (hTd : ∀ x ∈ Ioo 0 b, HasDerivAt T (E x * T x - C x * S x) x)
    (hCp : ∀ x ∈ Ioo 0 b, 0 < C x) (hBp : ∀ x ∈ Ioo 0 b, 0 < B x)
    (hSd : ∀ x ∈ Ioo 0 b, S x = 0 → HasDerivAt S (-(B x * h x)) x)
    (hTcritical : ∀ x ∈ Ioo 0 b, S x = 0 → ∃ d : ℝ, 0 < d ∧ T x = h x * d)
    (hScenter : ∀ᶠ t in 𝓝[<] b, 0 < S t)
    (hTcenter : ∀ᶠ t in 𝓝[<] b, 0 < T t) : ∀ x ∈ Ioo 0 b, 0 < S x := by
  intro a ha
  by_contra hnot
  have hsa : S a ≤ 0 := le_of_not_gt hnot
  obtain ⟨l, hl, hln⟩ := (mem_nhdsLT_iff_exists_mem_Ico_Ioo_subset ha.2).mp hScenter
  obtain ⟨s, hls, hsb⟩ := exists_between hl.2
  have has : a < s := hl.1.trans_lt hls
  have hss : 0 < S s := hln ⟨hls, hsb⟩
  have hseg : ContinuousOn S (Icc a s) := hSc.mono
    (fun _ hx => ⟨ha.1.trans_le hx.1, hx.2.trans_lt hsb⟩)
  obtain ⟨d, hd, hdzero⟩ := intermediate_value_Icc has.le hseg ⟨hsa, hss.le⟩
  have hdI : d ∈ Ioo 0 b := ⟨ha.1.trans_le hd.1, hd.2.trans_lt hsb⟩
  have hgcenter : ∀ᶠ t in 𝓝[<] b, -S t < 0 := hScenter.mono (fun _ ht => by linarith)
  have hgzero : -S d = 0 := by rw [hdzero]; ring
  obtain ⟨c, hc, hczero, hcneg⟩ := matched_last_zero_before_negative_endpoint hdI hSc.neg hgcenter hgzero
  have hSzero : S c = 0 := neg_eq_zero.mp hczero
  have hSafter : ∀ t ∈ Ioo c b, 0 < S t := by
    intro t ht
    have hneg := hcneg t ht
    change -S t < 0 at hneg
    linarith
  have hgderiv : HasDerivAt (fun t : ℝ => -S t) (B c * h c) c := by
    apply (hSd c hc hSzero).neg.congr_deriv
    ring
  have hprod : B c * h c ≤ 0 := matched_derivative_nonpos_of_negative_on_right hc.2 hgderiv hczero hcneg
  have hhnonpos : h c ≤ 0 := nonpos_of_mul_nonpos_right hprod (hBp c hc)
  obtain ⟨d0, hd0, hTvalue⟩ := hTcritical c hc hSzero
  have hTnonpos : T c ≤ 0 := by
    rw [hTvalue]
    exact mul_nonpos_of_nonpos_of_nonneg hhnonpos hd0.le
  have hTpos : 0 < T c :=
    matched_pohozaev_pos_before_positive_center hc hEc hTc hTd hCp hSafter hTcenter
  linarith

theorem original_matchedInverseVariationSlope_pos {params : Parameters} {u : Profile params.N}
    (w : WeakRadialWitness u) (hu : IsGroundState params u) (hp : 2 < params.p)
    (hN : 3 ≤ params.N) (ha : params.alpha = 2)
    {eta : Profile params.N}
    (hEta : ContinuousOn eta (Metric.closedBall (0 : Space params.N) 1))
    (hRad : ∀ x y : Space params.N, ‖x‖ ≤ 1 → ‖y‖ ≤ 1 → ‖x‖ = ‖y‖ → eta x = eta y)
    (theta : UnitSphere params.N) (hZero : eta theta.1 = 0)
    (hKernel : EqOn eta (matchedProfileDerivative (params := params) w eta theta.1)
      (Metric.closedBall (0 : Space params.N) 1))
    (hCenter : matchedNewtonRay (params := params) w eta theta 0 ≠ 0)
    {t : ℝ} (ht : compactLevel params < t) (htA : t < potential params u 0) :
    0 < matchedInverseVariationSlope (params := params) w eta theta t := by
  let beta : ℝ := compactLevel params
  let A : ℝ := potential params u 0
  let h : ℝ → ℝ := matchedInverseVariation (params := params) w eta theta
  let S : ℝ → ℝ := matchedInverseVariationSlope (params := params) w eta theta
  let T : ℝ → ℝ := matchedInverseVariationPohozaev (params := params) w eta theta
  let R : ℝ → ℝ := inverseRadius params u theta
  let W : ℝ → ℝ := inverseSpeed params u theta
  let F : ℝ → ℝ := sourceReaction params
  let H : ℝ → ℝ := sourcePrimitive params
  let E : ℝ → ℝ := fun s => F s / (W s) ^ 2
  let B : ℝ → ℝ := fun s => ((params.N : ℝ) - 1) / ((R s) ^ 2 * (W s) ^ 2)
  let C : ℝ → ℝ := fun s => 2 * F s * actualInverseY params u theta s / W s
  let hx : ℝ → ℝ := fun x => h (x + beta)
  let Sx : ℝ → ℝ := fun x => S (x + beta)
  let Tx : ℝ → ℝ := fun x => T (x + beta)
  let Ex : ℝ → ℝ := fun x => E (x + beta)
  let Bx : ℝ → ℝ := fun x => B (x + beta)
  let Cx : ℝ → ℝ := fun x => C (x + beta)
  have hBeta : 0 < beta := ground_compact_level_pos hu w hp.le theta
  have hSource : sourceLevel params = beta := by
    simp only [sourceLevel, if_neg (not_lt_of_ge hp.le), beta]
  have hNr : (3 : ℝ) ≤ (params.N : ℝ) := by exact_mod_cast hN
  have hLevel : ∀ x ∈ Ioo 0 (A - beta), beta < x + beta ∧ x + beta < A := by
    intro x hxi
    constructor <;> linarith [hxi.1, hxi.2]
  have hWp : ∀ s ∈ Ioo beta A, 0 < W s := by
    intro s hs
    exact ground_inverseSpeed_pos hu hN ha w theta (hBeta.trans hs.1) hs.2
  have hRp : ∀ s ∈ Ioo beta A, 0 < R s := by
    intro s hs
    exact ground_inverseRadius_pos hu w theta (hBeta.trans hs.1) hs.2
  have hFp : ∀ s ∈ Ioo beta A, 0 < F s := by
    intro s hs
    exact sourceReaction_pos hu.isAdmissible (by simpa only [hSource] using hs.1)
  have hSderiv : ∀ s ∈ Ioo beta A,
      HasDerivAt S
        ((-2 * ((params.N : ℝ) - 1) / (R s * W s) + 3 * F s / (W s) ^ 2) * S s -
          ((params.N : ℝ) - 1) * h s / ((R s) ^ 2 * (W s) ^ 2)) s := by
    intro s hs
    simpa only [S, R, W, F, h] using original_matchedInverseVariationSlope_hasDerivAt
      w hu hp hN ha hEta hRad theta hZero hKernel hCenter hs.1 hs.2
  have hTderiv : ∀ s ∈ Ioo beta A, HasDerivAt T (E s * T s - C s * S s) s := by
    intro s hs
    simpa only [T, E, C, F, W, S] using original_matchedInverseVariationPohozaev_hasDerivAt
      w hu hp hN ha hEta hRad theta hZero hKernel hCenter hs.1 hs.2
  have hScont : ContinuousOn S (Ioo beta A) := by
    intro s hs
    exact (hSderiv s hs).continuousAt.continuousWithinAt
  have hEcont : ContinuousOn E (Ioo beta A) := by
    intro s hs
    have hFc : ContinuousAt F s := (sourceReaction_contDiffAt hu.isAdmissible
      (by simpa only [hSource] using hs.1)).continuousAt
    have hWc : ContinuousAt W s := ground_inverseSpeed_continuousAt hu hN ha w theta
      (hBeta.trans hs.1) hs.2
    convert (hFc.div (hWc.pow 2) (pow_ne_zero 2 (hWp s hs).ne')).continuousWithinAt using 1 <;> rfl
  have hShiftCont : Continuous (fun x : ℝ => x + beta) := continuous_id.add continuous_const
  have hSc : ContinuousOn Sx (Ioo 0 (A - beta)) := by
    simpa only [Sx, Function.comp_def] using hScont.comp hShiftCont.continuousOn hLevel
  have hEc : ContinuousOn Ex (Ioo 0 (A - beta)) := by
    simpa only [Ex, Function.comp_def] using hEcont.comp hShiftCont.continuousOn hLevel
  have hTd : ∀ x ∈ Ioo 0 (A - beta), HasDerivAt Tx (Ex x * Tx x - Cx x * Sx x) x := by
    intro x hxi
    have hl := hLevel x hxi
    have hShift : HasDerivAt (fun s : ℝ => s + beta) 1 x :=
      (hasDerivAt_id x).add_const beta
    have hComp := (hTderiv (x + beta) hl).comp (h := fun s : ℝ => s + beta) x hShift
    have hCoefficient : (E (x + beta) * T (x + beta) - C (x + beta) * S (x + beta)) * 1 =
        Ex x * Tx x - Cx x * Sx x := by
      dsimp only [Ex, Tx, Cx, Sx]
      ring
    rw [hasDerivAt_iff_hasFDerivAt]
    apply HasFDerivAt.of_isLittleOTVS
    exact (hComp.congr_deriv hCoefficient).hasFDerivAt.isLittleOTVS.congr_left fun s => by
      simp only [Tx, Function.comp_apply, ContinuousLinearMap.toSpanSingleton_apply, smul_eq_mul]
  have hTc : ContinuousOn Tx (Ioo 0 (A - beta)) := by
    intro x hxi
    exact (hTd x hxi).continuousAt.continuousWithinAt
  have hCp : ∀ x ∈ Ioo 0 (A - beta), 0 < Cx x := by
    intro x hxi
    have hl := hLevel x hxi
    have hY := ground_inverseY_compact_pos hu hN ha w hp.le theta
      (by simpa only [hSource] using hl.1) hl.2
    exact div_pos (mul_pos (mul_pos (by norm_num) (hFp (x + beta) hl)) hY)
      (hWp (x + beta) hl)
  have hBp : ∀ x ∈ Ioo 0 (A - beta), 0 < Bx x := by
    intro x hxi
    have hl := hLevel x hxi
    exact div_pos (by linarith : 0 < (params.N : ℝ) - 1)
      (mul_pos (sq_pos_of_pos (hRp (x + beta) hl)) (sq_pos_of_pos (hWp (x + beta) hl)))
  have hSd : ∀ x ∈ Ioo 0 (A - beta), Sx x = 0 → HasDerivAt Sx (-(Bx x * hx x)) x := by
    intro x hxi hz
    have hl := hLevel x hxi
    have hZeroS : S (x + beta) = 0 := hz
    have hCoefficient :
        ((-2 * ((params.N : ℝ) - 1) / (R (x + beta) * W (x + beta)) +
          3 * F (x + beta) / (W (x + beta)) ^ 2) * S (x + beta) -
          ((params.N : ℝ) - 1) * h (x + beta) /
            ((R (x + beta)) ^ 2 * (W (x + beta)) ^ 2)) = -(Bx x * hx x) := by
      rw [hZeroS]
      dsimp only [Bx, B, hx]
      ring
    have hBase := (hSderiv (x + beta) hl).congr_deriv hCoefficient
    have hShift : HasDerivAt (fun s : ℝ => s + beta) 1 x :=
      (hasDerivAt_id x).add_const beta
    have hComp := hBase.comp (h := fun s : ℝ => s + beta) x hShift
    rw [hasDerivAt_iff_hasFDerivAt]
    apply HasFDerivAt.of_isLittleOTVS
    exact (hComp.congr_deriv (show -(Bx x * hx x) * 1 = -(Bx x * hx x) by ring)).hasFDerivAt.isLittleOTVS.congr_left fun s => by
      simp only [Sx, Function.comp_apply, ContinuousLinearMap.toSpanSingleton_apply, smul_eq_mul]
  have hTcritical : ∀ x ∈ Ioo 0 (A - beta), Sx x = 0 →
      ∃ d : ℝ, 0 < d ∧ Tx x = hx x * d := by
    intro x hxi hz
    have hl := hLevel x hxi
    have hH : 0 < H (x + beta) := sourcePrimitive_pos hu.isAdmissible
      (by simpa only [hSource] using hl.1)
    refine ⟨W (x + beta) / 2 + H (x + beta) / W (x + beta),
      by exact add_pos (div_pos (hWp (x + beta) hl) (by norm_num))
           (div_pos hH (hWp (x + beta) hl)), ?_⟩
    have hZeroS : matchedInverseVariationSlope (params := params) w eta theta (x + beta) = 0 := hz
    dsimp only [Tx, T, hx, h, W, H]
    simp only [matchedInverseVariationPohozaev, levelJacobiPohozaev, hZeroS,
      mul_zero, add_zero]
  have hTranslate : Tendsto (fun x : ℝ => x + beta) (𝓝[<] (A - beta)) (𝓝[<] A) := by
    apply tendsto_nhdsWithin_iff.mpr
    constructor
    · have hAt : Tendsto (fun x : ℝ => x + beta) (𝓝 (A - beta)) (𝓝 A) := by
        simpa only [sub_add_cancel] using hShiftCont.tendsto (A - beta)
      exact hAt.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with x hxi
      change x + beta < A
      have hxlt : x < A - beta := mem_Iio.mp hxi
      linarith
  have hCenterAll := original_matchedInverseVariation_eventually_pos_center
    w hu hp hN ha hEta hRad theta hZero hKernel hCenter
  have hScenter : ∀ᶠ x in 𝓝[<] (A - beta), 0 < Sx x := by
    filter_upwards [hTranslate.eventually hCenterAll] with x hxi
    exact hxi.2.2.1
  have hTcenter : ∀ᶠ x in 𝓝[<] (A - beta), 0 < Tx x := by
    filter_upwards [hTranslate.eventually hCenterAll] with x hxi
    exact hxi.2.2.2
  have hPos := matched_slope_pos_of_source_comparison (h := hx) (S := Sx) (T := Tx)
    (E := Ex) (B := Bx) (C := Cx) hSc hEc hTc hTd hCp hBp hSd hTcritical hScenter hTcenter
  have hti : t - beta ∈ Ioo 0 (A - beta) := by
    constructor <;> dsimp only [A, beta] <;> linarith
  change 0 < S t
  simpa only [Sx, sub_add_cancel] using hPos (t - beta) hti

theorem original_matchedNewtonRay_center_eq_zero {params : Parameters} {u : Profile params.N}
    (w : WeakRadialWitness u) (hu : IsGroundState params u) (hp : 2 < params.p)
    (hN : 3 ≤ params.N) (ha : params.alpha = 2)
    {eta : Profile params.N}
    (hEta : ContinuousOn eta (Metric.closedBall (0 : Space params.N) 1))
    (hRad : ∀ x y : Space params.N, ‖x‖ ≤ 1 → ‖y‖ ≤ 1 → ‖x‖ = ‖y‖ → eta x = eta y)
    (theta : UnitSphere params.N) (hZero : eta theta.1 = 0)
    (hKernel : EqOn eta (matchedProfileDerivative (params := params) w eta theta.1)
      (Metric.closedBall (0 : Space params.N) 1)) :
    matchedNewtonRay (params := params) w eta theta 0 = 0 := by
  by_contra hCenter
  let beta : ℝ := compactLevel params
  let A : ℝ := potential params u 0
  let S : ℝ → ℝ := matchedInverseVariationSlope (params := params) w eta theta
  let T : ℝ → ℝ := matchedInverseVariationPohozaev (params := params) w eta theta
  let W : ℝ → ℝ := inverseSpeed params u theta
  let F : ℝ → ℝ := sourceReaction params
  let E : ℝ → ℝ := fun t => F t / (W t) ^ 2
  let C : ℝ → ℝ := fun t => 2 * F t * actualInverseY params u theta t / W t
  have hBeta : 0 < beta := ground_compact_level_pos hu w hp.le theta
  have hBetaA : beta < A := ground_compact_center_gt_level hu hN ha w hp.le theta
  have hSource : sourceLevel params = beta := by
    simp only [sourceLevel, if_neg (not_lt_of_ge hp.le), beta]
  have hCenterAll := original_matchedInverseVariation_eventually_pos_center
    w hu hp hN ha hEta hRad theta hZero hKernel hCenter
  obtain ⟨l, hl, hln⟩ := (mem_nhdsLT_iff_exists_mem_Ico_Ioo_subset hBetaA).mp hCenterAll
  obtain ⟨b, hlb, hbA⟩ := exists_between hl.2
  have hBetaB : beta < b := hl.1.trans_lt hlb
  have hTb : 0 < T b := (hln ⟨hlb, hbA⟩).2.2.2
  have hFc : ContinuousOn F (Icc beta b) := by
    apply (sourceReaction_continuousOn hu.isAdmissible).mono
    intro s hs
    change sourceLevel params ≤ s
    rw [hSource]
    exact hs.1
  have hWc : ContinuousOn W (Icc beta b) := by
    intro s hs
    exact (ground_inverseSpeed_continuousAt hu hN ha w theta
      (hBeta.trans_le hs.1) (hs.2.trans_lt hbA)).continuousWithinAt
  have hWp : ∀ s ∈ Icc beta b, 0 < W s := by
    intro s hs
    exact ground_inverseSpeed_pos hu hN ha w theta
      (hBeta.trans_le hs.1) (hs.2.trans_lt hbA)
  have hEc : ContinuousOn E (Icc beta b) := by
    intro s hs
    convert (hFc s hs).div ((hWc s hs).pow 2) (pow_ne_zero 2 (hWp s hs).ne') using 1 <;> rfl
  have hTcompact := (original_matchedInverseVariation_continuousOn_compact
    w hu hp hN ha hEta hRad theta hZero hKernel hCenter hBetaB.le hbA).2.2
  have hTc : ContinuousOn (fun s : ℝ => -T s) (Icc beta b) := by
    convert hTcompact.neg using 1 <;> rfl
  have hTbeta : T beta = 0 := original_matchedInverseVariationPohozaev_compact
    w hu hp hN ha hEta hRad theta hZero hKernel hCenter
  have hForcing : ∀ s ∈ Ioo beta b, 0 < C s * S s := by
    intro s hs
    have hsA : s < A := hs.2.trans hbA
    have hsSource : sourceLevel params < s := by simpa only [hSource] using hs.1
    have hF := sourceReaction_pos hu.isAdmissible hsSource
    have hY := ground_inverseY_compact_pos hu hN ha w hp.le theta hsSource hsA
    have hS := original_matchedInverseVariationSlope_pos w hu hp hN ha hEta hRad theta
      hZero hKernel hCenter hs.1 hsA
    exact mul_pos (div_pos (mul_pos (mul_pos (by norm_num) hF) hY)
      (hWp s ⟨hs.1.le, hs.2.le⟩)) hS
  have hDerivative : ∀ s ∈ Ioo beta b,
      HasDerivAt (fun t : ℝ => -T t) (E s * (-T s) + C s * S s) s := by
    intro s hs
    have hRaw := original_matchedInverseVariationPohozaev_hasDerivAt
      w hu hp hN ha hEta hRad theta hZero hKernel hCenter hs.1 (hs.2.trans hbA)
    have hCoefficient :
        -(sourceReaction params s / (inverseSpeed params u theta s) ^ 2 *
            matchedInverseVariationPohozaev (params := params) w eta theta s -
          2 * sourceReaction params s * actualInverseY params u theta s /
            inverseSpeed params u theta s *
            matchedInverseVariationSlope (params := params) w eta theta s) =
          E s * (-T s) + C s * S s := by
      dsimp only [E, T, C, S, F, W]
      ring
    rw [hasDerivAt_iff_hasFDerivAt]
    apply HasFDerivAt.of_isLittleOTVS
    exact (hRaw.neg.congr_deriv hCoefficient).hasFDerivAt.isLittleOTVS.congr_left fun t => by
      simp only [T, Pi.neg_apply, ContinuousLinearMap.toSpanSingleton_apply, smul_eq_mul]
  have hNegative : 0 < -T b := matched_positive_of_linear_forcing
    (f := fun t : ℝ => -T t) (A := E) (B := fun t : ℝ => C t * S t)
    hBetaB hEc hTc hDerivative hForcing (by rw [hTbeta]; norm_num)
  linarith

theorem original_matchedNewtonRay_eq_zero {params : Parameters} {u : Profile params.N}
    (w : WeakRadialWitness u) (hu : IsGroundState params u) (hp : 2 < params.p)
    (hN : 3 ≤ params.N) (ha : params.alpha = 2)
    {eta : Profile params.N}
    (hEta : ContinuousOn eta (Metric.closedBall (0 : Space params.N) 1))
    (hRad : ∀ x y : Space params.N, ‖x‖ ≤ 1 → ‖y‖ ≤ 1 → ‖x‖ = ‖y‖ → eta x = eta y)
    (theta : UnitSphere params.N) (hZero : eta theta.1 = 0)
    (hKernel : EqOn eta (matchedProfileDerivative (params := params) w eta theta.1)
      (Metric.closedBall (0 : Space params.N) 1)) :
    ∀ r : ℝ, matchedNewtonRay (params := params) w eta theta r = 0 := by
  exact original_matchedNewtonRay_zero_of_center_zero w hu hp hN ha hEta hRad theta
    hZero hKernel (original_matchedNewtonRay_center_eq_zero w hu hp hN ha hEta hRad theta
      hZero hKernel)

theorem original_matchedProfileDerivative_kernel_trivial {params : Parameters} {u : Profile params.N}
    (w : WeakRadialWitness u) (hu : IsGroundState params u) (hp : 2 < params.p)
    (hN : 3 ≤ params.N) (ha : params.alpha = 2)
    {eta : Profile params.N}
    (hEta : ContinuousOn eta (Metric.closedBall (0 : Space params.N) 1))
    (hRad : ∀ x y : Space params.N, ‖x‖ ≤ 1 → ‖y‖ ≤ 1 → ‖x‖ = ‖y‖ → eta x = eta y)
    (theta : UnitSphere params.N) (hZero : eta theta.1 = 0)
    (hKernel : EqOn eta (matchedProfileDerivative (params := params) w eta theta.1)
      (Metric.closedBall (0 : Space params.N) 1)) :
    EqOn eta (fun _ : Space params.N => 0) (Metric.closedBall (0 : Space params.N) 1) := by
  have hRay := original_matchedNewtonRay_eq_zero w hu hp hN ha hEta hRad theta hZero hKernel
  have hEulerian : ∀ x : Space params.N,
      originalEulerianPotentialJet (params := params) w eta theta.1 x = 0 := by
    intro x
    rw [original_eulerian_eq_matchedNewtonRay w hu hp hN ha hEta hRad theta x]
    exact hRay ‖x‖
  let R : ℝ := w.supportRadius
  let beta : ℝ := compactLevel params
  let d : ℝ := profileRadiusLogJet params.N params.alpha params.p
    (interiorProfile (params := params) w) eta theta.1
  let V : ℝ → ℝ := fun r => potential params u (r • theta.1)
  have hR : 0 < R := (ground_compact_boundary hu w hp.le theta).1
  have hBeta : 0 < beta := ground_compact_level_pos hu w hp.le theta
  have hNr : (3 : ℝ) ≤ (params.N : ℝ) := by exact_mod_cast hN
  have hTheta : ‖theta.1‖ = 1 := by
    simpa only [Metric.mem_sphere, dist_zero_right] using theta.2
  have hThetaBall : theta.1 ∈ Metric.closedBall (0 : Space params.N) 1 := by
    simpa only [Metric.mem_closedBall, dist_zero_right, hTheta] using (le_refl (1 : ℝ))
  have hGround := ground_potential_hasDerivAt hu hN ha w theta hR
  have hFlux := ground_compact_boundary_flux hu hN ha w hp.le theta
  have hAtR : HasDerivAt V (-((params.N : ℝ) - 2) * beta / R) R := by
    exact hGround.congr_deriv (hGround.deriv.symm.trans hFlux)
  have hScale : HasDerivAt (fun s : ℝ => s * R) R 1 := by
    simpa only [id_def, one_mul] using (hasDerivAt_id (1 : ℝ)).mul_const R
  have hOuter : HasDerivAt V (-((params.N : ℝ) - 2) * beta / R)
      ((fun s : ℝ => s * R) 1) := by
    simpa only [one_mul] using hAtR
  have hComp := hOuter.comp (h := fun s : ℝ => s * R) 1 hScale
  have hCoefficient : (-((params.N : ℝ) - 2) * beta / R) * R =
      -((params.N : ℝ) - 2) * beta := by
    field_simp [hR.ne']
  have hPhysical : HasDerivAt (fun s : ℝ => potential params u (s • (R • theta.1)))
      (-((params.N : ℝ) - 2) * beta) 1 := by
    rw [hasDerivAt_iff_hasFDerivAt]
    apply HasFDerivAt.of_isLittleOTVS
    exact (hComp.congr_deriv hCoefficient).hasFDerivAt.isLittleOTVS.congr_left fun s => by
      simp only [V, Function.comp_apply, smul_smul,
        ContinuousLinearMap.toSpanSingleton_apply, smul_eq_mul]
  have hPhysicalNonzero : deriv (fun s : ℝ => potential params u (s • (R • theta.1))) 1 ≠ 0 := by
    rw [hPhysical.deriv]
    exact mul_ne_zero (neg_ne_zero.mpr (by linarith : (params.N : ℝ) - 2 ≠ 0)) hBeta.ne'
  have hBoundary := original_matched_kernel_eulerian_boundary w hu hp ha hTheta hZero
    (hKernel hThetaBall)
  change originalEulerianPotentialJet (params := params) w eta theta.1 (R • theta.1) =
    -d * deriv (fun s : ℝ => potential params u (s • (R • theta.1))) 1 at hBoundary
  rw [hEulerian (R • theta.1)] at hBoundary
  have hProduct : d * deriv (fun s : ℝ => potential params u (s • (R • theta.1))) 1 = 0 := by
    linarith
  have hRadiusJet : d = 0 := (mul_eq_zero.mp hProduct).resolve_right hPhysicalNonzero
  intro x hx
  have hxNorm : ‖x‖ ≤ 1 := by
    simpa only [Metric.mem_closedBall, dist_zero_right] using hx
  have hBulk := original_matched_kernel_eulerian_bulk w hu hp ha hTheta hxNorm (hKernel hx)
  change originalEulerianPotentialJet (params := params) w eta theta.1 (R • x) +
    d * deriv (fun s : ℝ => potential params u (s • (R • x))) 1 =
    jumpValue params.p params.q * deriv (boundaryNonlinearity params.p params.q)
      (jumpValue params.p params.q * interiorProfile (params := params) w x) * eta x at hBulk
  rw [hEulerian (R • x), hRadiusJet, zero_mul, zero_add] at hBulk
  have hL := TfcTf000.Endpoint.jumpValue_pos hp hu.isAdmissible.q_gt_p
  have hForward := original_inner_forward_derivative_pos w hu hp hxNorm
  have hNonzero : jumpValue params.p params.q * deriv (boundaryNonlinearity params.p params.q)
      (jumpValue params.p params.q * interiorProfile (params := params) w x) ≠ 0 :=
    mul_ne_zero hL.ne' hForward.ne'
  exact (mul_eq_zero.mp hBulk.symm).resolve_left hNonzero

end TfcTf000.Pgt2NearNewton
end
end
