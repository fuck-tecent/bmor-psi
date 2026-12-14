import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic
import Mathlib.Analysis.Calculus.LHopital
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Conjectures.Tfc.Tf008.Pack18
import Conjectures.Tfc.Tf008.Pack23
import Conjectures.Tfc.Tf008.Pack28
import Conjectures.Tfc.Tf008.Pack30
import Conjectures.Tfc.Tf008.Pack31

-- Ported from the official TFC Apache-2.0 4.32.1 reference archive
-- (commit 243c7a8980cd5688cb28803d8a461ec88d290945) to the 4.36.0 toolchain.

noncomputable section

section S01
/-!
# Actual G5 integrating-factor propagation and endpoint contradictions

F027 / G5.3 and G5b. A genuine compact-interval integrating factor pays
positive Delta propagation. Actual original equations and closed source
continuity pay its inputs. No integration reaches a singular center;
actual negative center limits give the contradictions. No noncrossing or
successful-center uniqueness is assumed or asserted by this module.
-/


open Set Filter MeasureTheory
open scoped Topology

namespace TfcTf000.NewtonComparisonPropagation

open TfcTf000.NewtonRepresentation TfcTf000.NewtonCompact TfcTf000.NewtonReaction
open TfcTf000.NewtonInverseRadius TfcTf000.NewtonInverseEquation TfcTf000.NewtonInverseEndpoint
open TfcTf000.NewtonPrimitive TfcTf000.NewtonLevelPohozaev TfcTf000.NewtonCompactPohozaev
open TfcTf000.NewtonComparisonEquations TfcTf000.NewtonComparisonForcing

private theorem positive_of_linear_forcing {f A B : ℝ → ℝ} {a b : ℝ}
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

private theorem ground_level_pos {params : Parameters} {u : Profile params.N}
    (hu : IsGroundState params u) (w : TfcTf000.RadialBoundary.WeakRadialWitness u)
    (theta : UnitSphere params.N) {t : ℝ} (ht : sourceLevel params < t) : 0 < t := by
  by_cases hp2 : params.p < 2
  · simpa only [sourceLevel, if_pos hp2] using ht
  · have hbeta := ground_compact_level_pos hu w (le_of_not_gt hp2) theta
    exact hbeta.trans (by simpa only [sourceLevel, if_neg hp2] using ht)

private theorem ground_comparison_inputs_interior {params : Parameters}
    {u1 u2 : Profile params.N} (hu1 : IsGroundState params u1) (hu2 : IsGroundState params u2)
    (hN : 3 ≤ params.N) (ha : params.alpha = 2)
    (w1 : TfcTf000.RadialBoundary.WeakRadialWitness u1) (w2 : TfcTf000.RadialBoundary.WeakRadialWitness u2)
    (theta1 theta2 : UnitSphere params.N) {a b : ℝ}
    (ha0 : sourceLevel params < a) (hb1 : b < potential params u1 0)
    (hb2 : b < potential params u2 0) :
    ContinuousOn (fun t : ℝ => sourceReaction params t / (inverseSpeed params u1 theta1 t) ^ 2) (Icc a b) ∧
      ContinuousOn (pohozaevDifference params u1 u2 theta1 theta2) (Icc a b) := by
  constructor
  · intro t ht
    have hst := ha0.trans_le ht.1
    have ht0 := ground_level_pos hu1 w1 theta1 hst
    have hw := ground_inverseSpeed_pos hu1 hN ha w1 theta1 ht0 (ht.2.trans_lt hb1)
    exact ((sourceReaction_contDiffAt hu1.isAdmissible hst).continuousAt.div
      ((ground_inverseSpeed_hasDerivAt hu1 hN ha w1 theta1 hst (ht.2.trans_lt hb1)).continuousAt.pow 2)
      (pow_ne_zero 2 hw.ne')).continuousWithinAt
  · intro t ht
    exact (ground_pohozaevDifference_hasDerivAt hu1 hu2 hN ha w1 w2 theta1 theta2
      (ha0.trans_le ht.1) (ht.2.trans_lt hb1) (ht.2.trans_lt hb2)).continuousAt.continuousWithinAt

/-- Positive forcing propagates an actual nonnegative Delta datum through
any actual compact interior interval where d'<0. -/
theorem ground_pohozaevDifference_pos_after_interior {params : Parameters}
    {u1 u2 : Profile params.N} (hu1 : IsGroundState params u1) (hu2 : IsGroundState params u2)
    (hN : 3 ≤ params.N) (ha : params.alpha = 2)
    (w1 : TfcTf000.RadialBoundary.WeakRadialWitness u1) (w2 : TfcTf000.RadialBoundary.WeakRadialWitness u2)
    (theta1 theta2 : UnitSphere params.N) {a b : ℝ}
    (ha0 : sourceLevel params < a) (hab : a < b)
    (hb1 : b < potential params u1 0) (hb2 : b < potential params u2 0)
    (hd : ∀ t ∈ Ioo a b, deriv (radiusDifference params u1 u2 theta1 theta2) t < 0)
    (hDelta : 0 ≤ pohozaevDifference params u1 u2 theta1 theta2 a) :
    0 < pohozaevDifference params u1 u2 theta1 theta2 b := by
  have hc := ground_comparison_inputs_interior hu1 hu2 hN ha w1 w2 theta1 theta2 ha0 hb1 hb2
  exact positive_of_linear_forcing hab hc.1 hc.2
    (fun t ht => ground_pohozaevDifference_hasDerivAt hu1 hu2 hN ha w1 w2 theta1 theta2
      (ha0.trans ht.1) (ht.2.trans hb1) (ht.2.trans hb2))
    (fun t ht => ground_comparison_forcing_pos_of_radiusDifference_deriv_neg hu1 hu2 hN ha w1 w2
      theta1 theta2 (ha0.trans ht.1) (ht.2.trans hb1) (ht.2.trans hb2) (hd t ht)) hDelta

/-- G5 excludes a positive critical point followed by d'<0 up to the
smaller actual center. No integration is performed at that center. -/
theorem ground_no_positive_critical_with_deriv_neg_to_center {params : Parameters}
    {u1 u2 : Profile params.N} (hu1 : IsGroundState params u1) (hu2 : IsGroundState params u2)
    (hN : 3 ≤ params.N) (ha : params.alpha = 2)
    (w1 : TfcTf000.RadialBoundary.WeakRadialWitness u1) (w2 : TfcTf000.RadialBoundary.WeakRadialWitness u2)
    (theta1 theta2 : UnitSphere params.N)
    (hA : potential params u1 0 < potential params u2 0) {b : ℝ}
    (hb0 : sourceLevel params < b) (hb1 : b < potential params u1 0)
    (hc : deriv (radiusDifference params u1 u2 theta1 theta2) b = 0)
    (hdb : 0 < radiusDifference params u1 u2 theta1 theta2 b)
    (hd : ∀ t ∈ Ioo b (potential params u1 0), deriv (radiusDifference params u1 u2 theta1 theta2) t < 0) :
    False := by
  have hDelta := ground_pohozaevDifference_pos_at_positive_critical hu1 hu2 hN ha w1 w2 theta1 theta2
    hb0 hb1 (hb1.trans hA) hc hdb
  have hneg := ground_pohozaevDifference_eventually_neg_at_smaller_center hu1 hu2 hN ha w1 w2 theta1 theta2 hA
  have hg : ∀ᶠ t in 𝓝[<] potential params u1 0,
      b < t ∧ t < potential params u1 0 ∧ pohozaevDifference params u1 u2 theta1 theta2 t < 0 := by
    filter_upwards [hneg, self_mem_nhdsWithin,
      (eventually_gt_nhds hb1).filter_mono nhdsWithin_le_nhds] with t ht htA hbt
    exact ⟨hbt, mem_Iio.mp htA, ht⟩
  obtain ⟨t, hbt, htA, htDelta⟩ := hg.exists
  have hp := ground_pohozaevDifference_pos_after_interior hu1 hu2 hN ha w1 w2 theta1 theta2
    hb0 hbt htA (htA.trans hA) (fun s hs => hd s ⟨hs.1, hs.2.trans htA⟩) hDelta.le
  exact hp.not_ge htDelta.le

private theorem ground_comparison_inputs_compact {params : Parameters} {u : Profile params.N}
    (hu : IsGroundState params u) (hN : 3 ≤ params.N) (ha : params.alpha = 2)
    (w : TfcTf000.RadialBoundary.WeakRadialWitness u) (hp2 : 2 ≤ params.p)
    (theta : UnitSphere params.N) {b : ℝ} (hb : b < potential params u 0) :
    ContinuousOn (actualInverseY params u theta) (Icc (sourceLevel params) b) ∧
      ContinuousOn (fun t : ℝ => sourceReaction params t / (inverseSpeed params u theta t) ^ 2)
        (Icc (sourceLevel params) b) := by
  have hsl : sourceLevel params = compactLevel params := by
    simp only [sourceLevel, if_neg (not_lt_of_ge hp2)]
  have hbeta : 0 < sourceLevel params := by
    rw [hsl]
    exact ground_compact_level_pos hu w hp2 theta
  have hr : ContinuousOn (inverseRadius params u theta) (Icc (sourceLevel params) b) := by
    intro t ht
    exact (ground_inverseRadius_hasDerivAt hu hN ha w theta (hbeta.trans_le ht.1)
      (ht.2.trans_lt hb)).continuousAt.continuousWithinAt
  have hw : ContinuousOn (inverseSpeed params u theta) (Icc (sourceLevel params) b) := by
    intro t ht
    exact (ground_inverseSpeed_continuousAt hu hN ha w theta (hbeta.trans_le ht.1)
      (ht.2.trans_lt hb)).continuousWithinAt
  have hnz : ∀ t ∈ Icc (sourceLevel params) b, inverseSpeed params u theta t ≠ 0 :=
    fun t ht => (ground_inverseSpeed_pos hu hN ha w theta (hbeta.trans_le ht.1) (ht.2.trans_lt hb)).ne'
  have hH : ContinuousOn (sourcePrimitive params) (Icc (sourceLevel params) b) :=
    (sourcePrimitive_continuousOn hu.isAdmissible).mono (fun _ ht => mem_Ici.mpr ht.1)
  have hK : ContinuousOn (sourceRatio params) (Icc (sourceLevel params) b) :=
    (sourceRatio_continuousOn_compact hu.isAdmissible hp2).mono (fun _ ht => mem_Ici.mpr ht.1)
  have hF : ContinuousOn (sourceReaction params) (Icc (sourceLevel params) b) :=
    (sourceReaction_continuousOn hu.isAdmissible).mono (fun _ ht => mem_Ici.mpr ht.1)
  constructor
  · exact (((hr.mul hw).div_const 2).add ((hr.mul hH).div hw hnz)).sub (hK.const_mul (params.N : ℝ))
  · exact hF.div (hw.pow 2) (fun t ht => pow_ne_zero 2 (hnz t ht))

/-- G5b's actual closed source endpoint Delta(beta)=0 and continuous
coefficients pay strict interior positivity whenever d'<0. This includes
the p=2 F(beta)=0 endpoint without a time Lipschitz assumption. -/
theorem ground_pohozaevDifference_compact_pos_of_deriv_neg {params : Parameters}
    {u1 u2 : Profile params.N} (hu1 : IsGroundState params u1) (hu2 : IsGroundState params u2)
    (hN : 3 ≤ params.N) (ha : params.alpha = 2)
    (w1 : TfcTf000.RadialBoundary.WeakRadialWitness u1) (w2 : TfcTf000.RadialBoundary.WeakRadialWitness u2)
    (hp2 : 2 ≤ params.p) (theta1 theta2 : UnitSphere params.N) {b : ℝ}
    (hb0 : sourceLevel params < b) (hb1 : b < potential params u1 0)
    (hb2 : b < potential params u2 0)
    (hd : ∀ t ∈ Ioo (sourceLevel params) b,
      deriv (radiusDifference params u1 u2 theta1 theta2) t < 0) :
    0 < pohozaevDifference params u1 u2 theta1 theta2 b := by
  have hc1 := ground_comparison_inputs_compact hu1 hN ha w1 hp2 theta1 hb1
  have hc2 := ground_comparison_inputs_compact hu2 hN ha w2 hp2 theta2 hb2
  have hDelta : pohozaevDifference params u1 u2 theta1 theta2 (sourceLevel params) = 0 := by
    simp only [pohozaevDifference, ground_inverseY_compact_boundary hu1 hN ha w1 hp2 theta1,
      ground_inverseY_compact_boundary hu2 hN ha w2 hp2 theta2, sub_self]
  exact positive_of_linear_forcing hb0 hc1.2 (hc1.1.sub hc2.1)
    (fun t ht => ground_pohozaevDifference_hasDerivAt hu1 hu2 hN ha w1 w2 theta1 theta2
      ht.1 (ht.2.trans hb1) (ht.2.trans hb2))
    (fun t ht => ground_comparison_forcing_pos_of_radiusDifference_deriv_neg hu1 hu2 hN ha w1 w2
      theta1 theta2 ht.1 (ht.2.trans hb1) (ht.2.trans hb2) (hd t ht)) (hDelta.symm.le)

/-- Actual compact original profiles cannot have d'<0 throughout their
common level interval after labeling their actual centers A1<A2. -/
theorem ground_compact_not_deriv_neg_throughout {params : Parameters}
    {u1 u2 : Profile params.N} (hu1 : IsGroundState params u1) (hu2 : IsGroundState params u2)
    (hN : 3 ≤ params.N) (ha : params.alpha = 2)
    (w1 : TfcTf000.RadialBoundary.WeakRadialWitness u1) (w2 : TfcTf000.RadialBoundary.WeakRadialWitness u2)
    (hp2 : 2 ≤ params.p) (theta1 theta2 : UnitSphere params.N)
    (hA : potential params u1 0 < potential params u2 0)
    (hd : ∀ t ∈ Ioo (sourceLevel params) (potential params u1 0),
      deriv (radiusDifference params u1 u2 theta1 theta2) t < 0) : False := by
  have hbeta := ground_center_above_sourceLevel hu1 hN ha w1 theta1
  have hneg := ground_pohozaevDifference_eventually_neg_at_smaller_center hu1 hu2 hN ha w1 w2 theta1 theta2 hA
  have hg : ∀ᶠ t in 𝓝[<] potential params u1 0,
      sourceLevel params < t ∧ t < potential params u1 0 ∧
        pohozaevDifference params u1 u2 theta1 theta2 t < 0 := by
    filter_upwards [hneg, self_mem_nhdsWithin,
      (eventually_gt_nhds hbeta).filter_mono nhdsWithin_le_nhds] with t ht htA hbt
    exact ⟨hbt, mem_Iio.mp htA, ht⟩
  obtain ⟨t, hbt, htA, htDelta⟩ := hg.exists
  have hp := ground_pohozaevDifference_compact_pos_of_deriv_neg hu1 hu2 hN ha w1 w2 hp2 theta1 theta2
    hbt htA (htA.trans hA) (fun s hs => hd s ⟨hs.1, hs.2.trans htA⟩)
  exact hp.not_ge htDelta.le

end TfcTf000.NewtonComparisonPropagation
end S01

section S02
/-!
# Original Jacobi center endpoint without a parameter family

F041 / D3. The literal signed flux pays the Jacobi derivative/radius limit.
L'Hopital applied to the already proved actual J derivative pays J/r^(N+2)
and Y/r^2. An exact algebraic decomposition of the literal T then gives its
source center constant. No neighboring ground-state or IVP family, Taylor
remainder derivative, Y rate or positive T limit is an input.
-/


open Set Filter MeasureTheory
open scoped Topology

namespace TfcTf000.NewtonKernelCenterEndpoint

open TfcTf000.NewtonRadial TfcTf000.NewtonRepresentation TfcTf000.NewtonReaction TfcTf000.NewtonPrimitive
open TfcTf000.NewtonSourceSigns TfcTf000.NewtonInverseRadius TfcTf000.NewtonInverseEquation
open TfcTf000.NewtonLevelPohozaev TfcTf000.NewtonPohozaev TfcTf000.NewtonCompactPohozaev
open TfcTf000.NewtonSubcriticalPohozaev TfcTf000.NewtonCenterSecond
open TfcTf000.NewtonKernelSpaces TfcTf000.NewtonKernelCoefficient TfcTf000.NewtonKernelDensity
open TfcTf000.NewtonKernelFlux TfcTf000.NewtonKernelRepresentation TfcTf000.NewtonKernelInverse
open TfcTf000.NewtonKernelPohozaev

private theorem sourceRatio_deriv_continuousAt {params : Parameters}
    (hp : params.IsAdmissible) {t : ℝ} (ht : sourceLevel params < t) :
    ContinuousAt (deriv (sourceRatio params)) t := by
  have hH := (sourcePrimitive_hasDerivAt hp ht).continuousAt
  have hF := (sourceReaction_hasDerivAt hp ht).continuousAt
  have hFp : ContinuousAt (deriv (sourceReaction params)) t :=
    ((sourceReaction_contDiffAt hp ht).derivWithin (m := 0) (by simp)).continuousAt
  have hc : ContinuousAt (fun s : ℝ => 1 - sourcePrimitive params s *
      deriv (sourceReaction params) s / (sourceReaction params s) ^ 2) t :=
    continuousAt_const.sub ((hH.mul hFp).div (hF.pow 2)
      (pow_ne_zero 2 (sourceReaction_pos hp ht).ne'))
  apply hc.congr_of_eventuallyEq
  filter_upwards [Ioi_mem_nhds ht] with s hs
  exact (sourceRatio_hasDerivAt hp hs).deriv

/-- Actual Phi continuity strictly above beta follows from the genuine
source quotient derivative. It is not an extra source smoothness premise. -/
theorem sourcePhi_continuousAt {params : Parameters} (hp : params.IsAdmissible)
    {t : ℝ} (ht : sourceLevel params < t) : ContinuousAt (sourcePhi params) t :=
  (sourceRatio_deriv_continuousAt hp ht).sub continuousAt_const

private theorem inverseRadius_tendsto_center_right {params : Parameters} {u : Profile params.N}
    (hu : IsGroundState params u) (hN : 3 ≤ params.N) (ha : params.alpha = 2)
    (w : TfcTf000.RadialBoundary.WeakRadialWitness u) (theta : UnitSphere params.N) :
    Tendsto (inverseRadius params u theta) (𝓝[<] potential params u 0) (𝓝[>] 0) := by
  apply tendsto_nhdsWithin_iff.mpr
  refine ⟨ground_inverseRadius_tendsto_center hu hN ha w theta, ?_⟩
  have hA := hu.isSolution.potential_pos hu.isAdmissible (0 : Space params.N)
  filter_upwards [self_mem_nhdsWithin,
    (eventually_gt_nhds hA).filter_mono nhdsWithin_le_nhds] with t ht ht0
  exact ground_inverseRadius_pos hu w theta ht0 (mem_Iio.mp ht)

/-- The actual center derivative coefficient of the signed Jacobi solution
is derived from its regular flux and the actual coefficient continuity. -/
theorem ground_jacobi_deriv_div_tendsto_center {params : Parameters} {u : Profile params.N}
    (hu : IsGroundState params u) (hN : 3 ≤ params.N) (ha : params.alpha = 2)
    (w : TfcTf000.RadialBoundary.WeakRadialWitness u) (hp2 : params.p < 2)
    (theta : UnitSphere params.N) {z : ℝ → ℝ}
    (hz : WeightedC2Variation ((params.N : ℝ) - 2) z)
    (hODE : JacobiEquation (params.N : ℝ) (radialJacobiCoefficient params u theta) z) :
    Tendsto (fun r : ℝ => deriv z r / r) (𝓝[>] 0)
      (𝓝 (-deriv (sourceReaction params) (potential params u 0) * z 0 / (params.N : ℝ))) := by
  have hc : Continuous (signedRadialDensity params u theta z) :=
    (radialJacobiCoefficient_continuous hu hp2 theta).mul hz.regular.continuous
  have ht := radialSlope_div_tendsto_origin (by omega : 1 ≤ params.N)
    (ground_jacobi_moments_integrable hu hN ha w hp2 theta hz).1
    (hc.continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
  simp only [signedRadialDensity, radialJacobiCoefficient, rayPotential, zero_smul, neg_mul] at ht
  have heq : (fun r : ℝ => radialSlope params.N (signedRadialDensity params u theta z) r / r) =ᶠ[𝓝[>] 0]
      (fun r : ℝ => deriv z r / r) := by
    filter_upwards [self_mem_nhdsWithin] with r hr
    rw [jacobi_deriv_eq_radialSlope hN hz.regular hODE
      (radialJacobiCoefficient_continuous hu hp2 theta).continuousOn hr]
    rfl
  simpa only [neg_mul] using ht.congr' heq

/-- The actual base J center coefficient is paid by its exact derivative
and genuine speed/radius limit, without a Taylor expansion premise. -/
theorem ground_radialJ_scaled_tendsto_center {params : Parameters} {u : Profile params.N}
    (hu : IsGroundState params u) (hN : 3 ≤ params.N) (ha : params.alpha = 2)
    (w : TfcTf000.RadialBoundary.WeakRadialWitness u) (hp2 : params.p < 2)
    (theta : UnitSphere params.N) :
    Tendsto (fun r : ℝ => actualRadialJ params u theta r / r ^ ((params.N : ℝ) + 2))
      (𝓝[>] 0) (𝓝 ((sourceReaction params (potential params u 0)) ^ 2 *
        sourcePhi params (potential params u 0) / ((params.N : ℝ) * ((params.N : ℝ) + 2)))) := by
  have hn := hu.isAdmissible.N_pos_real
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
  · filter_upwards [self_mem_nhdsWithin] with r hr
    exact ground_radialJ_hasDerivAt hu hN ha w theta hr (Or.inl hp2)
  · filter_upwards [self_mem_nhdsWithin] with r hr
    replace hr : 0 < r := mem_Ioi.mp hr
    simpa only [show ((params.N : ℝ) + 2) - 1 = (params.N : ℝ) + 1 by ring] using
      Real.hasDerivAt_rpow_const (x := r) (p := (params.N : ℝ) + 2) (Or.inl hr.ne')
  · filter_upwards [self_mem_nhdsWithin] with r hr
    exact mul_ne_zero (by linarith : (params.N : ℝ) + 2 ≠ 0)
      (Real.rpow_pos_of_pos hr _).ne'

/-- The actual Y/r^2 center coefficient follows from the literal J/mass
quotient and the genuine inverse speed limit. -/
theorem ground_inverseY_scaled_tendsto_center {params : Parameters} {u : Profile params.N}
    (hu : IsGroundState params u) (hN : 3 ≤ params.N) (ha : params.alpha = 2)
    (w : TfcTf000.RadialBoundary.WeakRadialWitness u) (hp2 : params.p < 2)
    (theta : UnitSphere params.N) :
    Tendsto (fun t : ℝ => actualInverseY params u theta t / (inverseRadius params u theta t) ^ 2)
      (𝓝[<] potential params u 0) (𝓝 (sourceReaction params (potential params u 0) *
        sourcePhi params (potential params u 0) / ((params.N : ℝ) + 2))) := by
  have hn := hu.isAdmissible.N_pos_real
  have hA := ground_center_above_sourceLevel hu hN ha w theta
  have hF := sourceReaction_pos hu.isAdmissible hA
  have hd := ((ground_radialJ_scaled_tendsto_center hu hN ha w hp2 theta).comp
    (inverseRadius_tendsto_center_right hu hN ha w theta)).div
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
    (eventually_gt_nhds hAp).filter_mono nhdsWithin_le_nhds] with t ht ht0
  have hr := (ground_inverseRadius_pos hu w theta ht0 ht).ne'
  have hw := (ground_inverseSpeed_pos hu hN ha w theta ht0 ht).ne'
  have hsl : sourceLevel params < t := by simpa only [sourceLevel, if_pos hp2] using ht0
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

/-- Exact algebraic physical decomposition of T. It replaces the source's
local family computation without inserting any family as an oracle. -/
theorem levelJacobiPohozaev_eq_physical_decomposition {n t Kp : ℝ} {R W F H K Z D : ℝ → ℝ}
    (hn : n ≠ 0) (hr : R t ≠ 0) (hw : W t ≠ 0) (hHK : H t = F t * K t) :
    levelJacobiPohozaev R W H (fun s => Z s / W s) (inverseJacobiSlope n R W F Z D) t =
      (-R t * D t + R t * F t * Z t / W t + n * D t * K t / W t - n * Kp * Z t) +
        n * (Kp - (n - 2) / (2 * n)) * Z t -
        (F t * Z t / (W t) ^ 2 - D t / W t) * levelY n R W H K t := by
  dsimp only [levelJacobiPohozaev, inverseJacobiSlope, levelY]
  rw [hHK]
  field_simp [hn, hr, hw] <;> ring

/-- The literal original normalized T has exactly the D3.1 positive-center
coefficient. All required rates are derived, with no variation family. -/
theorem ground_inverseVariationPohozaev_tendsto_center {params : Parameters} {u : Profile params.N}
    (hu : IsGroundState params u) (hN : 3 ≤ params.N) (ha : params.alpha = 2)
    (w : TfcTf000.RadialBoundary.WeakRadialWitness u) (hp2 : params.p < 2)
    (theta : UnitSphere params.N) {z : ℝ → ℝ}
    (hz : WeightedC2Variation ((params.N : ℝ) - 2) z)
    (hODE : JacobiEquation (params.N : ℝ) (radialJacobiCoefficient params u theta) z)
    (hcenter : z 0 = 1) :
    Tendsto (inverseVariationPohozaev params u theta z) (𝓝[<] potential params u 0)
      (𝓝 (2 * (params.N : ℝ) * sourcePhi params (potential params u 0) / ((params.N : ℝ) + 2))) := by
  let A : ℝ := potential params u 0
  let R := inverseRadius params u theta
  let W := inverseSpeed params u theta
  let F := sourceReaction params
  let K := sourceRatio params
  let Z : ℝ → ℝ := fun t => z (R t)
  let D : ℝ → ℝ := fun t => deriv z (R t)
  have hn := hu.isAdmissible.N_pos_real
  have hA := ground_center_above_sourceLevel hu hN ha w theta
  have hF := sourceReaction_pos hu.isAdmissible hA
  have hR := ground_inverseRadius_tendsto_center hu hN ha w theta
  have hW := ground_inverseSpeed_div_radius_tendsto_center hu hN ha w theta
  have hRW := hW.inv₀ (div_pos hF hn).ne'
  simp only [inv_div] at hRW
  have hZ : Tendsto Z (𝓝[<] A) (𝓝 1) := by
    simpa only [hcenter, Function.comp_def] using hz.regular.continuous.continuousAt.tendsto.comp hR
  have hD : Tendsto D (𝓝[<] A) (𝓝 0) := by
    simpa only [hz.origin_slope, Function.comp_def] using
      (hz.regular.continuous_deriv (by norm_num)).continuousAt.tendsto.comp hR
  have hDr := (ground_jacobi_deriv_div_tendsto_center hu hN ha w hp2 theta hz hODE).comp
    (inverseRadius_tendsto_center_right hu hN ha w theta)
  simp only [hcenter, mul_one, Function.comp_apply] at hDr
  have hDW := hDr.div hW (div_pos hF hn).ne'
  have hDWcoeff : (-deriv F A / (params.N : ℝ)) / (F A / (params.N : ℝ)) = -deriv F A / F A := by
    field_simp [hF.ne', hn.ne'] <;> ring
  change Tendsto _ _ (𝓝 ((-deriv F A / (params.N : ℝ)) / (F A / (params.N : ℝ)))) at hDW
  rw [hDWcoeff] at hDW
  have hDoverW : Tendsto (fun t => D t / W t) (𝓝[<] A) (𝓝 (-deriv F A / F A)) := by
    apply hDW.congr'
    have hAp := hu.isSolution.potential_pos hu.isAdmissible (0 : Space params.N)
    filter_upwards [self_mem_nhdsWithin,
      (eventually_gt_nhds hAp).filter_mono nhdsWithin_le_nhds] with t ht ht0
    change (deriv z (inverseRadius params u theta t) / inverseRadius params u theta t) /
      (inverseSpeed params u theta t / inverseRadius params u theta t) =
      deriv z (inverseRadius params u theta t) / inverseSpeed params u theta t
    field_simp [(ground_inverseRadius_pos hu w theta ht0 ht).ne',
      (ground_inverseSpeed_pos hu hN ha w theta ht0 ht).ne'] <;> ring
  have hFl : Tendsto F (𝓝[<] A) (𝓝 (F A)) :=
    (sourceReaction_hasDerivAt hu.isAdmissible hA).continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  have hKl : Tendsto K (𝓝[<] A) (𝓝 (K A)) :=
    (sourceRatio_hasDerivAt hu.isAdmissible hA).continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  have hKpl : Tendsto (deriv K) (𝓝[<] A) (𝓝 (deriv K A)) :=
    (sourceRatio_deriv_continuousAt hu.isAdmissible hA).tendsto.mono_left nhdsWithin_le_nhds
  have hPhi : Tendsto (sourcePhi params) (𝓝[<] A) (𝓝 (sourcePhi params A)) :=
    (sourcePhi_continuousAt hu.isAdmissible hA).tendsto.mono_left nhdsWithin_le_nhds
  have hphys := ((((hR.mul hD).neg).add ((hRW.mul hFl).mul hZ)).add
    ((hDoverW.mul hKl).const_mul (params.N : ℝ))).sub
    ((hKpl.mul hZ).const_mul (params.N : ℝ))
  have hphyscoeff : -(0 * 0) + ((params.N : ℝ) / F A * F A) * 1 +
      (params.N : ℝ) * (-deriv F A / F A * K A) - (params.N : ℝ) * (deriv K A * 1) = 0 := by
    have he := (sourceRatio_hasDerivAt hu.isAdmissible hA).deriv
    change deriv K A = 1 - sourcePrimitive params A * deriv F A / (F A) ^ 2 at he
    rw [he]
    dsimp only [K, sourceRatio, F]
    have hFA : sourceReaction params A ≠ 0 := hF.ne'
    field_simp [hFA] <;> ring
  rw [hphyscoeff] at hphys
  have hfactor := ((hFl.mul hZ).div (hW.pow 2) (pow_ne_zero 2 (div_pos hF hn).ne')).sub
    ((hR.pow 2).mul hDoverW)
  have hfactorcoeff : F A * 1 / (F A / (params.N : ℝ)) ^ 2 - 0 ^ 2 * (-deriv F A / F A) =
      (params.N : ℝ) ^ 2 / F A := by
    field_simp [hF.ne', hn.ne'] <;> ring
  rw [hfactorcoeff] at hfactor
  have hY := ground_inverseY_scaled_tendsto_center hu hN ha w hp2 theta
  have hd := (hphys.add ((hPhi.mul hZ).const_mul (params.N : ℝ))).sub (hfactor.mul hY)
  have hfinal : 0 + (params.N : ℝ) * (sourcePhi params A * 1) -
      ((params.N : ℝ) ^ 2 / F A) * (F A * sourcePhi params A / ((params.N : ℝ) + 2)) =
      2 * (params.N : ℝ) * sourcePhi params A / ((params.N : ℝ) + 2) := by
    dsimp only [F]
    have hFA : sourceReaction params A ≠ 0 := hF.ne'
    field_simp [hFA, (by linarith : (params.N : ℝ) + 2 ≠ 0)] <;> ring
  change Tendsto _ _ (𝓝 (0 + (params.N : ℝ) * (sourcePhi params A * 1) -
    ((params.N : ℝ) ^ 2 / F A) * (F A * sourcePhi params A / ((params.N : ℝ) + 2)))) at hd
  rw [hfinal] at hd
  apply hd.congr'
  have hAp := hu.isSolution.potential_pos hu.isAdmissible (0 : Space params.N)
  filter_upwards [self_mem_nhdsWithin,
    (eventually_gt_nhds hAp).filter_mono nhdsWithin_le_nhds] with t ht ht0
  have hr := (ground_inverseRadius_pos hu w theta ht0 ht).ne'
  have hw := (ground_inverseSpeed_pos hu hN ha w theta ht0 ht).ne'
  have hsl : sourceLevel params < t := by simpa only [sourceLevel, if_pos hp2] using ht0
  have hHK : sourcePrimitive params t = F t * K t := by
    dsimp only [F, K, sourceRatio]
    field_simp [(sourceReaction_pos hu.isAdmissible hsl).ne'] <;> ring
  have he := levelJacobiPohozaev_eq_physical_decomposition (n := (params.N : ℝ))
    (R := R) (W := W) (F := F) (H := sourcePrimitive params) (K := K) (Z := Z) (D := D)
    (Kp := deriv K t) hn.ne' hr hw hHK
  change _ = levelJacobiPohozaev R W (sourcePrimitive params) (fun s => Z s / W s)
    (inverseJacobiSlope (params.N : ℝ) R W F Z D) t
  rw [he]
  dsimp only [sourcePhi, R, W, F, K, Z, D, actualInverseY, levelY, Pi.div_apply]
  field_simp [hr, hw, hn.ne'] <;> ring

/-- D3's strictly positive T is now a consequence of the exact center
constant and the original center-above-crossing theorem. -/
theorem ground_inverseVariationPohozaev_eventually_pos_center {params : Parameters} {u : Profile params.N}
    (hu : IsGroundState params u) (hN : 3 ≤ params.N) (ha : params.alpha = 2)
    (w : TfcTf000.RadialBoundary.WeakRadialWitness u) (hp2 : params.p < 2)
    (theta : UnitSphere params.N) {z : ℝ → ℝ}
    (hz : WeightedC2Variation ((params.N : ℝ) - 2) z)
    (hODE : JacobiEquation (params.N : ℝ) (radialJacobiCoefficient params u theta) z)
    (hcenter : z 0 = 1) :
    ∀ᶠ t in 𝓝[<] potential params u 0, 0 < inverseVariationPohozaev params u theta z t := by
  have hPhi := (sourcePhi_subcritical_pos_iff hu.isAdmissible ha hp2
    (ground_center_above_sourceLevel hu hN ha w theta)).mpr
      (ground_center_above_crossingLevel hu hN ha w hp2 theta)
  have hn := hu.isAdmissible.N_pos_real
  have hpositive : 0 < 2 * (params.N : ℝ) * sourcePhi params (potential params u 0) /
      ((params.N : ℝ) + 2) := by positivity
  exact (ground_inverseVariationPohozaev_tendsto_center hu hN ha w hp2 theta hz hODE hcenter).eventually
    (Ioi_mem_nhds hpositive)

end TfcTf000.NewtonKernelCenterEndpoint
end S02

section S03
/-!
# Genuine center regularity of the weaker integral Jacobi class

F041 / the original final corollary. Continuity and the literal signed Newton
representation pay both derivatives at zero and C2 of the even working
profile. No center derivative, C2 hypothesis or derivative weight is added
to the original weak input. The eventual weight recovery remains separate.
-/


open Set Filter MeasureTheory
open scoped Topology ContDiff

namespace TfcTf000.NewtonKernelIntegralRegularity

open TfcTf000.NewtonRepresentation TfcTf000.NewtonRadial TfcTf000.NewtonCenterSecond
open TfcTf000.NewtonKernelSpaces TfcTf000.NewtonKernelDensity TfcTf000.NewtonKernelCoefficient
open TfcTf000.NewtonKernelIntegralRepresentation TfcTf000.NewtonSourceAsymptotics
open TfcTf000.SmallSetInteraction

private theorem evenProfile_continuous {Z : ℝ → ℝ}
    (hZ : ContinuousOn Z (Ici (0 : ℝ))) : Continuous (evenProfile Z) :=
  hZ.comp_continuous continuous_abs (fun r => mem_Ici.mpr (abs_nonneg r))

private theorem evenProfile_hasDerivAt_neg {N : ℕ} {Z rho : ℝ → ℝ}
    (hd : ∀ r > 0, HasDerivAt (evenProfile Z) (radialSlope N rho r) r)
    {r : ℝ} (hr : r < 0) :
    HasDerivAt (evenProfile Z) (-radialSlope N rho (-r)) r := by
  have hc : HasDerivAt (fun s : ℝ => evenProfile Z (-s))
      (-radialSlope N rho (-r)) r := by
    simpa only [Function.comp_def, id_eq, mul_neg_one] using
      (hd (-r) (neg_pos.mpr hr)).comp r (hasDerivAt_id' r).neg
  convert hc using 1
  funext s
  simp only [evenProfile, abs_neg]

private theorem evenProfile_hasDerivAt_zero {N : ℕ} (hN : 1 ≤ N)
    {Z rho : ℝ → ℝ} (hZ : ContinuousOn Z (Ici (0 : ℝ)))
    (hc : Continuous rho)
    (hm : IntegrableOn (fun s : ℝ => s ^ ((N : ℝ) - 1) * rho s) (Ioi 0))
    (hd : ∀ r > 0, HasDerivAt (evenProfile Z) (radialSlope N rho r) r) :
    HasDerivAt (evenProfile Z) 0 0 := by
  have hratio := radialSlope_div_tendsto_origin hN hm
    (hc.continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
  have hid : Tendsto (fun r : ℝ => r) (𝓝[>] 0) (𝓝 0) :=
    tendsto_id.mono_left nhdsWithin_le_nhds
  have hslope : Tendsto (radialSlope N rho) (𝓝[>] 0) (𝓝 0) := by
    have ht := hratio.mul hid
    simp only [mul_zero] at ht
    apply ht.congr'
    filter_upwards [self_mem_nhdsWithin] with r hr
    have hr0 : 0 < r := mem_Ioi.mp hr
    exact div_mul_cancel₀ (radialSlope N rho r) hr0.ne'
  have hff : ∀ᶠ r in 𝓝[>] (0 : ℝ),
      HasDerivAt (fun s : ℝ => evenProfile Z s - evenProfile Z 0) (radialSlope N rho r) r := by
    filter_upwards [self_mem_nhdsWithin] with r hr
    exact (hd r (mem_Ioi.mp hr)).sub_const (evenProfile Z 0)
  have hfa : Tendsto (fun r : ℝ => evenProfile Z r - evenProfile Z 0)
      (𝓝[>] 0) (𝓝 0) := by
    have hz0 : Tendsto (evenProfile Z) (𝓝[>] 0) (𝓝 (evenProfile Z 0)) :=
      ((evenProfile_continuous hZ).continuousAt (x := 0)).tendsto.mono_left nhdsWithin_le_nhds
    simpa only [sub_self] using hz0.sub_const (evenProfile Z 0)
  have hright : Tendsto (fun r : ℝ => (evenProfile Z r - evenProfile Z 0) / r)
      (𝓝[>] 0) (𝓝 0) := HasDerivAt.lhopital_zero_nhdsGT hff
    (Eventually.of_forall (fun r => hasDerivAt_id' r))
    (Eventually.of_forall (fun _ => one_ne_zero)) hfa hid
    (by simpa only [div_one] using hslope)
  have habs := hright.comp tendsto_abs_nhdsNE_zero
  have hn : Tendsto (fun r : ℝ => ‖(evenProfile Z r - evenProfile Z 0) / r‖)
      (𝓝[≠] 0) (𝓝 0) := by
    apply (tendsto_zero_iff_norm_tendsto_zero.mp habs).congr'
    exact Eventually.of_forall (fun r => by
      simp only [Function.comp_def, evenProfile, abs_abs, norm_div, Real.norm_eq_abs])
  rw [hasDerivAt_iff_tendsto_slope, slope_fun_def_field]
  simp only [sub_zero]
  exact tendsto_zero_iff_norm_tendsto_zero.mpr hn

private theorem evenProfile_hasDerivAt_deriv_pos {N : ℕ} {Z rho : ℝ → ℝ}
    (hc : Continuous rho)
    (hm : IntegrableOn (fun s : ℝ => s ^ ((N : ℝ) - 1) * rho s) (Ioi 0))
    (hd : ∀ r > 0, HasDerivAt (evenProfile Z) (radialSlope N rho r) r)
    {r : ℝ} (hr : 0 < r) :
    HasDerivAt (deriv (evenProfile Z))
      (-((N : ℝ) - 1) / r * radialSlope N rho r - rho r) r := by
  apply (radialSlope_hasDerivAt hc.measurable hm hr hc.continuousAt).congr_of_eventuallyEq
  filter_upwards [Ioi_mem_nhds hr] with s hs
  exact (hd s (mem_Ioi.mp hs)).deriv

private theorem evenProfile_hasDerivAt_deriv_neg {N : ℕ} {Z rho : ℝ → ℝ}
    (hc : Continuous rho)
    (hm : IntegrableOn (fun s : ℝ => s ^ ((N : ℝ) - 1) * rho s) (Ioi 0))
    (hd : ∀ r > 0, HasDerivAt (evenProfile Z) (radialSlope N rho r) r)
    {r : ℝ} (hr : r < 0) :
    HasDerivAt (deriv (evenProfile Z))
      (-((N : ℝ) - 1) / (-r) * radialSlope N rho (-r) - rho (-r)) r := by
  have hcomp := ((evenProfile_hasDerivAt_deriv_pos hc hm hd (neg_pos.mpr hr)).comp r
    (hasDerivAt_id' r).neg).neg
  have hcneg : HasDerivAt (fun s : ℝ => -deriv (evenProfile Z) (-s))
      (-((N : ℝ) - 1) / (-r) * radialSlope N rho (-r) - rho (-r)) r := by
    apply hcomp.congr_deriv
    ring
  apply hcneg.congr_of_eventuallyEq
  filter_upwards [Iio_mem_nhds hr] with s hs
  have hs0 : s < 0 := mem_Iio.mp hs
  rw [(evenProfile_hasDerivAt_neg hd hs0).deriv,
    (hd (-s) (neg_pos.mpr hs0)).deriv]

private theorem evenProfile_hasDerivAt_deriv_zero {N : ℕ} (hN : 1 ≤ N)
    {Z rho : ℝ → ℝ} (hZ : ContinuousOn Z (Ici (0 : ℝ)))
    (hc : Continuous rho)
    (hm : IntegrableOn (fun s : ℝ => s ^ ((N : ℝ) - 1) * rho s) (Ioi 0))
    (hd : ∀ r > 0, HasDerivAt (evenProfile Z) (radialSlope N rho r) r) :
    HasDerivAt (deriv (evenProfile Z)) (-rho 0 / (N : ℝ)) 0 := by
  have ht := radialSlope_div_tendsto_origin hN hm
    (hc.continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
  have htfull := ht.comp tendsto_abs_nhdsNE_zero
  change Tendsto (fun r : ℝ => radialSlope N rho |r| / |r|)
    (𝓝[≠] 0) (𝓝 (-rho 0 / (N : ℝ))) at htfull
  rw [hasDerivAt_iff_tendsto_slope, slope_fun_def_field,
    (evenProfile_hasDerivAt_zero hN hZ hc hm hd).deriv]
  simp only [sub_zero]
  apply htfull.congr'
  filter_upwards [self_mem_nhdsWithin] with r hr
  have hrne : r ≠ 0 := by simpa only [mem_compl_iff, mem_singleton_iff] using hr
  rcases lt_or_gt_of_ne hrne with hrneg | hrpos
  · rw [(evenProfile_hasDerivAt_neg hd hrneg).deriv,
      abs_of_neg hrneg, div_neg, neg_div]
  · rw [(hd r hrpos).deriv, abs_of_pos hrpos]

/-- The center C2 conclusion follows from continuity and the signed Newton
flux derivative. The actual weak integral consumer below supplies that
positive-radius derivative from its literal convolution equation. -/
theorem evenProfile_contDiff_two_of_newton_flux {N : ℕ} (hN : 1 ≤ N)
    {Z rho : ℝ → ℝ} (hZ : ContinuousOn Z (Ici (0 : ℝ)))
    (hc : Continuous rho)
    (hm : IntegrableOn (fun s : ℝ => s ^ ((N : ℝ) - 1) * rho s) (Ioi 0))
    (hd : ∀ r > 0, HasDerivAt (evenProfile Z) (radialSlope N rho r) r) :
    ContDiff ℝ 2 (evenProfile Z) ∧ HasDerivAt (evenProfile Z) 0 0 ∧
      HasDerivAt (deriv (evenProfile Z)) (-rho 0 / (N : ℝ)) 0 := by
  have hd0 := evenProfile_hasDerivAt_zero hN hZ hc hm hd
  have hd20 := evenProfile_hasDerivAt_deriv_zero hN hZ hc hm hd
  have hdiff : Differentiable ℝ (evenProfile Z) := by
    intro r
    rcases lt_trichotomy r 0 with hr | hr | hr
    · exact (evenProfile_hasDerivAt_neg hd hr).differentiableAt
    · subst r; exact hd0.differentiableAt
    · exact (hd r hr).differentiableAt
  have hdiffderiv : Differentiable ℝ (deriv (evenProfile Z)) := by
    intro r
    rcases lt_trichotomy r 0 with hr | hr | hr
    · exact (evenProfile_hasDerivAt_deriv_neg hc hm hd hr).differentiableAt
    · subst r; exact hd20.differentiableAt
    · exact (evenProfile_hasDerivAt_deriv_pos hc hm hd hr).differentiableAt
  let Q : ℝ → ℝ := fun r => -((N : ℝ) - 1) / r * radialSlope N rho r - rho r
  have hQcont : ∀ r > 0, ContinuousAt Q r := by
    intro r hr
    exact ((continuousAt_const.div continuousAt_id hr.ne').mul
      (radialSlope_hasDerivAt hc.measurable hm hr hc.continuousAt).continuousAt).sub hc.continuousAt
  have hsecondpos : ∀ r > 0, ContinuousAt (deriv (deriv (evenProfile Z))) r := by
    intro r hr
    apply (hQcont r hr).congr_of_eventuallyEq
    filter_upwards [Ioi_mem_nhds hr] with s hs
    exact (evenProfile_hasDerivAt_deriv_pos hc hm hd (mem_Ioi.mp hs)).deriv
  have hratio := radialSlope_div_tendsto_origin hN hm
    (hc.continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
  have hNr : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  have hQlimit : Tendsto Q (𝓝[>] 0) (𝓝 (-rho 0 / (N : ℝ))) := by
    have heq : -((N : ℝ) - 1) * (-rho 0 / (N : ℝ)) - rho 0 = -rho 0 / (N : ℝ) := by
      field_simp [hNr.ne']
      ring
    rw [← heq]
    apply ((hratio.const_mul (-((N : ℝ) - 1))).sub
      (hc.continuousAt.tendsto.mono_left nhdsWithin_le_nhds)).congr'
    exact Eventually.of_forall (fun r => by dsimp only [Q]; ring)
  have hQabs := hQlimit.comp tendsto_abs_nhdsNE_zero
  have hsecondcont : Continuous (deriv (deriv (evenProfile Z))) := by
    apply continuous_iff_continuousAt.mpr
    intro r
    rcases lt_trichotomy r 0 with hr | hr | hr
    · have hcomp : ContinuousAt (fun s : ℝ => deriv (deriv (evenProfile Z)) (-s)) r :=
        (hsecondpos (-r) (neg_pos.mpr hr)).comp continuousAt_id.neg
      apply hcomp.congr_of_eventuallyEq
      filter_upwards [Iio_mem_nhds hr] with s hs
      have hs0 : s < 0 := mem_Iio.mp hs
      rw [(evenProfile_hasDerivAt_deriv_neg hc hm hd hs0).deriv,
        (evenProfile_hasDerivAt_deriv_pos hc hm hd (neg_pos.mpr hs0)).deriv]
    · subst r
      rw [continuousAt_iff_punctured_nhds, hd20.deriv]
      apply hQabs.congr'
      filter_upwards [self_mem_nhdsWithin] with s hs
      change Q |s| = deriv (deriv (evenProfile Z)) s
      have hsne : s ≠ 0 := by simpa only [mem_compl_iff, mem_singleton_iff] using hs
      rcases lt_or_gt_of_ne hsne with hsneg | hspos
      · rw [(evenProfile_hasDerivAt_deriv_neg hc hm hd hsneg).deriv, abs_of_neg hsneg]
      · rw [(evenProfile_hasDerivAt_deriv_pos hc hm hd hspos).deriv, abs_of_pos hspos]
    · exact hsecondpos r hr
  have hderivC1 : ContDiff ℝ 1 (deriv (evenProfile Z)) :=
    contDiff_one_iff_deriv.mpr ⟨hdiffderiv, hsecondcont⟩
  refine ⟨?_, hd0, hd20⟩
  change ContDiff ℝ ((1 : ℕ∞ω) + 1) (evenProfile Z)
  exact contDiff_succ_iff_deriv.mpr ⟨hdiff, by simp, hderivC1⟩

/-- Original weak integral class: actual even C2 regularity and both center
Jacobi derivatives are conclusions. Only the stated continuity, zeroth
weight and literal unchanged Gamma convolution equation are hypotheses. -/
theorem ground_integral_variation_contDiff_two {params : Parameters} {u : Profile params.N}
    (hu : IsGroundState params u) (hN : 3 ≤ params.N) (ha : params.alpha = 2)
    (w : TfcTf000.RadialBoundary.WeakRadialWitness u) (hp2 : params.p < 2)
    (theta : UnitSphere params.N) {sigma : ℝ} {Z : ℝ → ℝ}
    (hZ : WeightedContinuousVariation sigma Z) (hsigma : 0 ≤ sigma)
    (hgamma : (params.N : ℝ) < sigma + ((params.N : ℝ) - 2) * (sourceDensityExponent params - 1))
    (hIntegral : ∀ x : Space params.N, Z ‖x‖ =
      densityPotential params.N 2 (signedSpatialDensity params u Z) x) :
    ContDiff ℝ 2 (evenProfile Z) ∧ HasDerivAt (evenProfile Z) 0 0 ∧
      HasDerivAt (deriv (evenProfile Z))
        (-signedRadialDensity params u theta Z 0 / (params.N : ℝ)) 0 := by
  have hc := signedEvenDensity_continuous hu hp2 theta hZ
  have hm := (signedEvenDensity_moments_integrable hu hN ha w hp2 theta hZ hsigma hgamma).1
  have hd : ∀ r > 0, HasDerivAt (evenProfile Z)
      (radialSlope params.N (signedEvenDensity params u theta Z) r) r :=
    fun r hr => ground_integral_variation_hasDerivAt hu hN ha w hp2 theta hZ hsigma hgamma hIntegral hr
  simpa only [signedEvenDensity, abs_zero] using
    evenProfile_contDiff_two_of_newton_flux (by omega : 1 ≤ params.N) hZ.continuous hc hm hd

/-- The positive-radius physical Jacobi equation is derived from the
literal weak integral equation, not imposed on the weak input. -/
theorem ground_integral_variation_jacobiEquation {params : Parameters} {u : Profile params.N}
    (hu : IsGroundState params u) (hN : 3 ≤ params.N) (ha : params.alpha = 2)
    (w : TfcTf000.RadialBoundary.WeakRadialWitness u) (hp2 : params.p < 2)
    (theta : UnitSphere params.N) {sigma : ℝ} {Z : ℝ → ℝ}
    (hZ : WeightedContinuousVariation sigma Z) (hsigma : 0 ≤ sigma)
    (hgamma : (params.N : ℝ) < sigma + ((params.N : ℝ) - 2) * (sourceDensityExponent params - 1))
    (hIntegral : ∀ x : Space params.N, Z ‖x‖ =
      densityPotential params.N 2 (signedSpatialDensity params u Z) x) :
    JacobiEquation (params.N : ℝ) (radialJacobiCoefficient params u theta) (evenProfile Z) := by
  intro r hr
  rw [(ground_integral_variation_hasDerivAt_deriv hu hN ha w hp2 theta hZ hsigma hgamma hIntegral hr).deriv,
    (ground_integral_variation_hasDerivAt hu hN ha w hp2 theta hZ hsigma hgamma hIntegral hr).deriv,
    evenProfile_of_nonneg Z hr.le]
  simp only [signedEvenDensity, abs_of_pos hr, signedRadialDensity]
  ring

end TfcTf000.NewtonKernelIntegralRegularity
end S03
