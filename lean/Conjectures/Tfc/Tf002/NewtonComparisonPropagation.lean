import Conjectures.Tfc.Tf002.NewtonComparisonForcing
import Conjectures.Tfc.Tf002.NewtonInverseEndpoint
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic

-- Port of the original TFC 4.32.1 source released in the Goldbach Proofs
-- Apache-2.0 repository at 243c7a8980cd5688cb28803d8a461ec88d290945.
-- Changes adapt module paths and proofs to the 4.36.0 checker.

/-!
# Actual G5 integrating-factor propagation and endpoint contradictions

F027 / G5.3 and G5b. A genuine compact-interval integrating factor pays
positive Delta propagation. Actual original equations and closed source
continuity pay its inputs. No integration reaches a singular center;
actual negative center limits give the contradictions. No noncrossing or
successful-center uniqueness is assumed or asserted by this module.
-/

noncomputable section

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
