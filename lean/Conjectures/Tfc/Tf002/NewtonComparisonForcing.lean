import Conjectures.Tfc.Tf002.NewtonComparisonEquations
import Conjectures.Tfc.Tf002.NewtonSubcriticalPohozaev
import Mathlib.Tactic

-- Port of the original TFC 4.32.1 source released in the Goldbach Proofs
-- Apache-2.0 repository at 243c7a8980cd5688cb28803d8a461ec88d290945.
-- Changes adapt module paths and proofs to the 4.36.0 checker.

/-!
# Positive forcing and the actual smaller-center obstruction in G5

F027 / G5. The actual original J/Y positivity and actual speed/radius
limits pay the forcing sign and the smaller-center signs. No assumed
positive Y, comparison ODE, or noncrossing configuration is used.
-/

noncomputable section

open Set Filter
open scoped Topology

namespace TfcTf000.NewtonComparisonForcing

open TfcTf000.NewtonRepresentation TfcTf000.NewtonCompact TfcTf000.NewtonReaction
open TfcTf000.NewtonInverseRadius TfcTf000.NewtonInverseEquation TfcTf000.NewtonPrimitive
open TfcTf000.NewtonLevelPohozaev TfcTf000.NewtonSubcriticalPohozaev TfcTf000.NewtonComparisonEquations

private theorem ground_level_pos {params : Parameters} {u : Profile params.N}
    (hu : IsGroundState params u) (w : TfcTf000.RadialBoundary.WeakRadialWitness u)
    (theta : UnitSphere params.N) {t : ℝ} (ht : sourceLevel params < t) : 0 < t := by
  by_cases hp2 : params.p < 2
  · simpa only [sourceLevel, if_pos hp2] using ht
  · have hbeta := ground_compact_level_pos hu w (le_of_not_gt hp2) theta
    exact hbeta.trans (by simpa only [sourceLevel, if_neg hp2] using ht)

/-- The actual homogeneous comparison coefficient is positive inside. -/
theorem ground_comparison_coefficient_pos {params : Parameters} {u : Profile params.N}
    (hu : IsGroundState params u) (hN : 3 ≤ params.N) (ha : params.alpha = 2)
    (w : TfcTf000.RadialBoundary.WeakRadialWitness u) (theta : UnitSphere params.N)
    {t : ℝ} (ht : sourceLevel params < t) (htA : t < potential params u 0) :
    0 < sourceReaction params t / (inverseSpeed params u theta t) ^ 2 := by
  have ht0 := ground_level_pos hu w theta ht
  exact div_pos (sourceReaction_pos hu.isAdmissible ht)
    (pow_pos (ground_inverseSpeed_pos hu hN ha w theta ht0 htA) 2)

/-- Actual Y2 positivity and actual speed ordering pay B>0 in G5.3. -/
theorem ground_comparison_forcing_pos_of_radiusDifference_deriv_neg {params : Parameters}
    {u1 u2 : Profile params.N} (hu1 : IsGroundState params u1) (hu2 : IsGroundState params u2)
    (hN : 3 ≤ params.N) (ha : params.alpha = 2)
    (w1 : TfcTf000.RadialBoundary.WeakRadialWitness u1) (w2 : TfcTf000.RadialBoundary.WeakRadialWitness u2)
    (theta1 theta2 : UnitSphere params.N) {t : ℝ}
    (ht : sourceLevel params < t) (ht1 : t < potential params u1 0)
    (ht2 : t < potential params u2 0)
    (hd : deriv (radiusDifference params u1 u2 theta1 theta2) t < 0) :
    0 < sourceReaction params t * actualInverseY params u2 theta2 t *
      (1 / (inverseSpeed params u1 theta1 t) ^ 2 - 1 / (inverseSpeed params u2 theta2 t) ^ 2) := by
  have ht0 := ground_level_pos hu1 w1 theta1 ht
  have hw1 := ground_inverseSpeed_pos hu1 hN ha w1 theta1 ht0 ht1
  have hw2 := ground_inverseSpeed_pos hu2 hN ha w2 theta2 ht0 ht2
  have hlt := (ground_radiusDifference_deriv_neg_iff hu1 hu2 hN ha w1 w2 theta1 theta2 ht ht1 ht2).mp hd
  have hsq := (sq_lt_sq₀ hw1.le hw2.le).mpr hlt
  have hinv := one_div_lt_one_div_of_lt (pow_pos hw1 2) hsq
  exact mul_pos (mul_pos (sourceReaction_pos hu1.isAdmissible ht)
    (ground_inverseY_pos hu2 hN ha w2 theta2 ht ht2)) (sub_pos.mpr hinv)

/-- The actual difference is positive at a positive critical radius difference. -/
theorem ground_pohozaevDifference_pos_at_positive_critical {params : Parameters}
    {u1 u2 : Profile params.N} (hu1 : IsGroundState params u1) (hu2 : IsGroundState params u2)
    (hN : 3 ≤ params.N) (ha : params.alpha = 2)
    (w1 : TfcTf000.RadialBoundary.WeakRadialWitness u1) (w2 : TfcTf000.RadialBoundary.WeakRadialWitness u2)
    (theta1 theta2 : UnitSphere params.N) {t : ℝ}
    (ht : sourceLevel params < t) (ht1 : t < potential params u1 0)
    (ht2 : t < potential params u2 0)
    (hc : deriv (radiusDifference params u1 u2 theta1 theta2) t = 0)
    (hd : 0 < radiusDifference params u1 u2 theta1 theta2 t) :
    0 < pohozaevDifference params u1 u2 theta1 theta2 t := by
  have ht0 := ground_level_pos hu1 w1 theta1 ht
  have hw1 := ground_inverseSpeed_pos hu1 hN ha w1 theta1 ht0 ht1
  rw [ground_pohozaevDifference_eq_at_critical hu1 hu2 hN ha w1 w2 theta1 theta2 ht ht1 ht2 hc]
  exact mul_pos hd (add_pos (div_pos hw1 (by norm_num))
    (div_pos (sourcePrimitive_pos hu1.isAdmissible ht) hw1))

/-- The physical first center limit is zero; the second profile is smooth
and has positive Y at that interior source level. Its totalized center value
is never substituted for its physical one-sided limit. -/
theorem ground_pohozaevDifference_tendsto_smaller_center {params : Parameters}
    {u1 u2 : Profile params.N} (hu1 : IsGroundState params u1) (hu2 : IsGroundState params u2)
    (hN : 3 ≤ params.N) (ha : params.alpha = 2)
    (w1 : TfcTf000.RadialBoundary.WeakRadialWitness u1) (w2 : TfcTf000.RadialBoundary.WeakRadialWitness u2)
    (theta1 theta2 : UnitSphere params.N)
    (hA : potential params u1 0 < potential params u2 0) :
    Tendsto (pohozaevDifference params u1 u2 theta1 theta2)
      (𝓝[<] potential params u1 0) (𝓝 (-actualInverseY params u2 theta2 (potential params u1 0))) := by
  have hsource := ground_center_above_sourceLevel hu1 hN ha w1 theta1
  have h2 : Tendsto (actualInverseY params u2 theta2) (𝓝[<] potential params u1 0)
      (𝓝 (actualInverseY params u2 theta2 (potential params u1 0))) :=
    (ground_inverseY_hasDerivAt hu2 hN ha w2 theta2 hsource hA).continuousAt.tendsto.mono_left
      nhdsWithin_le_nhds
  change Tendsto (fun t : ℝ => actualInverseY params u1 theta1 t - actualInverseY params u2 theta2 t)
    (𝓝[<] potential params u1 0) (𝓝 (-actualInverseY params u2 theta2 (potential params u1 0)))
  simpa only [zero_sub] using (ground_inverseY_tendsto_center hu1 hN ha w1 theta1).sub h2

/-- Actual Delta is strictly negative near the smaller center. -/
theorem ground_pohozaevDifference_eventually_neg_at_smaller_center {params : Parameters}
    {u1 u2 : Profile params.N} (hu1 : IsGroundState params u1) (hu2 : IsGroundState params u2)
    (hN : 3 ≤ params.N) (ha : params.alpha = 2)
    (w1 : TfcTf000.RadialBoundary.WeakRadialWitness u1) (w2 : TfcTf000.RadialBoundary.WeakRadialWitness u2)
    (theta1 theta2 : UnitSphere params.N)
    (hA : potential params u1 0 < potential params u2 0) :
    ∀ᶠ t in 𝓝[<] potential params u1 0, pohozaevDifference params u1 u2 theta1 theta2 t < 0 := by
  have hpos := ground_inverseY_pos hu2 hN ha w2 theta2
    (ground_center_above_sourceLevel hu1 hN ha w1 theta1) hA
  exact (ground_pohozaevDifference_tendsto_smaller_center hu1 hu2 hN ha w1 w2 theta1 theta2 hA).eventually
    (eventually_lt_nhds (neg_lt_zero.mpr hpos))

/-- The actual radius difference is negative near the smaller center. -/
theorem ground_radiusDifference_eventually_neg_at_smaller_center {params : Parameters}
    {u1 u2 : Profile params.N} (hu1 : IsGroundState params u1) (hu2 : IsGroundState params u2)
    (hN : 3 ≤ params.N) (ha : params.alpha = 2)
    (w1 : TfcTf000.RadialBoundary.WeakRadialWitness u1) (w2 : TfcTf000.RadialBoundary.WeakRadialWitness u2)
    (theta1 theta2 : UnitSphere params.N)
    (hA : potential params u1 0 < potential params u2 0) :
    ∀ᶠ t in 𝓝[<] potential params u1 0, radiusDifference params u1 u2 theta1 theta2 t < 0 := by
  have ht0 := hu1.isSolution.potential_pos hu1.isAdmissible (0 : Space params.N)
  have h2 : Tendsto (inverseRadius params u2 theta2) (𝓝[<] potential params u1 0)
      (𝓝 (inverseRadius params u2 theta2 (potential params u1 0))) :=
    (ground_inverseRadius_hasDerivAt hu2 hN ha w2 theta2 ht0 hA).continuousAt.tendsto.mono_left
      nhdsWithin_le_nhds
  have h : Tendsto (radiusDifference params u1 u2 theta1 theta2) (𝓝[<] potential params u1 0)
      (𝓝 (-inverseRadius params u2 theta2 (potential params u1 0))) := by
    change Tendsto (fun t : ℝ => inverseRadius params u1 theta1 t - inverseRadius params u2 theta2 t)
      (𝓝[<] potential params u1 0) (𝓝 (-inverseRadius params u2 theta2 (potential params u1 0)))
    simpa only [zero_sub] using (ground_inverseRadius_tendsto_center hu1 hN ha w1 theta1).sub h2
  exact h.eventually (eventually_lt_nhds (neg_lt_zero.mpr
    (ground_inverseRadius_pos hu2 w2 theta2 ht0 hA)))

/-- Actual w1 tends to zero while w2 has a strictly positive interior limit;
the proved derivative/speed ordering then gives d'<0 near the smaller center. -/
theorem ground_radiusDifference_deriv_eventually_neg_at_smaller_center {params : Parameters}
    {u1 u2 : Profile params.N} (hu1 : IsGroundState params u1) (hu2 : IsGroundState params u2)
    (hN : 3 ≤ params.N) (ha : params.alpha = 2)
    (w1 : TfcTf000.RadialBoundary.WeakRadialWitness u1) (w2 : TfcTf000.RadialBoundary.WeakRadialWitness u2)
    (theta1 theta2 : UnitSphere params.N)
    (hA : potential params u1 0 < potential params u2 0) :
    ∀ᶠ t in 𝓝[<] potential params u1 0, deriv (radiusDifference params u1 u2 theta1 theta2) t < 0 := by
  have hsource := ground_center_above_sourceLevel hu1 hN ha w1 theta1
  have ht0 := hu1.isSolution.potential_pos hu1.isAdmissible (0 : Space params.N)
  have hw2 := ground_inverseSpeed_pos hu2 hN ha w2 theta2 ht0 hA
  have h2 : Tendsto (inverseSpeed params u2 theta2) (𝓝[<] potential params u1 0)
      (𝓝 (inverseSpeed params u2 theta2 (potential params u1 0))) :=
    (ground_inverseSpeed_hasDerivAt hu2 hN ha w2 theta2 hsource hA).continuousAt.tendsto.mono_left
      nhdsWithin_le_nhds
  have h : Tendsto (fun t : ℝ => inverseSpeed params u1 theta1 t - inverseSpeed params u2 theta2 t)
      (𝓝[<] potential params u1 0) (𝓝 (-inverseSpeed params u2 theta2 (potential params u1 0))) := by
    simpa only [zero_sub] using (ground_inverseSpeed_tendsto_center hu1 hN ha w1 theta1).sub h2
  have hlt := h.eventually (eventually_lt_nhds (neg_lt_zero.mpr hw2))
  filter_upwards [hlt, self_mem_nhdsWithin,
    (eventually_gt_nhds hsource).filter_mono nhdsWithin_le_nhds] with t hwt htA hst
  exact (ground_radiusDifference_deriv_neg_iff hu1 hu2 hN ha w1 w2 theta1 theta2 hst
    (mem_Iio.mp htA) ((mem_Iio.mp htA).trans hA)).mpr (sub_neg.mp hwt)

end TfcTf000.NewtonComparisonForcing
