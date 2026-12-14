import Conjectures.Tfc.Tf002.NewtonTailUniqueness
import Conjectures.Tfc.Tf002.NewtonInverseSecondTail
import Conjectures.Tfc.Tf002.NewtonCenterUniqueness
import Conjectures.Tfc.Tf002.NewtonComparisonLastCritical
import Mathlib.Tactic

-- Port of the original TFC 4.32.1 source released in the Goldbach Proofs
-- Apache-2.0 repository at 243c7a8980cd5688cb28803d8a461ec88d290945.
-- Changes adapt module paths and proofs to the 4.36.0 checker.

/-!
# Original subcritical TF-002 comparison closure

F027 / G5a. The actual all-interior derivative sign gives the weak order of
actual tail coefficients. Equal coefficients are excluded by the proved
G4a contraction. G4.4 with its whole shared K retained then pays positive
Delta at an actual small interior level; propagation on finite intervals
contradicts its actual negative smaller-center limit. Every profile input
is an unchanged original ground state and its exact weak radial witness.
-/

noncomputable section

open Set Filter MeasureTheory
open scoped Topology

namespace TfcTf000.NewtonSubcriticalUniqueness

open TfcTf000.NewtonRepresentation TfcTf000.NewtonReaction TfcTf000.NewtonPrimitive
open TfcTf000.NewtonInverseRadius TfcTf000.NewtonInverseEquation TfcTf000.NewtonTail
open TfcTf000.NewtonComparisonEquations TfcTf000.NewtonComparisonForcing TfcTf000.NewtonComparisonPropagation
open TfcTf000.NewtonComparisonLastCritical TfcTf000.NewtonSourceAsymptotics
open TfcTf000.NewtonTailUniqueness TfcTf000.NewtonInverseSecondTail TfcTf000.NewtonCenterUniqueness

private theorem ground_radiusDifference_strictAnti_subcritical {params : Parameters}
    {u1 u2 : Profile params.N} (hu1 : IsGroundState params u1) (hu2 : IsGroundState params u2)
    (hN : 3 ≤ params.N) (ha : params.alpha = 2)
    (w1 : TfcTf000.RadialBoundary.WeakRadialWitness u1) (w2 : TfcTf000.RadialBoundary.WeakRadialWitness u2)
    (hp2 : params.p < 2) (theta1 theta2 : UnitSphere params.N)
    (hA : potential params u1 0 < potential params u2 0)
    (hne : ¬ u1 =ᵐ[lebesgue params.N] u2) :
    StrictAntiOn (radiusDifference params u1 u2 theta1 theta2) (Ioo (0 : ℝ) (potential params u1 0)) := by
  have hd : ∀ t ∈ Ioo (0 : ℝ) (potential params u1 0),
      deriv (radiusDifference params u1 u2 theta1 theta2) t < 0 := by
    simpa only [sourceLevel, if_pos hp2] using
      (ground_radiusDifference_deriv_neg_all hu1 hu2 hN ha w1 w2 theta1 theta2 hA hne)
  apply strictAntiOn_of_deriv_neg (convex_Ioo _ _)
    (fun t ht => (differentiableAt_of_deriv_ne_zero (hd t ht).ne).continuousAt.continuousWithinAt)
  intro t ht
  rw [interior_Ioo] at ht
  exact hd t ht

/-- Actual ordered centers force the weak order of actual Newton masses
needed in G5a. No tail ordering is presumed. -/
theorem ground_tailCoefficient_ge_of_center_lt {params : Parameters}
    {u1 u2 : Profile params.N} (hu1 : IsGroundState params u1) (hu2 : IsGroundState params u2)
    (hN : 3 ≤ params.N) (ha : params.alpha = 2)
    (w1 : TfcTf000.RadialBoundary.WeakRadialWitness u1) (w2 : TfcTf000.RadialBoundary.WeakRadialWitness u2)
    (hp2 : params.p < 2) (theta1 theta2 : UnitSphere params.N)
    (hA : potential params u1 0 < potential params u2 0)
    (hne : ¬ u1 =ᵐ[lebesgue params.N] u2) :
    tailCoefficient params u2 ≤ tailCoefficient params u1 := by
  let m : ℝ := (params.N : ℝ) - 2
  let b : ℝ := potential params u1 0 / 2
  have hm : 0 < m := by dsimp only [m]; exact sub_pos.mpr (by exact_mod_cast (by omega : 2 < params.N))
  have hA0 : 0 < potential params u1 0 := hu1.isSolution.potential_pos hu1.isAdmissible _
  have hb0 : 0 < b := half_pos hA0
  have hbA : b < potential params u1 0 := by dsimp only [b]; linarith
  have hmono := ground_radiusDifference_strictAnti_subcritical hu1 hu2 hN ha w1 w2 hp2 theta1 theta2 hA hne
  have hdiff : Tendsto (fun t : ℝ => t ^ (1 / m) * radiusDifference params u1 u2 theta1 theta2 t)
      (𝓝[>] 0) (𝓝 ((tailCoefficient params u1) ^ (1 / m) - (tailCoefficient params u2) ^ (1 / m))) := by
    have h := (ground_inverse_radius_power_scaled_tendsto hu1 hN ha w1 theta1 (1 : ℝ)).sub
      (ground_inverse_radius_power_scaled_tendsto hu2 hN ha w2 theta2 (1 : ℝ))
    apply h.congr'
    filter_upwards [self_mem_nhdsWithin] with t ht
    simp only [Real.rpow_one, radiusDifference]
    ring
  have ht : Tendsto (fun t : ℝ => t) (𝓝[>] 0) (𝓝 0) := tendsto_id.mono_left nhdsWithin_le_nhds
  have hlow : Tendsto (fun t : ℝ => t ^ (1 / m) * radiusDifference params u1 u2 theta1 theta2 b)
      (𝓝[>] 0) (𝓝 0) := by
    simpa only [zero_mul] using (ht.rpow_const_nhds_zero (one_div_pos.mpr hm)).mul_const
      (radiusDifference params u1 u2 theta1 theta2 b)
  have he : ∀ᶠ t in 𝓝[>] (0 : ℝ),
      t ^ (1 / m) * radiusDifference params u1 u2 theta1 theta2 b ≤
        t ^ (1 / m) * radiusDifference params u1 u2 theta1 theta2 t := by
    filter_upwards [self_mem_nhdsWithin,
      (eventually_lt_nhds hb0).filter_mono nhdsWithin_le_nhds] with t ht htb
    have ht0 := mem_Ioi.mp ht
    exact mul_le_mul_of_nonneg_left (hmono ⟨ht0, htb.trans hbA⟩ ⟨hb0, hbA⟩ htb).le
      (Real.rpow_nonneg ht0.le _)
  have hc := le_of_tendsto_of_tendsto hlow hdiff he
  exact (Real.rpow_le_rpow_iff
    (solution_tailCoefficient_pos hu2.isSolution hu2.isAdmissible hN).le
    (solution_tailCoefficient_pos hu1.isSolution hu1.isAdmissible hN).le
    (one_div_pos.mpr hm)).mp (sub_nonneg.mp hc)

/-- Exact original G5a contradiction. Tail coefficient inequality, the
second-tail Delta coefficient and the propagation inputs are all derived. -/
theorem ground_subcritical_not_distinct_of_center_lt {params : Parameters}
    {u1 u2 : Profile params.N} (hu1 : IsGroundState params u1) (hu2 : IsGroundState params u2)
    (hN : 3 ≤ params.N) (ha : params.alpha = 2)
    (w1 : TfcTf000.RadialBoundary.WeakRadialWitness u1) (w2 : TfcTf000.RadialBoundary.WeakRadialWitness u2)
    (hp2 : params.p < 2) (theta1 theta2 : UnitSphere params.N)
    (hA : potential params u1 0 < potential params u2 0)
    (hne : ¬ u1 =ᵐ[lebesgue params.N] u2) : False := by
  have hge := ground_tailCoefficient_ge_of_center_lt hu1 hu2 hN ha w1 w2 hp2 theta1 theta2 hA hne
  have hellne : tailCoefficient params u1 ≠ tailCoefficient params u2 := fun heq =>
    hne (ground_eq_ae_subcritical_of_tailCoefficient_eq hu1 hu2 hN ha w1 w2 hp2 theta1 theta2 heq)
  have hell : tailCoefficient params u2 < tailCoefficient params u1 := lt_of_le_of_ne hge hellne.symm
  have hm : 0 < (params.N : ℝ) - 2 := sub_pos.mpr (by exact_mod_cast (by omega : 2 < params.N))
  have hpw : (tailCoefficient params u2) ^ (2 / ((params.N : ℝ) - 2)) <
      (tailCoefficient params u1) ^ (2 / ((params.N : ℝ) - 2)) :=
    (Real.rpow_lt_rpow_iff (solution_tailCoefficient_pos hu2.isSolution hu2.isAdmissible hN).le
      (solution_tailCoefficient_pos hu1.isSolution hu1.isAdmissible hN).le (div_pos zero_lt_two hm)).mpr hell
  have hcpos := mul_pos (source_second_pohozaev_coefficient_pos hu1.isAdmissible hN ha hp2) (sub_pos.mpr hpw)
  have hpos := (ground_pohozaevDifference_second_tail_tendsto hu1 hu2 hN ha w1 w2 hp2 theta1 theta2).eventually
    (eventually_gt_nhds hcpos)
  have hA0 : 0 < potential params u1 0 := hu1.isSolution.potential_pos hu1.isAdmissible _
  have hsmall : ∀ᶠ t in 𝓝[>] (0 : ℝ), 0 < t ∧ t < potential params u1 0 ∧
      0 < pohozaevDifference params u1 u2 theta1 theta2 t := by
    filter_upwards [self_mem_nhdsWithin,
      (eventually_lt_nhds hA0).filter_mono nhdsWithin_le_nhds, hpos] with t ht htA htDelta
    have ht0 := mem_Ioi.mp ht
    exact ⟨ht0, htA, (div_pos_iff_of_pos_right (Real.rpow_pos_of_pos ht0 _)).mp htDelta⟩
  obtain ⟨a, ha0, haA, hDelta⟩ := hsmall.exists
  have hneg := ground_pohozaevDifference_eventually_neg_at_smaller_center hu1 hu2 hN ha w1 w2 theta1 theta2 hA
  have hnear : ∀ᶠ t in 𝓝[<] potential params u1 0,
      a < t ∧ t < potential params u1 0 ∧ pohozaevDifference params u1 u2 theta1 theta2 t < 0 := by
    filter_upwards [self_mem_nhdsWithin,
      (eventually_gt_nhds haA).filter_mono nhdsWithin_le_nhds, hneg] with t ht htA htDelta
    exact ⟨htA, mem_Iio.mp ht, htDelta⟩
  obtain ⟨b, hab, hbA, hbDelta⟩ := hnear.exists
  have hd := ground_radiusDifference_deriv_neg_all hu1 hu2 hN ha w1 w2 theta1 theta2 hA hne
  have haLevel : sourceLevel params < a := by simpa only [sourceLevel, if_pos hp2] using ha0
  have hfinal := ground_pohozaevDifference_pos_after_interior hu1 hu2 hN ha w1 w2 theta1 theta2
    haLevel hab hbA (hbA.trans hA)
    (fun t ht => hd t ⟨haLevel.trans ht.1, ht.2.trans hbA⟩) hDelta.le
  exact hfinal.not_ge hbDelta.le

/-- Original centered nonnegative nonincreasing radial grounds are unique
a.e. throughout the strict subcritical Newton source parameter range. -/
theorem ground_eq_ae_subcritical {params : Parameters} {u1 u2 : Profile params.N}
    (hu1 : IsGroundState params u1) (hu2 : IsGroundState params u2)
    (hN : 3 ≤ params.N) (ha : params.alpha = 2)
    (w1 : TfcTf000.RadialBoundary.WeakRadialWitness u1) (w2 : TfcTf000.RadialBoundary.WeakRadialWitness u2)
    (hp2 : params.p < 2) (theta1 theta2 : UnitSphere params.N) :
    u1 =ᵐ[lebesgue params.N] u2 := by
  rcases lt_trichotomy (potential params u1 0) (potential params u2 0) with hlt | heq | hgt
  · by_contra hne
    exact ground_subcritical_not_distinct_of_center_lt hu1 hu2 hN ha w1 w2 hp2 theta1 theta2 hlt hne
  · exact ground_eq_ae_of_center_eq hu1 hu2 hN ha w1 w2 theta1 theta2 heq
  · by_contra hne
    have hnes : ¬ u2 =ᵐ[lebesgue params.N] u1 := fun hs => hne hs.symm
    exact ground_subcritical_not_distinct_of_center_lt hu2 hu1 hN ha w2 w1 hp2 theta2 theta1 hgt hnes

end TfcTf000.NewtonSubcriticalUniqueness
