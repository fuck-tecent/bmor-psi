import Conjectures.Tfc.Tf026.N07NewtonKernelCenterEndpoint
import Mathlib.Tactic

-- Adapted from the Goldbach Proofs TFC v4.32.1 reference archive.

/-!
# Actual normalized inverse-Jacobi center signs

F041 / D3. The signs of h and h' come from the normalized regular Jacobi
center and the actual ground inverse speed/radius limit. No center sign,
Taylor expansion, parameter family or second-derivative premise is added.
-/

noncomputable section

open Set Filter
open scoped Topology

namespace TfcTf000.NewtonKernelCenterSigns

open TfcTf000.NewtonRepresentation TfcTf000.NewtonReaction TfcTf000.NewtonPrimitive
open TfcTf000.NewtonInverseRadius TfcTf000.NewtonInverseEquation TfcTf000.NewtonLevelPohozaev
open TfcTf000.NewtonKernelSpaces TfcTf000.NewtonKernelCoefficient TfcTf000.NewtonKernelInverse

/-- The scaled literal h' has its positive normalized center coefficient.
This proof uses the exact quotient derivative and regular first center data. -/
theorem ground_inverseVariation_deriv_scaled_tendsto_center {params : Parameters} {u : Profile params.N}
    (hu : IsGroundState params u) (hN : 3 ≤ params.N) (ha : params.alpha = 2)
    (w : TfcTf000.RadialBoundary.WeakRadialWitness u) (hp2 : params.p < 2)
    (theta : UnitSphere params.N) {z : ℝ → ℝ}
    (hz : WeightedC2Variation ((params.N : ℝ) - 2) z)
    (hODE : JacobiEquation (params.N : ℝ) (radialJacobiCoefficient params u theta) z)
    (hcenter : z 0 = 1) :
    Tendsto (fun t : ℝ => (inverseRadius params u theta t) ^ 3 *
      deriv (inverseVariation params u theta z) t) (𝓝[<] potential params u 0)
      (𝓝 ((params.N : ℝ) ^ 2 / (sourceReaction params (potential params u 0)) ^ 2)) := by
  let A : ℝ := potential params u 0
  let R := inverseRadius params u theta
  let W := inverseSpeed params u theta
  let F := sourceReaction params
  let Z : ℝ → ℝ := fun t => z (R t)
  let D : ℝ → ℝ := fun t => deriv z (R t)
  have hn := hu.isAdmissible.N_pos_real
  have hFA : 0 < F A := sourceReaction_pos hu.isAdmissible
    (ground_center_above_sourceLevel hu hN ha w theta)
  have hR := ground_inverseRadius_tendsto_center hu hN ha w theta
  have hZ : Tendsto Z (𝓝[<] A) (𝓝 1) := by
    simpa only [hcenter, Function.comp_def] using hz.regular.continuous.continuousAt.tendsto.comp hR
  have hD : Tendsto D (𝓝[<] A) (𝓝 0) := by
    simpa only [hz.origin_slope, Function.comp_def] using
      (hz.regular.continuous_deriv (by norm_num)).continuousAt.tendsto.comp hR
  have hFl : Tendsto F (𝓝[<] A) (𝓝 (F A)) :=
    (sourceReaction_hasDerivAt hu.isAdmissible
      (ground_center_above_sourceLevel hu hN ha w theta)).continuousAt.tendsto.mono_left nhdsWithin_le_nhds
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
  have hr : R t ≠ 0 := (ground_inverseRadius_pos hu w theta ht0 ht).ne'
  have hw : W t ≠ 0 := (ground_inverseSpeed_pos hu hN ha w theta ht0 ht).ne'
  change -(R t * D t) * (R t / W t) ^ 2 -
      ((params.N : ℝ) - 1) * (Z t * (R t / W t) ^ 2) +
      (F t * Z t) * (R t / W t) ^ 3 =
    (R t) ^ 3 * deriv (inverseVariation params u theta z) t
  rw [(ground_inverseVariation_hasDerivAt hu hN ha w hp2 theta hz hODE ht0 ht).deriv]
  change _ = (R t) ^ 3 * inverseJacobiSlope (params.N : ℝ) R W F Z D t
  dsimp only [inverseJacobiSlope]
  field_simp [hr, hw] <;> ring

/-- The actual normalized h and h' are both strictly positive near the
center endpoint, as required by the original D5 comparison. -/
theorem ground_inverseVariation_eventually_pos_center {params : Parameters} {u : Profile params.N}
    (hu : IsGroundState params u) (hN : 3 ≤ params.N) (ha : params.alpha = 2)
    (w : TfcTf000.RadialBoundary.WeakRadialWitness u) (hp2 : params.p < 2)
    (theta : UnitSphere params.N) {z : ℝ → ℝ}
    (hz : WeightedC2Variation ((params.N : ℝ) - 2) z)
    (hODE : JacobiEquation (params.N : ℝ) (radialJacobiCoefficient params u theta) z)
    (hcenter : z 0 = 1) :
    ∀ᶠ t in 𝓝[<] potential params u 0,
      0 < inverseVariation params u theta z t ∧ 0 < deriv (inverseVariation params u theta z) t := by
  have hn := hu.isAdmissible.N_pos_real
  have hF := sourceReaction_pos hu.isAdmissible (ground_center_above_sourceLevel hu hN ha w theta)
  have hlimit := (ground_inverseVariation_deriv_scaled_tendsto_center hu hN ha w hp2 theta hz hODE hcenter).eventually
    (Ioi_mem_nhds (div_pos (pow_pos hn 2) (pow_pos hF 2)))
  have hZ : Tendsto (fun t : ℝ => z (inverseRadius params u theta t))
      (𝓝[<] potential params u 0) (𝓝 1) := by
    simpa only [hcenter, Function.comp_def] using hz.regular.continuous.continuousAt.tendsto.comp
      (ground_inverseRadius_tendsto_center hu hN ha w theta)
  have hAp := hu.isSolution.potential_pos hu.isAdmissible (0 : Space params.N)
  filter_upwards [hlimit, hZ.eventually (Ioi_mem_nhds (by norm_num : (0 : ℝ) < 1)),
    self_mem_nhdsWithin, (eventually_gt_nhds hAp).filter_mono nhdsWithin_le_nhds] with t hd hzt ht ht0
  have hr := ground_inverseRadius_pos hu w theta ht0 ht
  have hw := ground_inverseSpeed_pos hu hN ha w theta ht0 ht
  refine ⟨div_pos hzt hw, ?_⟩
  exact (mul_pos_iff_of_pos_left (pow_pos hr 3)).mp hd

end TfcTf000.NewtonKernelCenterSigns
