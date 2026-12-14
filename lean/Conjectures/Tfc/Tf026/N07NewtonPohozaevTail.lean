import Conjectures.Tfc.Tf026.N07NewtonLevelPohozaev
import Conjectures.Tfc.Tf026.N07NewtonSourceAsymptotics
import Conjectures.Tfc.Tf026.N07NewtonTail
import Mathlib.Tactic

-- Adapted from the Goldbach Proofs TFC v4.32.1 reference archive.

-- Port of the original TFC 4.32.1 source released in the Goldbach Proofs
-- Apache-2.0 repository at 243c7a8980cd5688cb28803d8a461ec88d290945.
-- Changes adapt module paths and proofs to the 4.36.0 checker.

/-!
# The actual subcritical radial J vanishes at infinity

F027 / the p<2 endpoint used by G3. The actual normalized source limits and
the frozen original first Newton potential/flux limits pay every term of J.
No tail estimate or J limit is assumed. This is not the second tail term.
-/

noncomputable section

open Set Filter MeasureTheory
open scoped Topology

namespace TfcTf000.NewtonPohozaevTail

open TfcTf000.NewtonRadial TfcTf000.NewtonRepresentation TfcTf000.NewtonReaction TfcTf000.NewtonInverseRadius
open TfcTf000.NewtonPrimitive TfcTf000.NewtonSourceAsymptotics TfcTf000.NewtonPohozaev
open TfcTf000.NewtonLevelPohozaev TfcTf000.NewtonTail

private theorem source_primitive_decay_exponent {params : Parameters} (hp : params.IsAdmissible)
    (hN : 3 ≤ params.N) (ha : params.alpha = 2) (hp2 : params.p < 2) :
    (params.N : ℝ) - ((params.N : ℝ) - 2) * sourcePrimitiveExponent params < 0 := by
  have hn : (2 : ℝ) < params.N := by exact_mod_cast (by omega : 2 < params.N)
  have hl := (div_lt_iff₀ hp.N_pos_real).mp hp.2.2.2.1
  rw [ha] at hl
  have hnp : (4 : ℝ) < (params.N : ℝ) * params.p := by nlinarith
  have he : (params.N : ℝ) - ((params.N : ℝ) - 2) * sourcePrimitiveExponent params =
      (4 - (params.N : ℝ) * params.p) / (2 - params.p) := by
    unfold sourcePrimitiveExponent
    field_simp [(sub_pos.mpr hp2).ne'] <;> ring
  rw [he]
  exact div_neg_of_neg_of_pos (sub_neg.mpr hnp) (sub_pos.mpr hp2)

private theorem actual_potential_tendsto_zero_right {params : Parameters} {u : Profile params.N}
    (hu : IsGroundState params u) (w : TfcTf000.RadialBoundary.WeakRadialWitness u)
    (theta : UnitSphere params.N) :
    Tendsto (rayPotential params u theta) atTop (𝓝[>] 0) := by
  apply tendsto_nhdsWithin_iff.mpr
  exact ⟨ground_ray_tendsto_zero hu w theta,
    Eventually.of_forall (fun r => hu.isSolution.potential_pos hu.isAdmissible (r • theta.1))⟩

private theorem actual_flux_tendsto {params : Parameters} {u : Profile params.N}
    (hu : IsGroundState params u) (hN : 3 ≤ params.N) (ha : params.alpha = 2)
    (w : TfcTf000.RadialBoundary.WeakRadialWitness u) (theta : UnitSphere params.N) :
    Tendsto (fun r : ℝ => r ^ ((params.N : ℝ) - 1) * radialSpeed params u theta r) atTop
      (𝓝 ((∫ y, absPow params.p u y ∂lebesgue params.N) / angularFactor params.N)) := by
  change Tendsto (fun r : ℝ => r ^ ((params.N : ℝ) - 1) *
      (-deriv (fun t : ℝ => potential params u (t • theta.1)) r)) atTop
    (𝓝 ((∫ y, absPow params.p u y ∂lebesgue params.N) / angularFactor params.N))
  simpa only [neg_mul, mul_neg] using
    solution_potential_flux_tendsto hu.isSolution hu.isAdmissible hN ha w theta

private theorem actual_kinetic_J_tendsto_zero {params : Parameters} {u : Profile params.N}
    (hu : IsGroundState params u) (hN : 3 ≤ params.N) (ha : params.alpha = 2)
    (w : TfcTf000.RadialBoundary.WeakRadialWitness u) (theta : UnitSphere params.N) :
    Tendsto (fun r : ℝ => r ^ (params.N : ℝ) * (radialSpeed params u theta r) ^ 2)
      atTop (𝓝 0) := by
  have hn : (2 : ℝ) < params.N := by exact_mod_cast (by omega : 2 < params.N)
  have hd : Tendsto (fun r : ℝ => r ^ (2 - (params.N : ℝ))) atTop (𝓝 0) := by
    simpa only [neg_sub] using tendsto_rpow_neg_atTop (sub_pos.mpr hn)
  have h := ((actual_flux_tendsto hu hN ha w theta).pow 2).mul hd
  simp only [mul_zero] at h
  apply h.congr'
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with r hr
  have he : (r ^ ((params.N : ℝ) - 1)) ^ 2 * r ^ (2 - (params.N : ℝ)) = r ^ (params.N : ℝ) := by
    rw [← Real.rpow_mul_natCast hr.le ((params.N : ℝ) - 1) 2, ← Real.rpow_add hr]
    congr 1
    ring
  calc
    _ = ((r ^ ((params.N : ℝ) - 1)) ^ 2 * r ^ (2 - (params.N : ℝ))) *
        (radialSpeed params u theta r) ^ 2 := by ring
    _ = _ := by rw [he]

private theorem actual_primitive_J_tendsto_zero {params : Parameters} {u : Profile params.N}
    (hu : IsGroundState params u) (hN : 3 ≤ params.N) (ha : params.alpha = 2)
    (w : TfcTf000.RadialBoundary.WeakRadialWitness u) (hp2 : params.p < 2)
    (theta : UnitSphere params.N) :
    Tendsto (fun r : ℝ => r ^ (params.N : ℝ) * sourcePrimitive params (rayPotential params u theta r))
      atTop (𝓝 0) := by
  have hH := (sourcePrimitive_scaled_tendsto_zero hu.isAdmissible hp2).comp
    (actual_potential_tendsto_zero_right hu w theta)
  have hV := solution_potential_scaled_tendsto hu.isSolution hu.isAdmissible hN ha w theta
  have hVp := hV.rpow_const (p := sourcePrimitiveExponent params)
    (Or.inl (solution_tailCoefficient_pos hu.isSolution hu.isAdmissible hN).ne')
  have hexp := source_primitive_decay_exponent hu.isAdmissible hN ha hp2
  have hd : Tendsto (fun r : ℝ => r ^ ((params.N : ℝ) -
      ((params.N : ℝ) - 2) * sourcePrimitiveExponent params)) atTop (𝓝 0) := by
    simpa only [neg_neg] using tendsto_rpow_neg_atTop (neg_pos.mpr hexp)
  have h := (hH.mul hVp).mul hd
  simp only [mul_zero] at h
  apply h.congr'
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with r hr
  have hVr : 0 < rayPotential params u theta r := hu.isSolution.potential_pos hu.isAdmissible _
  have he : r ^ (((params.N : ℝ) - 2) * sourcePrimitiveExponent params) *
      r ^ ((params.N : ℝ) - ((params.N : ℝ) - 2) * sourcePrimitiveExponent params) =
      r ^ (params.N : ℝ) := by
    rw [← Real.rpow_add hr]
    congr 1
    ring
  change (sourcePrimitive params (rayPotential params u theta r) /
      (rayPotential params u theta r) ^ sourcePrimitiveExponent params) *
      (r ^ ((params.N : ℝ) - 2) * rayPotential params u theta r) ^ sourcePrimitiveExponent params *
      r ^ ((params.N : ℝ) - ((params.N : ℝ) - 2) * sourcePrimitiveExponent params) = _
  calc
    _ = sourcePrimitive params (rayPotential params u theta r) *
        (r ^ (((params.N : ℝ) - 2) * sourcePrimitiveExponent params) *
          r ^ ((params.N : ℝ) - ((params.N : ℝ) - 2) * sourcePrimitiveExponent params)) := by
      rw [Real.mul_rpow (Real.rpow_pos_of_pos hr _).le hVr.le, ← Real.rpow_mul hr.le]
      field_simp [(Real.rpow_pos_of_pos hVr (sourcePrimitiveExponent params)).ne'] <;> ring
    _ = _ := by rw [he]; ring

/-- Every term of the literal actual J tends to zero at infinity in the
unchanged original p<2 Newton regime. No tail or J endpoint is assumed. -/
theorem ground_radialJ_tendsto_atTop_zero {params : Parameters} {u : Profile params.N}
    (hu : IsGroundState params u) (hN : 3 ≤ params.N) (ha : params.alpha = 2)
    (w : TfcTf000.RadialBoundary.WeakRadialWitness u) (hp2 : params.p < 2)
    (theta : UnitSphere params.N) :
    Tendsto (actualRadialJ params u theta) atTop (𝓝 0) := by
  have hK := (sourceRatio_tendsto_zero hu.isAdmissible hp2).comp
    (actual_potential_tendsto_zero_right hu w theta)
  have hterm := ((actual_flux_tendsto hu hN ha w theta).mul hK).const_mul (params.N : ℝ)
  simp only [mul_zero] at hterm
  have h := (((actual_kinetic_J_tendsto_zero hu hN ha w theta).div_const 2).add
    (actual_primitive_J_tendsto_zero hu hN ha w hp2 theta)).sub hterm
  simp only [zero_div, zero_add, sub_zero] at h
  apply h.congr'
  exact Eventually.of_forall (fun r => by
    simp only [actualRadialJ, radialJ, rayPotential, Function.comp_def]
    ring)

end TfcTf000.NewtonPohozaevTail
