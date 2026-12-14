import Conjectures.Tfc.Tf010.NewtonCompactPohozaev
import Conjectures.Tfc.Tf010.NewtonComparisonEquations
import Conjectures.Tfc.Tf010.NewtonLevelPohozaev
import Conjectures.Tfc.Tf010.NewtonSourceAsymptotics
import Conjectures.Tfc.Tf010.NewtonTail
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Tactic

-- Adapted from the Goldbach Proofs TFC v4.32.1 reference archive.

-- Adapted from the Goldbach Proofs TFC v4.32.1 reference archive.

section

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
end
end


section

-- Port of the original TFC 4.32.1 source released in the Goldbach Proofs
-- Apache-2.0 repository at 243c7a8980cd5688cb28803d8a461ec88d290945.
-- Changes adapt module paths and proofs to the 4.36.0 checker.

/-!
# Actual subcritical J/Y positivity

F027 / the p<2 part of G3. The actual J has zero physical endpoints and the
actual Phi has a single source-level sign change. This proves that the center
is above the crossing, and then J and its actual positive mass quotient Y
are positive. No sign-pattern or J/Y positivity hypothesis is added.
-/

noncomputable section

open Set Filter
open scoped Topology

namespace TfcTf000.NewtonSubcriticalPohozaev

open TfcTf000.NewtonRepresentation TfcTf000.NewtonMonotonicity TfcTf000.NewtonReaction
open TfcTf000.NewtonInverseRadius TfcTf000.NewtonInverseEquation TfcTf000.NewtonPrimitive
open TfcTf000.NewtonSourceSigns TfcTf000.NewtonLevelPohozaev TfcTf000.NewtonCompactPohozaev TfcTf000.NewtonPohozaevTail

private theorem pos_of_strictAnti_tendsto_zero {f : ℝ → ℝ} {a r : ℝ}
    (hf : StrictAntiOn f (Ici a)) (ht : Tendsto f atTop (𝓝 0)) (hr : a ≤ r) : 0 < f r := by
  have hzero : 0 ≤ f (r + 1) := by
    apply le_of_tendsto ht
    filter_upwards [eventually_ge_atTop (r + 1)] with s hs
    exact hf.antitoneOn (mem_Ici.mpr (by linarith)) (mem_Ici.mpr (by linarith)) hs
  exact hzero.trans_lt (hf (mem_Ici.mpr hr) (mem_Ici.mpr (by linarith)) (by linarith))

private theorem radialJ_continuousOn_nonneg {params : Parameters} {u : Profile params.N}
    (hu : IsGroundState params u) (hN : 3 ≤ params.N) (ha : params.alpha = 2)
    (w : TfcTf000.RadialBoundary.WeakRadialWitness u) (hp2 : params.p < 2)
    (theta : UnitSphere params.N) : ContinuousOn (actualRadialJ params u theta) (Ici (0 : ℝ)) := by
  intro r hr
  by_cases hz : r = 0
  · subst r
    exact (ground_radialJ_continuousAt_center hu hN ha w theta).continuousWithinAt
  · have hr0 : 0 < r := lt_of_le_of_ne (mem_Ici.mp hr) (Ne.symm hz)
    exact (ground_radialJ_hasDerivAt hu hN ha w theta hr0 (Or.inl hp2)).continuousAt.continuousWithinAt

private theorem radial_J_factor_pos {params : Parameters} {u : Profile params.N}
    (hu : IsGroundState params u) (hN : 3 ≤ params.N) (ha : params.alpha = 2)
    (w : TfcTf000.RadialBoundary.WeakRadialWitness u) (theta : UnitSphere params.N)
    {r : ℝ} (hr : 0 < r) :
    0 < (params.N : ℝ) * r ^ ((params.N : ℝ) - 1) * (radialSpeed params u theta r) ^ 2 := by
  have hw : 0 < radialSpeed params u theta r :=
    neg_pos.mpr (ground_potential_deriv_neg hu hN ha w theta hr)
  exact mul_pos (mul_pos hu.isAdmissible.N_pos_real (Real.rpow_pos_of_pos hr _)) (pow_pos hw 2)

/-- A source center at or below the crossing would make actual J strictly
decrease from zero while retaining zero at infinity, a contradiction. -/
theorem ground_center_above_crossingLevel {params : Parameters} {u : Profile params.N}
    (hu : IsGroundState params u) (hN : 3 ≤ params.N) (ha : params.alpha = 2)
    (w : TfcTf000.RadialBoundary.WeakRadialWitness u) (hp2 : params.p < 2)
    (theta : UnitSphere params.N) : sourceCrossingLevel params < potential params u 0 := by
  by_contra hn
  have hA : potential params u 0 ≤ sourceCrossingLevel params := le_of_not_gt hn
  have hm : StrictAntiOn (actualRadialJ params u theta) (Ici (0 : ℝ)) := by
    apply strictAntiOn_of_deriv_neg (convex_Ici _) (radialJ_continuousOn_nonneg hu hN ha w hp2 theta)
    intro r hr
    have hr0 : 0 < r := by simpa only [interior_Ici, mem_Ioi] using hr
    rw [(ground_radialJ_hasDerivAt hu hN ha w theta hr0 (Or.inl hp2)).deriv]
    have hPhi : sourcePhi params (rayPotential params u theta r) < 0 :=
      (sourcePhi_subcritical_neg_iff hu.isAdmissible ha hp2
        (ground_potential_above_sourceLevel hu hN ha w theta hr0 (Or.inl hp2))).mpr
          ((ground_potential_center_gt hu hN ha w theta hr0).trans_le hA)
    exact mul_neg_of_pos_of_neg (radial_J_factor_pos hu hN ha w theta hr0) hPhi
  have h := pos_of_strictAnti_tendsto_zero hm
    (ground_radialJ_tendsto_atTop_zero hu hN ha w hp2 theta) (show (0 : ℝ) ≤ 0 from le_rfl)
  rw [ground_radialJ_center hu hN theta] at h
  exact lt_irrefl _ h

/-- Actual radial J is positive in the full subcritical physical interior.
Its increasing and decreasing regions come from the ACTUAL threshold radius. -/
theorem ground_radialJ_subcritical_pos {params : Parameters} {u : Profile params.N}
    (hu : IsGroundState params u) (hN : 3 ≤ params.N) (ha : params.alpha = 2)
    (w : TfcTf000.RadialBoundary.WeakRadialWitness u) (hp2 : params.p < 2)
    (theta : UnitSphere params.N) {r : ℝ} (hr : 0 < r) : 0 < actualRadialJ params u theta r := by
  let R := inverseRadius params u theta (sourceCrossingLevel params)
  have ht := sourceCrossingLevel_pos hu.isAdmissible ha hp2
  have htA := ground_center_above_crossingLevel hu hN ha w hp2 theta
  have hR : 0 < R := ground_inverseRadius_pos hu w theta ht htA
  have hVR : rayPotential params u theta R = sourceCrossingLevel params :=
    (ground_inverseRadius_mem_and_right hu w theta ht htA.le).2
  have hc := radialJ_continuousOn_nonneg hu hN ha w hp2 theta
  have hm : StrictMonoOn (actualRadialJ params u theta) (Icc (0 : ℝ) R) := by
    apply strictMonoOn_of_deriv_pos (convex_Icc _ _) (hc.mono (fun _ hx => mem_Ici.mpr hx.1))
    intro s hs
    have hsi : 0 < s ∧ s < R := by simpa only [interior_Icc, mem_Ioo] using hs
    rw [(ground_radialJ_hasDerivAt hu hN ha w theta hsi.1 (Or.inl hp2)).deriv]
    have hV : sourceCrossingLevel params < rayPotential params u theta s := by
      rw [← hVR]
      exact (ground_potential_strictAntiOn hu hN ha w theta) hsi.1.le hR.le hsi.2
    exact mul_pos (radial_J_factor_pos hu hN ha w theta hsi.1)
      ((sourcePhi_subcritical_pos_iff hu.isAdmissible ha hp2
        (ground_potential_above_sourceLevel hu hN ha w theta hsi.1 (Or.inl hp2))).mpr hV)
  have hd : StrictAntiOn (actualRadialJ params u theta) (Ici R) := by
    apply strictAntiOn_of_deriv_neg (convex_Ici _) (hc.mono (fun _ hx => mem_Ici.mpr (hR.le.trans hx)))
    intro s hs
    have hsR : R < s := by simpa only [interior_Ici, mem_Ioi] using hs
    have hs0 := hR.trans hsR
    rw [(ground_radialJ_hasDerivAt hu hN ha w theta hs0 (Or.inl hp2)).deriv]
    have hV : rayPotential params u theta s < sourceCrossingLevel params := by
      rw [← hVR]
      exact (ground_potential_strictAntiOn hu hN ha w theta) hR.le hs0.le hsR
    exact mul_neg_of_pos_of_neg (radial_J_factor_pos hu hN ha w theta hs0)
      ((sourcePhi_subcritical_neg_iff hu.isAdmissible ha hp2
        (ground_potential_above_sourceLevel hu hN ha w theta hs0 (Or.inl hp2))).mpr hV)
  by_cases hrR : r ≤ R
  · have h := hm (show (0 : ℝ) ∈ Icc (0 : ℝ) R from ⟨le_rfl, hR.le⟩)
      (show r ∈ Icc (0 : ℝ) R from ⟨hr.le, hrR⟩) hr
    simpa only [ground_radialJ_center hu hN theta] using h
  · exact pos_of_strictAnti_tendsto_zero hd
      (ground_radialJ_tendsto_atTop_zero hu hN ha w hp2 theta) (le_of_lt (lt_of_not_ge hrR))

/-- The actual positive original integrated mass pays subcritical Y>0. -/
theorem ground_inverseY_subcritical_pos {params : Parameters} {u : Profile params.N}
    (hu : IsGroundState params u) (hN : 3 ≤ params.N) (ha : params.alpha = 2)
    (w : TfcTf000.RadialBoundary.WeakRadialWitness u) (hp2 : params.p < 2)
    (theta : UnitSphere params.N) {t : ℝ}
    (ht : sourceLevel params < t) (htA : t < potential params u 0) :
    0 < actualInverseY params u theta t := by
  have ht0 : 0 < t := by simpa only [sourceLevel, if_pos hp2] using ht
  rw [← ground_inverseJ_div_mass hu hN ha w theta ht htA]
  exact div_pos (ground_radialJ_subcritical_pos hu hN ha w hp2 theta
    (ground_inverseRadius_pos hu w theta ht0 htA)) (ground_inverseMass_pos hu hN ha w theta ht0 htA)

/-- Actual G3 Y positivity in ALL original admissible p sectors. -/
theorem ground_inverseY_pos {params : Parameters} {u : Profile params.N}
    (hu : IsGroundState params u) (hN : 3 ≤ params.N) (ha : params.alpha = 2)
    (w : TfcTf000.RadialBoundary.WeakRadialWitness u) (theta : UnitSphere params.N)
    {t : ℝ} (ht : sourceLevel params < t) (htA : t < potential params u 0) :
    0 < actualInverseY params u theta t := by
  rcases lt_or_ge params.p 2 with hp2 | hp2
  · exact ground_inverseY_subcritical_pos hu hN ha w hp2 theta ht htA
  · exact ground_inverseY_compact_pos hu hN ha w hp2 theta ht htA

end TfcTf000.NewtonSubcriticalPohozaev
end
end


section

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
end
end
