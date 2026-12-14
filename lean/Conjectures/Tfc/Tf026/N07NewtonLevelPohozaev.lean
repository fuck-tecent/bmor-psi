import Conjectures.Tfc.Tf026.N07NewtonInverseEquation
import Conjectures.Tfc.Tf026.N07NewtonSourceSigns
import Mathlib.Tactic

-- Adapted from the Goldbach Proofs TFC v4.32.1 reference archive.

-- Port of the original TFC 4.32.1 source released in the Goldbach Proofs
-- Apache-2.0 repository at 243c7a8980cd5688cb28803d8a461ec88d290945.
-- Changes adapt module paths and proofs to the 4.36.0 checker.

/-!
# Actual original radial and level Pohozaev consumers

F027 / G2.2--G2.5 and the literal compact boundary value G3.3. The genuine
original radius/speed equations and normalized primitive pay J and Y for the
unchanged Gamma potential. The actual origin slope expansion pays the center
limit. No J/Y equation, center limit or boundary datum is assumed.
-/

noncomputable section

open Set Filter
open scoped Topology

namespace TfcTf000.NewtonLevelPohozaev

open TfcTf000.NewtonRepresentation TfcTf000.NewtonDifferentiation TfcTf000.NewtonMonotonicity
open TfcTf000.NewtonCompact TfcTf000.NewtonReaction TfcTf000.NewtonInverseRadius TfcTf000.NewtonInverseEquation
open TfcTf000.NewtonPrimitive TfcTf000.NewtonSourceSigns TfcTf000.NewtonPohozaev

def radialSpeed (params : Parameters) (u : Profile params.N)
    (theta : UnitSphere params.N) (r : ℝ) : ℝ := -deriv (rayPotential params u theta) r

def actualRadialJ (params : Parameters) (u : Profile params.N)
    (theta : UnitSphere params.N) : ℝ → ℝ :=
  radialJ (params.N : ℝ) (rayPotential params u theta) (radialSpeed params u theta)
    (sourcePrimitive params) (sourceRatio params)

def actualInverseJ (params : Parameters) (u : Profile params.N)
    (theta : UnitSphere params.N) (t : ℝ) : ℝ :=
  actualRadialJ params u theta (inverseRadius params u theta t)

def actualInverseY (params : Parameters) (u : Profile params.N)
    (theta : UnitSphere params.N) : ℝ → ℝ :=
  levelY (params.N : ℝ) (inverseRadius params u theta) (inverseSpeed params u theta)
    (sourcePrimitive params) (sourceRatio params)

private theorem actual_level_inputs {params : Parameters} {u : Profile params.N}
    (hu : IsGroundState params u) (hN : 3 ≤ params.N) (ha : params.alpha = 2)
    (w : TfcTf000.RadialBoundary.WeakRadialWitness u) (theta : UnitSphere params.N)
    {t : ℝ} (ht : sourceLevel params < t) (htA : t < potential params u 0) :
    0 < t ∧ 0 < inverseRadius params u theta t ∧
      (params.p < 2 ∨ inverseRadius params u theta t < w.supportRadius) := by
  by_cases hp2 : params.p < 2
  · have ht0 : 0 < t := by simpa only [sourceLevel, if_pos hp2] using ht
    exact ⟨ht0, ground_inverseRadius_pos hu w theta ht0 htA, Or.inl hp2⟩
  · have hpc := le_of_not_gt hp2
    have htc : compactLevel params < t := by simpa only [sourceLevel, if_neg hp2] using ht
    have ht0 := (ground_compact_level_pos hu w hpc theta).trans htc
    exact ⟨ht0, ground_inverseRadius_pos hu w theta ht0 htA,
      Or.inr (ground_inverseRadius_lt_support hu hN ha w hpc theta htc htA)⟩

private theorem primitive_eq_reaction_mul_ratio {params : Parameters} (hp : params.IsAdmissible)
    {t : ℝ} (ht : sourceLevel params < t) :
    sourcePrimitive params t = sourceReaction params t * sourceRatio params t := by
  simp only [sourceRatio]
  field_simp [(sourceReaction_pos hp ht).ne'] <;> ring

/-- Actual original radial identity G2.3 on the genuine interior. -/
theorem ground_radialJ_hasDerivAt {params : Parameters} {u : Profile params.N}
    (hu : IsGroundState params u) (hN : 3 ≤ params.N) (ha : params.alpha = 2)
    (w : TfcTf000.RadialBoundary.WeakRadialWitness u) (theta : UnitSphere params.N)
    {r : ℝ} (hr : 0 < r) (hi : params.p < 2 ∨ r < w.supportRadius) :
    HasDerivAt (actualRadialJ params u theta)
      ((params.N : ℝ) * r ^ ((params.N : ℝ) - 1) * (radialSpeed params u theta r) ^ 2 *
        sourcePhi params (rayPotential params u theta r)) r := by
  have ht := ground_potential_above_sourceLevel hu hN ha w theta hr hi
  have hV : HasDerivAt (rayPotential params u theta) (-radialSpeed params u theta r) r := by
    change HasDerivAt (fun t : ℝ => potential params u (t • theta.1))
      (-(-deriv (fun t : ℝ => potential params u (t • theta.1)) r)) r
    simpa only [neg_neg] using
      (solution_potential_hasDerivAt hu.isSolution hu.isAdmissible hN ha w theta hr).differentiableAt.hasDerivAt
  have hw : HasDerivAt (radialSpeed params u theta)
      (sourceReaction params (rayPotential params u theta r) -
        ((params.N : ℝ) - 1) * radialSpeed params u theta r / r) r := by
    apply (ground_hasDerivAt_deriv_reaction hu hN ha w theta hr hi).neg.congr_deriv
    change -(-((params.N : ℝ) - 1) / r *
        deriv (fun t : ℝ => potential params u (t • theta.1)) r -
        sourceReaction params (potential params u (r • theta.1))) =
      sourceReaction params (potential params u (r • theta.1)) -
        ((params.N : ℝ) - 1) * (-deriv (fun t : ℝ => potential params u (t • theta.1)) r) / r
    ring
  exact radialJ_hasDerivAt hu.isAdmissible.N_pos_real.ne' hr hV hw
    (sourcePrimitive_hasDerivAt hu.isAdmissible ht)
    ((sourceRatio_hasDerivAt hu.isAdmissible ht).differentiableAt.hasDerivAt)
    (primitive_eq_reaction_mul_ratio hu.isAdmissible ht)

/-- The actual level quotient is exactly G2.2; its denominator is the actual
positive original integrated mass, by the frozen inverse-mass theorem. -/
theorem ground_inverseJ_div_mass {params : Parameters} {u : Profile params.N}
    (hu : IsGroundState params u) (hN : 3 ≤ params.N) (ha : params.alpha = 2)
    (w : TfcTf000.RadialBoundary.WeakRadialWitness u) (theta : UnitSphere params.N)
    {t : ℝ} (ht : sourceLevel params < t) (htA : t < potential params u 0) :
    actualInverseJ params u theta t / inverseMass params u theta t =
      actualInverseY params u theta t := by
  have hi := actual_level_inputs hu hN ha w theta ht htA
  have hw := ground_inverseSpeed_pos hu hN ha w theta hi.1 htA
  have heq := (ground_inverseRadius_mem_and_right hu w theta hi.1 htA.le).2
  have h := radialJ_quotient (N := (params.N : ℝ))
    (V := rayPotential params u theta) (w := radialSpeed params u theta)
    (H := sourcePrimitive params) (K := sourceRatio params) hi.2.1 hw.ne'
  rw [heq] at h
  exact h

/-- Multiply the genuine quotient by its positive actual mass. -/
theorem ground_inverseJ_eq_mass_mul_Y {params : Parameters} {u : Profile params.N}
    (hu : IsGroundState params u) (hN : 3 ≤ params.N) (ha : params.alpha = 2)
    (w : TfcTf000.RadialBoundary.WeakRadialWitness u) (theta : UnitSphere params.N)
    {t : ℝ} (ht : sourceLevel params < t) (htA : t < potential params u 0) :
    actualInverseJ params u theta t =
      inverseMass params u theta t * actualInverseY params u theta t := by
  have hi := actual_level_inputs hu hN ha w theta ht htA
  have hm := ground_inverseMass_pos hu hN ha w theta hi.1 htA
  have h := (div_eq_iff hm.ne').mp (ground_inverseJ_div_mass hu hN ha w theta ht htA)
  simpa only [mul_comm] using h

/-- The actual level J satisfies J'=-N*mu*Phi. -/
theorem ground_inverseJ_hasDerivAt {params : Parameters} {u : Profile params.N}
    (hu : IsGroundState params u) (hN : 3 ≤ params.N) (ha : params.alpha = 2)
    (w : TfcTf000.RadialBoundary.WeakRadialWitness u) (theta : UnitSphere params.N)
    {t : ℝ} (ht : sourceLevel params < t) (htA : t < potential params u 0) :
    HasDerivAt (actualInverseJ params u theta)
      (-(params.N : ℝ) * inverseMass params u theta t * sourcePhi params t) t := by
  have hi := actual_level_inputs hu hN ha w theta ht htA
  have hw := ground_inverseSpeed_pos hu hN ha w theta hi.1 htA
  have h := (ground_radialJ_hasDerivAt hu hN ha w theta hi.2.1 hi.2.2).comp t
    (ground_inverseRadius_hasDerivAt hu hN ha w theta hi.1 htA)
  apply h.congr_deriv
  rw [(ground_inverseRadius_mem_and_right hu w theta hi.1 htA.le).2]
  change ((params.N : ℝ) * (inverseRadius params u theta t) ^ ((params.N : ℝ) - 1) *
      (inverseSpeed params u theta t) ^ 2 * sourcePhi params t) *
      (-1 / inverseSpeed params u theta t) = _
  simp only [inverseMass]
  field_simp [hw.ne'] <;> ring

/-- Actual level identity G2.4 uses the genuine radius/speed equations and
the proved normalized H'=F and literal K=H/F derivative. -/
theorem ground_inverseY_hasDerivAt {params : Parameters} {u : Profile params.N}
    (hu : IsGroundState params u) (hN : 3 ≤ params.N) (ha : params.alpha = 2)
    (w : TfcTf000.RadialBoundary.WeakRadialWitness u) (theta : UnitSphere params.N)
    {t : ℝ} (ht : sourceLevel params < t) (htA : t < potential params u 0) :
    HasDerivAt (actualInverseY params u theta)
      (-(params.N : ℝ) * sourcePhi params t + sourceReaction params t /
        (inverseSpeed params u theta t) ^ 2 * actualInverseY params u theta t) t := by
  have hi := actual_level_inputs hu hN ha w theta ht htA
  exact levelY_hasDerivAt hu.isAdmissible.N_pos_real.ne' hi.2.1.ne'
    (ground_inverseSpeed_pos hu hN ha w theta hi.1 htA).ne'
    (ground_inverseRadius_hasDerivAt hu hN ha w theta hi.1 htA)
    (ground_inverseSpeed_hasDerivAt hu hN ha w theta ht htA)
    (sourcePrimitive_hasDerivAt hu.isAdmissible ht)
    ((sourceRatio_hasDerivAt hu.isAdmissible ht).differentiableAt.hasDerivAt)
    (primitive_eq_reaction_mul_ratio hu.isAdmissible ht)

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

/-- The actual inverse speed has its source-derived center coefficient.
The original density limit and radius inverse limit are paid dependencies. -/
theorem ground_inverseSpeed_div_radius_tendsto_center {params : Parameters} {u : Profile params.N}
    (hu : IsGroundState params u) (hN : 3 ≤ params.N) (ha : params.alpha = 2)
    (w : TfcTf000.RadialBoundary.WeakRadialWitness u) (theta : UnitSphere params.N) :
    Tendsto (fun t : ℝ => inverseSpeed params u theta t / inverseRadius params u theta t)
      (𝓝[<] potential params u 0)
      (𝓝 (sourceReaction params (potential params u 0) / (params.N : ℝ))) := by
  have h := (ground_deriv_div_tendsto_center_reaction hu hN ha w theta).neg.comp
    (inverseRadius_tendsto_center_right hu hN ha w theta)
  change Tendsto (fun t : ℝ => -deriv (fun r : ℝ => potential params u (r • theta.1))
      (inverseRadius params u theta t) / inverseRadius params u theta t)
    (𝓝[<] potential params u 0)
    (𝓝 (sourceReaction params (potential params u 0) / (params.N : ℝ)))
  simpa only [Function.comp_def, neg_div, neg_neg] using h

/-- Genuine speed tends to zero as the level tends to the actual center. -/
theorem ground_inverseSpeed_tendsto_center {params : Parameters} {u : Profile params.N}
    (hu : IsGroundState params u) (hN : 3 ≤ params.N) (ha : params.alpha = 2)
    (w : TfcTf000.RadialBoundary.WeakRadialWitness u) (theta : UnitSphere params.N) :
    Tendsto (inverseSpeed params u theta) (𝓝[<] potential params u 0) (𝓝 0) := by
  have h := (ground_inverseSpeed_div_radius_tendsto_center hu hN ha w theta).mul
    (ground_inverseRadius_tendsto_center hu hN ha w theta)
  simp only [mul_zero] at h
  apply h.congr'
  have hA := hu.isSolution.potential_pos hu.isAdmissible (0 : Space params.N)
  filter_upwards [self_mem_nhdsWithin,
    (eventually_gt_nhds hA).filter_mono nhdsWithin_le_nhds] with t ht ht0
  exact div_mul_cancel₀ _ (ground_inverseRadius_pos hu w theta ht0 (mem_Iio.mp ht)).ne'

/-- Exact source center limit G2.5. The totalized value Y(A) is not used;
only the physical one-sided limit from actual interior levels is asserted. -/
theorem ground_inverseY_tendsto_center {params : Parameters} {u : Profile params.N}
    (hu : IsGroundState params u) (hN : 3 ≤ params.N) (ha : params.alpha = 2)
    (w : TfcTf000.RadialBoundary.WeakRadialWitness u) (theta : UnitSphere params.N) :
    Tendsto (actualInverseY params u theta) (𝓝[<] potential params u 0) (𝓝 0) := by
  have hA := ground_center_above_sourceLevel hu hN ha w theta
  have hF := sourceReaction_pos hu.isAdmissible hA
  have hc := div_pos hF hu.isAdmissible.N_pos_real
  have hrw : Tendsto (fun t : ℝ => inverseRadius params u theta t / inverseSpeed params u theta t)
      (𝓝[<] potential params u 0)
      (𝓝 ((params.N : ℝ) / sourceReaction params (potential params u 0))) := by
    simpa only [inv_div] using
      (ground_inverseSpeed_div_radius_tendsto_center hu hN ha w theta).inv₀ hc.ne'
  have hH : Tendsto (sourcePrimitive params) (𝓝[<] potential params u 0)
      (𝓝 (sourcePrimitive params (potential params u 0))) :=
    (sourcePrimitive_hasDerivAt hu.isAdmissible hA).continuousAt.tendsto.mono_left
      nhdsWithin_le_nhds
  have hK : Tendsto (sourceRatio params) (𝓝[<] potential params u 0)
      (𝓝 (sourceRatio params (potential params u 0))) :=
    (sourceRatio_hasDerivAt hu.isAdmissible hA).continuousAt.tendsto.mono_left
      nhdsWithin_le_nhds
  have hfirst := ((ground_inverseRadius_tendsto_center hu hN ha w theta).mul
    (ground_inverseSpeed_tendsto_center hu hN ha w theta)).div_const 2
  simp only [zero_mul, zero_div] at hfirst
  have h := (hfirst.add (hrw.mul hH)).sub (hK.const_mul (params.N : ℝ))
  have he : (0 : ℝ) + (params.N : ℝ) / sourceReaction params (potential params u 0) *
      sourcePrimitive params (potential params u 0) -
      (params.N : ℝ) * sourceRatio params (potential params u 0) = 0 := by
    simp only [sourceRatio, div_eq_mul_inv]
    ring
  rw [he] at h
  apply h.congr'
  exact Eventually.of_forall (fun t => by
    simp only [actualInverseY, levelY, div_eq_mul_inv]
    ring)

/-- Actual compact boundary G3.3, with the literal support radius and flux,
independent of that radius. No supplied boundary data are accepted. -/
theorem ground_inverseY_compact_boundary {params : Parameters} {u : Profile params.N}
    (hu : IsGroundState params u) (hN : 3 ≤ params.N) (ha : params.alpha = 2)
    (w : TfcTf000.RadialBoundary.WeakRadialWitness u) (hp2 : 2 ≤ params.p)
    (theta : UnitSphere params.N) :
    actualInverseY params u theta (sourceLevel params) =
      ((params.N : ℝ) - 2) * sourceLevel params / 2 := by
  have he : sourceLevel params = compactLevel params := by
    simp only [sourceLevel, if_neg (not_lt_of_ge hp2)]
  have hR := (ground_compact_boundary hu w hp2 theta).1
  have hw : inverseSpeed params u theta (compactLevel params) =
      ((params.N : ℝ) - 2) * compactLevel params / w.supportRadius := by
    change -deriv (fun r : ℝ => potential params u (r • theta.1))
      (inverseRadius params u theta (compactLevel params)) = _
    rw [ground_inverseRadius_compact_boundary hu hN ha w hp2 theta]
    rw [ground_compact_boundary_flux hu hN ha w hp2 theta]
    ring
  rw [he]
  exact compact_boundary_levelY hR.ne'
    (ground_inverseRadius_compact_boundary hu hN ha w hp2 theta) hw
    (by simpa only [he] using sourcePrimitive_at_sourceLevel hu.isAdmissible)
    (by simpa only [he] using sourceRatio_at_sourceLevel hu.isAdmissible)

/-- At the physical center the actual radial J is zero. -/
theorem ground_radialJ_center {params : Parameters} {u : Profile params.N}
    (hu : IsGroundState params u) (hN : 3 ≤ params.N) (theta : UnitSphere params.N) :
    actualRadialJ params u theta 0 = 0 := by
  have hn1 : (0 : ℝ) < (params.N : ℝ) - 1 := by
    have hn : (2 : ℝ) < params.N := by exact_mod_cast (by omega : 2 < params.N)
    linarith
  simp only [actualRadialJ, radialJ, Real.zero_rpow hu.isAdmissible.N_pos_real.ne',
    Real.zero_rpow hn1.ne', zero_mul, mul_zero, sub_zero]

end TfcTf000.NewtonLevelPohozaev
