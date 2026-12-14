import Conjectures.Tfc.Tf010.NewtonLevelPohozaev
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Tactic

-- Adapted from the Goldbach Proofs TFC v4.32.1 reference archive.

-- Adapted from the Goldbach Proofs TFC v4.32.1 reference archive.

-- Port of the original TFC 4.32.1 source released in the Goldbach Proofs
-- Apache-2.0 repository at 243c7a8980cd5688cb28803d8a461ec88d290945.
-- Changes adapt module paths and proofs to the 4.36.0 checker.

/-!
# Actual compact J/Y positivity and the one-sided free boundary

F027 / the compact part of G3. The actual Phi sign makes the actual radial
J positive from its physical center. The actual mass quotient gives Y>0.
At p=2, the literal linear ratio pays the degenerate F(beta)=0 endpoint;
at p>2, the actual interior reaction stays positive at its jump endpoint.
No J/Y positivity, boundary continuity or prescribed endpoint is assumed.
-/

noncomputable section

open Set Filter
open scoped Topology

namespace TfcTf000.NewtonCompactPohozaev

open TfcTf000.BoundaryScalar TfcTf000.OriginalPositiveInverse
open TfcTf000.NewtonRepresentation TfcTf000.NewtonDifferentiation TfcTf000.NewtonMonotonicity
open TfcTf000.NewtonCompact TfcTf000.NewtonReaction TfcTf000.NewtonInverseRadius TfcTf000.NewtonInverseEquation
open TfcTf000.NewtonPrimitive TfcTf000.NewtonSourceSigns TfcTf000.NewtonPohozaev TfcTf000.NewtonLevelPohozaev

/-- The actual quadratic K is linear above its source level, derived from
the genuine amplitude primitive and right inverse, including all q>2. -/
theorem sourceRatio_eq_quadratic {params : Parameters} (hp : params.IsAdmissible)
    (hp2 : params.p = 2) {t : ℝ} (ht : 1 < t) :
    sourceRatio params t = (params.q - 2) / params.q * (t - 1) := by
  have hn : ¬ params.p < 2 := by rw [hp2]; exact lt_irrefl 2
  have hlevel : sourceLevel params = 1 := by
    simp only [sourceLevel, if_neg hn, compactLevel, if_pos hp2]
  have hs := sourceAmplitude_branch_properties hp (show sourceLevel params < t by rwa [hlevel])
  have hpow : (sourceAmplitude params t) ^ (params.q - 2) = t - 1 := by
    have h := hs.2.1
    rw [boundaryNonlinearity, hp2, sub_self, Real.rpow_zero] at h
    linarith
  have hqpow : (sourceAmplitude params t) ^ params.q =
      (sourceAmplitude params t) ^ (2 : ℕ) * (sourceAmplitude params t) ^ (params.q - 2) := by
    rw [← Real.rpow_natCast (sourceAmplitude params t) 2, ← Real.rpow_add hs.1]
    congr 1
    ring
  rw [sourceRatio, sourcePrimitive, sourceReaction_eq_amplitude_power, hp2, Real.rpow_ofNat]
  simp only [amplitudePrimitive, sub_self, zero_div, zero_mul, zero_add]
  rw [hqpow, hpow]
  field_simp [hs.1.ne', pow_ne_zero 2 hs.1.ne', hp.q_pos.ne'] <;> ring

/-- The literal K is continuous from the compact interior, including beta.
No exterior zero-extension of the p>2 reaction is used. -/
theorem sourceRatio_continuousOn_compact {params : Parameters} (hp : params.IsAdmissible)
    (hp2 : 2 ≤ params.p) : ContinuousOn (sourceRatio params) (Ici (sourceLevel params)) := by
  by_cases heq : params.p = 2
  · have hlevel : sourceLevel params = 1 := by
      simp only [sourceLevel, if_neg (not_lt_of_ge hp2), compactLevel, if_pos heq]
    have hc : Continuous (fun t : ℝ => (params.q - 2) / params.q * (t - 1)) := by fun_prop
    apply hc.continuousOn.congr
    intro t ht
    rcases lt_or_eq_of_le (mem_Ici.mp ht) with hlt | heqt
    · exact sourceRatio_eq_quadratic hp heq (by rwa [hlevel] at hlt)
    · rw [← heqt, sourceRatio_at_sourceLevel hp, hlevel]
      ring
  · have hgt : 2 < params.p := lt_of_le_of_ne hp2 (Ne.symm heq)
    have hAmp : sourceAmplitude params (sourceLevel params) = jumpValue params.p params.q := by
      rw [sourceLevel, if_neg (not_lt_of_ge hp2), compactLevel, if_neg heq,
        sourceAmplitude, if_neg (not_lt_of_ge hp2), if_neg heq,
        (jump_branch_at_boundary hgt hp.q_gt_p).1]
    have hFbeta : 0 < sourceReaction params (sourceLevel params) := by
      rw [sourceReaction_eq_amplitude_power, hAmp]
      exact Real.rpow_pos_of_pos (TfcTf000.Endpoint.jumpValue_pos hgt hp.q_gt_p) _
    exact (sourcePrimitive_continuousOn hp).div (sourceReaction_continuousOn hp) (fun t ht => by
      rcases lt_or_eq_of_le (mem_Ici.mp ht) with hlt | heqt
      · exact (sourceReaction_pos hp hlt).ne'
      · rw [← heqt]
        exact hFbeta.ne')

/-- The actual radial J is continuous at the physical center. Actual
second-ray differentiability and actual scalar smoothness pay the input. -/
theorem ground_radialJ_continuousAt_center {params : Parameters} {u : Profile params.N}
    (hu : IsGroundState params u) (hN : 3 ≤ params.N) (ha : params.alpha = 2)
    (w : TfcTf000.RadialBoundary.WeakRadialWitness u) (theta : UnitSphere params.N) :
    ContinuousAt (actualRadialJ params u theta) 0 := by
  have hn1 : 0 ≤ (params.N : ℝ) - 1 := by
    have hn : (2 : ℝ) < params.N := by exact_mod_cast (by omega : 2 < params.N)
    linarith
  have hray : Continuous (fun r : ℝ => r • theta.1) := by fun_prop
  have hV : ContinuousAt (rayPotential params u theta) 0 :=
    ((hu.isSolution.potential_continuous hu.isAdmissible).comp hray).continuousAt
  have hA := ground_center_above_sourceLevel hu hN ha w theta
  have hH : ContinuousAt (sourcePrimitive params) (rayPotential params u theta 0) := by
    simpa only [rayPotential, zero_smul] using (sourcePrimitive_hasDerivAt hu.isAdmissible hA).continuousAt
  have hK : ContinuousAt (sourceRatio params) (rayPotential params u theta 0) := by
    simpa only [rayPotential, zero_smul] using (sourceRatio_hasDerivAt hu.isAdmissible hA).continuousAt
  have hw : ContinuousAt (radialSpeed params u theta) 0 :=
    (ground_hasDerivAt_deriv_center_reaction hu hN ha w theta).continuousAt.neg
  have hn : ContinuousAt (fun r : ℝ => r ^ (params.N : ℝ)) 0 :=
    continuousAt_id.rpow_const (Or.inr hu.isAdmissible.N_pos_real.le)
  have hn' : ContinuousAt (fun r : ℝ => r ^ ((params.N : ℝ) - 1)) 0 :=
    continuousAt_id.rpow_const (Or.inr hn1)
  exact (hn.mul (((hw.pow 2).div_const 2).add (hH.comp hV))).sub
    (((hn'.const_mul (params.N : ℝ)).mul hw).mul (hK.comp hV))

/-- Actual compact radial J strictly increases throughout the physical
half-open support interval; its derivative sign is the proved actual Phi. -/
theorem ground_radialJ_compact_strictMonoOn {params : Parameters} {u : Profile params.N}
    (hu : IsGroundState params u) (hN : 3 ≤ params.N) (ha : params.alpha = 2)
    (w : TfcTf000.RadialBoundary.WeakRadialWitness u) (hp2 : 2 ≤ params.p)
    (theta : UnitSphere params.N) :
    StrictMonoOn (actualRadialJ params u theta) (Ico (0 : ℝ) w.supportRadius) := by
  have hc : ContinuousOn (actualRadialJ params u theta) (Ico (0 : ℝ) w.supportRadius) := by
    intro r hr
    by_cases hz : r = 0
    · subst r
      exact (ground_radialJ_continuousAt_center hu hN ha w theta).continuousWithinAt
    · have hr0 : 0 < r := lt_of_le_of_ne hr.1 (Ne.symm hz)
      exact (ground_radialJ_hasDerivAt hu hN ha w theta hr0 (Or.inr hr.2)).continuousAt.continuousWithinAt
  apply strictMonoOn_of_deriv_pos (convex_Ico (0 : ℝ) w.supportRadius) hc
  intro r hr
  have hri : 0 < r ∧ r < w.supportRadius := by simpa only [interior_Ico, mem_Ioo] using hr
  rw [(ground_radialJ_hasDerivAt hu hN ha w theta hri.1 (Or.inr hri.2)).deriv]
  have hw : 0 < radialSpeed params u theta r :=
    neg_pos.mpr (ground_potential_deriv_neg hu hN ha w theta hri.1)
  exact mul_pos (mul_pos (mul_pos hu.isAdmissible.N_pos_real (Real.rpow_pos_of_pos hri.1 _))
    (pow_pos hw 2)) (sourcePhi_compact_pos hu.isAdmissible ha hp2
      (ground_potential_above_sourceLevel hu hN ha w theta hri.1 (Or.inr hri.2)))

/-- Actual compact J is positive at each positive interior radius. -/
theorem ground_radialJ_compact_pos {params : Parameters} {u : Profile params.N}
    (hu : IsGroundState params u) (hN : 3 ≤ params.N) (ha : params.alpha = 2)
    (w : TfcTf000.RadialBoundary.WeakRadialWitness u) (hp2 : 2 ≤ params.p)
    (theta : UnitSphere params.N) {r : ℝ} (hr : 0 < r) (hrR : r < w.supportRadius) :
    0 < actualRadialJ params u theta r := by
  have hR := (ground_compact_boundary hu w hp2 theta).1
  have h := (ground_radialJ_compact_strictMonoOn hu hN ha w hp2 theta)
    (show (0 : ℝ) ∈ Ico (0 : ℝ) w.supportRadius from ⟨le_rfl, hR⟩)
    (show r ∈ Ico (0 : ℝ) w.supportRadius from ⟨hr.le, hrR⟩) hr
  simpa only [ground_radialJ_center hu hN theta] using h

/-- The actual integrated mass quotient pays Y positivity in both compact
regimes, including all q>2 at the p=2 non-Lipschitz endpoint. -/
theorem ground_inverseY_compact_pos {params : Parameters} {u : Profile params.N}
    (hu : IsGroundState params u) (hN : 3 ≤ params.N) (ha : params.alpha = 2)
    (w : TfcTf000.RadialBoundary.WeakRadialWitness u) (hp2 : 2 ≤ params.p)
    (theta : UnitSphere params.N) {t : ℝ}
    (ht : sourceLevel params < t) (htA : t < potential params u 0) :
    0 < actualInverseY params u theta t := by
  have he : sourceLevel params = compactLevel params := by
    simp only [sourceLevel, if_neg (not_lt_of_ge hp2)]
  have ht0 : 0 < t := by rw [he] at ht; exact (ground_compact_level_pos hu w hp2 theta).trans ht
  have hr := ground_inverseRadius_pos hu w theta ht0 htA
  have hrR := ground_inverseRadius_lt_support hu hN ha w hp2 theta (by rwa [he] at ht) htA
  rw [← ground_inverseJ_div_mass hu hN ha w theta ht htA]
  exact div_pos (ground_radialJ_compact_pos hu hN ha w hp2 theta hr hrR)
    (ground_inverseMass_pos hu hN ha w theta ht0 htA)

/-- The ACTUAL one-sided Y boundary limit is the fixed source value G3.3.
In particular the p=2 vanishing F endpoint is paid by the literal K above. -/
theorem ground_inverseY_tendsto_compact_boundary {params : Parameters} {u : Profile params.N}
    (hu : IsGroundState params u) (hN : 3 ≤ params.N) (ha : params.alpha = 2)
    (w : TfcTf000.RadialBoundary.WeakRadialWitness u) (hp2 : 2 ≤ params.p)
    (theta : UnitSphere params.N) :
    Tendsto (actualInverseY params u theta) (𝓝[>] sourceLevel params)
      (𝓝 (((params.N : ℝ) - 2) * sourceLevel params / 2)) := by
  have he : sourceLevel params = compactLevel params := by
    simp only [sourceLevel, if_neg (not_lt_of_ge hp2)]
  have hbeta : 0 < sourceLevel params := by
    rw [he]; exact ground_compact_level_pos hu w hp2 theta
  have hA : sourceLevel params < potential params u 0 := ground_center_above_sourceLevel hu hN ha w theta
  have hR := (ground_compact_boundary hu w hp2 theta).1
  have hr : Tendsto (inverseRadius params u theta) (𝓝[>] sourceLevel params)
      (𝓝 (inverseRadius params u theta (sourceLevel params))) :=
    (ground_inverseRadius_hasStrictDerivAt hu hN ha w theta hbeta hA).hasDerivAt.continuousAt.tendsto.mono_left
      nhdsWithin_le_nhds
  have hc : ContinuousAt (fun r : ℝ => -deriv (rayPotential params u theta) r)
      (inverseRadius params u theta (sourceLevel params)) := by
    rw [he, ground_inverseRadius_compact_boundary hu hN ha w hp2 theta]
    exact (solution_potential_deriv_continuousAt hu.isSolution hu.isAdmissible hN ha w theta hR).neg
  have hw : Tendsto (inverseSpeed params u theta) (𝓝[>] sourceLevel params)
      (𝓝 (inverseSpeed params u theta (sourceLevel params))) := hc.tendsto.comp hr
  have hH : Tendsto (sourcePrimitive params) (𝓝[>] sourceLevel params)
      (𝓝 (sourcePrimitive params (sourceLevel params))) :=
    ((sourcePrimitive_continuousOn hu.isAdmissible) _ self_mem_Ici).tendsto.mono_left
      (nhdsWithin_mono _ Ioi_subset_Ici_self)
  have hK : Tendsto (sourceRatio params) (𝓝[>] sourceLevel params)
      (𝓝 (sourceRatio params (sourceLevel params))) :=
    ((sourceRatio_continuousOn_compact hu.isAdmissible hp2) _ self_mem_Ici).tendsto.mono_left
      (nhdsWithin_mono _ Ioi_subset_Ici_self)
  have h := (((hr.mul hw).div_const 2).add ((hr.mul hH).div hw
    (ground_inverseSpeed_pos hu hN ha w theta hbeta hA).ne')).sub
      (hK.const_mul (params.N : ℝ))
  change Tendsto (actualInverseY params u theta) (𝓝[>] sourceLevel params)
    (𝓝 (actualInverseY params u theta (sourceLevel params))) at h
  rwa [ground_inverseY_compact_boundary hu hN ha w hp2 theta] at h

end TfcTf000.NewtonCompactPohozaev
