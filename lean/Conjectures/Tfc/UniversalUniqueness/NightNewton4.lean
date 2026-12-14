import Mathlib
import Conjectures.Tfc.UniversalUniqueness.NightNewton2
import Conjectures.Tfc.UniversalUniqueness.NightNewton3

-- TF002 Newton uniqueness, sharing the radial setup with TF006.
-- Adapted from goldbach-proofs at 2af586ccdbc3ec220e91ebb2d52a1f83cb6bbe0f under Apache-2.0.
noncomputable section

open Set
open scoped Topology

namespace TfcTf000.NewtonSourceSigns

open TfcTf000.BoundaryScalar TfcTf000.OriginalPositiveInverse
open TfcTf000.NewtonReaction TfcTf000.NewtonPrimitive TfcTf000.NewtonPohozaev TfcTf000.NewtonScalarSigns

def sourcePhi (params : Parameters) (t : ℝ) : ℝ :=
  deriv (sourceRatio params) t - ((params.N : ℝ) - 2) / (2 * (params.N : ℝ))

def sourceCrossingLevel (params : Parameters) : ℝ :=
  boundaryNonlinearity params.p params.q
    ((crossingThreshold (params.N : ℝ) params.p params.q) ^ (params.q - 2)⁻¹)

private theorem newton_parameter_bounds {params : Parameters}
    (hp : params.IsAdmissible) (ha : params.alpha = 2) :
    (params.N : ℝ) + 2 < (params.N : ℝ) * params.p ∧
      2 * (params.N : ℝ) * params.p < ((params.N : ℝ) + 2) * params.q := by
  have hlow := (div_lt_iff₀ hp.N_pos_real).mp hp.2.2.2.1
  have hupp := (div_lt_iff₀ hp.N_add_alpha_pos).mp hp.2.2.2.2
  rw [ha] at hlow hupp
  constructor <;> nlinarith

theorem sourceAmplitude_denominator_pos {params : Parameters} (hp : params.IsAdmissible)
    {t : ℝ} (ht : sourceLevel params < t) :
    0 < (2 - params.p) + (params.q - params.p) *
      (sourceAmplitude params t) ^ (params.q - 2) := by
  have hs := sourceAmplitude_branch_properties hp ht
  have hd := hs.2.2.1
  rw [(hasDerivAt_boundaryNonlinearity (p := params.p) (q := params.q) hs.1).deriv] at hd
  simpa only [neg_sub] using
    pos_of_mul_pos_right hd (Real.rpow_pos_of_pos hs.1 (1 - params.p)).le

private theorem ratio_coefficient_eq_kPrime {p q s : ℝ} (hs : 0 < s) (hq : q ≠ 0)
    (hden : (2 - p) + (q - p) * s ^ (q - 2) ≠ 0) :
    1 - amplitudePrimitive p q s * (p * s ^ (p - 1) /
      deriv (boundaryNonlinearity p q) s) / (s ^ p) ^ 2 =
      kPrime p q (s ^ (q - 2)) := by
  have hqpow : s ^ q = s ^ (2 : ℕ) * s ^ (q - 2) := by
    rw [← Real.rpow_natCast s 2, ← Real.rpow_add hs]
    congr 1
    ring
  have hscale : s ^ (2 : ℕ) * s ^ (p - 1) = (s ^ p) ^ 2 * s ^ (1 - p) := by
    rw [← Real.rpow_natCast s 2, ← Real.rpow_mul_natCast hs.le p 2,
      ← Real.rpow_add hs, ← Real.rpow_add hs]
    congr 1
    ring
  have hnum : amplitudePrimitive p q s * (p * s ^ (p - 1)) =
      p * ((2 - p) / 2 + (q - p) / q * s ^ (q - 2)) * (s ^ p) ^ 2 * s ^ (1 - p) := by
    rw [amplitudePrimitive, hqpow]
    calc
      _ = p * ((2 - p) / 2 + (q - p) / q * s ^ (q - 2)) *
          (s ^ (2 : ℕ) * s ^ (p - 1)) := by ring
      _ = _ := by rw [hscale]; ring
  have hc : amplitudePrimitive p q s *
        (p * s ^ (p - 1) / (s ^ (1 - p) * ((2 - p) + (q - p) * s ^ (q - 2)))) /
        (s ^ p) ^ 2 =
      p * ((2 - p) / 2 + (q - p) / q * s ^ (q - 2)) /
        ((2 - p) + (q - p) * s ^ (q - 2)) := by
    rw [← mul_div_assoc, div_div, hnum]
    field_simp [hq, hden, (Real.rpow_pos_of_pos hs p).ne',
      (Real.rpow_pos_of_pos hs (1 - p)).ne'] <;> ring
  rw [(hasDerivAt_boundaryNonlinearity (p := p) (q := q) hs).deriv]
  simp only [neg_sub]
  rw [hc]
  unfold kPrime
  field_simp [hq, hden] <;> ring

theorem sourceRatio_deriv_eq_kPrime {params : Parameters} (hp : params.IsAdmissible)
    {t : ℝ} (ht : sourceLevel params < t) :
    deriv (sourceRatio params) t =
      kPrime params.p params.q ((sourceAmplitude params t) ^ (params.q - 2)) := by
  rw [(sourceRatio_hasDerivAt hp ht).deriv,
    (sourceReaction_hasDerivAt hp ht).deriv, sourceReaction_eq_amplitude_power]
  change 1 - amplitudePrimitive params.p params.q (sourceAmplitude params t) *
      (params.p * (sourceAmplitude params t) ^ (params.p - 1) /
        deriv (boundaryNonlinearity params.p params.q) (sourceAmplitude params t)) /
        ((sourceAmplitude params t) ^ params.p) ^ 2 = _
  exact ratio_coefficient_eq_kPrime (sourceAmplitude_branch_properties hp ht).1 hp.q_pos.ne'
    (sourceAmplitude_denominator_pos hp ht).ne'

theorem sourcePhi_compact_pos {params : Parameters} (hp : params.IsAdmissible)
    (ha : params.alpha = 2) (hp2 : 2 ≤ params.p)
    {t : ℝ} (ht : sourceLevel params < t) : 0 < sourcePhi params t := by
  rw [sourcePhi, sourceRatio_deriv_eq_kPrime hp ht]
  exact sub_pos.mpr (kPrime_compact_strict_sign hp.N_pos_real hp2 hp.q_gt_p
    (newton_parameter_bounds hp ha).2 (sourceAmplitude_denominator_pos hp ht))

theorem sourceCrossingThreshold_pos {params : Parameters} (hp : params.IsAdmissible)
    (ha : params.alpha = 2) (hp2 : params.p < 2) :
    0 < crossingThreshold (params.N : ℝ) params.p params.q :=
  crossingThreshold_pos hp.N_pos_real hp2 hp.q_pos hp.q_gt_p
    (newton_parameter_bounds hp ha).1 (newton_parameter_bounds hp ha).2

private theorem crossing_power_and_order {params : Parameters} (hp : params.IsAdmissible)
    (ha : params.alpha = 2) (hp2 : params.p < 2)
    {t : ℝ} (ht : sourceLevel params < t) :
    ((crossingThreshold (params.N : ℝ) params.p params.q <
        (sourceAmplitude params t) ^ (params.q - 2)) ↔ sourceCrossingLevel params < t) ∧
      (((sourceAmplitude params t) ^ (params.q - 2) <
        crossingThreshold (params.N : ℝ) params.p params.q) ↔ t < sourceCrossingLevel params) := by
  have hc := sourceCrossingThreshold_pos hp ha hp2
  have hs := sourceAmplitude_branch_properties hp ht
  let z := (crossingThreshold (params.N : ℝ) params.p params.q) ^ (params.q - 2)⁻¹
  have hz : 0 < z := Real.rpow_pos_of_pos hc _
  have hpow : z ^ (params.q - 2) = crossingThreshold (params.N : ℝ) params.p params.q :=
    Real.rpow_inv_rpow hc.le (sub_pos.mpr hp.q_gt_two).ne'
  have hm := boundary_strictMonoOn_le_two hp2.le hp.q_gt_p
  have h1 := hm.lt_iff_lt (mem_Ici.mpr hz.le) (mem_Ici.mpr hs.1.le)
  have h2 := hm.lt_iff_lt (mem_Ici.mpr hs.1.le) (mem_Ici.mpr hz.le)
  rw [hs.2.1] at h1 h2
  constructor
  · rw [← hpow, Real.rpow_lt_rpow_iff hz.le hs.1.le (sub_pos.mpr hp.q_gt_two)]
    exact h1.symm
  · rw [← hpow, Real.rpow_lt_rpow_iff hs.1.le hz.le (sub_pos.mpr hp.q_gt_two)]
    exact h2.symm

theorem sourceCrossingLevel_pos {params : Parameters} (hp : params.IsAdmissible)
    (ha : params.alpha = 2) (hp2 : params.p < 2) : 0 < sourceCrossingLevel params := by
  have hz : 0 < (crossingThreshold (params.N : ℝ) params.p params.q) ^ (params.q - 2)⁻¹ :=
    Real.rpow_pos_of_pos (sourceCrossingThreshold_pos hp ha hp2) _
  exact add_pos (Real.rpow_pos_of_pos hz _) (Real.rpow_pos_of_pos hz _)

theorem sourcePhi_subcritical_pos_iff {params : Parameters} (hp : params.IsAdmissible)
    (ha : params.alpha = 2) (hp2 : params.p < 2)
    {t : ℝ} (ht : sourceLevel params < t) :
    0 < sourcePhi params t ↔ sourceCrossingLevel params < t := by
  rw [sourcePhi, sub_pos, sourceRatio_deriv_eq_kPrime hp ht]
  exact (kPrime_subcritical_sign_iff hp.N_pos_real hp2 hp.q_pos hp.q_gt_p
    (newton_parameter_bounds hp ha).2
    (Real.rpow_nonneg (sourceAmplitude_branch_properties hp ht).1.le _)).trans
      (crossing_power_and_order hp ha hp2 ht).1

theorem sourcePhi_eq_crossing_factor {params : Parameters} (hp : params.IsAdmissible)
    (ha : params.alpha = 2) (hp2 : params.p < 2)
    {t : ℝ} (ht : sourceLevel params < t) :
    sourcePhi params t =
      ((params.q - params.p) * (((params.N : ℝ) + 2) * params.q -
        2 * (params.N : ℝ) * params.p) *
        ((sourceAmplitude params t) ^ (params.q - 2) -
          crossingThreshold (params.N : ℝ) params.p params.q)) /
        (2 * (params.N : ℝ) * params.q * ((2 - params.p) +
          (params.q - params.p) * (sourceAmplitude params t) ^ (params.q - 2))) := by
  have hA : (params.q - params.p) * (((params.N : ℝ) + 2) * params.q -
      2 * (params.N : ℝ) * params.p) ≠ 0 :=
    (mul_pos (sub_pos.mpr hp.q_gt_p) (sub_pos.mpr (newton_parameter_bounds hp ha).2)).ne'
  have hc : (params.q - params.p) * (((params.N : ℝ) + 2) * params.q -
      2 * (params.N : ℝ) * params.p) * crossingThreshold (params.N : ℝ) params.p params.q =
      params.q * (2 - params.p) * ((params.N : ℝ) * params.p - (params.N : ℝ) - 2) := by
    exact mul_div_cancel₀ _ hA
  rw [sourcePhi, sourceRatio_deriv_eq_kPrime hp ht,
    kPrime_sub_threshold hp.N_pos_real.ne' hp.q_pos.ne'
      (sourceAmplitude_denominator_pos hp ht).ne']
  congr 1
  rw [← hc]
  ring

theorem sourcePhi_subcritical_neg_iff {params : Parameters} (hp : params.IsAdmissible)
    (ha : params.alpha = 2) (hp2 : params.p < 2)
    {t : ℝ} (ht : sourceLevel params < t) :
    sourcePhi params t < 0 ↔ t < sourceCrossingLevel params := by
  have hA : 0 < (params.q - params.p) * (((params.N : ℝ) + 2) * params.q -
      2 * (params.N : ℝ) * params.p) :=
    mul_pos (sub_pos.mpr hp.q_gt_p) (sub_pos.mpr (newton_parameter_bounds hp ha).2)
  have hD : 0 < 2 * (params.N : ℝ) * params.q * ((2 - params.p) +
      (params.q - params.p) * (sourceAmplitude params t) ^ (params.q - 2)) :=
    mul_pos (mul_pos (mul_pos (by norm_num) hp.N_pos_real) hp.q_pos)
      (sourceAmplitude_denominator_pos hp ht)
  rw [sourcePhi_eq_crossing_factor hp ha hp2 ht]
  have he : ((params.q - params.p) * (((params.N : ℝ) + 2) * params.q -
        2 * (params.N : ℝ) * params.p) *
        ((sourceAmplitude params t) ^ (params.q - 2) -
          crossingThreshold (params.N : ℝ) params.p params.q)) /
        (2 * (params.N : ℝ) * params.q * ((2 - params.p) +
          (params.q - params.p) * (sourceAmplitude params t) ^ (params.q - 2))) < 0 ↔
      (sourceAmplitude params t) ^ (params.q - 2) <
        crossingThreshold (params.N : ℝ) params.p params.q := by
    constructor
    · intro h
      have hm := (div_lt_iff₀ hD).mp h
      simp only [zero_mul] at hm
      apply sub_neg.mp
      by_contra hn
      exact (not_lt_of_ge (mul_nonneg hA.le (le_of_not_gt hn))) hm
    · intro h
      exact div_neg_of_neg_of_pos (mul_neg_of_pos_of_neg hA (sub_neg.mpr h)) hD
  exact he.trans (crossing_power_and_order hp ha hp2 ht).2

theorem sourcePhi_subcritical_zero_iff {params : Parameters} (hp : params.IsAdmissible)
    (ha : params.alpha = 2) (hp2 : params.p < 2)
    {t : ℝ} (ht : sourceLevel params < t) :
    sourcePhi params t = 0 ↔ t = sourceCrossingLevel params := by
  constructor
  · intro hz
    apply le_antisymm
    · apply le_of_not_gt
      intro h
      have hh := (sourcePhi_subcritical_pos_iff hp ha hp2 ht).mpr h
      rw [hz] at hh
      exact lt_irrefl _ hh
    · apply le_of_not_gt
      intro h
      have hh := (sourcePhi_subcritical_neg_iff hp ha hp2 ht).mpr h
      rw [hz] at hh
      exact lt_irrefl _ hh
  · intro heq
    apply le_antisymm
    · apply le_of_not_gt
      rw [sourcePhi_subcritical_pos_iff hp ha hp2 ht, heq]
      exact lt_irrefl _
    · apply le_of_not_gt
      rw [sourcePhi_subcritical_neg_iff hp ha hp2 ht, heq]
      exact lt_irrefl _

end TfcTf000.NewtonSourceSigns
end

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

theorem ground_radialJ_center {params : Parameters} {u : Profile params.N}
    (hu : IsGroundState params u) (hN : 3 ≤ params.N) (theta : UnitSphere params.N) :
    actualRadialJ params u theta 0 = 0 := by
  have hn1 : (0 : ℝ) < (params.N : ℝ) - 1 := by
    have hn : (2 : ℝ) < params.N := by exact_mod_cast (by omega : 2 < params.N)
    linarith
  simp only [actualRadialJ, radialJ, Real.zero_rpow hu.isAdmissible.N_pos_real.ne',
    Real.zero_rpow hn1.ne', zero_mul, mul_zero, sub_zero]

end TfcTf000.NewtonLevelPohozaev
end

noncomputable section

open Set Filter
open scoped Topology

namespace TfcTf000.NewtonComparisonEquations

open TfcTf000.NewtonRepresentation TfcTf000.NewtonCompact TfcTf000.NewtonReaction
open TfcTf000.NewtonInverseRadius TfcTf000.NewtonInverseEquation TfcTf000.NewtonPrimitive
open TfcTf000.NewtonPohozaev TfcTf000.NewtonLevelPohozaev

def radiusDifference (params : Parameters) (u1 u2 : Profile params.N)
    (theta1 theta2 : UnitSphere params.N) (t : ℝ) : ℝ :=
  inverseRadius params u1 theta1 t - inverseRadius params u2 theta2 t

def pohozaevDifference (params : Parameters) (u1 u2 : Profile params.N)
    (theta1 theta2 : UnitSphere params.N) (t : ℝ) : ℝ :=
  actualInverseY params u1 theta1 t - actualInverseY params u2 theta2 t

private theorem ground_level_pos {params : Parameters} {u : Profile params.N}
    (hu : IsGroundState params u) (w : TfcTf000.RadialBoundary.WeakRadialWitness u)
    (theta : UnitSphere params.N) {t : ℝ} (ht : sourceLevel params < t) : 0 < t := by
  by_cases hp2 : params.p < 2
  · simpa only [sourceLevel, if_pos hp2] using ht
  · have hbeta := ground_compact_level_pos hu w (le_of_not_gt hp2) theta
    exact hbeta.trans (by simpa only [sourceLevel, if_neg hp2] using ht)

theorem ground_radiusDifference_hasDerivAt {params : Parameters}
    {u1 u2 : Profile params.N} (hu1 : IsGroundState params u1) (hu2 : IsGroundState params u2)
    (hN : 3 ≤ params.N) (ha : params.alpha = 2)
    (w1 : TfcTf000.RadialBoundary.WeakRadialWitness u1) (w2 : TfcTf000.RadialBoundary.WeakRadialWitness u2)
    (theta1 theta2 : UnitSphere params.N) {t : ℝ}
    (ht : sourceLevel params < t) (ht1 : t < potential params u1 0)
    (ht2 : t < potential params u2 0) :
    HasDerivAt (radiusDifference params u1 u2 theta1 theta2)
      (-1 / inverseSpeed params u1 theta1 t - (-1 / inverseSpeed params u2 theta2 t)) t := by
  have ht0 := ground_level_pos hu1 w1 theta1 ht
  exact (ground_inverseRadius_hasDerivAt hu1 hN ha w1 theta1 ht0 ht1).sub
    (ground_inverseRadius_hasDerivAt hu2 hN ha w2 theta2 ht0 ht2)

theorem ground_radiusDifference_deriv_eq_sub {params : Parameters}
    {u1 u2 : Profile params.N} (hu1 : IsGroundState params u1) (hu2 : IsGroundState params u2)
    (hN : 3 ≤ params.N) (ha : params.alpha = 2)
    (w1 : TfcTf000.RadialBoundary.WeakRadialWitness u1) (w2 : TfcTf000.RadialBoundary.WeakRadialWitness u2)
    (theta1 theta2 : UnitSphere params.N) {t : ℝ}
    (ht : sourceLevel params < t) (ht1 : t < potential params u1 0)
    (ht2 : t < potential params u2 0) :
    deriv (radiusDifference params u1 u2 theta1 theta2) t =
      deriv (inverseRadius params u1 theta1) t - deriv (inverseRadius params u2 theta2) t := by
  have ht0 := ground_level_pos hu1 w1 theta1 ht
  rw [(ground_radiusDifference_hasDerivAt hu1 hu2 hN ha w1 w2 theta1 theta2 ht ht1 ht2).deriv,
    (ground_inverseRadius_hasDerivAt hu1 hN ha w1 theta1 ht0 ht1).deriv,
    (ground_inverseRadius_hasDerivAt hu2 hN ha w2 theta2 ht0 ht2).deriv]

theorem ground_radiusDifference_deriv_eq_ratio {params : Parameters}
    {u1 u2 : Profile params.N} (hu1 : IsGroundState params u1) (hu2 : IsGroundState params u2)
    (hN : 3 ≤ params.N) (ha : params.alpha = 2)
    (w1 : TfcTf000.RadialBoundary.WeakRadialWitness u1) (w2 : TfcTf000.RadialBoundary.WeakRadialWitness u2)
    (theta1 theta2 : UnitSphere params.N) {t : ℝ}
    (ht : sourceLevel params < t) (ht1 : t < potential params u1 0)
    (ht2 : t < potential params u2 0) :
    deriv (radiusDifference params u1 u2 theta1 theta2) t =
      (inverseSpeed params u1 theta1 t - inverseSpeed params u2 theta2 t) /
        (inverseSpeed params u1 theta1 t * inverseSpeed params u2 theta2 t) := by
  have ht0 := ground_level_pos hu1 w1 theta1 ht
  have hw1 := ground_inverseSpeed_pos hu1 hN ha w1 theta1 ht0 ht1
  have hw2 := ground_inverseSpeed_pos hu2 hN ha w2 theta2 ht0 ht2
  rw [(ground_radiusDifference_hasDerivAt hu1 hu2 hN ha w1 w2 theta1 theta2 ht ht1 ht2).deriv]
  field_simp [hw1.ne', hw2.ne'] <;> ring

theorem ground_radiusDifference_deriv_neg_iff {params : Parameters}
    {u1 u2 : Profile params.N} (hu1 : IsGroundState params u1) (hu2 : IsGroundState params u2)
    (hN : 3 ≤ params.N) (ha : params.alpha = 2)
    (w1 : TfcTf000.RadialBoundary.WeakRadialWitness u1) (w2 : TfcTf000.RadialBoundary.WeakRadialWitness u2)
    (theta1 theta2 : UnitSphere params.N) {t : ℝ}
    (ht : sourceLevel params < t) (ht1 : t < potential params u1 0)
    (ht2 : t < potential params u2 0) :
    deriv (radiusDifference params u1 u2 theta1 theta2) t < 0 ↔
      inverseSpeed params u1 theta1 t < inverseSpeed params u2 theta2 t := by
  have ht0 := ground_level_pos hu1 w1 theta1 ht
  have hw1 := ground_inverseSpeed_pos hu1 hN ha w1 theta1 ht0 ht1
  have hw2 := ground_inverseSpeed_pos hu2 hN ha w2 theta2 ht0 ht2
  rw [ground_radiusDifference_deriv_eq_ratio hu1 hu2 hN ha w1 w2 theta1 theta2 ht ht1 ht2,
    div_lt_iff₀ (mul_pos hw1 hw2), zero_mul, sub_neg]

theorem ground_inverseSpeed_eq_at_radiusDifference_critical {params : Parameters}
    {u1 u2 : Profile params.N} (hu1 : IsGroundState params u1) (hu2 : IsGroundState params u2)
    (hN : 3 ≤ params.N) (ha : params.alpha = 2)
    (w1 : TfcTf000.RadialBoundary.WeakRadialWitness u1) (w2 : TfcTf000.RadialBoundary.WeakRadialWitness u2)
    (theta1 theta2 : UnitSphere params.N) {t : ℝ}
    (ht : sourceLevel params < t) (ht1 : t < potential params u1 0)
    (ht2 : t < potential params u2 0)
    (hc : deriv (radiusDifference params u1 u2 theta1 theta2) t = 0) :
    inverseSpeed params u1 theta1 t = inverseSpeed params u2 theta2 t := by
  have ht0 := ground_level_pos hu1 w1 theta1 ht
  have hw1 := ground_inverseSpeed_pos hu1 hN ha w1 theta1 ht0 ht1
  have hw2 := ground_inverseSpeed_pos hu2 hN ha w2 theta2 ht0 ht2
  have hzero := (ground_radiusDifference_deriv_eq_ratio hu1 hu2 hN ha w1 w2 theta1 theta2
    ht ht1 ht2).symm.trans hc
  have hnum := (div_eq_iff (mul_ne_zero hw1.ne' hw2.ne')).mp hzero
  exact sub_eq_zero.mp (by simpa only [zero_mul] using hnum)

theorem ground_radiusDifference_hasDerivAt_deriv_at_critical {params : Parameters}
    {u1 u2 : Profile params.N} (hu1 : IsGroundState params u1) (hu2 : IsGroundState params u2)
    (hN : 3 ≤ params.N) (ha : params.alpha = 2)
    (w1 : TfcTf000.RadialBoundary.WeakRadialWitness u1) (w2 : TfcTf000.RadialBoundary.WeakRadialWitness u2)
    (theta1 theta2 : UnitSphere params.N) {t : ℝ}
    (ht : sourceLevel params < t) (ht1 : t < potential params u1 0)
    (ht2 : t < potential params u2 0)
    (hc : deriv (radiusDifference params u1 u2 theta1 theta2) t = 0) :
    HasDerivAt (deriv (radiusDifference params u1 u2 theta1 theta2))
      (((params.N : ℝ) - 1) *
        (1 / inverseRadius params u1 theta1 t - 1 / inverseRadius params u2 theta2 t) *
        (deriv (inverseRadius params u1 theta1) t) ^ 2) t := by
  have hsame : deriv (inverseRadius params u1 theta1) t =
      deriv (inverseRadius params u2 theta2) t := by
    have h := ground_radiusDifference_deriv_eq_sub hu1 hu2 hN ha w1 w2 theta1 theta2 ht ht1 ht2
    rw [hc] at h
    exact sub_eq_zero.mp h.symm
  have h : HasDerivAt (fun s : ℝ => deriv (inverseRadius params u1 theta1) s -
      deriv (inverseRadius params u2 theta2) s)
      (((params.N : ℝ) - 1) *
        (1 / inverseRadius params u1 theta1 t - 1 / inverseRadius params u2 theta2 t) *
        (deriv (inverseRadius params u1 theta1) t) ^ 2) t := by
    apply ((ground_inverseRadius_hasDerivAt_deriv hu1 hN ha w1 theta1 ht ht1).sub
      (ground_inverseRadius_hasDerivAt_deriv hu2 hN ha w2 theta2 ht ht2)).congr_deriv
    rw [← hsame]
    ring
  apply h.congr_of_eventuallyEq
  filter_upwards [Ioi_mem_nhds ht, Iio_mem_nhds ht1, Iio_mem_nhds ht2] with s hs hs1 hs2
  exact ground_radiusDifference_deriv_eq_sub hu1 hu2 hN ha w1 w2 theta1 theta2
    (mem_Ioi.mp hs) (mem_Iio.mp hs1) (mem_Iio.mp hs2)

theorem ground_radiusDifference_second_deriv_pos_at_negative_critical {params : Parameters}
    {u1 u2 : Profile params.N} (hu1 : IsGroundState params u1) (hu2 : IsGroundState params u2)
    (hN : 3 ≤ params.N) (ha : params.alpha = 2)
    (w1 : TfcTf000.RadialBoundary.WeakRadialWitness u1) (w2 : TfcTf000.RadialBoundary.WeakRadialWitness u2)
    (theta1 theta2 : UnitSphere params.N) {t : ℝ}
    (ht : sourceLevel params < t) (ht1 : t < potential params u1 0)
    (ht2 : t < potential params u2 0)
    (hc : deriv (radiusDifference params u1 u2 theta1 theta2) t = 0)
    (hd : radiusDifference params u1 u2 theta1 theta2 t < 0) :
    0 < deriv (deriv (radiusDifference params u1 u2 theta1 theta2)) t := by
  have ht0 := ground_level_pos hu1 w1 theta1 ht
  have hr1 := ground_inverseRadius_pos hu1 w1 theta1 ht0 ht1
  have hw1 := ground_inverseSpeed_pos hu1 hN ha w1 theta1 ht0 ht1
  have hz : deriv (inverseRadius params u1 theta1) t < 0 := by
    rw [(ground_inverseRadius_hasDerivAt hu1 hN ha w1 theta1 ht0 ht1).deriv]
    exact div_neg_of_neg_of_pos (by norm_num) hw1
  have hn : (1 : ℝ) < params.N := by exact_mod_cast (by omega : 1 < params.N)
  have hlt : inverseRadius params u1 theta1 t < inverseRadius params u2 theta2 t := sub_neg.mp hd
  rw [(ground_radiusDifference_hasDerivAt_deriv_at_critical hu1 hu2 hN ha w1 w2
    theta1 theta2 ht ht1 ht2 hc).deriv]
  exact mul_pos (mul_pos (sub_pos.mpr hn) (sub_pos.mpr (one_div_lt_one_div_of_lt hr1 hlt)))
    (sq_pos_of_ne_zero hz.ne)

theorem ground_radiusDifference_second_deriv_neg_at_positive_critical {params : Parameters}
    {u1 u2 : Profile params.N} (hu1 : IsGroundState params u1) (hu2 : IsGroundState params u2)
    (hN : 3 ≤ params.N) (ha : params.alpha = 2)
    (w1 : TfcTf000.RadialBoundary.WeakRadialWitness u1) (w2 : TfcTf000.RadialBoundary.WeakRadialWitness u2)
    (theta1 theta2 : UnitSphere params.N) {t : ℝ}
    (ht : sourceLevel params < t) (ht1 : t < potential params u1 0)
    (ht2 : t < potential params u2 0)
    (hc : deriv (radiusDifference params u1 u2 theta1 theta2) t = 0)
    (hd : 0 < radiusDifference params u1 u2 theta1 theta2 t) :
    deriv (deriv (radiusDifference params u1 u2 theta1 theta2)) t < 0 := by
  have ht0 := ground_level_pos hu1 w1 theta1 ht
  have hr2 := ground_inverseRadius_pos hu2 w2 theta2 ht0 ht2
  have hw1 := ground_inverseSpeed_pos hu1 hN ha w1 theta1 ht0 ht1
  have hz : deriv (inverseRadius params u1 theta1) t < 0 := by
    rw [(ground_inverseRadius_hasDerivAt hu1 hN ha w1 theta1 ht0 ht1).deriv]
    exact div_neg_of_neg_of_pos (by norm_num) hw1
  have hn : (1 : ℝ) < params.N := by exact_mod_cast (by omega : 1 < params.N)
  have hlt : inverseRadius params u2 theta2 t < inverseRadius params u1 theta1 t := sub_pos.mp hd
  rw [(ground_radiusDifference_hasDerivAt_deriv_at_critical hu1 hu2 hN ha w1 w2
    theta1 theta2 ht ht1 ht2 hc).deriv]
  exact mul_neg_of_neg_of_pos
    (mul_neg_of_pos_of_neg (sub_pos.mpr hn) (sub_neg.mpr (one_div_lt_one_div_of_lt hr2 hlt)))
    (sq_pos_of_ne_zero hz.ne)

theorem ground_pohozaevDifference_eq_at_critical {params : Parameters}
    {u1 u2 : Profile params.N} (hu1 : IsGroundState params u1) (hu2 : IsGroundState params u2)
    (hN : 3 ≤ params.N) (ha : params.alpha = 2)
    (w1 : TfcTf000.RadialBoundary.WeakRadialWitness u1) (w2 : TfcTf000.RadialBoundary.WeakRadialWitness u2)
    (theta1 theta2 : UnitSphere params.N) {t : ℝ}
    (ht : sourceLevel params < t) (ht1 : t < potential params u1 0)
    (ht2 : t < potential params u2 0)
    (hc : deriv (radiusDifference params u1 u2 theta1 theta2) t = 0) :
    pohozaevDifference params u1 u2 theta1 theta2 t =
      radiusDifference params u1 u2 theta1 theta2 t *
        (inverseSpeed params u1 theta1 t / 2 + sourcePrimitive params t / inverseSpeed params u1 theta1 t) := by
  have hsame := ground_inverseSpeed_eq_at_radiusDifference_critical hu1 hu2 hN ha w1 w2
    theta1 theta2 ht ht1 ht2 hc
  simp only [pohozaevDifference, actualInverseY, levelY, radiusDifference, ← hsame]
  ring

theorem ground_pohozaevDifference_hasDerivAt {params : Parameters}
    {u1 u2 : Profile params.N} (hu1 : IsGroundState params u1) (hu2 : IsGroundState params u2)
    (hN : 3 ≤ params.N) (ha : params.alpha = 2)
    (w1 : TfcTf000.RadialBoundary.WeakRadialWitness u1) (w2 : TfcTf000.RadialBoundary.WeakRadialWitness u2)
    (theta1 theta2 : UnitSphere params.N) {t : ℝ}
    (ht : sourceLevel params < t) (ht1 : t < potential params u1 0)
    (ht2 : t < potential params u2 0) :
    HasDerivAt (pohozaevDifference params u1 u2 theta1 theta2)
      (sourceReaction params t / (inverseSpeed params u1 theta1 t) ^ 2 *
        pohozaevDifference params u1 u2 theta1 theta2 t +
       sourceReaction params t * actualInverseY params u2 theta2 t *
        (1 / (inverseSpeed params u1 theta1 t) ^ 2 - 1 / (inverseSpeed params u2 theta2 t) ^ 2)) t := by
  exact level_difference_hasDerivAt
    (ground_inverseY_hasDerivAt hu1 hN ha w1 theta1 ht ht1)
    (ground_inverseY_hasDerivAt hu2 hN ha w2 theta2 ht ht2)

end TfcTf000.NewtonComparisonEquations
end

noncomputable section

open Set Filter
open scoped Topology

namespace TfcTf000.NewtonCompactPohozaev

open TfcTf000.BoundaryScalar TfcTf000.OriginalPositiveInverse
open TfcTf000.NewtonRepresentation TfcTf000.NewtonDifferentiation TfcTf000.NewtonMonotonicity
open TfcTf000.NewtonCompact TfcTf000.NewtonReaction TfcTf000.NewtonInverseRadius TfcTf000.NewtonInverseEquation
open TfcTf000.NewtonPrimitive TfcTf000.NewtonSourceSigns TfcTf000.NewtonPohozaev TfcTf000.NewtonLevelPohozaev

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
end

noncomputable section

open Set Filter
open scoped Topology

namespace TfcTf000.NewtonSourceAsymptotics

open TfcTf000.BoundaryScalar TfcTf000.OriginalPositiveInverse
open TfcTf000.NewtonReaction TfcTf000.NewtonPrimitive TfcTf000.NewtonPohozaev

def sourceDensityExponent (params : Parameters) : ℝ := params.p / (2 - params.p)

def sourcePrimitiveExponent (params : Parameters) : ℝ := 2 / (2 - params.p)

theorem sourcePrimitiveExponent_eq_density_add_one {params : Parameters} (hp2 : params.p < 2) :
    sourcePrimitiveExponent params = sourceDensityExponent params + 1 := by
  unfold sourcePrimitiveExponent sourceDensityExponent
  field_simp [(sub_pos.mpr hp2).ne'] <;> ring

theorem sourceAmplitude_zero {params : Parameters} (hp : params.IsAdmissible) (hp2 : params.p < 2) :
    sourceAmplitude params 0 = 0 := by
  have h := branchInverse_left (boundary_strictMonoOn_le_two hp2.le hp.q_gt_p)
    (show (0 : ℝ) ≤ 0 from le_rfl)
  rw [boundary_zero_p_lt_two hp2 hp.q_gt_p] at h
  simpa only [sourceAmplitude, if_pos hp2] using h

theorem sourceAmplitude_tendsto_zero {params : Parameters} (hp : params.IsAdmissible) (hp2 : params.p < 2) :
    Tendsto (sourceAmplitude params) (𝓝[>] 0) (𝓝 0) := by
  have hc : ContinuousWithinAt (sourceAmplitude params) (Ici (0 : ℝ)) 0 := by
    simpa only [sourceLevel, if_pos hp2] using
      (sourceAmplitude_continuousOn hp) (sourceLevel params) self_mem_Ici
  have h : Tendsto (sourceAmplitude params) (𝓝[>] 0) (𝓝 (sourceAmplitude params 0)) :=
    hc.tendsto.mono_left (nhdsWithin_mono _ Ioi_subset_Ici_self)
  simpa only [sourceAmplitude_zero hp hp2] using h

private theorem amplitude_inputs {params : Parameters} (hp : params.IsAdmissible)
    (hp2 : params.p < 2) {t : ℝ} (ht : 0 < t) :
    0 < sourceAmplitude params t ∧
      t = (sourceAmplitude params t) ^ (2 - params.p) *
        (1 + (sourceAmplitude params t) ^ (params.q - 2)) := by
  have hs := sourceAmplitude_branch_properties hp (show sourceLevel params < t by
    simpa only [sourceLevel, if_pos hp2] using ht)
  refine ⟨hs.1, ?_⟩
  have hpow : (sourceAmplitude params t) ^ (2 - params.p) *
      (sourceAmplitude params t) ^ (params.q - 2) =
      (sourceAmplitude params t) ^ (params.q - params.p) := by
    rw [← Real.rpow_add hs.1]
    congr 1
    ring
  calc
    t = boundaryNonlinearity params.p params.q (sourceAmplitude params t) := hs.2.1.symm
    _ = _ := by rw [boundaryNonlinearity, ← hpow]; ring

theorem sourceReaction_scaled_eq {params : Parameters} (hp : params.IsAdmissible)
    (hp2 : params.p < 2) {t : ℝ} (ht : 0 < t) :
    sourceReaction params t / t ^ sourceDensityExponent params =
      1 / (1 + (sourceAmplitude params t) ^ (params.q - 2)) ^ sourceDensityExponent params := by
  have hs := amplitude_inputs hp hp2 ht
  have hbase : 0 < 1 + (sourceAmplitude params t) ^ (params.q - 2) := by
    exact add_pos_of_pos_of_nonneg (by norm_num) (Real.rpow_nonneg hs.1.le _)
  have he : (2 - params.p) * sourceDensityExponent params = params.p := by
    unfold sourceDensityExponent
    exact mul_div_cancel₀ _ (sub_pos.mpr hp2).ne'
  have hden : t ^ sourceDensityExponent params = (sourceAmplitude params t) ^ params.p *
      (1 + (sourceAmplitude params t) ^ (params.q - 2)) ^ sourceDensityExponent params := by
    calc
      _ = ((sourceAmplitude params t) ^ (2 - params.p) *
          (1 + (sourceAmplitude params t) ^ (params.q - 2))) ^ sourceDensityExponent params :=
        congrArg (fun z : ℝ => z ^ sourceDensityExponent params) hs.2
      _ = _ := by rw [Real.mul_rpow (Real.rpow_pos_of_pos hs.1 _).le hbase.le,
        ← Real.rpow_mul hs.1.le, he]
  rw [sourceReaction_eq_amplitude_power, hden]
  field_simp [(Real.rpow_pos_of_pos hs.1 params.p).ne',
    (Real.rpow_pos_of_pos hbase (sourceDensityExponent params)).ne'] <;> ring

theorem sourcePrimitive_scaled_eq {params : Parameters} (hp : params.IsAdmissible)
    (hp2 : params.p < 2) {t : ℝ} (ht : 0 < t) :
    sourcePrimitive params t / t ^ sourcePrimitiveExponent params =
      ((2 - params.p) / 2 + (params.q - params.p) / params.q *
        (sourceAmplitude params t) ^ (params.q - 2)) /
        (1 + (sourceAmplitude params t) ^ (params.q - 2)) ^ sourcePrimitiveExponent params := by
  have hs := amplitude_inputs hp hp2 ht
  have hbase : 0 < 1 + (sourceAmplitude params t) ^ (params.q - 2) := by
    exact add_pos_of_pos_of_nonneg (by norm_num) (Real.rpow_nonneg hs.1.le _)
  have he : (2 - params.p) * sourcePrimitiveExponent params = 2 := by
    unfold sourcePrimitiveExponent
    exact mul_div_cancel₀ _ (sub_pos.mpr hp2).ne'
  have hqpow : (sourceAmplitude params t) ^ params.q =
      (sourceAmplitude params t) ^ (2 : ℕ) * (sourceAmplitude params t) ^ (params.q - 2) := by
    rw [← Real.rpow_natCast (sourceAmplitude params t) 2, ← Real.rpow_add hs.1]
    congr 1
    ring
  have hden : t ^ sourcePrimitiveExponent params = (sourceAmplitude params t) ^ (2 : ℕ) *
      (1 + (sourceAmplitude params t) ^ (params.q - 2)) ^ sourcePrimitiveExponent params := by
    calc
      _ = ((sourceAmplitude params t) ^ (2 - params.p) *
          (1 + (sourceAmplitude params t) ^ (params.q - 2))) ^ sourcePrimitiveExponent params :=
        congrArg (fun z : ℝ => z ^ sourcePrimitiveExponent params) hs.2
      _ = _ := by rw [Real.mul_rpow (Real.rpow_pos_of_pos hs.1 _).le hbase.le,
        ← Real.rpow_mul hs.1.le, he, Real.rpow_ofNat]
  have hnum : sourcePrimitive params t = (sourceAmplitude params t) ^ (2 : ℕ) *
      ((2 - params.p) / 2 + (params.q - params.p) / params.q *
        (sourceAmplitude params t) ^ (params.q - 2)) := by
    rw [sourcePrimitive, amplitudePrimitive, hqpow]
    ring
  rw [hnum, hden]
  exact mul_div_mul_left _ _ (pow_ne_zero 2 hs.1.ne')

theorem sourceRatio_div_level_eq {params : Parameters} (hp : params.IsAdmissible)
    (hp2 : params.p < 2) {t : ℝ} (ht : 0 < t) :
    sourceRatio params t / t =
      ((2 - params.p) / 2 + (params.q - params.p) / params.q *
        (sourceAmplitude params t) ^ (params.q - 2)) /
        (1 + (sourceAmplitude params t) ^ (params.q - 2)) := by
  have hs := amplitude_inputs hp hp2 ht
  have hbase : 0 < 1 + (sourceAmplitude params t) ^ (params.q - 2) := by
    exact add_pos_of_pos_of_nonneg (by norm_num) (Real.rpow_nonneg hs.1.le _)
  have hpow : (sourceAmplitude params t) ^ params.p * (sourceAmplitude params t) ^ (2 - params.p) =
      (sourceAmplitude params t) ^ (2 : ℕ) := by
    rw [← Real.rpow_add hs.1]
    have he : params.p + (2 - params.p) = 2 := by ring
    rw [he, Real.rpow_ofNat]
  have hFt : sourceReaction params t * t = (sourceAmplitude params t) ^ (2 : ℕ) *
      (1 + (sourceAmplitude params t) ^ (params.q - 2)) := by
    calc
      _ = (sourceAmplitude params t) ^ params.p * t := by rw [sourceReaction_eq_amplitude_power]
      _ = (sourceAmplitude params t) ^ params.p * ((sourceAmplitude params t) ^ (2 - params.p) *
          (1 + (sourceAmplitude params t) ^ (params.q - 2))) :=
        congrArg (fun z : ℝ => (sourceAmplitude params t) ^ params.p * z) hs.2
      _ = _ := by rw [← mul_assoc, hpow]
  have hqpow : (sourceAmplitude params t) ^ params.q =
      (sourceAmplitude params t) ^ (2 : ℕ) * (sourceAmplitude params t) ^ (params.q - 2) := by
    rw [← Real.rpow_natCast (sourceAmplitude params t) 2, ← Real.rpow_add hs.1]
    congr 1
    ring
  have hnum : sourcePrimitive params t = (sourceAmplitude params t) ^ (2 : ℕ) *
      ((2 - params.p) / 2 + (params.q - params.p) / params.q *
        (sourceAmplitude params t) ^ (params.q - 2)) := by
    rw [sourcePrimitive, amplitudePrimitive, hqpow]
    ring
  rw [sourceRatio, div_div, hFt, hnum]
  exact mul_div_mul_left _ _ (pow_ne_zero 2 hs.1.ne')

private theorem amplitudePower_tendsto_zero {params : Parameters} (hp : params.IsAdmissible)
    (hp2 : params.p < 2) :
    Tendsto (fun t : ℝ => (sourceAmplitude params t) ^ (params.q - 2)) (𝓝[>] 0) (𝓝 0) :=
  (sourceAmplitude_tendsto_zero hp hp2).rpow_const_nhds_zero (sub_pos.mpr hp.q_gt_two)

theorem sourceReaction_scaled_tendsto_zero {params : Parameters} (hp : params.IsAdmissible)
    (hp2 : params.p < 2) :
    Tendsto (fun t : ℝ => sourceReaction params t / t ^ sourceDensityExponent params)
      (𝓝[>] 0) (𝓝 1) := by
  have hb : Tendsto (fun t : ℝ => 1 + (sourceAmplitude params t) ^ (params.q - 2))
      (𝓝[>] 0) (𝓝 1) := by
    simpa only [add_zero] using (amplitudePower_tendsto_zero hp hp2).const_add 1
  have h : Tendsto (fun t : ℝ => 1 /
      (1 + (sourceAmplitude params t) ^ (params.q - 2)) ^ sourceDensityExponent params)
      (𝓝[>] 0) (𝓝 1) := by
    simpa only [Real.one_rpow, inv_one, one_div] using
      (hb.rpow_const (Or.inl one_ne_zero)).inv₀ (by simp)
  apply h.congr'
  filter_upwards [self_mem_nhdsWithin] with t ht
  exact (sourceReaction_scaled_eq hp hp2 (mem_Ioi.mp ht)).symm

theorem sourcePrimitive_scaled_tendsto_zero {params : Parameters} (hp : params.IsAdmissible)
    (hp2 : params.p < 2) :
    Tendsto (fun t : ℝ => sourcePrimitive params t / t ^ sourcePrimitiveExponent params)
      (𝓝[>] 0) (𝓝 ((2 - params.p) / 2)) := by
  have hx := amplitudePower_tendsto_zero hp hp2
  have hn : Tendsto (fun t : ℝ => (2 - params.p) / 2 + (params.q - params.p) / params.q *
      (sourceAmplitude params t) ^ (params.q - 2)) (𝓝[>] 0) (𝓝 ((2 - params.p) / 2)) := by
    simpa only [mul_zero, add_zero] using (hx.const_mul ((params.q - params.p) / params.q)).const_add ((2 - params.p) / 2)
  have hb : Tendsto (fun t : ℝ => 1 + (sourceAmplitude params t) ^ (params.q - 2))
      (𝓝[>] 0) (𝓝 1) := by simpa only [add_zero] using hx.const_add 1
  have hd := hb.rpow_const (p := sourcePrimitiveExponent params) (Or.inl one_ne_zero)
  have h := hn.div hd (by simp)
  simp only [Real.one_rpow, div_one] at h
  apply h.congr'
  filter_upwards [self_mem_nhdsWithin] with t ht
  exact (sourcePrimitive_scaled_eq hp hp2 (mem_Ioi.mp ht)).symm

theorem sourceRatio_div_level_tendsto_zero {params : Parameters} (hp : params.IsAdmissible)
    (hp2 : params.p < 2) :
    Tendsto (fun t : ℝ => sourceRatio params t / t) (𝓝[>] 0) (𝓝 ((2 - params.p) / 2)) := by
  have hx := amplitudePower_tendsto_zero hp hp2
  have hn : Tendsto (fun t : ℝ => (2 - params.p) / 2 + (params.q - params.p) / params.q *
      (sourceAmplitude params t) ^ (params.q - 2)) (𝓝[>] 0) (𝓝 ((2 - params.p) / 2)) := by
    simpa only [mul_zero, add_zero] using (hx.const_mul ((params.q - params.p) / params.q)).const_add ((2 - params.p) / 2)
  have hd : Tendsto (fun t : ℝ => 1 + (sourceAmplitude params t) ^ (params.q - 2))
      (𝓝[>] 0) (𝓝 1) := by simpa only [add_zero] using hx.const_add 1
  have h := hn.div hd one_ne_zero
  simp only [div_one] at h
  apply h.congr'
  filter_upwards [self_mem_nhdsWithin] with t ht
  exact (sourceRatio_div_level_eq hp hp2 (mem_Ioi.mp ht)).symm

theorem sourceRatio_tendsto_zero {params : Parameters} (hp : params.IsAdmissible)
    (hp2 : params.p < 2) : Tendsto (sourceRatio params) (𝓝[>] 0) (𝓝 0) := by
  have ht : Tendsto (fun t : ℝ => t) (𝓝[>] 0) (𝓝 0) :=
    tendsto_id.mono_left nhdsWithin_le_nhds
  have h := (sourceRatio_div_level_tendsto_zero hp hp2).mul ht
  simp only [mul_zero] at h
  apply h.congr'
  filter_upwards [self_mem_nhdsWithin] with t ht0
  exact div_mul_cancel₀ _ (mem_Ioi.mp ht0).ne'

end TfcTf000.NewtonSourceAsymptotics
end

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

theorem ground_comparison_coefficient_pos {params : Parameters} {u : Profile params.N}
    (hu : IsGroundState params u) (hN : 3 ≤ params.N) (ha : params.alpha = 2)
    (w : TfcTf000.RadialBoundary.WeakRadialWitness u) (theta : UnitSphere params.N)
    {t : ℝ} (ht : sourceLevel params < t) (htA : t < potential params u 0) :
    0 < sourceReaction params t / (inverseSpeed params u theta t) ^ 2 := by
  have ht0 := ground_level_pos hu w theta ht
  exact div_pos (sourceReaction_pos hu.isAdmissible ht)
    (pow_pos (ground_inverseSpeed_pos hu hN ha w theta ht0 htA) 2)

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
end
