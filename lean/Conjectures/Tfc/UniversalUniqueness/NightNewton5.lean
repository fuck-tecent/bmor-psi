import Mathlib
import Conjectures.Tfc.UniversalUniqueness.NightNewton2
import Conjectures.Tfc.UniversalUniqueness.NightNewton3
import Conjectures.Tfc.UniversalUniqueness.NightNewton4
import Conjectures.Tfc.Tf000.OriginalSymmetry
import Conjectures.Tfc.Tf001.FinalRadialJump

-- TF002 Newton uniqueness, sharing the radial setup with TF006.
-- Adapted from goldbach-proofs at 2af586ccdbc3ec220e91ebb2d52a1f83cb6bbe0f under Apache-2.0.
noncomputable section

open Set Filter MeasureTheory
open scoped Topology

namespace TfcTf000.NewtonComparisonLastCritical

open TfcTf000.NewtonRepresentation TfcTf000.NewtonReaction TfcTf000.NewtonInverseRadius
open TfcTf000.NewtonInverseEquation TfcTf000.NewtonInverseEndpoint TfcTf000.NewtonInteriorIdentity
open TfcTf000.NewtonComparisonEquations TfcTf000.NewtonComparisonForcing TfcTf000.NewtonComparisonPropagation

private theorem last_zero_before_negative_endpoint {g : ℝ → ℝ} {a b c : ℝ}
    (hc : c ∈ Ioo a b) (hcont : ContinuousOn g (Ioo a b))
    (hneg : ∀ᶠ t in 𝓝[<] b, g t < 0) (hzero : g c = 0) :
    ∃ z ∈ Ioo a b, g z = 0 ∧ ∀ t ∈ Ioo z b, g t < 0 := by
  obtain ⟨l, hl, hln⟩ := (mem_nhdsLT_iff_exists_mem_Ico_Ioo_subset hc.2).mp hneg
  obtain ⟨s, hls, hsb⟩ := exists_between hl.2
  have hcs : c < s := hl.1.trans_lt hls
  have hgs : g s < 0 := hln ⟨hls, hsb⟩
  have hseg : ContinuousOn g (Icc c s) := hcont.mono
    (fun _ ht => ⟨hc.1.trans_le ht.1, ht.2.trans_lt hsb⟩)
  let Z : Set ℝ := Icc c s ∩ g ⁻¹' {0}
  have hZclosed : IsClosed Z := hseg.preimage_isClosed_of_isClosed isClosed_Icc isClosed_singleton
  have hZcompact : IsCompact Z := isCompact_Icc.of_isClosed_subset hZclosed inter_subset_left
  have hcZ : c ∈ Z := ⟨⟨le_rfl, hcs.le⟩, mem_singleton_iff.mpr hzero⟩
  obtain ⟨z, hz, hmax⟩ := hZcompact.exists_isMaxOn ⟨c, hcZ⟩ continuous_id.continuousOn
  have hzc : c ≤ z := hz.1.1
  have hzs : z ≤ s := hz.1.2
  have hgzero : g z = 0 := mem_singleton_iff.mp hz.2
  refine ⟨z, ⟨hc.1.trans_le hzc, hzs.trans_lt hsb⟩, hgzero, ?_⟩
  intro t ht
  by_cases hts : t ≤ s
  · by_contra hnt
    have hgt : 0 ≤ g t := le_of_not_gt hnt
    have htseg : ContinuousOn g (Icc t s) := hcont.mono
      (fun _ hu => ⟨(hc.1.trans_le hzc).trans_le (ht.1.le.trans hu.1), hu.2.trans_lt hsb⟩)
    obtain ⟨k, hk, hgk⟩ := intermediate_value_Icc' hts htseg ⟨hgs.le, hgt⟩
    have hkZ : k ∈ Z := ⟨⟨hzc.trans (ht.1.le.trans hk.1), hk.2⟩, mem_singleton_iff.mpr hgk⟩
    have hkz : k ≤ z := hmax hkZ
    exact (ht.1.trans_le hk.1).not_ge hkz
  · exact hln ⟨hls.trans (lt_of_not_ge hts), ht.2⟩

private theorem derivative_nonpos_of_negative_on_right {g : ℝ → ℝ} {c b k : ℝ}
    (hcb : c < b) (hd : HasDerivAt g k c) (hzero : g c = 0)
    (hneg : ∀ t ∈ Ioo c b, g t < 0) : k ≤ 0 := by
  have ht := (hasDerivAt_iff_tendsto_slope_left_right.mp hd).2
  apply le_of_tendsto ht
  filter_upwards [self_mem_nhdsWithin,
    (eventually_lt_nhds hcb).filter_mono nhdsWithin_le_nhds] with t htc htb
  have hct : c < t := mem_Ioi.mp htc
  rw [slope_def_field, hzero, sub_zero]
  exact (div_neg_of_neg_of_pos (hneg t ⟨hct, htb⟩) (sub_pos.mpr hct)).le

private theorem ground_radiusDifference_deriv_continuousOn {params : Parameters}
    {u1 u2 : Profile params.N} (hu1 : IsGroundState params u1) (hu2 : IsGroundState params u2)
    (hN : 3 ≤ params.N) (ha : params.alpha = 2)
    (w1 : TfcTf000.RadialBoundary.WeakRadialWitness u1) (w2 : TfcTf000.RadialBoundary.WeakRadialWitness u2)
    (theta1 theta2 : UnitSphere params.N) (hA : potential params u1 0 < potential params u2 0) :
    ContinuousOn (deriv (radiusDifference params u1 u2 theta1 theta2))
      (Ioo (sourceLevel params) (potential params u1 0)) := by
  intro t ht
  have hC : ContinuousAt (deriv (radiusDifference params u1 u2 theta1 theta2)) t := by
    apply ((ground_inverseRadius_hasDerivAt_deriv hu1 hN ha w1 theta1 ht.1 ht.2).continuousAt.sub
      (ground_inverseRadius_hasDerivAt_deriv hu2 hN ha w2 theta2 ht.1 (ht.2.trans hA)).continuousAt).congr_of_eventuallyEq
    filter_upwards [Ioo_mem_nhds ht.1 ht.2] with s hs
    exact ground_radiusDifference_deriv_eq_sub hu1 hu2 hN ha w1 w2 theta1 theta2 hs.1 hs.2 (hs.2.trans hA)
  exact hC.continuousWithinAt

theorem ground_radiusDifference_deriv_neg_all {params : Parameters}
    {u1 u2 : Profile params.N} (hu1 : IsGroundState params u1) (hu2 : IsGroundState params u2)
    (hN : 3 ≤ params.N) (ha : params.alpha = 2)
    (w1 : TfcTf000.RadialBoundary.WeakRadialWitness u1) (w2 : TfcTf000.RadialBoundary.WeakRadialWitness u2)
    (theta1 theta2 : UnitSphere params.N)
    (hA : potential params u1 0 < potential params u2 0)
    (hne : ¬ u1 =ᵐ[lebesgue params.N] u2) :
    ∀ t ∈ Ioo (sourceLevel params) (potential params u1 0),
      deriv (radiusDifference params u1 u2 theta1 theta2) t < 0 := by
  have hcont := ground_radiusDifference_deriv_continuousOn hu1 hu2 hN ha w1 w2 theta1 theta2 hA
  have hneg := ground_radiusDifference_deriv_eventually_neg_at_smaller_center hu1 hu2 hN ha w1 w2 theta1 theta2 hA
  intro t ht
  by_contra hn
  have htD : 0 ≤ deriv (radiusDifference params u1 u2 theta1 theta2) t := le_of_not_gt hn
  have hev : ∀ᶠ s in 𝓝[<] potential params u1 0,
      t < s ∧ s < potential params u1 0 ∧ deriv (radiusDifference params u1 u2 theta1 theta2) s < 0 := by
    filter_upwards [hneg, self_mem_nhdsWithin,
      (eventually_gt_nhds ht.2).filter_mono nhdsWithin_le_nhds] with s hs hsA hts
    exact ⟨hts, mem_Iio.mp hsA, hs⟩
  obtain ⟨s, hts, hsA, hsD⟩ := hev.exists
  have hseg : ContinuousOn (deriv (radiusDifference params u1 u2 theta1 theta2)) (Icc t s) :=
    hcont.mono (fun _ hk => ⟨ht.1.trans_le hk.1, hk.2.trans_lt hsA⟩)
  obtain ⟨c, hc, hcD⟩ := intermediate_value_Icc' hts.le hseg ⟨hsD.le, htD⟩
  have hcint : c ∈ Ioo (sourceLevel params) (potential params u1 0) :=
    ⟨ht.1.trans_le hc.1, hc.2.trans_lt hsA⟩
  obtain ⟨z, hz, hzD, hafter⟩ := last_zero_before_negative_endpoint hcint hcont hneg hcD
  have hnonpos : deriv (deriv (radiusDifference params u1 u2 theta1 theta2)) z ≤ 0 := by
    have hd := ground_radiusDifference_hasDerivAt_deriv_at_critical hu1 hu2 hN ha w1 w2 theta1 theta2
      hz.1 hz.2 (hz.2.trans hA) hzD
    exact derivative_nonpos_of_negative_on_right hz.2 hd.differentiableAt.hasDerivAt hzD hafter
  have hdpos : 0 < radiusDifference params u1 u2 theta1 theta2 z := by
    rcases lt_trichotomy (radiusDifference params u1 u2 theta1 theta2 z) 0 with hlt | heq | hgt
    · exact False.elim ((ground_radiusDifference_second_deriv_pos_at_negative_critical
        hu1 hu2 hN ha w1 w2 theta1 theta2 hz.1 hz.2 (hz.2.trans hA) hzD hlt).not_ge hnonpos)
    · have hr : inverseRadius params u1 theta1 z = inverseRadius params u2 theta2 z :=
        sub_eq_zero.mp heq
      have htrans := ground_inverseRadius_zero_transverse hu1 hu2 hN ha w1 w2 theta1 theta2
        hz.1 hz.2 (hz.2.trans hA) hne hr
      change deriv (radiusDifference params u1 u2 theta1 theta2) z ≠ 0 at htrans
      exact False.elim (htrans hzD)
    · exact hgt
  exact ground_no_positive_critical_with_deriv_neg_to_center hu1 hu2 hN ha w1 w2 theta1 theta2
    hA hz.1 hz.2 hzD hdpos hafter

theorem ground_compact_not_distinct_of_center_lt {params : Parameters}
    {u1 u2 : Profile params.N} (hu1 : IsGroundState params u1) (hu2 : IsGroundState params u2)
    (hN : 3 ≤ params.N) (ha : params.alpha = 2)
    (w1 : TfcTf000.RadialBoundary.WeakRadialWitness u1) (w2 : TfcTf000.RadialBoundary.WeakRadialWitness u2)
    (hp2 : 2 ≤ params.p) (theta1 theta2 : UnitSphere params.N)
    (hA : potential params u1 0 < potential params u2 0)
    (hne : ¬ u1 =ᵐ[lebesgue params.N] u2) : False :=
  ground_compact_not_deriv_neg_throughout hu1 hu2 hN ha w1 w2 hp2 theta1 theta2 hA
    (ground_radiusDifference_deriv_neg_all hu1 hu2 hN ha w1 w2 theta1 theta2 hA hne)

end TfcTf000.NewtonComparisonLastCritical
end

noncomputable section

open MeasureTheory

namespace TfcTf000.NewtonCompactUniqueness

open TfcTf000.NewtonRepresentation TfcTf000.NewtonCenterUniqueness TfcTf000.NewtonComparisonLastCritical

theorem ground_eq_ae_compact {params : Parameters} {u1 u2 : Profile params.N}
    (hu1 : IsGroundState params u1) (hu2 : IsGroundState params u2)
    (hN : 3 ≤ params.N) (ha : params.alpha = 2)
    (w1 : TfcTf000.RadialBoundary.WeakRadialWitness u1) (w2 : TfcTf000.RadialBoundary.WeakRadialWitness u2)
    (hp2 : 2 ≤ params.p) (theta1 theta2 : UnitSphere params.N) :
    u1 =ᵐ[lebesgue params.N] u2 := by
  rcases lt_trichotomy (potential params u1 0) (potential params u2 0) with hlt | heq | hgt
  · by_contra hne
    exact ground_compact_not_distinct_of_center_lt hu1 hu2 hN ha w1 w2 hp2 theta1 theta2 hlt hne
  · exact ground_eq_ae_of_center_eq hu1 hu2 hN ha w1 w2 theta1 theta2 heq
  · by_contra hne
    have hnes : ¬ u2 =ᵐ[lebesgue params.N] u1 := fun hs => hne hs.symm
    exact ground_compact_not_distinct_of_center_lt hu2 hu1 hN ha w2 w1 hp2 theta2 theta1 hgt hnes

end TfcTf000.NewtonCompactUniqueness
end

noncomputable section

open Set Filter MeasureTheory
open scoped Topology

namespace TfcTf000.NewtonSubcriticalTailInputs

open TfcTf000.BoundaryScalar TfcTf000.NewtonRadial TfcTf000.NewtonRepresentation TfcTf000.NewtonOriginal
open TfcTf000.NewtonDifferentiation TfcTf000.NewtonReaction TfcTf000.NewtonPrimitive
open TfcTf000.NewtonSourceAsymptotics TfcTf000.NewtonInverseRadius TfcTf000.NewtonTail

theorem sourceDensityExponent_subcritical_bounds {params : Parameters}
    (hp : params.IsAdmissible) (hN : 3 ≤ params.N) (ha : params.alpha = 2)
    (hp2 : params.p < 2) :
    1 < sourceDensityExponent params ∧
      (params.N : ℝ) + 2 < ((params.N : ℝ) - 2) * sourceDensityExponent params := by
  have ha0 : 0 < 2 - params.p := sub_pos.mpr hp2
  have hk : 1 < sourceDensityExponent params := by
    unfold sourceDensityExponent
    apply (lt_div_iff₀ ha0).mpr
    linarith [hp.p_gt_one]
  have hl := (div_lt_iff₀ hp.N_pos_real).mp hp.2.2.2.1
  rw [ha] at hl
  refine ⟨hk, ?_⟩
  unfold sourceDensityExponent
  rw [← mul_div_assoc]
  apply (lt_div_iff₀ ha0).mpr
  nlinarith

private theorem densityExponent_gt_one {params : Parameters} (hp : params.IsAdmissible)
    (hp2 : params.p < 2) : 1 < sourceDensityExponent params := by
  unfold sourceDensityExponent
  apply (lt_div_iff₀ (sub_pos.mpr hp2)).mpr
  linarith [hp.p_gt_one]

theorem sourceReaction_deriv_power_bounds {params : Parameters} (hp : params.IsAdmissible)
    (hp2 : params.p < 2) {t : ℝ} (ht : 0 < t) :
    0 < deriv (sourceReaction params) t ∧
      deriv (sourceReaction params) t ≤ sourceDensityExponent params * t ^ (sourceDensityExponent params - 1) := by
  have hsl : sourceLevel params < t := by simpa only [sourceLevel, if_pos hp2] using ht
  have hs := sourceAmplitude_branch_properties hp hsl
  have ha0 : 0 < 2 - params.p := sub_pos.mpr hp2
  have hx : 0 ≤ (sourceAmplitude params t) ^ (params.q - 2) := Real.rpow_nonneg hs.1.le _
  have hfac : 0 < (2 - params.p) + (params.q - params.p) * (sourceAmplitude params t) ^ (params.q - 2) := by
    exact add_pos_of_pos_of_nonneg ha0 (mul_nonneg (sub_pos.mpr hp.q_gt_p).le hx)
  have hpow : (sourceAmplitude params t) ^ (1 - params.p) *
      (sourceAmplitude params t) ^ (2 * params.p - 2) = (sourceAmplitude params t) ^ (params.p - 1) := by
    rw [← Real.rpow_add hs.1]
    congr 1
    ring
  have hd : deriv (sourceReaction params) t =
      params.p * (sourceAmplitude params t) ^ (2 * params.p - 2) /
        ((2 - params.p) + (params.q - params.p) * (sourceAmplitude params t) ^ (params.q - 2)) := by
    rw [(sourceReaction_hasDerivAt hp hsl).deriv,
      (hasDerivAt_boundaryNonlinearity hs.1).deriv,
      show -(params.p - 2) = 2 - params.p by ring]
    apply (div_eq_div_iff (mul_ne_zero (Real.rpow_pos_of_pos hs.1 _).ne' hfac.ne') hfac.ne').mpr
    rw [← hpow]
    ring
  have hDpos : 0 < deriv (sourceReaction params) t := by
    rw [hd]
    exact div_pos (mul_pos hp.p_pos (Real.rpow_pos_of_pos hs.1 _)) hfac
  refine ⟨hDpos, ?_⟩
  have hfacge : 2 - params.p ≤ (2 - params.p) + (params.q - params.p) * (sourceAmplitude params t) ^ (params.q - 2) :=
    le_add_of_nonneg_right (mul_nonneg (sub_pos.mpr hp.q_gt_p).le hx)
  have hnum : 0 ≤ params.p * (sourceAmplitude params t) ^ (2 * params.p - 2) :=
    mul_nonneg hp.p_pos.le (Real.rpow_nonneg hs.1.le _)
  have hu : (sourceAmplitude params t) ^ (2 - params.p) ≤ t := by
    calc
      _ ≤ (sourceAmplitude params t) ^ (2 - params.p) + (sourceAmplitude params t) ^ (params.q - params.p) :=
        le_add_of_nonneg_right (Real.rpow_nonneg hs.1.le _)
      _ = t := hs.2.1
  have he : (2 - params.p) * (sourceDensityExponent params - 1) = 2 * params.p - 2 := by
    unfold sourceDensityExponent
    field_simp [ha0.ne'] <;> ring
  have hpw : (sourceAmplitude params t) ^ (2 * params.p - 2) =
      ((sourceAmplitude params t) ^ (2 - params.p)) ^ (sourceDensityExponent params - 1) := by
    rw [← Real.rpow_mul hs.1.le, he]
  have hbound : (sourceAmplitude params t) ^ (2 * params.p - 2) ≤ t ^ (sourceDensityExponent params - 1) := by
    rw [hpw]
    exact Real.rpow_le_rpow (Real.rpow_nonneg hs.1.le _) hu (sub_pos.mpr (densityExponent_gt_one hp hp2)).le
  have hk : 0 ≤ sourceDensityExponent params := (zero_lt_one.trans (densityExponent_gt_one hp hp2)).le
  calc
    _ = params.p * (sourceAmplitude params t) ^ (2 * params.p - 2) /
        ((2 - params.p) + (params.q - params.p) * (sourceAmplitude params t) ^ (params.q - 2)) := hd
    _ ≤ params.p * (sourceAmplitude params t) ^ (2 * params.p - 2) / (2 - params.p) :=
      div_le_div_of_nonneg_left hnum ha0 hfacge
    _ = sourceDensityExponent params * (sourceAmplitude params t) ^ (2 * params.p - 2) := by
      unfold sourceDensityExponent
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hbound hk

theorem sourceReaction_norm_sub_le_power {params : Parameters} (hp : params.IsAdmissible)
    (hp2 : params.p < 2) {a b C : ℝ} (ha : 0 < a) (hb : 0 < b) (haC : a ≤ C) (hbC : b ≤ C) :
    ‖sourceReaction params a - sourceReaction params b‖ ≤
      (sourceDensityExponent params * C ^ (sourceDensityExponent params - 1)) * ‖a - b‖ := by
  apply Convex.norm_image_sub_le_of_norm_deriv_le (s := Ioc (0 : ℝ) C)
    (fun x hx => (sourceReaction_contDiffAt hp (by simpa only [sourceLevel, if_pos hp2] using hx.1)).differentiableAt (by simp))
    ?_ (convex_Ioc _ _) ⟨hb, hbC⟩ ⟨ha, haC⟩
  intro x hx
  have h := sourceReaction_deriv_power_bounds hp hp2 hx.1
  rw [Real.norm_of_nonneg h.1.le]
  exact h.2.trans (mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow hx.1.le hx.2 (sub_pos.mpr (densityExponent_gt_one hp hp2)).le)
    (zero_lt_one.trans (densityExponent_gt_one hp hp2)).le)

private theorem actual_potential_tendsto_zero_right {params : Parameters} {u : Profile params.N}
    (hu : IsGroundState params u) (w : TfcTf000.RadialBoundary.WeakRadialWitness u)
    (theta : UnitSphere params.N) :
    Tendsto (rayPotential params u theta) atTop (𝓝[>] 0) := by
  apply tendsto_nhdsWithin_iff.mpr
  exact ⟨ground_ray_tendsto_zero hu w theta,
    Eventually.of_forall (fun r => hu.isSolution.potential_pos hu.isAdmissible (r • theta.1))⟩

theorem ground_sourceReaction_scaled_tendsto {params : Parameters} {u : Profile params.N}
    (hu : IsGroundState params u) (hN : 3 ≤ params.N) (ha : params.alpha = 2)
    (w : TfcTf000.RadialBoundary.WeakRadialWitness u) (hp2 : params.p < 2) (theta : UnitSphere params.N) :
    Tendsto (fun r : ℝ => r ^ (((params.N : ℝ) - 2) * sourceDensityExponent params) *
      sourceReaction params (rayPotential params u theta r)) atTop
      (𝓝 ((tailCoefficient params u) ^ sourceDensityExponent params)) := by
  have hF := (sourceReaction_scaled_tendsto_zero hu.isAdmissible hp2).comp
    (actual_potential_tendsto_zero_right hu w theta)
  have hV : Tendsto (fun r : ℝ => (r ^ ((params.N : ℝ) - 2) * rayPotential params u theta r) ^ sourceDensityExponent params)
      atTop (𝓝 ((tailCoefficient params u) ^ sourceDensityExponent params)) :=
    (solution_potential_scaled_tendsto hu.isSolution hu.isAdmissible hN ha w theta).rpow_const
      (Or.inl (solution_tailCoefficient_pos hu.isSolution hu.isAdmissible hN).ne')
  have h := hF.mul hV
  simp only [one_mul] at h
  apply h.congr'
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with r hr
  have hv : 0 < rayPotential params u theta r := hu.isSolution.potential_pos hu.isAdmissible _
  dsimp only [Function.comp_def]
  rw [Real.mul_rpow (Real.rpow_nonneg hr.le _) hv.le, ← Real.rpow_mul hr.le]
  field_simp [(Real.rpow_pos_of_pos hv (sourceDensityExponent params)).ne'] <;> ring

private theorem ground_source_tail_inputs {params : Parameters} {u : Profile params.N}
    (hu : IsGroundState params u) (hN : 3 ≤ params.N) (ha : params.alpha = 2)
    (w : TfcTf000.RadialBoundary.WeakRadialWitness u) (hp2 : params.p < 2) (theta : UnitSphere params.N) :
    IntegrableOn (fun s : ℝ => s ^ ((params.N : ℝ) - 1) * sourceReaction params (rayPotential params u theta s)) (Ioi (0 : ℝ)) ∧
      IntegrableOn (fun s : ℝ => s * sourceReaction params (rayPotential params u theta s)) (Ioi (0 : ℝ)) ∧
      (∫ s in Ioi (0 : ℝ), s ^ ((params.N : ℝ) - 1) * sourceReaction params (rayPotential params u theta s)) =
        ((params.N : ℝ) - 2) * tailCoefficient params u := by
  have hmass := solution_radialMass_integrable hu.isSolution hu.isAdmissible hN w
  have htail := solution_radialTail_integrable hu.isSolution hu.isAdmissible hN w
  have heq : EqOn (fun s : ℝ => |w.radial s| ^ params.p)
      (fun s : ℝ => sourceReaction params (rayPotential params u theta s)) (Ioi (0 : ℝ)) := by
    intro s hs
    exact ground_density_eq_reaction hu w theta hs (Or.inl hp2)
  have heqm : EqOn (fun s : ℝ => s ^ ((params.N : ℝ) - 1) * (|w.radial s| ^ params.p))
      (fun s : ℝ => s ^ ((params.N : ℝ) - 1) * sourceReaction params (rayPotential params u theta s)) (Ioi (0 : ℝ)) :=
    fun s hs => congrArg (fun y : ℝ => s ^ ((params.N : ℝ) - 1) * y) (heq hs)
  have heqt : EqOn (fun s : ℝ => s * (|w.radial s| ^ params.p))
      (fun s : ℝ => s * sourceReaction params (rayPotential params u theta s)) (Ioi (0 : ℝ)) :=
    fun s hs => congrArg (fun y : ℝ => s * y) (heq hs)
  refine ⟨hmass.congr_fun heqm measurableSet_Ioi, htail.congr_fun heqt measurableSet_Ioi, ?_⟩
  rw [← setIntegral_congr_fun measurableSet_Ioi (fun s hs => heqm hs),
    solution_radial_totalMass_eq hu.isSolution hu.isAdmissible hN w, tailCoefficient]
  have hm : (params.N : ℝ) - 2 ≠ 0 := (sub_pos.mpr (by exact_mod_cast (by omega : 2 < params.N))).ne'
  have hw := (angularFactor_pos hN).ne'
  field_simp [hm, hw] <;> ring

theorem ground_subcritical_volterra {params : Parameters} {u : Profile params.N}
    (hu : IsGroundState params u) (hN : 3 ≤ params.N) (ha : params.alpha = 2)
    (w : TfcTf000.RadialBoundary.WeakRadialWitness u) (hp2 : params.p < 2)
    (theta : UnitSphere params.N) {r : ℝ} (hr : 0 < r) :
    IntegrableOn (fun s : ℝ =>
      (r ^ (2 - (params.N : ℝ)) * s ^ ((params.N : ℝ) - 1) - s) *
        sourceReaction params (rayPotential params u theta s)) (Ioi r) ∧
      rayPotential params u theta r = tailCoefficient params u * r ^ (2 - (params.N : ℝ)) -
        (∫ s in Ioi r, (r ^ (2 - (params.N : ℝ)) * s ^ ((params.N : ℝ) - 1) - s) *
          sourceReaction params (rayPotential params u theta s)) / ((params.N : ℝ) - 2) := by
  let rho : ℝ → ℝ := fun s => sourceReaction params (rayPotential params u theta s)
  have hi := ground_source_tail_inputs hu hN ha w hp2 theta
  have hsub : Ioi r ⊆ Ioi (0 : ℝ) := fun _ hs => hr.trans hs
  have hM0 : IntegrableOn (fun s : ℝ => s ^ ((params.N : ℝ) - 1) * rho s) (Ioi (0 : ℝ)) := hi.1
  have htotal : (∫ s in Ioi (0 : ℝ), s ^ ((params.N : ℝ) - 1) * rho s) =
      ((params.N : ℝ) - 2) * tailCoefficient params u := hi.2.2
  have hM : IntegrableOn (fun s : ℝ => s ^ ((params.N : ℝ) - 1) * rho s) (Ioi r) := hM0.mono_set hsub
  have hT : IntegrableOn (fun s : ℝ => s * rho s) (Ioi r) := hi.2.1.mono_set hsub
  have hK : IntegrableOn (fun s : ℝ => (r ^ (2 - (params.N : ℝ)) * s ^ ((params.N : ℝ) - 1) - s) * rho s) (Ioi r) :=
    IntegrableOn.congr_fun ((hM.const_mul (r ^ (2 - (params.N : ℝ)))).sub hT)
      (fun _ _ => by dsimp; ring) measurableSet_Ioi
  refine ⟨hK, ?_⟩
  have hraw : ∀ s > 0, |w.radial s| ^ params.p = rho s :=
    fun s hs => ground_density_eq_reaction hu w theta hs (Or.inl hp2)
  have hmass : radialMass params.N (fun s => |w.radial s| ^ params.p) r = radialMass params.N rho r := by
    apply intervalIntegral.integral_congr_Ioo_of_le hr.le
    intro s hs
    exact congrArg (fun y : ℝ => s ^ ((params.N : ℝ) - 1) * y) (hraw s hs.1)
  have htail : radialTail (fun s => |w.radial s| ^ params.p) r = radialTail rho r := by
    apply setIntegral_congr_fun measurableSet_Ioi
    intro s hs
    exact congrArg (fun y : ℝ => s * y) (hraw s (hr.trans hs))
  have hx : r • theta.1 ≠ 0 := norm_pos_iff.mp (by rw [norm_positive_smul_sphere theta hr]; exact hr)
  have hV : rayPotential params u theta r =
      (r ^ (2 - (params.N : ℝ)) * radialMass params.N rho r + radialTail rho r) / ((params.N : ℝ) - 2) := by
    change potential params u (r • theta.1) = _
    rw [solution_potential_eq_newton hu.isSolution hu.isAdmissible hN ha w hx,
      norm_positive_smul_sphere theta hr, radialPotential, hmass, htail]
  have hrest : (∫ s in Ioi r, s ^ ((params.N : ℝ) - 1) * rho s) =
      ((params.N : ℝ) - 2) * tailCoefficient params u - radialMass params.N rho r := by
    have h := setIntegral_sdiff measurableSet_Ioc hM0
      (show Ioc (0 : ℝ) r ⊆ Ioi (0 : ℝ) from fun _ hs => hs.1)
    rw [Ioi_sdiff_Ioc, max_eq_right hr.le, htotal] at h
    simpa only [radialMass, intervalIntegral.integral_of_le hr.le] using h
  have hkernel : (∫ s in Ioi r, (r ^ (2 - (params.N : ℝ)) * s ^ ((params.N : ℝ) - 1) - s) * rho s) =
      r ^ (2 - (params.N : ℝ)) * (((params.N : ℝ) - 2) * tailCoefficient params u - radialMass params.N rho r) - radialTail rho r := by
    calc
      _ = ∫ s in Ioi r, r ^ (2 - (params.N : ℝ)) * (s ^ ((params.N : ℝ) - 1) * rho s) - s * rho s := by
        apply setIntegral_congr_fun measurableSet_Ioi
        intro s hs
        ring
      _ = r ^ (2 - (params.N : ℝ)) * (∫ s in Ioi r, s ^ ((params.N : ℝ) - 1) * rho s) - radialTail rho r := by
        rw [integral_sub (hM.const_mul _) hT, integral_const_mul]
        rfl
      _ = _ := by rw [hrest]
  change rayPotential params u theta r = tailCoefficient params u * r ^ (2 - (params.N : ℝ)) -
    (∫ s in Ioi r, (r ^ (2 - (params.N : ℝ)) * s ^ ((params.N : ℝ) - 1) - s) * rho s) / ((params.N : ℝ) - 2)
  rw [hV, hkernel]
  have hm : (params.N : ℝ) - 2 ≠ 0 := (sub_pos.mpr (by exact_mod_cast (by omega : 2 < params.N))).ne'
  field_simp [hm] <;> ring

end TfcTf000.NewtonSubcriticalTailInputs
end

noncomputable section

open Set Filter MeasureTheory
open scoped Topology

namespace TfcTf000.NewtonTailUniqueness

open TfcTf000.NewtonRadial TfcTf000.NewtonRepresentation TfcTf000.NewtonDifferentiation
open TfcTf000.NewtonMonotonicity TfcTf000.NewtonReaction TfcTf000.NewtonPrimitive
open TfcTf000.NewtonInverseRadius TfcTf000.NewtonInverseEquation TfcTf000.NewtonInverseEndpoint
open TfcTf000.NewtonInteriorIdentity TfcTf000.NewtonSourceAsymptotics TfcTf000.NewtonTail
open TfcTf000.NewtonSubcriticalTailInputs

private theorem tail_kernel_nonneg {n r s : ℝ} (hn : 2 < n)
    (hr : 0 < r) (hrs : r ≤ s) :
    0 ≤ r ^ (2 - n) * s ^ (n - 1) - s := by
  have hs : 0 < s := hr.trans_le hrs
  have hpow := Real.rpow_le_rpow hr.le hrs (sub_pos.mpr hn).le
  have hpi : r ^ (2 - n) * r ^ (n - 2) = 1 := by
    rw [← Real.rpow_add hr, show 2 - n + (n - 2) = 0 by ring, Real.rpow_zero]
  have hrat : 1 ≤ r ^ (2 - n) * s ^ (n - 2) := by
    rw [← hpi]
    exact mul_le_mul_of_nonneg_left hpow (Real.rpow_nonneg hr.le _)
  have hsrow : s ^ (n - 1) = s ^ (n - 2) * s := by
    calc
      _ = s ^ ((n - 2) + 1) := by congr 1; ring
      _ = s ^ (n - 2) * s ^ (1 : ℝ) := Real.rpow_add hs _ _
      _ = _ := by rw [Real.rpow_one]
  rw [hsrow]
  nlinarith

private theorem tail_kernel_power {n a r : ℝ} (hn : 2 < n)
    (ha : n < a) (hr : 0 < r) :
    IntegrableOn (fun s : ℝ => (r ^ (2 - n) * s ^ (n - 1) - s) * s ^ (-a)) (Ioi r) ∧
      r ^ (n - 2) / (n - 2) *
        (∫ s in Ioi r, (r ^ (2 - n) * s ^ (n - 1) - s) * s ^ (-a)) =
          r ^ (n - a) / ((a - n) * (a - 2)) := by
  have hna : n - 1 - a < -1 := by linarith
  have h2a : 1 - a < -1 := by linarith
  have hI1 := integrableOn_Ioi_rpow_of_lt hna hr
  have hI2 := integrableOn_Ioi_rpow_of_lt h2a hr
  have heq : EqOn (fun s : ℝ => (r ^ (2 - n) * s ^ (n - 1) - s) * s ^ (-a))
      (fun s : ℝ => r ^ (2 - n) * s ^ (n - 1 - a) - s ^ (1 - a)) (Ioi r) := by
    intro s hs
    have hs0 := hr.trans (mem_Ioi.mp hs)
    calc
      _ = r ^ (2 - n) * (s ^ (n - 1) * s ^ (-a)) - s ^ (1 : ℝ) * s ^ (-a) := by
        rw [Real.rpow_one]
        ring
      _ = _ := by
        rw [← Real.rpow_add hs0, ← Real.rpow_add hs0,
          show n - 1 + -a = n - 1 - a by ring, show (1 : ℝ) + -a = 1 - a by ring]
  have hI : IntegrableOn (fun s : ℝ => (r ^ (2 - n) * s ^ (n - 1) - s) * s ^ (-a)) (Ioi r) :=
    IntegrableOn.congr_fun ((hI1.const_mul (r ^ (2 - n))).sub hI2) heq.symm measurableSet_Ioi
  refine ⟨hI, ?_⟩
  have hInt : (∫ s in Ioi r, (r ^ (2 - n) * s ^ (n - 1) - s) * s ^ (-a)) =
      r ^ (2 - n) * (-r ^ (n - a) / (n - a)) - (-r ^ (2 - a) / (2 - a)) := by
    rw [setIntegral_congr_fun measurableSet_Ioi (fun s hs => heq hs),
      integral_sub (hI1.const_mul _) hI2, integral_const_mul,
      integral_Ioi_rpow_of_lt hna hr, integral_Ioi_rpow_of_lt h2a hr,
      show n - 1 - a + 1 = n - a by ring, show (1 : ℝ) - a + 1 = 2 - a by ring]
  have hpi : r ^ (n - 2) * r ^ (2 - n) = 1 := by
    rw [← Real.rpow_add hr, show n - 2 + (2 - n) = 0 by ring, Real.rpow_zero]
  have hpa : r ^ (n - 2) * r ^ (2 - a) = r ^ (n - a) := by
    rw [← Real.rpow_add hr]
    congr 1
    ring
  rw [hInt]
  calc
    _ = (-(r ^ (n - 2) * r ^ (2 - n)) * r ^ (n - a) / (n - a) +
        (r ^ (n - 2) * r ^ (2 - a)) / (2 - a)) / (n - 2) := by ring
    _ = (-r ^ (n - a) / (n - a) + r ^ (n - a) / (2 - a)) / (n - 2) := by
      rw [hpi, hpa]
      ring
    _ = _ := by
      field_simp [(sub_pos.mpr hn).ne', (sub_pos.mpr ha).ne',
        (sub_neg.mpr ha).ne, (sub_neg.mpr (hn.trans ha)).ne,
        (sub_pos.mpr (hn.trans ha)).ne'] <;> ring

private theorem ground_pair_tail_bound {params : Parameters} {u1 u2 : Profile params.N}
    (hu1 : IsGroundState params u1) (hu2 : IsGroundState params u2)
    (hN : 3 ≤ params.N) (ha : params.alpha = 2)
    (w1 : TfcTf000.RadialBoundary.WeakRadialWitness u1) (w2 : TfcTf000.RadialBoundary.WeakRadialWitness u2)
    (theta1 theta2 : UnitSphere params.N) :
    ∃ C0 R0 : ℝ, 0 < C0 ∧ 0 < R0 ∧ ∀ r ≥ R0,
      0 < rayPotential params u1 theta1 r ∧ 0 < rayPotential params u2 theta2 r ∧
      rayPotential params u1 theta1 r ≤ C0 * r ^ (2 - (params.N : ℝ)) ∧
      rayPotential params u2 theta2 r ≤ C0 * r ^ (2 - (params.N : ℝ)) := by
  let C0 : ℝ := max (tailCoefficient params u1) (tailCoefficient params u2) + 1
  have hC0 : 0 < C0 := by
    dsimp only [C0]
    linarith [solution_tailCoefficient_pos hu1.isSolution hu1.isAdmissible hN,
      le_max_left (tailCoefficient params u1) (tailCoefficient params u2)]
  have hC1 : tailCoefficient params u1 < C0 := by
    dsimp only [C0]
    linarith [le_max_left (tailCoefficient params u1) (tailCoefficient params u2)]
  have hC2 : tailCoefficient params u2 < C0 := by
    dsimp only [C0]
    linarith [le_max_right (tailCoefficient params u1) (tailCoefficient params u2)]
  have he1 := (solution_potential_scaled_tendsto hu1.isSolution hu1.isAdmissible hN ha w1 theta1).eventually
    (eventually_lt_nhds hC1)
  have he2 := (solution_potential_scaled_tendsto hu2.isSolution hu2.isAdmissible hN ha w2 theta2).eventually
    (eventually_lt_nhds hC2)
  have he : ∀ᶠ r : ℝ in atTop, 0 < r ∧
      r ^ ((params.N : ℝ) - 2) * rayPotential params u1 theta1 r < C0 ∧
      r ^ ((params.N : ℝ) - 2) * rayPotential params u2 theta2 r < C0 := by
    filter_upwards [eventually_gt_atTop (0 : ℝ), he1, he2] with r hr h1 h2
    exact ⟨hr, h1, h2⟩
  obtain ⟨R0, hR0⟩ := eventually_atTop.mp he
  refine ⟨C0, R0, hC0, (hR0 R0 le_rfl).1, ?_⟩
  intro r hr
  have h := hR0 r hr
  have hpi : r ^ (2 - (params.N : ℝ)) * r ^ ((params.N : ℝ) - 2) = 1 := by
    rw [← Real.rpow_add h.1, show 2 - (params.N : ℝ) + ((params.N : ℝ) - 2) = 0 by ring,
      Real.rpow_zero]
  have hB1 := mul_le_mul_of_nonneg_left h.2.1.le (Real.rpow_nonneg h.1.le (2 - (params.N : ℝ)))
  have hB2 := mul_le_mul_of_nonneg_left h.2.2.le (Real.rpow_nonneg h.1.le (2 - (params.N : ℝ)))
  rw [← mul_assoc, hpi, one_mul] at hB1 hB2
  exact ⟨hu1.isSolution.potential_pos hu1.isAdmissible _, hu2.isSolution.potential_pos hu2.isAdmissible _,
    by simpa only [mul_comm] using hB1, by simpa only [mul_comm] using hB2⟩

theorem ground_ray_eqOn_tail_of_tailCoefficient_eq {params : Parameters}
    {u1 u2 : Profile params.N} (hu1 : IsGroundState params u1) (hu2 : IsGroundState params u2)
    (hN : 3 ≤ params.N) (ha : params.alpha = 2)
    (w1 : TfcTf000.RadialBoundary.WeakRadialWitness u1) (w2 : TfcTf000.RadialBoundary.WeakRadialWitness u2)
    (hp2 : params.p < 2) (theta1 theta2 : UnitSphere params.N)
    (hell : tailCoefficient params u1 = tailCoefficient params u2) :
    ∃ R : ℝ, 0 < R ∧ EqOn (rayPotential params u1 theta1) (rayPotential params u2 theta2) (Ici R) := by
  let n : ℝ := params.N
  let k : ℝ := sourceDensityExponent params
  let a : ℝ := (n - 2) * k
  have hn : 2 < n := by dsimp only [n]; exact_mod_cast (by omega : 2 < params.N)
  have hk : 1 < k := (sourceDensityExponent_subcritical_bounds hu1.isAdmissible hN ha hp2).1
  have hna : n < a := by
    have h := (sourceDensityExponent_subcritical_bounds hu1.isAdmissible hN ha hp2).2
    change n + 2 < a at h
    linarith
  have hden : 0 < (a - n) * (a - 2) := mul_pos (sub_pos.mpr hna) (sub_pos.mpr (hn.trans hna))
  obtain ⟨C0, R0, hC0, hR0, hB⟩ := ground_pair_tail_bound hu1 hu2 hN ha w1 w2 theta1 theta2
  let L : ℝ := k * C0 ^ (k - 1)
  have hL : 0 < L := mul_pos (zero_lt_one.trans hk) (Real.rpow_pos_of_pos hC0 _)
  have ht : Tendsto (fun r : ℝ => L * r ^ (n - a) / ((a - n) * (a - 2))) atTop (𝓝 0) := by
    have h := (tendsto_rpow_neg_atTop (sub_pos.mpr hna)).const_mul L |>.div_const ((a - n) * (a - 2))
    simpa only [neg_sub, mul_zero, zero_div] using h
  have he : ∀ᶠ r : ℝ in atTop, R0 ≤ r ∧ L * r ^ (n - a) / ((a - n) * (a - 2)) < 1 := by
    filter_upwards [eventually_ge_atTop R0, ht.eventually (eventually_lt_nhds zero_lt_one)] with r hR hcon
    exact ⟨hR, hcon⟩
  obtain ⟨R, hRR, hcon⟩ := he.exists
  have hR : 0 < R := hR0.trans_le hRR
  let S : Set ℝ := (fun r : ℝ => r ^ (n - 2) * ‖rayPotential params u1 theta1 r - rayPotential params u2 theta2 r‖) '' Ici R
  have hS : S.Nonempty := ⟨_, ⟨R, mem_Ici.mpr le_rfl, rfl⟩⟩
  have hSb : BddAbove S := by
    refine ⟨2 * C0, ?_⟩
    rintro b ⟨r, hr, rfl⟩
    have hr0 := hR.trans_le hr
    have hBr := hB r (hRR.trans hr)
    have hpi : r ^ (n - 2) * r ^ (2 - n) = 1 := by
      rw [← Real.rpow_add hr0, show n - 2 + (2 - n) = 0 by ring, Real.rpow_zero]
    have hsum := norm_sub_le (rayPotential params u1 theta1 r) (rayPotential params u2 theta2 r)
    rw [Real.norm_of_nonneg hBr.1.le, Real.norm_of_nonneg hBr.2.1.le] at hsum
    calc
      _ ≤ r ^ (n - 2) * (rayPotential params u1 theta1 r + rayPotential params u2 theta2 r) :=
        mul_le_mul_of_nonneg_left hsum (Real.rpow_nonneg hr0.le _)
      _ ≤ r ^ (n - 2) * (C0 * r ^ (2 - n) + C0 * r ^ (2 - n)) :=
        mul_le_mul_of_nonneg_left (add_le_add hBr.2.2.1 hBr.2.2.2) (Real.rpow_nonneg hr0.le _)
      _ = 2 * C0 := by
        calc
          _ = 2 * C0 * (r ^ (n - 2) * r ^ (2 - n)) := by ring
          _ = _ := by rw [hpi]; ring
  let M : ℝ := sSup S
  have hMb : ∀ r ≥ R, r ^ (n - 2) * ‖rayPotential params u1 theta1 r - rayPotential params u2 theta2 r‖ ≤ M :=
    fun r hr => le_csSup hSb ⟨r, hr, rfl⟩
  have hM : 0 ≤ M := (mul_nonneg (Real.rpow_nonneg hR.le _) (norm_nonneg _)).trans (hMb R le_rfl)
  have hF : ∀ s ≥ R,
      ‖sourceReaction params (rayPotential params u1 theta1 s) - sourceReaction params (rayPotential params u2 theta2 s)‖ ≤
        L * M * s ^ (-a) := by
    intro s hs
    have hs0 := hR.trans_le hs
    have hBs := hB s (hRR.trans hs)
    have hpi : s ^ (2 - n) * s ^ (n - 2) = 1 := by
      rw [← Real.rpow_add hs0, show 2 - n + (n - 2) = 0 by ring, Real.rpow_zero]
    have hD := mul_le_mul_of_nonneg_left (hMb s hs) (Real.rpow_nonneg hs0.le (2 - n))
    rw [← mul_assoc, hpi, one_mul] at hD
    have hD' : ‖rayPotential params u1 theta1 s - rayPotential params u2 theta2 s‖ ≤ M * s ^ (2 - n) := by
      simpa only [mul_comm] using hD
    have hpow : (s ^ (2 - n)) ^ (k - 1) * s ^ (2 - n) = s ^ (-a) := by
      rw [← Real.rpow_mul hs0.le, ← Real.rpow_add hs0]
      congr 1
      dsimp only [a]
      ring
    have hLF := sourceReaction_norm_sub_le_power hu1.isAdmissible hp2 hBs.1 hBs.2.1 hBs.2.2.1 hBs.2.2.2
    calc
      _ ≤ (k * (C0 * s ^ (2 - n)) ^ (k - 1)) * ‖rayPotential params u1 theta1 s - rayPotential params u2 theta2 s‖ := hLF
      _ ≤ (k * (C0 * s ^ (2 - n)) ^ (k - 1)) * (M * s ^ (2 - n)) :=
        mul_le_mul_of_nonneg_left hD' (mul_nonneg (zero_lt_one.trans hk).le
          (Real.rpow_nonneg (mul_nonneg hC0.le (Real.rpow_nonneg hs0.le _)) _))
      _ = L * M * s ^ (-a) := by
        rw [Real.mul_rpow hC0.le (Real.rpow_nonneg hs0.le _)]
        dsimp only [L]
        calc
          _ = k * C0 ^ (k - 1) * M * ((s ^ (2 - n)) ^ (k - 1) * s ^ (2 - n)) := by ring
          _ = _ := by rw [hpow]
  have hcontract : ∀ r ≥ R,
      r ^ (n - 2) * ‖rayPotential params u1 theta1 r - rayPotential params u2 theta2 r‖ ≤
        (L * R ^ (n - a) / ((a - n) * (a - 2))) * M := by
    intro r hr
    have hr0 := hR.trans_le hr
    have hi1 := ground_subcritical_volterra hu1 hN ha w1 hp2 theta1 hr0
    have hi2 := ground_subcritical_volterra hu2 hN ha w2 hp2 theta2 hr0
    have hpower := tail_kernel_power hn hna hr0
    have hdiff : (∫ s in Ioi r, (r ^ (2 - n) * s ^ (n - 1) - s) *
        (sourceReaction params (rayPotential params u1 theta1 s) - sourceReaction params (rayPotential params u2 theta2 s))) =
        (∫ s in Ioi r, (r ^ (2 - n) * s ^ (n - 1) - s) * sourceReaction params (rayPotential params u1 theta1 s)) -
          (∫ s in Ioi r, (r ^ (2 - n) * s ^ (n - 1) - s) * sourceReaction params (rayPotential params u2 theta2 s)) := by
      simp only [mul_sub]
      exact integral_sub hi1.1 hi2.1
    have hV : rayPotential params u1 theta1 r - rayPotential params u2 theta2 r =
        -(∫ s in Ioi r, (r ^ (2 - n) * s ^ (n - 1) - s) *
          (sourceReaction params (rayPotential params u1 theta1 s) - sourceReaction params (rayPotential params u2 theta2 s))) / (n - 2) := by
      rw [hi1.2, hi2.2, hell, hdiff]
      ring
    have hmajor : IntegrableOn (fun s : ℝ => L * M * ((r ^ (2 - n) * s ^ (n - 1) - s) * s ^ (-a))) (Ioi r) :=
      hpower.1.const_mul (L * M)
    have hJ : ‖(∫ s in Ioi r, (r ^ (2 - n) * s ^ (n - 1) - s) *
          (sourceReaction params (rayPotential params u1 theta1 s) - sourceReaction params (rayPotential params u2 theta2 s)))‖ ≤
        ∫ s in Ioi r, L * M * ((r ^ (2 - n) * s ^ (n - 1) - s) * s ^ (-a)) := by
      apply norm_integral_le_of_norm_le hmajor
      apply (ae_restrict_iff' measurableSet_Ioi).mpr
      apply Eventually.of_forall
      intro s hs
      have hsr := mem_Ioi.mp hs
      have hker := tail_kernel_nonneg hn hr0 hsr.le
      calc
        _ = (r ^ (2 - n) * s ^ (n - 1) - s) *
          ‖sourceReaction params (rayPotential params u1 theta1 s) - sourceReaction params (rayPotential params u2 theta2 s)‖ := by
          rw [norm_mul, Real.norm_of_nonneg hker]
        _ ≤ (r ^ (2 - n) * s ^ (n - 1) - s) * (L * M * s ^ (-a)) :=
          mul_le_mul_of_nonneg_left (hF s (hr.trans hsr.le)) hker
        _ = _ := by ring
    have hpowR : r ^ (n - a) ≤ R ^ (n - a) :=
      Real.rpow_le_rpow_of_nonpos hR hr (sub_neg.mpr hna).le
    calc
      _ = (r ^ (n - 2) / (n - 2)) * ‖(∫ s in Ioi r, (r ^ (2 - n) * s ^ (n - 1) - s) *
          (sourceReaction params (rayPotential params u1 theta1 s) - sourceReaction params (rayPotential params u2 theta2 s)))‖ := by
        rw [hV, norm_div, norm_neg, Real.norm_of_nonneg (sub_pos.mpr hn).le]
        ring
      _ ≤ (r ^ (n - 2) / (n - 2)) *
          (∫ s in Ioi r, L * M * ((r ^ (2 - n) * s ^ (n - 1) - s) * s ^ (-a))) :=
        mul_le_mul_of_nonneg_left hJ (div_nonneg (Real.rpow_nonneg hr0.le _) (sub_pos.mpr hn).le)
      _ = L * M * ((r ^ (n - 2) / (n - 2)) *
          (∫ s in Ioi r, (r ^ (2 - n) * s ^ (n - 1) - s) * s ^ (-a))) := by
        rw [integral_const_mul]
        ring
      _ = L * M * (r ^ (n - a) / ((a - n) * (a - 2))) := by rw [hpower.2]
      _ ≤ L * M * (R ^ (n - a) / ((a - n) * (a - 2))) :=
        mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hpowR hden.le) (mul_nonneg hL.le hM)
      _ = _ := by ring
  have hMc : M ≤ (L * R ^ (n - a) / ((a - n) * (a - 2))) * M := by
    apply csSup_le hS
    rintro b ⟨r, hr, rfl⟩
    exact hcontract r hr
  have hMz : M = 0 := by nlinarith
  refine ⟨R, hR, ?_⟩
  intro r hr
  have hw := Real.rpow_pos_of_pos (hR.trans_le hr) (n - 2)
  have hnorm : ‖rayPotential params u1 theta1 r - rayPotential params u2 theta2 r‖ = 0 := by
    have h := hMb r hr
    rw [hMz] at h
    nlinarith [norm_nonneg (rayPotential params u1 theta1 r - rayPotential params u2 theta2 r)]
  exact sub_eq_zero.mp (norm_eq_zero.mp hnorm)

theorem ground_eq_ae_subcritical_of_tailCoefficient_eq {params : Parameters}
    {u1 u2 : Profile params.N} (hu1 : IsGroundState params u1) (hu2 : IsGroundState params u2)
    (hN : 3 ≤ params.N) (ha : params.alpha = 2)
    (w1 : TfcTf000.RadialBoundary.WeakRadialWitness u1) (w2 : TfcTf000.RadialBoundary.WeakRadialWitness u2)
    (hp2 : params.p < 2) (theta1 theta2 : UnitSphere params.N)
    (hell : tailCoefficient params u1 = tailCoefficient params u2) :
    u1 =ᵐ[lebesgue params.N] u2 := by
  obtain ⟨R, hR, hsame⟩ := ground_ray_eqOn_tail_of_tailCoefficient_eq hu1 hu2 hN ha w1 w2 hp2 theta1 theta2 hell
  let r : ℝ := R + 1
  have hr : 0 < r := by dsimp only [r]; linarith
  have hrR : R < r := by dsimp only [r]; linarith
  have hval : rayPotential params u1 theta1 r = rayPotential params u2 theta2 r := hsame hrR.le
  have hevent : rayPotential params u1 theta1 =ᶠ[𝓝 r] rayPotential params u2 theta2 := by
    filter_upwards [Ioi_mem_nhds hrR] with s hs
    exact hsame (mem_Ioi.mp hs).le
  have hd : deriv (rayPotential params u1 theta1) r = deriv (rayPotential params u2 theta2) r := hevent.deriv_eq
  have ht0 : 0 < rayPotential params u1 theta1 r := hu1.isSolution.potential_pos hu1.isAdmissible _
  have ht : sourceLevel params < rayPotential params u1 theta1 r := by
    simpa only [sourceLevel, if_pos hp2] using ht0
  have ht1 : rayPotential params u1 theta1 r < potential params u1 0 := ground_potential_center_gt hu1 hN ha w1 theta1 hr
  have ht2 : rayPotential params u1 theta1 r < potential params u2 0 := by
    rw [hval]
    exact ground_potential_center_gt hu2 hN ha w2 theta2 hr
  have hleft1 := ground_inverseRadius_left hu1 hN ha w1 theta1 hr.le
  have hleft2 : inverseRadius params u2 theta2 (rayPotential params u1 theta1 r) = r := by
    rw [hval]
    exact ground_inverseRadius_left hu2 hN ha w2 theta2 hr.le
  have hspeed : inverseSpeed params u1 theta1 (rayPotential params u1 theta1 r) =
      inverseSpeed params u2 theta2 (rayPotential params u1 theta1 r) := by
    change -deriv (rayPotential params u1 theta1) (inverseRadius params u1 theta1 (rayPotential params u1 theta1 r)) =
      -deriv (rayPotential params u2 theta2) (inverseRadius params u2 theta2 (rayPotential params u1 theta1 r))
    rw [hleft1, hleft2, hd]
  have hstate : inverseState params u1 theta1 (rayPotential params u1 theta1 r) =
      inverseState params u2 theta2 (rayPotential params u1 theta1 r) := by
    apply Prod.ext
    · change inverseRadius params u1 theta1 (rayPotential params u1 theta1 r) =
        inverseRadius params u2 theta2 (rayPotential params u1 theta1 r)
      rw [hleft1, hleft2]
    · change deriv (inverseRadius params u1 theta1) (rayPotential params u1 theta1 r) =
        deriv (inverseRadius params u2 theta2) (rayPotential params u1 theta1 r)
      rw [(ground_inverseRadius_hasDerivAt hu1 hN ha w1 theta1 ht0 ht1).deriv,
        (ground_inverseRadius_hasDerivAt hu2 hN ha w2 theta2 ht0 ht2).deriv, hspeed]
  exact ground_eq_ae_of_interior_data hu1 hu2 hN ha w1 w2 theta1 theta2 ht ht1 ht2 hstate

end TfcTf000.NewtonTailUniqueness
end

noncomputable section

open Set Filter MeasureTheory
open scoped Topology

namespace TfcTf000.NewtonSecondTail

open TfcTf000.NewtonRadial TfcTf000.NewtonRepresentation TfcTf000.NewtonOriginal
open TfcTf000.NewtonDifferentiation TfcTf000.NewtonReaction TfcTf000.NewtonPrimitive
open TfcTf000.NewtonSourceAsymptotics TfcTf000.NewtonInverseRadius TfcTf000.NewtonTail
open TfcTf000.NewtonSubcriticalTailInputs

private theorem power_tail_scaled_tendsto {f : ℝ → ℝ} {a b L : ℝ}
    (hab : b + 1 < a)
    (hi : IntegrableOn (fun s : ℝ => s ^ b * f s) (Ioi (0 : ℝ)))
    (hf : Tendsto (fun s : ℝ => s ^ a * f s) atTop (𝓝 L)) :
    Tendsto (fun r : ℝ => r ^ (a - b - 1) * (∫ s in Ioi r, s ^ b * f s))
      atTop (𝓝 (L / (a - b - 1))) := by
  let d : ℝ := a - b - 1
  have hd : 0 < d := by dsimp only [d]; linarith
  have hex : b - a < -1 := by linarith
  apply Metric.tendsto_nhds.2
  intro eps heps
  let delta : ℝ := eps / 2 * d
  have hdelta : 0 < delta := mul_pos (half_pos heps) hd
  obtain ⟨R0, hR0⟩ := eventually_atTop.mp ((Metric.tendsto_nhds.1 hf) delta hdelta)
  filter_upwards [eventually_ge_atTop R0, eventually_gt_atTop (0 : ℝ)] with r hr hr0
  have hIp := integrableOn_Ioi_rpow_of_lt hex hr0
  have hIf : IntegrableOn (fun s : ℝ => s ^ b * f s) (Ioi r) :=
    hi.mono_set (fun s hs => hr0.trans hs)
  have hpow : (∫ s : ℝ in Ioi r, s ^ (b - a)) = r ^ (-d) / d := by
    rw [integral_Ioi_rpow_of_lt hex hr0,
      show b - a + 1 = -d by dsimp only [d]; ring]
    ring
  have hpi : r ^ d * r ^ (-d) = 1 := by
    rw [← Real.rpow_add hr0, add_neg_cancel, Real.rpow_zero]
  have hrow : ∀ s ∈ Ioi r,
      s ^ b * f s - L * s ^ (b - a) = s ^ (b - a) * (s ^ a * f s - L) := by
    intro s hs
    have hs0 := hr0.trans (mem_Ioi.mp hs)
    have hp : s ^ (b - a) * s ^ a = s ^ b := by
      rw [← Real.rpow_add hs0, sub_add_cancel]
    rw [mul_sub, ← mul_assoc, hp]
    ring
  have hJ : (∫ s in Ioi r, s ^ b * f s - L * s ^ (b - a)) =
      (∫ s in Ioi r, s ^ b * f s) - L * (r ^ (-d) / d) := by
    rw [integral_sub hIf (hIp.const_mul _), integral_const_mul, hpow]
  have hnorm : ‖(∫ s in Ioi r, s ^ b * f s - L * s ^ (b - a))‖ ≤ delta * (r ^ (-d) / d) := by
    have hmajor : IntegrableOn (fun s : ℝ => delta * s ^ (b - a)) (Ioi r) := hIp.const_mul delta
    have hbound : ∀ᵐ s : ℝ ∂volume.restrict (Ioi r),
        ‖s ^ b * f s - L * s ^ (b - a)‖ ≤ delta * s ^ (b - a) := by
      apply (ae_restrict_iff' measurableSet_Ioi).mpr
      apply Eventually.of_forall
      intro s hs
      have hs0 := hr0.trans (mem_Ioi.mp hs)
      have he : ‖s ^ a * f s - L‖ < delta := by
        simpa only [dist_eq_norm] using hR0 s (hr.trans (mem_Ioi.mp hs).le)
      rw [hrow s hs, norm_mul, Real.norm_of_nonneg (Real.rpow_nonneg hs0.le _)]
      calc
        _ ≤ s ^ (b - a) * delta := mul_le_mul_of_nonneg_left he.le (Real.rpow_nonneg hs0.le _)
        _ = _ := by ring
    have h := norm_integral_le_of_norm_le hmajor hbound
    rwa [integral_const_mul, hpow] at h
  have hscaled : r ^ d * (∫ s in Ioi r, s ^ b * f s) - L / d =
      r ^ d * (∫ s in Ioi r, s ^ b * f s - L * s ^ (b - a)) := by
    rw [hJ]
    calc
      _ = r ^ d * (∫ s in Ioi r, s ^ b * f s) - L * (r ^ d * r ^ (-d)) / d := by rw [hpi]; ring
      _ = _ := by ring
  have hfinal : ‖r ^ d * (∫ s in Ioi r, s ^ b * f s) - L / d‖ ≤ eps / 2 := by
    rw [hscaled, norm_mul, Real.norm_of_nonneg (Real.rpow_nonneg hr0.le _)]
    calc
      _ ≤ r ^ d * (delta * (r ^ (-d) / d)) :=
        mul_le_mul_of_nonneg_left hnorm (Real.rpow_nonneg hr0.le _)
      _ = delta / d := by
        calc
          _ = delta * (r ^ d * r ^ (-d)) / d := by ring
          _ = _ := by rw [hpi]; ring
      _ = eps / 2 := by dsimp only [delta]; field_simp [hd.ne']
  change dist (r ^ d * (∫ s in Ioi r, s ^ b * f s)) (L / d) < eps
  rw [dist_eq_norm]
  exact hfinal.trans_lt (by linarith)

private theorem ground_reaction_weighted_integrable {params : Parameters} {u : Profile params.N}
    (hu : IsGroundState params u) (hN : 3 ≤ params.N)
    (w : TfcTf000.RadialBoundary.WeakRadialWitness u) (hp2 : params.p < 2) (theta : UnitSphere params.N) :
    IntegrableOn (fun s : ℝ => s ^ ((params.N : ℝ) - 1) * sourceReaction params (rayPotential params u theta s)) (Ioi (0 : ℝ)) ∧
      IntegrableOn (fun s : ℝ => s * sourceReaction params (rayPotential params u theta s)) (Ioi (0 : ℝ)) := by
  have hm := solution_radialMass_integrable hu.isSolution hu.isAdmissible hN w
  have ht := solution_radialTail_integrable hu.isSolution hu.isAdmissible hN w
  refine ⟨hm.congr_fun ?_ measurableSet_Ioi, ht.congr_fun ?_ measurableSet_Ioi⟩
  · intro s hs
    exact congrArg (fun y : ℝ => s ^ ((params.N : ℝ) - 1) * y)
      (ground_density_eq_reaction hu w theta hs (Or.inl hp2))
  · intro s hs
    exact congrArg (fun y : ℝ => s * y)
      (ground_density_eq_reaction hu w theta hs (Or.inl hp2))

theorem ground_remaining_mass_scaled_tendsto {params : Parameters} {u : Profile params.N}
    (hu : IsGroundState params u) (hN : 3 ≤ params.N) (ha : params.alpha = 2)
    (w : TfcTf000.RadialBoundary.WeakRadialWitness u) (hp2 : params.p < 2) (theta : UnitSphere params.N) :
    Tendsto (fun r : ℝ => r ^ (((params.N : ℝ) - 2) * sourceDensityExponent params - (params.N : ℝ)) *
      (∫ s in Ioi r, s ^ ((params.N : ℝ) - 1) * sourceReaction params (rayPotential params u theta s)))
      atTop (𝓝 ((tailCoefficient params u) ^ sourceDensityExponent params /
        (((params.N : ℝ) - 2) * sourceDensityExponent params - (params.N : ℝ)))) := by
  have h := (sourceDensityExponent_subcritical_bounds hu.isAdmissible hN ha hp2).2
  have hbound : ((params.N : ℝ) - 1) + 1 < ((params.N : ℝ) - 2) * sourceDensityExponent params := by linarith
  have ht := power_tail_scaled_tendsto hbound
    (ground_reaction_weighted_integrable hu hN w hp2 theta).1
    (ground_sourceReaction_scaled_tendsto hu hN ha w hp2 theta)
  simpa only [show ((params.N : ℝ) - 2) * sourceDensityExponent params - ((params.N : ℝ) - 1) - 1 =
    ((params.N : ℝ) - 2) * sourceDensityExponent params - (params.N : ℝ) by ring] using ht

theorem ground_reaction_tail_scaled_tendsto {params : Parameters} {u : Profile params.N}
    (hu : IsGroundState params u) (hN : 3 ≤ params.N) (ha : params.alpha = 2)
    (w : TfcTf000.RadialBoundary.WeakRadialWitness u) (hp2 : params.p < 2) (theta : UnitSphere params.N) :
    Tendsto (fun r : ℝ => r ^ (((params.N : ℝ) - 2) * sourceDensityExponent params - 2) *
      (∫ s in Ioi r, s * sourceReaction params (rayPotential params u theta s)))
      atTop (𝓝 ((tailCoefficient params u) ^ sourceDensityExponent params /
        (((params.N : ℝ) - 2) * sourceDensityExponent params - 2))) := by
  have h := (sourceDensityExponent_subcritical_bounds hu.isAdmissible hN ha hp2).2
  have hn : (0 : ℝ) < params.N := hu.isAdmissible.N_pos_real
  have hbound : (1 : ℝ) + 1 < ((params.N : ℝ) - 2) * sourceDensityExponent params := by linarith
  have hi : IntegrableOn (fun s : ℝ => s ^ (1 : ℝ) * sourceReaction params (rayPotential params u theta s)) (Ioi (0 : ℝ)) := by
    simpa only [Real.rpow_one] using (ground_reaction_weighted_integrable hu hN w hp2 theta).2
  have ht := power_tail_scaled_tendsto hbound hi (ground_sourceReaction_scaled_tendsto hu hN ha w hp2 theta)
  simpa only [Real.rpow_one, show ((params.N : ℝ) - 2) * sourceDensityExponent params - 1 - 1 =
    ((params.N : ℝ) - 2) * sourceDensityExponent params - 2 by ring] using ht

theorem ground_potential_second_tail_tendsto {params : Parameters} {u : Profile params.N}
    (hu : IsGroundState params u) (hN : 3 ≤ params.N) (ha : params.alpha = 2)
    (w : TfcTf000.RadialBoundary.WeakRadialWitness u) (hp2 : params.p < 2) (theta : UnitSphere params.N) :
    Tendsto (fun r : ℝ => r ^ (((params.N : ℝ) - 2) * sourceDensityExponent params - 2) *
      (tailCoefficient params u * r ^ (2 - (params.N : ℝ)) - rayPotential params u theta r))
      atTop (𝓝 ((tailCoefficient params u) ^ sourceDensityExponent params /
        (((params.N : ℝ) - 2) * sourceDensityExponent params - (params.N : ℝ)) /
          (((params.N : ℝ) - 2) * sourceDensityExponent params - 2))) := by
  let n : ℝ := params.N
  let a : ℝ := (n - 2) * sourceDensityExponent params
  let ell : ℝ := tailCoefficient params u
  have hn : 2 < n := by dsimp only [n]; exact_mod_cast (by omega : 2 < params.N)
  have hna : n < a := by
    have h := (sourceDensityExponent_subcritical_bounds hu.isAdmissible hN ha hp2).2
    change n + 2 < a at h
    linarith
  have hlim := ((ground_remaining_mass_scaled_tendsto hu hN ha w hp2 theta).sub
    (ground_reaction_tail_scaled_tendsto hu hN ha w hp2 theta)).div_const (n - 2)
  have hcoeff : (ell ^ sourceDensityExponent params / (a - n) - ell ^ sourceDensityExponent params / (a - 2)) / (n - 2) =
      ell ^ sourceDensityExponent params / (a - n) / (a - 2) := by
    field_simp [(sub_pos.mpr hn).ne', (sub_pos.mpr hna).ne', (sub_pos.mpr (hn.trans hna)).ne'] <;> ring
  change Tendsto _ atTop (𝓝 ((ell ^ sourceDensityExponent params / (a - n) - ell ^ sourceDensityExponent params / (a - 2)) / (n - 2))) at hlim
  rw [hcoeff] at hlim
  apply hlim.congr'
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with r hr
  have hi := ground_subcritical_volterra hu hN ha w hp2 theta hr
  have hinputs := ground_reaction_weighted_integrable hu hN w hp2 theta
  have hsub : Ioi r ⊆ Ioi (0 : ℝ) := fun s hs => hr.trans hs
  have hm := hinputs.1.mono_set hsub
  have ht := hinputs.2.mono_set hsub
  have hInt : (∫ s in Ioi r, (r ^ (2 - n) * s ^ (n - 1) - s) * sourceReaction params (rayPotential params u theta s)) =
      r ^ (2 - n) * (∫ s in Ioi r, s ^ (n - 1) * sourceReaction params (rayPotential params u theta s)) -
        (∫ s in Ioi r, s * sourceReaction params (rayPotential params u theta s)) := by
    calc
      _ = ∫ s in Ioi r, r ^ (2 - n) * (s ^ (n - 1) * sourceReaction params (rayPotential params u theta s)) -
          s * sourceReaction params (rayPotential params u theta s) := by
        apply setIntegral_congr_fun measurableSet_Ioi
        intro s hs
        ring
      _ = _ := by rw [integral_sub (hm.const_mul _) ht, integral_const_mul]
  have hpow : r ^ (a - 2) * r ^ (2 - n) = r ^ (a - n) := by
    rw [← Real.rpow_add hr]
    congr 1
    ring
  change (r ^ (a - n) * (∫ s in Ioi r, s ^ (n - 1) * sourceReaction params (rayPotential params u theta s)) -
    r ^ (a - 2) * (∫ s in Ioi r, s * sourceReaction params (rayPotential params u theta s))) / (n - 2) =
      r ^ (a - 2) * (ell * r ^ (2 - n) - rayPotential params u theta r)
  rw [hi.2, hInt]
  calc
    _ = r ^ (a - 2) * ((r ^ (2 - n) *
        (∫ s in Ioi r, s ^ (n - 1) * sourceReaction params (rayPotential params u theta s)) -
          (∫ s in Ioi r, s * sourceReaction params (rayPotential params u theta s))) / (n - 2)) := by
      calc
        _ = ((r ^ (a - 2) * r ^ (2 - n)) *
          (∫ s in Ioi r, s ^ (n - 1) * sourceReaction params (rayPotential params u theta s)) -
            r ^ (a - 2) * (∫ s in Ioi r, s * sourceReaction params (rayPotential params u theta s))) / (n - 2) := by rw [hpow]
        _ = _ := by ring
    _ = _ := by ring

theorem ground_flux_second_tail_tendsto {params : Parameters} {u : Profile params.N}
    (hu : IsGroundState params u) (hN : 3 ≤ params.N) (ha : params.alpha = 2)
    (w : TfcTf000.RadialBoundary.WeakRadialWitness u) (hp2 : params.p < 2) (theta : UnitSphere params.N) :
    Tendsto (fun r : ℝ => r ^ (((params.N : ℝ) - 2) * sourceDensityExponent params - 2) *
      (r * deriv (rayPotential params u theta) r + ((params.N : ℝ) - 2) * rayPotential params u theta r))
      atTop (𝓝 ((tailCoefficient params u) ^ sourceDensityExponent params /
        (((params.N : ℝ) - 2) * sourceDensityExponent params - 2))) := by
  apply (ground_reaction_tail_scaled_tendsto hu hN ha w hp2 theta).congr'
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with r hr
  have hn : 2 < (params.N : ℝ) := by exact_mod_cast (by omega : 2 < params.N)
  have hpow : r * r ^ (1 - (params.N : ℝ)) = r ^ (2 - (params.N : ℝ)) := by
    calc
      _ = r ^ (1 : ℝ) * r ^ (1 - (params.N : ℝ)) := by rw [Real.rpow_one]
      _ = _ := by rw [← Real.rpow_add hr]; congr 1; ring
  have hx : r • theta.1 ≠ 0 := norm_pos_iff.mp (by rw [norm_positive_smul_sphere theta hr]; exact hr)
  have hV : rayPotential params u theta r = radialPotential params.N (fun s => |w.radial s| ^ params.p) r := by
    change potential params u (r • theta.1) = _
    rw [solution_potential_eq_newton hu.isSolution hu.isAdmissible hN ha w hx, norm_positive_smul_sphere theta hr]
  have hD : deriv (rayPotential params u theta) r = radialSlope params.N (fun s => |w.radial s| ^ params.p) r :=
    (solution_potential_hasDerivAt hu.isSolution hu.isAdmissible hN ha w theta hr).deriv
  have htail : radialTail (fun s => |w.radial s| ^ params.p) r =
      (∫ s in Ioi r, s * sourceReaction params (rayPotential params u theta s)) := by
    apply setIntegral_congr_fun measurableSet_Ioi
    intro s hs
    exact congrArg (fun y : ℝ => s * y) (ground_density_eq_reaction hu w theta (hr.trans hs) (Or.inl hp2))
  have heq : r * deriv (rayPotential params u theta) r + ((params.N : ℝ) - 2) * rayPotential params u theta r =
      (∫ s in Ioi r, s * sourceReaction params (rayPotential params u theta s)) := by
    rw [hD, hV, radialSlope, radialPotential, ← htail]
    have hden := (sub_pos.mpr hn).ne'
    calc
      _ = -(r * r ^ (1 - (params.N : ℝ))) * radialMass params.N (fun s => |w.radial s| ^ params.p) r +
          (r ^ (2 - (params.N : ℝ)) * radialMass params.N (fun s => |w.radial s| ^ params.p) r +
            radialTail (fun s => |w.radial s| ^ params.p) r) := by
        field_simp [hden] <;> ring
      _ = _ := by rw [hpow]; ring
  exact congrArg (fun x : ℝ => r ^ (((params.N : ℝ) - 2) * sourceDensityExponent params - 2) * x) heq.symm

end TfcTf000.NewtonSecondTail
end

noncomputable section

open Set Filter MeasureTheory
open scoped Topology

namespace TfcTf000.NewtonInverseSecondTail

open TfcTf000.NewtonRadial TfcTf000.NewtonRepresentation TfcTf000.NewtonDifferentiation
open TfcTf000.NewtonReaction TfcTf000.NewtonPrimitive TfcTf000.NewtonSourceAsymptotics
open TfcTf000.NewtonInverseRadius TfcTf000.NewtonInverseEquation TfcTf000.NewtonTail
open TfcTf000.NewtonSecondTail TfcTf000.NewtonSubcriticalTailInputs
open TfcTf000.NewtonPohozaev TfcTf000.NewtonLevelPohozaev TfcTf000.NewtonComparisonEquations

private theorem ground_inverse_scaled_level_tendsto {params : Parameters} {u : Profile params.N}
    (hu : IsGroundState params u) (hN : 3 ≤ params.N) (ha : params.alpha = 2)
    (w : TfcTf000.RadialBoundary.WeakRadialWitness u) (theta : UnitSphere params.N) :
    Tendsto (fun t : ℝ => (inverseRadius params u theta t) ^ ((params.N : ℝ) - 2) * t)
      (𝓝[>] 0) (𝓝 (tailCoefficient params u)) := by
  have h := (solution_potential_scaled_tendsto hu.isSolution hu.isAdmissible hN ha w theta).comp
    (ground_inverseRadius_tendsto_zero hu hN ha w theta)
  apply h.congr'
  have hA : 0 < potential params u 0 := hu.isSolution.potential_pos hu.isAdmissible _
  filter_upwards [self_mem_nhdsWithin,
    (eventually_lt_nhds hA).filter_mono nhdsWithin_le_nhds] with t ht htA
  change (inverseRadius params u theta t) ^ ((params.N : ℝ) - 2) *
    rayPotential params u theta (inverseRadius params u theta t) = _
  rw [(ground_inverseRadius_mem_and_right hu w theta (mem_Ioi.mp ht) htA.le).2]

theorem ground_inverse_radius_power_scaled_tendsto {params : Parameters} {u : Profile params.N}
    (hu : IsGroundState params u) (hN : 3 ≤ params.N) (ha : params.alpha = 2)
    (w : TfcTf000.RadialBoundary.WeakRadialWitness u) (theta : UnitSphere params.N) (b : ℝ) :
    Tendsto (fun t : ℝ => (inverseRadius params u theta t) ^ b * t ^ (b / ((params.N : ℝ) - 2)))
      (𝓝[>] 0) (𝓝 ((tailCoefficient params u) ^ (b / ((params.N : ℝ) - 2)))) := by
  have hn : 0 < (params.N : ℝ) - 2 := sub_pos.mpr (by exact_mod_cast (by omega : 2 < params.N))
  have h := (ground_inverse_scaled_level_tendsto hu hN ha w theta).rpow_const
    (p := b / ((params.N : ℝ) - 2)) (Or.inl (solution_tailCoefficient_pos hu.isSolution hu.isAdmissible hN).ne')
  apply h.congr'
  have hA : 0 < potential params u 0 := hu.isSolution.potential_pos hu.isAdmissible _
  filter_upwards [self_mem_nhdsWithin,
    (eventually_lt_nhds hA).filter_mono nhdsWithin_le_nhds] with t ht htA
  have hr := ground_inverseRadius_pos hu w theta (mem_Ioi.mp ht) htA
  rw [Real.mul_rpow (Real.rpow_nonneg hr.le _) (mem_Ioi.mp ht).le, ← Real.rpow_mul hr.le,
    show ((params.N : ℝ) - 2) * (b / ((params.N : ℝ) - 2)) = b by field_simp [hn.ne']]

private theorem ground_radial_flux_scaled_tendsto {params : Parameters} {u : Profile params.N}
    (hu : IsGroundState params u) (hN : 3 ≤ params.N) (ha : params.alpha = 2)
    (w : TfcTf000.RadialBoundary.WeakRadialWitness u) (theta : UnitSphere params.N) :
    Tendsto (fun r : ℝ => r ^ ((params.N : ℝ) - 2) * (r * (-deriv (rayPotential params u theta) r)))
      atTop (𝓝 (((params.N : ℝ) - 2) * tailCoefficient params u)) := by
  have h := solution_potential_flux_tendsto hu.isSolution hu.isAdmissible hN ha w theta
  have hm : (params.N : ℝ) - 2 ≠ 0 := (sub_pos.mpr (by exact_mod_cast (by omega : 2 < params.N))).ne'
  have hw := (angularFactor_pos hN).ne'
  have hcoeff : ((∫ y, absPow params.p u y ∂lebesgue params.N) / angularFactor params.N) =
      ((params.N : ℝ) - 2) * tailCoefficient params u := by
    unfold tailCoefficient
    field_simp [hm, hw] <;> ring
  rw [hcoeff] at h
  apply h.congr'
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with r hr
  have hpow : r ^ ((params.N : ℝ) - 2) * r = r ^ ((params.N : ℝ) - 1) := by
    calc
      _ = r ^ ((params.N : ℝ) - 2) * r ^ (1 : ℝ) := by rw [Real.rpow_one]
      _ = _ := by rw [← Real.rpow_add hr]; congr 1; ring
  change -r ^ ((params.N : ℝ) - 1) * deriv (rayPotential params u theta) r = _
  rw [← hpow]
  ring

theorem ground_inverse_rw_div_level_tendsto {params : Parameters} {u : Profile params.N}
    (hu : IsGroundState params u) (hN : 3 ≤ params.N) (ha : params.alpha = 2)
    (w : TfcTf000.RadialBoundary.WeakRadialWitness u) (theta : UnitSphere params.N) :
    Tendsto (fun t : ℝ => inverseRadius params u theta t * inverseSpeed params u theta t / t)
      (𝓝[>] 0) (𝓝 ((params.N : ℝ) - 2)) := by
  have h := ((ground_radial_flux_scaled_tendsto hu hN ha w theta).comp
    (ground_inverseRadius_tendsto_zero hu hN ha w theta)).div
      (ground_inverse_scaled_level_tendsto hu hN ha w theta)
      (solution_tailCoefficient_pos hu.isSolution hu.isAdmissible hN).ne'
  rw [mul_div_cancel_right₀ _ (solution_tailCoefficient_pos hu.isSolution hu.isAdmissible hN).ne'] at h
  apply h.congr'
  have hA : 0 < potential params u 0 := hu.isSolution.potential_pos hu.isAdmissible _
  filter_upwards [self_mem_nhdsWithin,
    (eventually_lt_nhds hA).filter_mono nhdsWithin_le_nhds] with t ht htA
  have hr := ground_inverseRadius_pos hu w theta (mem_Ioi.mp ht) htA
  change ((inverseRadius params u theta t) ^ ((params.N : ℝ) - 2) *
    (inverseRadius params u theta t * (-deriv (rayPotential params u theta) (inverseRadius params u theta t)))) /
      ((inverseRadius params u theta t) ^ ((params.N : ℝ) - 2) * t) =
        inverseRadius params u theta t * (-deriv (rayPotential params u theta) (inverseRadius params u theta t)) / t
  field_simp [(Real.rpow_pos_of_pos hr ((params.N : ℝ) - 2)).ne', (mem_Ioi.mp ht).ne'] <;> ring

theorem ground_inverse_flux_second_tail_tendsto {params : Parameters} {u : Profile params.N}
    (hu : IsGroundState params u) (hN : 3 ≤ params.N) (ha : params.alpha = 2)
    (w : TfcTf000.RadialBoundary.WeakRadialWitness u) (hp2 : params.p < 2) (theta : UnitSphere params.N) :
    Tendsto (fun t : ℝ => (((params.N : ℝ) - 2) * t -
      inverseRadius params u theta t * inverseSpeed params u theta t) /
        t ^ (sourceDensityExponent params - 2 / ((params.N : ℝ) - 2)))
      (𝓝[>] 0) (𝓝 ((tailCoefficient params u) ^ (2 / ((params.N : ℝ) - 2)) /
        (((params.N : ℝ) - 2) * sourceDensityExponent params - 2))) := by
  let m : ℝ := (params.N : ℝ) - 2
  let k : ℝ := sourceDensityExponent params
  let ell : ℝ := tailCoefficient params u
  let e : ℝ := k - 2 / m
  have hm : 0 < m := by
    dsimp only [m]
    exact sub_pos.mpr (by exact_mod_cast (by omega : 2 < params.N))
  have hell : 0 < ell := solution_tailCoefficient_pos hu.isSolution hu.isAdmissible hN
  have hden := (ground_inverse_scaled_level_tendsto hu hN ha w theta).rpow_const
    (p := e) (Or.inl hell.ne')
  have h := ((ground_flux_second_tail_tendsto hu hN ha w hp2 theta).comp
    (ground_inverseRadius_tendsto_zero hu hN ha w theta)).div hden (Real.rpow_pos_of_pos hell e).ne'
  have hcoeff : ell ^ k / (m * k - 2) / ell ^ e = ell ^ (2 / m) / (m * k - 2) := by
    calc
      _ = (ell ^ k / ell ^ e) / (m * k - 2) := by ring
      _ = ell ^ (k - e) / (m * k - 2) :=
        congrArg (fun x : ℝ => x / (m * k - 2)) (Real.rpow_sub hell k e).symm
      _ = _ := by rw [show k - e = 2 / m by dsimp only [e]; ring]
  change Tendsto _ (𝓝[>] 0) (𝓝 (ell ^ k / (m * k - 2) / ell ^ e)) at h
  rw [hcoeff] at h
  apply h.congr'
  have hA : 0 < potential params u 0 := hu.isSolution.potential_pos hu.isAdmissible _
  filter_upwards [self_mem_nhdsWithin,
    (eventually_lt_nhds hA).filter_mono nhdsWithin_le_nhds] with t ht htA
  have ht0 := mem_Ioi.mp ht
  have hr := ground_inverseRadius_pos hu w theta ht0 htA
  have hv := (ground_inverseRadius_mem_and_right hu w theta ht0 htA.le).2
  have he : m * e = m * k - 2 := by dsimp only [e]; field_simp [hm.ne'] <;> ring
  have hpow : ((inverseRadius params u theta t) ^ m * t) ^ e =
      (inverseRadius params u theta t) ^ (m * k - 2) * t ^ e := by
    rw [Real.mul_rpow (Real.rpow_nonneg hr.le _) ht0.le, ← Real.rpow_mul hr.le, he]
  dsimp only [Function.comp_def]
  change ((inverseRadius params u theta t) ^ (m * k - 2) *
      (inverseRadius params u theta t * deriv (rayPotential params u theta) (inverseRadius params u theta t) +
        m * rayPotential params u theta (inverseRadius params u theta t))) /
        ((inverseRadius params u theta t) ^ m * t) ^ e = _
  rw [hv, hpow]
  change _ = (m * t - inverseRadius params u theta t * (-deriv (rayPotential params u theta) (inverseRadius params u theta t))) / t ^ e
  field_simp [(Real.rpow_pos_of_pos hr (m * k - 2)).ne', (Real.rpow_pos_of_pos ht0 e).ne'] <;> ring

theorem ground_inverse_primitive_second_tail_tendsto {params : Parameters} {u : Profile params.N}
    (hu : IsGroundState params u) (hN : 3 ≤ params.N) (ha : params.alpha = 2)
    (w : TfcTf000.RadialBoundary.WeakRadialWitness u) (hp2 : params.p < 2) (theta : UnitSphere params.N) :
    Tendsto (fun t : ℝ => (inverseRadius params u theta t * sourcePrimitive params t /
      inverseSpeed params u theta t) / t ^ (sourceDensityExponent params - 2 / ((params.N : ℝ) - 2)))
      (𝓝[>] 0) (𝓝 ((tailCoefficient params u) ^ (2 / ((params.N : ℝ) - 2)) /
        (((params.N : ℝ) - 2) * (sourceDensityExponent params + 1)))) := by
  let m : ℝ := (params.N : ℝ) - 2
  let k : ℝ := sourceDensityExponent params
  let e : ℝ := k - 2 / m
  have hm : 0 < m := by
    dsimp only [m]
    exact sub_pos.mpr (by exact_mod_cast (by omega : 2 < params.N))
  have hH : Tendsto (fun t : ℝ => sourcePrimitive params t / t ^ (k + 1))
      (𝓝[>] 0) (𝓝 (1 / (k + 1))) := by
    have h := sourcePrimitive_scaled_tendsto_zero hu.isAdmissible hp2
    rw [sourcePrimitiveExponent_eq_density_add_one hp2] at h
    have hc : (2 - params.p) / 2 = 1 / (k + 1) := by
      dsimp only [k, sourceDensityExponent]
      field_simp [(sub_pos.mpr hp2).ne'] <;> ring
    rwa [hc] at h
  have hR2 := ground_inverse_radius_power_scaled_tendsto hu hN ha w theta (2 : ℝ)
  have h := (hR2.mul hH).div (ground_inverse_rw_div_level_tendsto hu hN ha w theta) hm.ne'
  have hcoeff : (tailCoefficient params u) ^ (2 / m) * (1 / (k + 1)) / m =
      (tailCoefficient params u) ^ (2 / m) / (m * (k + 1)) := by
    simp only [div_eq_mul_inv, one_div, mul_inv_rev]
    ring
  change Tendsto _ (𝓝[>] 0) (𝓝 ((tailCoefficient params u) ^ (2 / m) * (1 / (k + 1)) / m)) at h
  rw [hcoeff] at h
  apply h.congr'
  have hA : 0 < potential params u 0 := hu.isSolution.potential_pos hu.isAdmissible _
  filter_upwards [self_mem_nhdsWithin,
    (eventually_lt_nhds hA).filter_mono nhdsWithin_le_nhds] with t ht htA
  have ht0 := mem_Ioi.mp ht
  have hr := ground_inverseRadius_pos hu w theta ht0 htA
  have hw := ground_inverseSpeed_pos hu hN ha w theta ht0 htA
  have hpow : t ^ e * t ^ (2 / m) * t = t ^ (k + 1) := by
    calc
      _ = t ^ (e + 2 / m) * t ^ (1 : ℝ) := by rw [← Real.rpow_add ht0, Real.rpow_one]
      _ = t ^ (k + 1) := by rw [← Real.rpow_add ht0]; congr 1; dsimp only [e]; ring
  change ((inverseRadius params u theta t) ^ (2 : ℝ) * t ^ (2 / m)) *
    (sourcePrimitive params t / t ^ (k + 1)) /
      (inverseRadius params u theta t * inverseSpeed params u theta t / t) = _
  rw [Real.rpow_two, ← hpow]
  field_simp [hr.ne', hw.ne', ht0.ne', (Real.rpow_pos_of_pos ht0 e).ne',
    (Real.rpow_pos_of_pos ht0 (2 / m)).ne'] <;> ring

theorem source_second_pohozaev_coefficient_pos {params : Parameters}
    (hp : params.IsAdmissible) (hN : 3 ≤ params.N) (ha : params.alpha = 2) (hp2 : params.p < 2) :
    0 < (((params.N : ℝ) - 2) / 2 - (params.N : ℝ) / (sourceDensityExponent params + 1)) /
      (((params.N : ℝ) - 2) * (((params.N : ℝ) - 2) * sourceDensityExponent params - 2)) := by
  have hn : 2 < (params.N : ℝ) := by exact_mod_cast (by omega : 2 < params.N)
  have hk := (sourceDensityExponent_subcritical_bounds hp hN ha hp2).1
  have hb := (sourceDensityExponent_subcritical_bounds hp hN ha hp2).2
  have he : 0 < sourceDensityExponent params + 1 := by linarith
  have hc : (params.N : ℝ) / (sourceDensityExponent params + 1) < ((params.N : ℝ) - 2) / 2 := by
    apply (div_lt_iff₀ he).mpr
    nlinarith
  exact div_pos (sub_pos.mpr hc) (mul_pos (sub_pos.mpr hn) (by linarith))

theorem ground_inverseY_second_tail_tendsto {params : Parameters} {u : Profile params.N}
    (hu : IsGroundState params u) (hN : 3 ≤ params.N) (ha : params.alpha = 2)
    (w : TfcTf000.RadialBoundary.WeakRadialWitness u) (hp2 : params.p < 2) (theta : UnitSphere params.N) :
    Tendsto (fun t : ℝ => (actualInverseY params u theta t - ((params.N : ℝ) - 2) * t / 2 +
      (params.N : ℝ) * sourceRatio params t) /
        t ^ (sourceDensityExponent params - 2 / ((params.N : ℝ) - 2)))
      (𝓝[>] 0) (𝓝 (((((params.N : ℝ) - 2) / 2 - (params.N : ℝ) / (sourceDensityExponent params + 1)) /
        (((params.N : ℝ) - 2) * (((params.N : ℝ) - 2) * sourceDensityExponent params - 2))) *
          (tailCoefficient params u) ^ (2 / ((params.N : ℝ) - 2)))) := by
  let n : ℝ := params.N
  let m : ℝ := n - 2
  let k : ℝ := sourceDensityExponent params
  let ell : ℝ := tailCoefficient params u
  have hm : 0 < m := by
    dsimp only [m, n]
    exact sub_pos.mpr (by exact_mod_cast (by omega : 2 < params.N))
  have hk : 0 < k + 1 := by have h := (sourceDensityExponent_subcritical_bounds hu.isAdmissible hN ha hp2).1; dsimp only [k]; linarith
  have ha2 : 0 < m * k - 2 := by
    have h := (sourceDensityExponent_subcritical_bounds hu.isAdmissible hN ha hp2).2
    change n + 2 < m * k at h
    have hn : 2 < n := by dsimp only [n]; exact_mod_cast (by omega : 2 < params.N)
    linarith
  have h := ((ground_inverse_flux_second_tail_tendsto hu hN ha w hp2 theta).neg.div_const 2).add
    (ground_inverse_primitive_second_tail_tendsto hu hN ha w hp2 theta)
  have hcoeff : -(ell ^ (2 / m) / (m * k - 2)) / 2 + ell ^ (2 / m) / (m * (k + 1)) =
      (m / 2 - n / (k + 1)) / (m * (m * k - 2)) * ell ^ (2 / m) := by
    rw [show n = m + 2 by dsimp only [m]; ring]
    field_simp [hm.ne', hk.ne', ha2.ne'] <;> ring
  change Tendsto _ (𝓝[>] 0) (𝓝 (-(ell ^ (2 / m) / (m * k - 2)) / 2 + ell ^ (2 / m) / (m * (k + 1)))) at h
  rw [hcoeff] at h
  apply h.congr'
  filter_upwards [self_mem_nhdsWithin] with t ht
  change (-((m * t - inverseRadius params u theta t * inverseSpeed params u theta t) /
      t ^ (k - 2 / m))) / 2 +
        (inverseRadius params u theta t * sourcePrimitive params t / inverseSpeed params u theta t) /
          t ^ (k - 2 / m) = _
  dsimp only [actualInverseY, levelY]
  ring

theorem ground_pohozaevDifference_second_tail_tendsto {params : Parameters}
    {u1 u2 : Profile params.N} (hu1 : IsGroundState params u1) (hu2 : IsGroundState params u2)
    (hN : 3 ≤ params.N) (ha : params.alpha = 2)
    (w1 : TfcTf000.RadialBoundary.WeakRadialWitness u1) (w2 : TfcTf000.RadialBoundary.WeakRadialWitness u2)
    (hp2 : params.p < 2) (theta1 theta2 : UnitSphere params.N) :
    Tendsto (fun t : ℝ => pohozaevDifference params u1 u2 theta1 theta2 t /
      t ^ (sourceDensityExponent params - 2 / ((params.N : ℝ) - 2)))
      (𝓝[>] 0) (𝓝 (((((params.N : ℝ) - 2) / 2 - (params.N : ℝ) / (sourceDensityExponent params + 1)) /
        (((params.N : ℝ) - 2) * (((params.N : ℝ) - 2) * sourceDensityExponent params - 2))) *
          ((tailCoefficient params u1) ^ (2 / ((params.N : ℝ) - 2)) -
            (tailCoefficient params u2) ^ (2 / ((params.N : ℝ) - 2))))) := by
  have h := (ground_inverseY_second_tail_tendsto hu1 hN ha w1 hp2 theta1).sub
    (ground_inverseY_second_tail_tendsto hu2 hN ha w2 hp2 theta2)
  rw [← mul_sub] at h
  apply h.congr'
  filter_upwards [self_mem_nhdsWithin] with t ht
  dsimp only [pohozaevDifference]
  ring

end TfcTf000.NewtonInverseSecondTail
end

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
end

noncomputable section

open MeasureTheory

namespace TfcTf000.NewtonUniqueness

open TfcTf000.NewtonRepresentation TfcTf000.NewtonCompactUniqueness TfcTf000.NewtonSubcriticalUniqueness
open TfcTf000.RadialBoundary TfcTf000.OriginalSymmetry TfcTf000.ReflectionCenter

theorem ground_eq_ae_weakRadial {params : Parameters} {u1 u2 : Profile params.N}
    (hu1 : IsGroundState params u1) (hu2 : IsGroundState params u2)
    (hN : 3 ≤ params.N) (ha : params.alpha = 2)
    (w1 : WeakRadialWitness u1) (w2 : WeakRadialWitness u2) :
    u1 =ᵐ[lebesgue params.N] u2 := by
  let i : Fin params.N := ⟨0, by omega⟩
  let theta : UnitSphere params.N := ⟨axis i, by
    simpa only [Metric.mem_sphere, dist_zero_right] using axis_norm i⟩
  rcases lt_or_ge params.p 2 with hp2 | hp2
  · exact ground_eq_ae_subcritical hu1 hu2 hN ha w1 w2 hp2 theta theta
  · exact ground_eq_ae_compact hu1 hu2 hN ha w1 w2 hp2 theta theta

theorem radialGroundStateUniqueness {params : Parameters}
    (hN : 3 ≤ params.N) (ha : params.alpha = 2) : RadialGroundStateUniqueness params := by
  intro u1 u2 hu1 hu2 hr1 hr2
  obtain ⟨w1⟩ := exists_weakRadialWitness_of_radialNonincreasingAtOrigin hr1 hu1.isSolution.2.1
  obtain ⟨w2⟩ := exists_weakRadialWitness_of_radialNonincreasingAtOrigin hr2 hu2.isSolution.2.1
  exact ground_eq_ae_weakRadial hu1 hu2 hN ha w1 w2

theorem ground_translationEquivalent {params : Parameters} {u1 u2 : Profile params.N}
    (hu1 : IsGroundState params u1) (hu2 : IsGroundState params u2)
    (hN : 3 ≤ params.N) (ha : params.alpha = 2) : TranslationEquivalent u1 u2 := by
  obtain ⟨v1, hv1, htrans1, hw1⟩ := original_ground_has_translated_weakRadialWitness hu1
  obtain ⟨v2, hv2, htrans2, hw2⟩ := original_ground_has_translated_weakRadialWitness hu2
  obtain ⟨w1⟩ := hw1
  obtain ⟨w2⟩ := hw2
  have hae : v1 =ᵐ[lebesgue params.N] v2 := ground_eq_ae_weakRadial hv1 hv2 hN ha w1 w2
  have htrans : TranslationEquivalent v1 v2 := by
    refine ⟨(0 : Space params.N), ?_⟩
    rw [translate_zero]
    exact hae
  exact htrans1.trans (htrans.trans htrans2.symm)

theorem groundStateUniqueness {params : Parameters}
    (hN : 3 ≤ params.N) (ha : params.alpha = 2) : GroundStateUniqueness params := by
  intro u1 u2 hu1 hu2
  exact ground_translationEquivalent hu1 hu2 hN ha

end TfcTf000.NewtonUniqueness
end
