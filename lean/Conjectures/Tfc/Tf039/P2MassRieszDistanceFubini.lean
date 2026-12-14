import Conjectures.Tfc.Tf039.P2MassRieszDistanceLayers

-- Adapted from the Goldbach Proofs TFC v4.32.1 reference archive.

-- Port of the Goldbach Proofs TFC reference archive (v4.32.1).
-- Source archive SHA-256 b1f082414b94cc6c0210d0cf51048eb5cbfed47415b2aca43a0674907a70a9e0.
-- Adapted for mathlib v4.36.0.

/-!
# Finite original probability interaction and distance/spatial Fubini

The literal Gamma-normalized distance-layer integrand is proved integrable
on the full product measure before Fubini is used. Its absolute row integral
is the already finite original probability interaction integrand. Density
representatives are only nonnegative almost everywhere, as in the original
domain. Positive dimension pays the actual diagonal null set.

There is no integrable distance-zero row assertion, no isolated integration
of the divergent distance weight, and no strictness or uniqueness conclusion.
-/

noncomputable section
open MeasureTheory Set Filter
open scoped Topology

namespace TfcTf000.P2Mass

def densityNearDistance (params : Parameters) (sigma : Profile params.N) (s : ℝ) : ℝ :=
  ∫ z : Space params.N × Space params.N,
    (if ‖z.1 - z.2‖ < s then sigma z.1 * sigma z.2 else 0)
    ∂((lebesgue params.N).prod (lebesgue params.N))

def densityRieszDistanceIntegrand (params : Parameters) (sigma : Profile params.N)
    (zs : (Space params.N × Space params.N) × ℝ) : ℝ :=
  (sigma zs.1.1 * sigma zs.1.2) *
    rieszDistanceRow params.N params.alpha ‖zs.1.1 - zs.1.2‖ zs.2

private theorem pair_coefficient_nonnegative_ae {params : Parameters}
    {sigma : Profile params.N} (hsigma : DensityDomain params sigma) :
    ∀ᵐ z : Space params.N × Space params.N
      ∂((lebesgue params.N).prod (lebesgue params.N)),
      0 ≤ sigma z.1 * sigma z.2 := by
  have hfst := (Measure.quasiMeasurePreserving_fst
    (μ := lebesgue params.N) (ν := lebesgue params.N)).ae hsigma.1
  have hsnd := (Measure.quasiMeasurePreserving_snd
    (μ := lebesgue params.N) (ν := lebesgue params.N)).ae hsigma.1
  filter_upwards [hfst, hsnd] with z h₁ h₂
  exact mul_nonneg h₁ h₂

private theorem pair_difference_ne_zero_ae {N : ℕ} (hN : 1 ≤ N) :
    ∀ᵐ z : Space N × Space N ∂((lebesgue N).prod (lebesgue N)),
      z.1 - z.2 ≠ 0 := by
  letI : SFinite (lebesgue N) := by unfold lebesgue; infer_instance
  letI : Nonempty (Fin N) := ⟨⟨0, by omega⟩⟩
  apply (Measure.ae_prod_iff_ae_ae
    (isClosed_eq (continuous_fst.sub continuous_snd) continuous_const).measurableSet.compl).mpr
  exact Filter.Eventually.of_forall (fun x => by
    have h : ∀ᵐ y ∂lebesgue N, y ≠ x := by
      simpa only [lebesgue] using (volume : Measure (Space N)).ae_ne x
    filter_upwards [h] with y hy
    exact fun hn => hy (sub_eq_zero.mp hn).symm)

private theorem integral_norm_const_mul_nonnegative {nu : Measure ℝ}
    {f : ℝ → ℝ} {c : ℝ} (hc : 0 ≤ c) (hf : ∀ᵐ s ∂nu, 0 ≤ f s) :
    (∫ s, ‖c * f s‖ ∂nu) = c * ∫ s, f s ∂nu := by
  calc
    _ = ∫ s, c * f s ∂nu := by
      apply integral_congr_ae
      filter_upwards [hf] with s hs
      exact Real.norm_of_nonneg (mul_nonneg hc hs)
    _ = _ := integral_const_mul c f

theorem densityNearDistance_integrable {params : Parameters}
    {sigma : Profile params.N} (hsigma : DensityDomain params sigma) (s : ℝ) :
    Integrable (fun z : Space params.N × Space params.N =>
      if ‖z.1 - z.2‖ < s then sigma z.1 * sigma z.2 else 0)
      ((lebesgue params.N).prod (lebesgue params.N)) := by
  change Integrable (({z : Space params.N × Space params.N | ‖z.1 - z.2‖ < s}).indicator
    (fun z => sigma z.1 * sigma z.2)) _
  exact (hsigma.2.1.mul_prod hsigma.2.1).indicator
    (isOpen_lt (continuous_fst.sub continuous_snd).norm continuous_const).measurableSet

theorem densityNearDistance_nonnegative {params : Parameters}
    {sigma : Profile params.N} (hsigma : DensityDomain params sigma) (s : ℝ) :
    0 ≤ densityNearDistance params sigma s := by
  apply integral_nonneg_of_ae
  filter_upwards [pair_coefficient_nonnegative_ae hsigma] with z hz
  change (0 : ℝ) ≤ if ‖z.1 - z.2‖ < s then sigma z.1 * sigma z.2 else 0
  by_cases h : ‖z.1 - z.2‖ < s
  · simpa only [if_pos h] using hz
  · simp only [if_neg h, le_refl]

theorem densityNearDistance_le_one {params : Parameters}
    {sigma : Profile params.N} (hsigma : DensityDomain params sigma) (s : ℝ) :
    densityNearDistance params sigma s ≤ 1 := by
  letI : SFinite (lebesgue params.N) := by unfold lebesgue; infer_instance
  have hcoeff := hsigma.2.1.mul_prod hsigma.2.1
  calc
    densityNearDistance params sigma s ≤
        ∫ z : Space params.N × Space params.N, sigma z.1 * sigma z.2
          ∂((lebesgue params.N).prod (lebesgue params.N)) := by
      apply integral_mono_ae (densityNearDistance_integrable hsigma s) hcoeff
      filter_upwards [pair_coefficient_nonnegative_ae hsigma] with z hz
      by_cases h : ‖z.1 - z.2‖ < s
      · simp only [if_pos h, le_refl]
      · simpa only [if_neg h] using hz
    _ = (∫ x, sigma x ∂lebesgue params.N) * ∫ y, sigma y ∂lebesgue params.N :=
      integral_prod_mul sigma sigma
    _ = 1 := by rw [hsigma.2.2.1, one_mul]

theorem rieszDistanceRows_measurable (N : ℕ) (alpha : ℝ) :
    Measurable (fun zs : (Space N × Space N) × ℝ =>
      rieszDistanceRow N alpha ‖zs.1.1 - zs.1.2‖ zs.2) := by
  unfold rieszDistanceRow rieszDistanceWeight
  exact Measurable.ite
    (isOpen_lt (continuous_fst.fst.sub continuous_fst.snd).norm continuous_snd).measurableSet
    ((measurable_const.mul measurable_const).mul
      (measurable_snd.pow_const (alpha - (N : ℝ) - 1))) measurable_const

theorem densityRieszDistance_aestronglyMeasurable {params : Parameters}
    {sigma : Profile params.N} (hsigma : DensityDomain params sigma) :
    AEStronglyMeasurable (densityRieszDistanceIntegrand params sigma)
      (((lebesgue params.N).prod (lebesgue params.N)).prod
        (volume.restrict (Ioi (0 : ℝ)))) := by
  have hm := hsigma.2.1.aestronglyMeasurable.aemeasurable
  have hcoeff : AEMeasurable (fun z : Space params.N × Space params.N =>
      sigma z.1 * sigma z.2) ((lebesgue params.N).prod (lebesgue params.N)) :=
    hm.comp_fst.mul hm.comp_snd
  exact (hcoeff.comp_fst.mul
    (rieszDistanceRows_measurable params.N params.alpha).aemeasurable).aestronglyMeasurable

theorem densityRieszDistance_integrable {params : Parameters}
    (hparams : params.IsAdmissible) (hp : params.p = 2)
    {sigma : Profile params.N} (hsigma : DensityDomain params sigma) :
    Integrable (densityRieszDistanceIntegrand params sigma)
      (((lebesgue params.N).prod (lebesgue params.N)).prod
        (volume.restrict (Ioi (0 : ℝ)))) := by
  letI : SFinite (lebesgue params.N) := by unfold lebesgue; infer_instance
  have hrow_nonneg (d : ℝ) : ∀ᵐ s ∂(volume.restrict (Ioi (0 : ℝ))),
      0 ≤ rieszDistanceRow params.N params.alpha d s := by
    filter_upwards [(ae_restrict_mem measurableSet_Ioi :
      ∀ᵐ s : ℝ ∂volume.restrict (Ioi (0 : ℝ)), s ∈ Ioi (0 : ℝ))] with s hs
    change 0 < s at hs
    unfold rieszDistanceRow
    split_ifs
    · exact (rieszDistanceWeight_pos hparams.alpha_pos hparams.alpha_lt_N hs).le
    · exact le_rfl
  apply (integrable_prod_iff (densityRieszDistance_aestronglyMeasurable hsigma)).mpr
  refine ⟨?_, ?_⟩
  · filter_upwards [pair_difference_ne_zero_ae hparams.1] with z hz
    exact (rieszDistanceRow_integrable hparams.alpha_lt_N (norm_pos_iff.mpr hz)).const_mul
      (sigma z.1 * sigma z.2)
  · have hi := densityInteraction_double_integrable hparams hp hsigma (A := 1) zero_lt_one
    apply hi.congr
    filter_upwards [pair_coefficient_nonnegative_ae hsigma,
      rieszKernel_eq_distance_row_integral_ae hparams.1 hparams.alpha_lt_N] with z hc hk
    change sigma z.1 * (rieszKernel params.N params.alpha (z.1 - z.2) * sigma z.2) =
      ∫ s in Ioi (0 : ℝ),
        ‖(sigma z.1 * sigma z.2) *
          rieszDistanceRow params.N params.alpha ‖z.1 - z.2‖ s‖
    rw [integral_norm_const_mul_nonnegative hc (hrow_nonneg _), ← hk]
    ring

theorem densityRieszDistance_spatial_integral (params : Parameters)
    (sigma : Profile params.N) (s : ℝ) :
    (∫ z : Space params.N × Space params.N,
      densityRieszDistanceIntegrand params sigma (z, s)
      ∂((lebesgue params.N).prod (lebesgue params.N))) =
      rieszDistanceWeight params.N params.alpha s * densityNearDistance params sigma s := by
  calc
    _ = ∫ z : Space params.N × Space params.N,
        rieszDistanceWeight params.N params.alpha s *
          (if ‖z.1 - z.2‖ < s then sigma z.1 * sigma z.2 else 0)
        ∂((lebesgue params.N).prod (lebesgue params.N)) := by
      apply integral_congr_ae
      filter_upwards [] with z
      unfold densityRieszDistanceIntegrand rieszDistanceRow
      split_ifs <;> ring
    _ = _ := integral_const_mul _ _

theorem densityDistanceLayer_outer_integrable {params : Parameters}
    (hparams : params.IsAdmissible) (hp : params.p = 2)
    {sigma : Profile params.N} (hsigma : DensityDomain params sigma) :
    IntegrableOn (fun s => rieszDistanceWeight params.N params.alpha s *
      densityNearDistance params sigma s) (Ioi (0 : ℝ)) := by
  letI : SFinite (lebesgue params.N) := by unfold lebesgue; infer_instance
  apply (densityRieszDistance_integrable hparams hp hsigma).integral_prod_right.congr
  exact Filter.Eventually.of_forall (fun s =>
    densityRieszDistance_spatial_integral params sigma s)

theorem densityInteraction_eq_distance_layers {params : Parameters}
    (hparams : params.IsAdmissible) (hp : params.p = 2)
    {sigma : Profile params.N} (hsigma : DensityDomain params sigma) :
    densityInteraction params sigma = ∫ s in Ioi (0 : ℝ),
      rieszDistanceWeight params.N params.alpha s * densityNearDistance params sigma s := by
  letI : SFinite (lebesgue params.N) := by unfold lebesgue; infer_instance
  have hi := densityRieszDistance_integrable hparams hp hsigma
  calc
    _ = ∫ z : Space params.N × Space params.N,
        sigma z.1 * (rieszKernel params.N params.alpha (z.1 - z.2) * sigma z.2)
        ∂((lebesgue params.N).prod (lebesgue params.N)) :=
      densityInteraction_eq_double hparams hp hsigma (A := 1) zero_lt_one
    _ = ∫ z : Space params.N × Space params.N,
        (∫ s in Ioi (0 : ℝ), densityRieszDistanceIntegrand params sigma (z, s))
        ∂((lebesgue params.N).prod (lebesgue params.N)) := by
      apply integral_congr_ae
      filter_upwards [rieszKernel_eq_distance_row_integral_ae hparams.1 hparams.alpha_lt_N]
        with z hz
      change sigma z.1 * (rieszKernel params.N params.alpha (z.1 - z.2) * sigma z.2) =
        ∫ s in Ioi (0 : ℝ), (sigma z.1 * sigma z.2) *
          rieszDistanceRow params.N params.alpha ‖z.1 - z.2‖ s
      rw [integral_const_mul, ← hz]
      ring
    _ = ∫ zs, densityRieszDistanceIntegrand params sigma zs
        ∂(((lebesgue params.N).prod (lebesgue params.N)).prod
          (volume.restrict (Ioi (0 : ℝ)))) := (integral_prod _ hi).symm
    _ = ∫ s in Ioi (0 : ℝ), ∫ z : Space params.N × Space params.N,
        densityRieszDistanceIntegrand params sigma (z, s)
        ∂((lebesgue params.N).prod (lebesgue params.N)) := integral_prod_symm _ hi
    _ = _ := integral_congr_ae (Filter.Eventually.of_forall (fun s =>
      densityRieszDistance_spatial_integral params sigma s))

end TfcTf000.P2Mass
