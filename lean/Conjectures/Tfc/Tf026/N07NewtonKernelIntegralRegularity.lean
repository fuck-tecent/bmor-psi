import Conjectures.Tfc.Tf026.N07NewtonCenterSecond
import Conjectures.Tfc.Tf026.N07NewtonKernelIntegralRepresentation
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.LHopital
import Mathlib.Tactic

-- Adapted from the Goldbach Proofs TFC v4.32.1 reference archive.

/-!
# Genuine center regularity of the weaker integral Jacobi class

F041 / the original final corollary. Continuity and the literal signed Newton
representation pay both derivatives at zero and C2 of the even working
profile. No center derivative, C2 hypothesis or derivative weight is added
to the original weak input. The eventual weight recovery remains separate.
-/

noncomputable section

open Set Filter MeasureTheory
open scoped Topology ContDiff

namespace TfcTf000.NewtonKernelIntegralRegularity

open TfcTf000.NewtonRepresentation TfcTf000.NewtonRadial TfcTf000.NewtonCenterSecond
open TfcTf000.NewtonKernelSpaces TfcTf000.NewtonKernelDensity TfcTf000.NewtonKernelCoefficient
open TfcTf000.NewtonKernelIntegralRepresentation TfcTf000.NewtonSourceAsymptotics
open TfcTf000.SmallSetInteraction

private theorem evenProfile_continuous {Z : ℝ → ℝ}
    (hZ : ContinuousOn Z (Ici (0 : ℝ))) : Continuous (evenProfile Z) :=
  hZ.comp_continuous continuous_abs (fun r => mem_Ici.mpr (abs_nonneg r))

private theorem evenProfile_hasDerivAt_neg {N : ℕ} {Z rho : ℝ → ℝ}
    (hd : ∀ r > 0, HasDerivAt (evenProfile Z) (radialSlope N rho r) r)
    {r : ℝ} (hr : r < 0) :
    HasDerivAt (evenProfile Z) (-radialSlope N rho (-r)) r := by
  have hc : HasDerivAt (fun s : ℝ => evenProfile Z (-s))
      (-radialSlope N rho (-r)) r := by
    simpa only [Function.comp_def, id_eq, mul_neg_one] using
      (hd (-r) (neg_pos.mpr hr)).comp r (hasDerivAt_id' r).neg
  convert hc using 1
  funext s
  simp only [evenProfile, abs_neg]

private theorem evenProfile_hasDerivAt_zero {N : ℕ} (hN : 1 ≤ N)
    {Z rho : ℝ → ℝ} (hZ : ContinuousOn Z (Ici (0 : ℝ)))
    (hc : Continuous rho)
    (hm : IntegrableOn (fun s : ℝ => s ^ ((N : ℝ) - 1) * rho s) (Ioi 0))
    (hd : ∀ r > 0, HasDerivAt (evenProfile Z) (radialSlope N rho r) r) :
    HasDerivAt (evenProfile Z) 0 0 := by
  have hratio := radialSlope_div_tendsto_origin hN hm
    (hc.continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
  have hid : Tendsto (fun r : ℝ => r) (𝓝[>] 0) (𝓝 0) :=
    tendsto_id.mono_left nhdsWithin_le_nhds
  have hslope : Tendsto (radialSlope N rho) (𝓝[>] 0) (𝓝 0) := by
    have ht := hratio.mul hid
    simp only [mul_zero] at ht
    apply ht.congr'
    filter_upwards [self_mem_nhdsWithin] with r hr
    have hr0 : 0 < r := mem_Ioi.mp hr
    exact div_mul_cancel₀ (radialSlope N rho r) hr0.ne'
  have hff : ∀ᶠ r in 𝓝[>] (0 : ℝ),
      HasDerivAt (fun s : ℝ => evenProfile Z s - evenProfile Z 0) (radialSlope N rho r) r := by
    filter_upwards [self_mem_nhdsWithin] with r hr
    exact (hd r (mem_Ioi.mp hr)).sub_const (evenProfile Z 0)
  have hfa : Tendsto (fun r : ℝ => evenProfile Z r - evenProfile Z 0)
      (𝓝[>] 0) (𝓝 0) := by
    have hz0 : Tendsto (evenProfile Z) (𝓝[>] 0) (𝓝 (evenProfile Z 0)) :=
      ((evenProfile_continuous hZ).continuousAt (x := 0)).tendsto.mono_left nhdsWithin_le_nhds
    simpa only [sub_self] using hz0.sub_const (evenProfile Z 0)
  have hright : Tendsto (fun r : ℝ => (evenProfile Z r - evenProfile Z 0) / r)
      (𝓝[>] 0) (𝓝 0) := HasDerivAt.lhopital_zero_nhdsGT hff
    (Eventually.of_forall (fun r => hasDerivAt_id' r))
    (Eventually.of_forall (fun _ => one_ne_zero)) hfa hid
    (by simpa only [div_one] using hslope)
  have habs := hright.comp tendsto_abs_nhdsNE_zero
  have hn : Tendsto (fun r : ℝ => ‖(evenProfile Z r - evenProfile Z 0) / r‖)
      (𝓝[≠] 0) (𝓝 0) := by
    apply (tendsto_zero_iff_norm_tendsto_zero.mp habs).congr'
    exact Eventually.of_forall (fun r => by
      simp only [Function.comp_def, evenProfile, abs_abs, norm_div, Real.norm_eq_abs])
  rw [hasDerivAt_iff_tendsto_slope, slope_fun_def_field]
  simp only [sub_zero]
  exact tendsto_zero_iff_norm_tendsto_zero.mpr hn

private theorem evenProfile_hasDerivAt_deriv_pos {N : ℕ} {Z rho : ℝ → ℝ}
    (hc : Continuous rho)
    (hm : IntegrableOn (fun s : ℝ => s ^ ((N : ℝ) - 1) * rho s) (Ioi 0))
    (hd : ∀ r > 0, HasDerivAt (evenProfile Z) (radialSlope N rho r) r)
    {r : ℝ} (hr : 0 < r) :
    HasDerivAt (deriv (evenProfile Z))
      (-((N : ℝ) - 1) / r * radialSlope N rho r - rho r) r := by
  apply (radialSlope_hasDerivAt hc.measurable hm hr hc.continuousAt).congr_of_eventuallyEq
  filter_upwards [Ioi_mem_nhds hr] with s hs
  exact (hd s (mem_Ioi.mp hs)).deriv

private theorem evenProfile_hasDerivAt_deriv_neg {N : ℕ} {Z rho : ℝ → ℝ}
    (hc : Continuous rho)
    (hm : IntegrableOn (fun s : ℝ => s ^ ((N : ℝ) - 1) * rho s) (Ioi 0))
    (hd : ∀ r > 0, HasDerivAt (evenProfile Z) (radialSlope N rho r) r)
    {r : ℝ} (hr : r < 0) :
    HasDerivAt (deriv (evenProfile Z))
      (-((N : ℝ) - 1) / (-r) * radialSlope N rho (-r) - rho (-r)) r := by
  have hcomp := ((evenProfile_hasDerivAt_deriv_pos hc hm hd (neg_pos.mpr hr)).comp r
    (hasDerivAt_id' r).neg).neg
  have hcneg : HasDerivAt (fun s : ℝ => -deriv (evenProfile Z) (-s))
      (-((N : ℝ) - 1) / (-r) * radialSlope N rho (-r) - rho (-r)) r := by
    apply hcomp.congr_deriv
    ring
  apply hcneg.congr_of_eventuallyEq
  filter_upwards [Iio_mem_nhds hr] with s hs
  have hs0 : s < 0 := mem_Iio.mp hs
  rw [(evenProfile_hasDerivAt_neg hd hs0).deriv,
    (hd (-s) (neg_pos.mpr hs0)).deriv]

private theorem evenProfile_hasDerivAt_deriv_zero {N : ℕ} (hN : 1 ≤ N)
    {Z rho : ℝ → ℝ} (hZ : ContinuousOn Z (Ici (0 : ℝ)))
    (hc : Continuous rho)
    (hm : IntegrableOn (fun s : ℝ => s ^ ((N : ℝ) - 1) * rho s) (Ioi 0))
    (hd : ∀ r > 0, HasDerivAt (evenProfile Z) (radialSlope N rho r) r) :
    HasDerivAt (deriv (evenProfile Z)) (-rho 0 / (N : ℝ)) 0 := by
  have ht := radialSlope_div_tendsto_origin hN hm
    (hc.continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
  have htfull := ht.comp tendsto_abs_nhdsNE_zero
  change Tendsto (fun r : ℝ => radialSlope N rho |r| / |r|)
    (𝓝[≠] 0) (𝓝 (-rho 0 / (N : ℝ))) at htfull
  rw [hasDerivAt_iff_tendsto_slope, slope_fun_def_field,
    (evenProfile_hasDerivAt_zero hN hZ hc hm hd).deriv]
  simp only [sub_zero]
  apply htfull.congr'
  filter_upwards [self_mem_nhdsWithin] with r hr
  have hrne : r ≠ 0 := by simpa only [mem_compl_iff, mem_singleton_iff] using hr
  rcases lt_or_gt_of_ne hrne with hrneg | hrpos
  · rw [(evenProfile_hasDerivAt_neg hd hrneg).deriv,
      abs_of_neg hrneg, div_neg, neg_div]
  · rw [(hd r hrpos).deriv, abs_of_pos hrpos]

/-- The center C2 conclusion follows from continuity and the signed Newton
flux derivative. The actual weak integral consumer below supplies that
positive-radius derivative from its literal convolution equation. -/
theorem evenProfile_contDiff_two_of_newton_flux {N : ℕ} (hN : 1 ≤ N)
    {Z rho : ℝ → ℝ} (hZ : ContinuousOn Z (Ici (0 : ℝ)))
    (hc : Continuous rho)
    (hm : IntegrableOn (fun s : ℝ => s ^ ((N : ℝ) - 1) * rho s) (Ioi 0))
    (hd : ∀ r > 0, HasDerivAt (evenProfile Z) (radialSlope N rho r) r) :
    ContDiff ℝ 2 (evenProfile Z) ∧ HasDerivAt (evenProfile Z) 0 0 ∧
      HasDerivAt (deriv (evenProfile Z)) (-rho 0 / (N : ℝ)) 0 := by
  have hd0 := evenProfile_hasDerivAt_zero hN hZ hc hm hd
  have hd20 := evenProfile_hasDerivAt_deriv_zero hN hZ hc hm hd
  have hdiff : Differentiable ℝ (evenProfile Z) := by
    intro r
    rcases lt_trichotomy r 0 with hr | hr | hr
    · exact (evenProfile_hasDerivAt_neg hd hr).differentiableAt
    · subst r; exact hd0.differentiableAt
    · exact (hd r hr).differentiableAt
  have hdiffderiv : Differentiable ℝ (deriv (evenProfile Z)) := by
    intro r
    rcases lt_trichotomy r 0 with hr | hr | hr
    · exact (evenProfile_hasDerivAt_deriv_neg hc hm hd hr).differentiableAt
    · subst r; exact hd20.differentiableAt
    · exact (evenProfile_hasDerivAt_deriv_pos hc hm hd hr).differentiableAt
  let Q : ℝ → ℝ := fun r => -((N : ℝ) - 1) / r * radialSlope N rho r - rho r
  have hQcont : ∀ r > 0, ContinuousAt Q r := by
    intro r hr
    exact ((continuousAt_const.div continuousAt_id hr.ne').mul
      (radialSlope_hasDerivAt hc.measurable hm hr hc.continuousAt).continuousAt).sub hc.continuousAt
  have hsecondpos : ∀ r > 0, ContinuousAt (deriv (deriv (evenProfile Z))) r := by
    intro r hr
    apply (hQcont r hr).congr_of_eventuallyEq
    filter_upwards [Ioi_mem_nhds hr] with s hs
    exact (evenProfile_hasDerivAt_deriv_pos hc hm hd (mem_Ioi.mp hs)).deriv
  have hratio := radialSlope_div_tendsto_origin hN hm
    (hc.continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
  have hNr : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  have hQlimit : Tendsto Q (𝓝[>] 0) (𝓝 (-rho 0 / (N : ℝ))) := by
    have heq : -((N : ℝ) - 1) * (-rho 0 / (N : ℝ)) - rho 0 = -rho 0 / (N : ℝ) := by
      field_simp [hNr.ne']
      ring
    rw [← heq]
    apply ((hratio.const_mul (-((N : ℝ) - 1))).sub
      (hc.continuousAt.tendsto.mono_left nhdsWithin_le_nhds)).congr'
    exact Eventually.of_forall (fun r => by dsimp only [Q]; ring)
  have hQabs := hQlimit.comp tendsto_abs_nhdsNE_zero
  have hsecondcont : Continuous (deriv (deriv (evenProfile Z))) := by
    apply continuous_iff_continuousAt.mpr
    intro r
    rcases lt_trichotomy r 0 with hr | hr | hr
    · have hcomp : ContinuousAt (fun s : ℝ => deriv (deriv (evenProfile Z)) (-s)) r :=
        (hsecondpos (-r) (neg_pos.mpr hr)).comp continuousAt_id.neg
      apply hcomp.congr_of_eventuallyEq
      filter_upwards [Iio_mem_nhds hr] with s hs
      have hs0 : s < 0 := mem_Iio.mp hs
      rw [(evenProfile_hasDerivAt_deriv_neg hc hm hd hs0).deriv,
        (evenProfile_hasDerivAt_deriv_pos hc hm hd (neg_pos.mpr hs0)).deriv]
    · subst r
      rw [continuousAt_iff_punctured_nhds, hd20.deriv]
      apply hQabs.congr'
      filter_upwards [self_mem_nhdsWithin] with s hs
      change Q |s| = deriv (deriv (evenProfile Z)) s
      have hsne : s ≠ 0 := by simpa only [mem_compl_iff, mem_singleton_iff] using hs
      rcases lt_or_gt_of_ne hsne with hsneg | hspos
      · rw [(evenProfile_hasDerivAt_deriv_neg hc hm hd hsneg).deriv, abs_of_neg hsneg]
      · rw [(evenProfile_hasDerivAt_deriv_pos hc hm hd hspos).deriv, abs_of_pos hspos]
    · exact hsecondpos r hr
  have hderivC1 : ContDiff ℝ 1 (deriv (evenProfile Z)) :=
    contDiff_one_iff_deriv.mpr ⟨hdiffderiv, hsecondcont⟩
  refine ⟨?_, hd0, hd20⟩
  change ContDiff ℝ ((1 : ℕ∞ω) + 1) (evenProfile Z)
  exact contDiff_succ_iff_deriv.mpr ⟨hdiff, by simp, hderivC1⟩

/-- Original weak integral class: actual even C2 regularity and both center
Jacobi derivatives are conclusions. Only the stated continuity, zeroth
weight and literal unchanged Gamma convolution equation are hypotheses. -/
theorem ground_integral_variation_contDiff_two {params : Parameters} {u : Profile params.N}
    (hu : IsGroundState params u) (hN : 3 ≤ params.N) (ha : params.alpha = 2)
    (w : TfcTf000.RadialBoundary.WeakRadialWitness u) (hp2 : params.p < 2)
    (theta : UnitSphere params.N) {sigma : ℝ} {Z : ℝ → ℝ}
    (hZ : WeightedContinuousVariation sigma Z) (hsigma : 0 ≤ sigma)
    (hgamma : (params.N : ℝ) < sigma + ((params.N : ℝ) - 2) * (sourceDensityExponent params - 1))
    (hIntegral : ∀ x : Space params.N, Z ‖x‖ =
      densityPotential params.N 2 (signedSpatialDensity params u Z) x) :
    ContDiff ℝ 2 (evenProfile Z) ∧ HasDerivAt (evenProfile Z) 0 0 ∧
      HasDerivAt (deriv (evenProfile Z))
        (-signedRadialDensity params u theta Z 0 / (params.N : ℝ)) 0 := by
  have hc := signedEvenDensity_continuous hu hp2 theta hZ
  have hm := (signedEvenDensity_moments_integrable hu hN ha w hp2 theta hZ hsigma hgamma).1
  have hd : ∀ r > 0, HasDerivAt (evenProfile Z)
      (radialSlope params.N (signedEvenDensity params u theta Z) r) r :=
    fun r hr => ground_integral_variation_hasDerivAt hu hN ha w hp2 theta hZ hsigma hgamma hIntegral hr
  simpa only [signedEvenDensity, abs_zero] using
    evenProfile_contDiff_two_of_newton_flux (by omega : 1 ≤ params.N) hZ.continuous hc hm hd

/-- The positive-radius physical Jacobi equation is derived from the
literal weak integral equation, not imposed on the weak input. -/
theorem ground_integral_variation_jacobiEquation {params : Parameters} {u : Profile params.N}
    (hu : IsGroundState params u) (hN : 3 ≤ params.N) (ha : params.alpha = 2)
    (w : TfcTf000.RadialBoundary.WeakRadialWitness u) (hp2 : params.p < 2)
    (theta : UnitSphere params.N) {sigma : ℝ} {Z : ℝ → ℝ}
    (hZ : WeightedContinuousVariation sigma Z) (hsigma : 0 ≤ sigma)
    (hgamma : (params.N : ℝ) < sigma + ((params.N : ℝ) - 2) * (sourceDensityExponent params - 1))
    (hIntegral : ∀ x : Space params.N, Z ‖x‖ =
      densityPotential params.N 2 (signedSpatialDensity params u Z) x) :
    JacobiEquation (params.N : ℝ) (radialJacobiCoefficient params u theta) (evenProfile Z) := by
  intro r hr
  rw [(ground_integral_variation_hasDerivAt_deriv hu hN ha w hp2 theta hZ hsigma hgamma hIntegral hr).deriv,
    (ground_integral_variation_hasDerivAt hu hN ha w hp2 theta hZ hsigma hgamma hIntegral hr).deriv,
    evenProfile_of_nonneg Z hr.le]
  simp only [signedEvenDensity, abs_of_pos hr, signedRadialDensity]
  ring

end TfcTf000.NewtonKernelIntegralRegularity
