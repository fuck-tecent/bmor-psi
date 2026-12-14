import Conjectures.Tfc.Tf026.N07NewtonKernelIntegralRegularity
import Conjectures.Tfc.Tf026.N07NewtonKernelRepresentation
import Mathlib.Analysis.Normed.Group.Bounded
import Mathlib.Tactic

-- Adapted from the Goldbach Proofs TFC v4.32.1 reference archive.

/-!
# Derived derivative weights of the original weak integral Jacobi class

F041 / final corollary. The signed total mass fixes the leading potential
and derivative coefficients. The actual density power tail gives the second
scaled derivative. Compact continuity then converts these finite limits into
all three original finite weights; none of those weights is an input.
-/

noncomputable section

open Set Filter MeasureTheory
open scoped Topology ContDiff

namespace TfcTf000.NewtonKernelIntegralWeights

open TfcTf000.NewtonRadial TfcTf000.NewtonTail TfcTf000.NewtonRepresentation
open TfcTf000.NewtonKernelSpaces TfcTf000.NewtonKernelDensity TfcTf000.NewtonKernelCoefficient
open TfcTf000.NewtonKernelRepresentation TfcTf000.NewtonKernelIntegralRepresentation
open TfcTf000.NewtonKernelIntegralRegularity TfcTf000.NewtonSourceAsymptotics
open TfcTf000.SmallSetInteraction

/-- A finite genuine scaled limit and compact continuity supply the literal
finite source weight. The conclusion is a global bound on the half-line. -/
theorem weighted_bound_of_scaled_tendsto {f : ℝ → ℝ} {d L : ℝ}
    (hd : 0 ≤ d) (hc : ContinuousOn f (Ici (0 : ℝ)))
    (ht : Tendsto (fun r : ℝ => r ^ d * f r) atTop (𝓝 L)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ r ≥ 0, (1 + r) ^ d * |f r| ≤ C := by
  have he : ∀ᶠ r : ℝ in atTop, ‖r ^ d * f r‖ ≤ ‖L‖ + 1 :=
    (ht.norm.eventually (eventually_lt_nhds (lt_add_one ‖L‖))).mono (fun _ h => h.le)
  obtain ⟨R0, hR0⟩ := eventually_atTop.mp he
  let R : ℝ := max R0 1
  have hR1 : 1 ≤ R := le_max_right _ _
  have hR0R : R0 ≤ R := le_max_left _ _
  have hweight : ContinuousOn (fun r : ℝ => (1 + r) ^ d * |f r|) (Icc 0 R) :=
    (((Real.continuous_rpow_const hd).comp (continuous_const.add continuous_id)).continuousOn).mul
      (hc.mono (Icc_subset_Ici_self : Icc (0 : ℝ) R ⊆ Ici 0)).abs
  obtain ⟨C0, hC0⟩ := isCompact_Icc.exists_bound_of_continuousOn hweight
  let C : ℝ := max |C0| ((2 : ℝ) ^ d * (‖L‖ + 1))
  refine ⟨C, (abs_nonneg C0).trans (le_max_left _ _), ?_⟩
  intro r hr
  by_cases hrR : r ≤ R
  · have h := hC0 r ⟨hr, hrR⟩
    have hnn : 0 ≤ (1 + r) ^ d * |f r| :=
      mul_nonneg (Real.rpow_nonneg (by linarith) _) (abs_nonneg _)
    rw [Real.norm_eq_abs, abs_of_nonneg hnn] at h
    exact h.trans ((le_abs_self C0).trans (le_max_left _ _))
  · have hr1 : 1 ≤ r := hR1.trans (le_of_lt (lt_of_not_ge hrR))
    have hrp : 0 < r := zero_lt_one.trans_le hr1
    have hscaled : r ^ d * |f r| ≤ ‖L‖ + 1 := by
      have h := hR0 r (hR0R.trans (le_of_lt (lt_of_not_ge hrR)))
      simpa only [norm_mul, Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg hrp.le _)] using h
    have hp : (1 + r) ^ d ≤ (2 : ℝ) ^ d * r ^ d := by
      calc
        _ ≤ ((2 : ℝ) * r) ^ d :=
          Real.rpow_le_rpow (by linarith) (by linarith) hd
        _ = _ := Real.mul_rpow (by norm_num) hrp.le
    calc
      _ ≤ ((2 : ℝ) ^ d * r ^ d) * |f r| :=
        mul_le_mul_of_nonneg_right hp (abs_nonneg _)
      _ = (2 : ℝ) ^ d * (r ^ d * |f r|) := by ring
      _ ≤ (2 : ℝ) ^ d * (‖L‖ + 1) :=
        mul_le_mul_of_nonneg_left hscaled (Real.rpow_nonneg (by norm_num) _)
      _ ≤ C := le_max_right _ _

private theorem scaled_density_tendsto_zero_of_power_tail {rho : ℝ → ℝ} {d gamma : ℝ}
    (hg : d < gamma)
    (hb : ∃ C R : ℝ, 0 ≤ C ∧ 0 < R ∧ ∀ r ≥ R, ‖rho r‖ ≤ C * r ^ (-gamma)) :
    Tendsto (fun r : ℝ => r ^ d * rho r) atTop (𝓝 0) := by
  obtain ⟨C, R, hC, hR, hbound⟩ := hb
  have hpow : Tendsto (fun r : ℝ => C * r ^ (d - gamma)) atTop (𝓝 0) := by
    simpa only [neg_sub, mul_zero] using (tendsto_rpow_neg_atTop (sub_pos.mpr hg)).const_mul C
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  apply squeeze_zero' (Eventually.of_forall (fun r => norm_nonneg (r ^ d * rho r))) _ hpow
  filter_upwards [eventually_ge_atTop R] with r hr
  have hrp : 0 < r := hR.trans_le hr
  rw [norm_mul, Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg hrp.le _)]
  calc
    _ ≤ r ^ d * (C * r ^ (-gamma)) :=
      mul_le_mul_of_nonneg_left (hbound r hr) (Real.rpow_nonneg hrp.le _)
    _ = C * r ^ (d - gamma) := by
      rw [show d - gamma = d + (-gamma) by ring, Real.rpow_add hrp]
      ring

private theorem signed_radialSlope_scaled_tendsto {N : ℕ} {rho : ℝ → ℝ}
    (hm : IntegrableOn (fun s : ℝ => s ^ ((N : ℝ) - 1) * rho s) (Ioi 0)) :
    Tendsto (fun r : ℝ => r ^ ((N : ℝ) - 1) * radialSlope N rho r) atTop
      (𝓝 (-(∫ s in Ioi (0 : ℝ), s ^ ((N : ℝ) - 1) * rho s))) := by
  apply (radialMass_tendsto_total hm).neg.congr'
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with r hr
  rw [radialSlope_eq_quotient hr]
  field_simp [(Real.rpow_pos_of_pos hr ((N : ℝ) - 1)).ne'] <;> ring

private theorem scaled_second_formula {N : ℕ} {rho : ℝ → ℝ} {r : ℝ} (hr : 0 < r) :
    r ^ (N : ℝ) * (-((N : ℝ) - 1) / r * radialSlope N rho r - rho r) =
      -((N : ℝ) - 1) * (r ^ ((N : ℝ) - 1) * radialSlope N rho r) - r ^ (N : ℝ) * rho r := by
  have hp : r ^ ((N : ℝ) - 1) * r = r ^ (N : ℝ) := by
    calc
      _ = r ^ ((N : ℝ) - 1) * r ^ (1 : ℝ) := by rw [Real.rpow_one]
      _ = _ := by rw [← Real.rpow_add hr, sub_add_cancel]
  rw [← hp]
  field_simp [hr.ne']

/-- The original weak convolution class acquires all three finite source
weights by its actual signed mass and flux limits. No derivative norm or
far-field coefficient is prescribed. -/
theorem ground_integral_variation_toWeightedC2 {params : Parameters} {u : Profile params.N}
    (hu : IsGroundState params u) (hN : 3 ≤ params.N) (ha : params.alpha = 2)
    (w : TfcTf000.RadialBoundary.WeakRadialWitness u) (hp2 : params.p < 2)
    (theta : UnitSphere params.N) {sigma : ℝ} {Z : ℝ → ℝ}
    (hZ : WeightedContinuousVariation sigma Z) (hsigma : 0 ≤ sigma)
    (hgamma : (params.N : ℝ) < sigma + ((params.N : ℝ) - 2) * (sourceDensityExponent params - 1))
    (hIntegral : ∀ x : Space params.N, Z ‖x‖ =
      densityPotential params.N 2 (signedSpatialDensity params u Z) x) :
    WeightedC2Variation ((params.N : ℝ) - 2) (evenProfile Z) := by
  let rho := signedEvenDensity params u theta Z
  have hreg := ground_integral_variation_contDiff_two hu hN ha w hp2 theta hZ hsigma hgamma hIntegral
  obtain ⟨hm, ht⟩ := signedEvenDensity_moments_integrable hu hN ha w hp2 theta hZ hsigma hgamma
  let M : ℝ := ∫ s in Ioi (0 : ℝ), s ^ ((params.N : ℝ) - 1) * rho s
  have hzero : Tendsto (fun r : ℝ => r ^ ((params.N : ℝ) - 2) * evenProfile Z r) atTop
      (𝓝 (M / ((params.N : ℝ) - 2))) := by
    apply (signed_radialPotential_scaled_tendsto hN hm ht).congr'
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with r hr
    rw [evenProfile_of_nonneg Z hr.le,
      ground_integral_variation_eq_radialPotential hu hN ha w hp2 theta hZ hsigma hgamma hIntegral hr]
  have hfirst : Tendsto (fun r : ℝ => r ^ ((params.N : ℝ) - 1) * deriv (evenProfile Z) r) atTop
      (𝓝 (-M)) := by
    apply (signed_radialSlope_scaled_tendsto hm).congr'
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with r hr
    rw [(ground_integral_variation_hasDerivAt hu hN ha w hp2 theta hZ hsigma hgamma hIntegral hr).deriv]
  have hdensity : Tendsto (fun r : ℝ => r ^ (params.N : ℝ) * rho r) atTop (𝓝 0) := by
    apply scaled_density_tendsto_zero_of_power_tail hgamma
    obtain ⟨C, R, hC, hR, hb⟩ := signedRadialDensity_tail_bound hu hN ha w hp2 theta hZ hsigma
    refine ⟨C, R, hC.le, hR, ?_⟩
    intro r hr
    have hrp : 0 < r := hR.trans_le hr
    simpa only [rho, signedEvenDensity, abs_of_pos hrp] using hb r hr
  have hsecond : Tendsto (fun r : ℝ => r ^ (params.N : ℝ) * deriv (deriv (evenProfile Z)) r) atTop
      (𝓝 (((params.N : ℝ) - 1) * M)) := by
    have hlim := (hfirst.const_mul (-((params.N : ℝ) - 1))).sub hdensity
    simp only [neg_mul_neg, sub_zero] at hlim
    apply hlim.congr'
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with r hr
    rw [(ground_integral_variation_hasDerivAt_deriv hu hN ha w hp2 theta hZ hsigma hgamma hIntegral hr).deriv,
      (ground_integral_variation_hasDerivAt hu hN ha w hp2 theta hZ hsigma hgamma hIntegral hr).deriv]
    exact (scaled_second_formula hr).symm
  have hn : (2 : ℝ) < params.N := by exact_mod_cast (by omega : 2 < params.N)
  obtain ⟨C0, hC0, hb0⟩ := weighted_bound_of_scaled_tendsto (by linarith : 0 ≤ (params.N : ℝ) - 2)
    hreg.1.continuous.continuousOn hzero
  obtain ⟨C1, hC1, hb1⟩ := weighted_bound_of_scaled_tendsto (by linarith : 0 ≤ (params.N : ℝ) - 1)
    (hreg.1.continuous_deriv (by norm_num)).continuousOn hfirst
  have hderivC1 : ContDiff ℝ 1 (deriv (evenProfile Z)) :=
    (contDiff_succ_iff_deriv.mp (show ContDiff ℝ ((1 : ℕ∞ω) + 1) (evenProfile Z) from hreg.1)).2.2
  obtain ⟨C2, hC2, hb2⟩ := weighted_bound_of_scaled_tendsto (by linarith : 0 ≤ (params.N : ℝ))
    hderivC1.continuous_deriv_one.continuousOn hsecond
  refine ⟨hreg.1, hreg.2.1.deriv, C0 + C1 + C2, by linarith, ?_⟩
  intro r hr
  refine ⟨(hb0 r hr).trans (by linarith), ?_, ?_⟩
  · have he : ((params.N : ℝ) - 2) + 1 = (params.N : ℝ) - 1 := by ring
    rw [he]
    exact (hb1 r hr).trans (by linarith)
  · have he : ((params.N : ℝ) - 2) + 2 = (params.N : ℝ) := by ring
    rw [he]
    exact (hb2 r hr).trans (by linarith)

end TfcTf000.NewtonKernelIntegralWeights
