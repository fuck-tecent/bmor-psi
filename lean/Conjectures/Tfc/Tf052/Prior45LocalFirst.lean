import Conjectures.Tfc.Tf052.Prior45LocalDefs
noncomputable section
open MeasureTheory Filter Set TfcTf000 TfcTf000.CriticalProfile
open scoped Topology ENNReal
namespace TF45

/- Positive level tests adapted from Tf039.CriticalProfileQuotientVariation,
   Tf039.CriticalProfileDensityEuler and Tf039.CriticalProfilePhysicalNormalization
   (Goldbach Proofs, Apache 2.0). Only a local bound for the restoring quotient is used. -/
lemma localIndicator {N:ℕ} {p alpha:ℝ} {rho:Profile N}
    (hrho:DensityClass N (2/p) rho) (hmax:LocalQ p alpha rho)
    {S:Set (Space N)} (hS:MeasurableSet S) (hSf:lebesgue N S ≠ ∞)
    (ht:ContinuousAt (fun t=>localLq (2/p) (indicatorPerturbation rho S t)) 0) :
    ∀ᶠ t in 𝓝 (0:ℝ), NonnegativeAE (indicatorPerturbation rho S t) →
      densityRestoringQuotient p (indicatorPerturbation rho S t) alpha ≤
      densityRestoringQuotient p rho alpha := by
  obtain ⟨δ,hd,hb⟩ := hmax
  have hlim : Tendsto (fun t:ℝ=>massL2 (indicatorPerturbation rho S t-rho)) (𝓝 0) (𝓝 0) := by
    have eq (t:ℝ) : indicatorPerturbation rho S t-rho=P2Mass.amplitude t (densityIndicator S) := by
      rw [indicatorPerturbation,add_sub_cancel_left];rfl
    simp_rw [eq,P2Mass.massL2_amplitude]
    suffices ContinuousAt (fun t:ℝ=>t^2*massL2 (densityIndicator S)) 0 by
      simpa using this.tendsto
    fun_prop
  have hlim' := (ht.tendsto.sub_const 1).abs
  simp only [indicatorPerturbation_zero,hrho.moment_m,sub_self,abs_zero] at hlim'
  filter_upwards [hlim.eventually (gt_mem_nhds hd),hlim'.eventually (gt_mem_nhds hd)] with t h h' ht'
  exact hb _ ht' (hrho.memLp_m.add ((densityIndicator_memLp hS hSf _).const_smul t))
    (hrho.memLp_two.add ((densityIndicator_memLp hS hSf _).const_smul t)) h h'

theorem local_densityVariationSlope_eq_zero {N : ℕ} (hN : 1 ≤ N)
    {p alpha : ℝ} (hp : 1 < p) (ha : 0 < alpha) (haN : alpha < (N : ℝ))
    (hac : alpha < (N : ℝ) * (p - 1)) {rho : Profile N}
    (hrho : DensityClass N (2 / p) rho)
    (hmax : LocalQ p alpha rho)
    {delta M : ℝ} (hd : 0 < delta) (hdM : delta ≤ M)
    {S : Set (Space N)} (hS : MeasurableSet S) (hSf : lebesgue N S ≠ ∞)
    (hlevels : ∀ᵐ x ∂lebesgue N, x ∈ S → delta ≤ rho x ∧ rho x ≤ M) :
    densityVariationSlope N p alpha rho S = 0 := by
  have hlocal : IsLocalMax (fun t=>densityRestoringQuotient p (indicatorPerturbation rho S t) alpha) 0 := by
    have ht := (localLq_indicator_hasDerivAt_zero (div_pos two_pos (zero_lt_one.trans hp))
      hrho.memLp_m hd hdM hS hSf hlevels).continuousAt
    have hsmall : ∀ᶠ t in 𝓝 (0:ℝ), t∈Ioo (-(delta/2)) (delta/2) :=
      Ioo_mem_nhds (by linarith) (half_pos hd)
    change ∀ᶠ t in 𝓝 (0:ℝ), _ ≤ densityRestoringQuotient p (indicatorPerturbation rho S 0) alpha
    rw [indicatorPerturbation_zero]
    filter_upwards [localIndicator hrho hmax hS hSf ht,hsmall] with t hi hs
    exact hi (indicatorPerturbation_nonnegative_of_levels hrho.nonnegative hd hlevels hs)
  have hjet := hrho.restoringQuotient_indicator_hasDerivAt_zero hN hp ha haN hac hd hdM hS hSf hlevels
  exact hlocal.hasDerivAt_eq_zero hjet

theorem local_eulerResidual_integrableOn_and_integral_zero {N : ℕ} (hN : 1 ≤ N)
    {p alpha : ℝ} (hp : 1 < p) (ha : 0 < alpha) (haN : alpha < (N : ℝ))
    (hac : alpha < (N : ℝ) * (p - 1)) {rho : Profile N}
    (hrho : DensityClass N (2 / p) rho)
    (hmax : LocalQ p alpha rho)
    {delta M : ℝ} (hd : 0 < delta) (hdM : delta ≤ M)
    {S : Set (Space N)} (hS : MeasurableSet S) (hSf : lebesgue N S ≠ ∞)
    (hlevels : ∀ᵐ x ∂lebesgue N, x ∈ S → delta ≤ rho x ∧ rho x ≤ M) :
    IntegrableOn (densityEulerResidual N p alpha rho) S (lebesgue N) ∧
      (∫ x in S, densityEulerResidual N p alpha rho x ∂lebesgue N) = 0 := by
  have hp0 : 0 < p := zero_lt_one.trans hp
  have hparams := criticalParameters_isAdmissible hN hp ha haN hac
  have hV := (indicator_mixed_pair_eq_setPotential hparams
    hrho.nonnegative hrho.memLp_m hrho.memLp_two hS hSf).1
  have hpow := positive_level_power_integrableOn (div_pos two_pos hp0)
    hrho.memLp_two.aestronglyMeasurable hd hdM hS hSf hlevels
  have hrhoS : IntegrableOn rho S (lebesgue N) := by
    have h := positive_level_power_integrableOn (by norm_num : (0 : ℝ) < 2)
      hrho.memLp_two.aestronglyMeasurable hd hdM hS hSf hlevels
    simpa only [show (2 : ℝ) - 1 = 1 by norm_num, Real.rpow_one] using h
  let eA : ℝ := p * alpha / ((N : ℝ) * (p - 1))
  let eB : ℝ := 1 - alpha / ((N : ℝ) * (p - 1))
  have hfirst := hpow.const_mul (eA * (2 / p))
  have hsecond := hrhoS.const_mul (eB * 2)
  have hinner : IntegrableOn (fun x =>
      eA * (2 / p) * rho x ^ (2 / p - 1) + eB * 2 * rho x) S (lebesgue N) := by
    convert hfirst.add hsecond using 1; rfl
  have hres := (hV.const_mul 2).sub (hinner.const_mul (rieszDensityEnergy N alpha rho))
  refine ⟨?_, ?_⟩
  · convert hres using 1; rfl
  · have hI : (∫ x in S, densityEulerResidual N p alpha rho x ∂lebesgue N) =
        densityVariationSlope N p alpha rho S := by
      change (∫ x in S, 2 * SmallSetInteraction.densityPotential N alpha rho x -
        rieszDensityEnergy N alpha rho *
          (eA * (2 / p) * rho x ^ (2 / p - 1) + eB * 2 * rho x) ∂lebesgue N) = _
      rw [integral_sub (hV.const_mul 2) (hinner.const_mul (rieszDensityEnergy N alpha rho)),
        integral_const_mul, integral_const_mul, integral_add hfirst hsecond,
        integral_const_mul, integral_const_mul]
      rfl
    exact hI.trans (local_densityVariationSlope_eq_zero hN hp ha haN hac hrho hmax hd hdM hS hSf hlevels)
theorem local_eulerResidual_ae_zero_on_level {N : ℕ} (hN : 1 ≤ N)
    {p alpha : ℝ} (hp : 1 < p) (ha : 0 < alpha) (haN : alpha < (N : ℝ))
    (hac : alpha < (N : ℝ) * (p - 1)) {rho : Profile N}
    (hrho : DensityClass N (2 / p) rho) (hmeas : Measurable rho)
    (hmax : LocalQ p alpha rho) (n : ℕ) :
    ∀ᵐ x ∂lebesgue N, x ∈ positiveLevelSet rho n → densityEulerResidual N p alpha rho x = 0 := by
  let E : Set (Space N) := positiveLevelSet rho n
  have hE : MeasurableSet E := positiveLevelSet_measurable hmeas n
  have hEf : lebesgue N E ≠ ∞ := (positiveLevelSet_measure_lt_top rho n).ne
  have hd := (positiveLevelSet_level_data n).1
  have hdM := (positiveLevelSet_level_data n).2
  have hlevels : ∀ᵐ x ∂lebesgue N, x ∈ E →
      1 / ((n : ℝ) + 1) ≤ rho x ∧ rho x ≤ (n : ℝ) + 1 :=
    Eventually.of_forall fun x hx => hx.2
  have hI : IntegrableOn (densityEulerResidual N p alpha rho) E (lebesgue N) :=
    (local_eulerResidual_integrableOn_and_integral_zero hN hp ha haN hac hrho hmax
      hd hdM hE hEf hlevels).1
  have hzero : densityEulerResidual N p alpha rho =ᵐ[(lebesgue N).restrict E] 0 := by
    apply hI.ae_eq_zero_of_forall_setIntegral_eq_zero
    intro S hS hSf
    have hSE : MeasurableSet (S ∩ E) := hS.inter hE
    have hSEf : lebesgue N (S ∩ E) ≠ ∞ :=
      ((measure_mono inter_subset_right).trans_lt (lt_top_iff_ne_top.mpr hEf)).ne
    have hSElevels : ∀ᵐ x ∂lebesgue N, x ∈ S ∩ E →
        1 / ((n : ℝ) + 1) ≤ rho x ∧ rho x ≤ (n : ℝ) + 1 :=
      Eventually.of_forall fun x hx => hx.2.2
    have hz := (local_eulerResidual_integrableOn_and_integral_zero hN hp ha haN hac hrho hmax
      hd hdM hSE hSEf hSElevels).2
    change (∫ x, densityEulerResidual N p alpha rho x ∂((lebesgue N).restrict E).restrict S) = 0
    rw [Measure.restrict_restrict hS]
    exact hz
  exact (ae_restrict_iff' hE).mp hzero

/-- The countable ACTUAL levels exhaust the positive density set. No AE
equation or limiting optimizer is assumed instead of the original variation. -/
theorem local_densityEuler_on_positive_set {N : ℕ} (hN : 1 ≤ N)
    {p alpha : ℝ} (hp : 1 < p) (ha : 0 < alpha) (haN : alpha < (N : ℝ))
    (hac : alpha < (N : ℝ) * (p - 1)) {rho : Profile N}
    (hrho : DensityClass N (2 / p) rho) (hmeas : Measurable rho)
    (hmax : LocalQ p alpha rho) :
    ∀ᵐ x ∂lebesgue N, 0 < rho x →
      SmallSetInteraction.densityPotential N alpha rho x =
        rieszDensityEnergy N alpha rho *
          ((p * alpha / ((N : ℝ) * (p - 1))) / p * rho x ^ (2 / p - 1) +
            (1 - alpha / ((N : ℝ) * (p - 1))) * rho x) := by
  have hlevels : ∀ᵐ x ∂lebesgue N, ∀ n : ℕ,
      x ∈ positiveLevelSet rho n → densityEulerResidual N p alpha rho x = 0 :=
    ae_all_iff.mpr fun n => local_eulerResidual_ae_zero_on_level hN hp ha haN hac hrho hmeas hmax n
  filter_upwards [hlevels] with x hx
  intro hxpos
  obtain ⟨n, hn⟩ := exists_mem_positiveLevelSet hxpos
  have hz := hx n hn
  change 2 * SmallSetInteraction.densityPotential N alpha rho x -
    rieszDensityEnergy N alpha rho *
      ((p * alpha / ((N : ℝ) * (p - 1))) * (2 / p) * rho x ^ (2 / p - 1) +
        (1 - alpha / ((N : ℝ) * (p - 1))) * 2 * rho x) = 0 at hz
  linear_combination (1 / 2 : ℝ) * hz
theorem local_root_euler {N : ℕ} (hN : 1 ≤ N)
    {p alpha : ℝ} (hp : 1 < p) (ha : 0 < alpha) (haN : alpha < (N : ℝ))
    (hac : alpha < (N : ℝ) * (p - 1)) {rho : Profile N}
    (hrho : DensityClass N (2 / p) rho) (hmeas : Measurable rho)
    (hmax : LocalQ p alpha rho) :
    ∀ᵐ x ∂lebesgue N,
      potential (AlphaZero.zeroParameters N p (2 * p) alpha)
        (densityRoot (N := N) p rho) x * (densityRoot (N := N) p rho x) ^ (p - 1) =
      interaction (AlphaZero.zeroParameters N p (2 * p) alpha)
        (densityRoot (N := N) p rho) *
        (AlphaZero.massExponent (AlphaZero.zeroParameters N p (2 * p) alpha) / p *
          densityRoot (N := N) p rho x +
        AlphaZero.localExponent (AlphaZero.zeroParameters N p (2 * p) alpha) *
          (densityRoot (N := N) p rho x) ^ (2 * p - 1)) := by
  have hp0 : 0 < p := zero_lt_one.trans hp
  have hparams := criticalParameters_isAdmissible hN hp ha haN hac
  have hD : interaction (AlphaZero.zeroParameters N p (2 * p) alpha)
      (densityRoot (N := N) p rho) = rieszDensityEnergy N alpha rho :=
    hrho.root_interaction_eq_pair hparams
  have hpos := local_densityEuler_on_positive_set hN hp ha haN hac hrho hmeas hmax
  rw [AlphaZero.critical_massExponent hN hp alpha,
    AlphaZero.critical_localExponent hN hp alpha]
  filter_upwards [hrho.nonnegative, hpos] with x hxnn hxEuler
  change 0 ≤ rho x at hxnn
  have hw : densityRoot (N := N) p rho x = rho x ^ (1 / p) := by
    simp only [densityRoot, absPow, abs_of_nonneg hxnn]
  by_cases hx : rho x = 0
  · have hwzero : densityRoot (N := N) p rho x = 0 := by
      rw [hw, hx, Real.zero_rpow (one_div_ne_zero hp0.ne')]
    rw [hwzero, Real.zero_rpow (sub_pos.mpr hp).ne',
      Real.zero_rpow (show 2 * p - 1 ≠ 0 by linarith)]
    ring
  · have hxpos : 0 < rho x := lt_of_le_of_ne hxnn (Ne.symm hx)
    have hid := positive_density_root_power_identities hp0 hxpos
    have hfirst : rho x ^ (2 / p - 1) *
        (densityRoot (N := N) p rho x) ^ (p - 1) = densityRoot (N := N) p rho x := by
      simpa only [hw] using hid.1
    have hsecond : rho x * (densityRoot (N := N) p rho x) ^ (p - 1) =
        (densityRoot (N := N) p rho x) ^ (2 * p - 1) := by
      simpa only [hw] using hid.2
    calc
      _ = rieszDensityEnergy N alpha rho *
          ((p * alpha / ((N : ℝ) * (p - 1))) / p * rho x ^ (2 / p - 1) +
            (1 - alpha / ((N : ℝ) * (p - 1))) * rho x) *
          (densityRoot (N := N) p rho x) ^ (p - 1) := by
        rw [densityRoot_potential_eq hp0 hrho.nonnegative alpha x, hxEuler hxpos]
      _ = rieszDensityEnergy N alpha rho *
          ((p * alpha / ((N : ℝ) * (p - 1))) / p *
            (rho x ^ (2 / p - 1) * (densityRoot (N := N) p rho x) ^ (p - 1)) +
          (1 - alpha / ((N : ℝ) * (p - 1))) *
            (rho x * (densityRoot (N := N) p rho x) ^ (p - 1))) := by ring
      _ = _ := by rw [hfirst, hsecond, ← hD]

end TF45
