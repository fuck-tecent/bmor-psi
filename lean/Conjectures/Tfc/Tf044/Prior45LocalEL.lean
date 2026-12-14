import Mathlib
import Conjectures.Tfc.Tf039.CriticalProfilePhysicalNormalization

-- Adapted from Goldbach Proofs Tf045.LocalDefs (Apache-2.0).
section Prior45LocalDefs
noncomputable section
open MeasureTheory Filter Set TfcTf000 TfcTf000.CriticalProfile
open scoped Topology ENNReal
namespace TF45

def LocalQ {N : ℕ} (p alpha : ℝ) (rho : Profile N) : Prop :=
  ∃ δ:ℝ, 0<δ ∧ ∀v:Profile N, NonnegativeAE v →
    MemLp v (ENNReal.ofReal (2/p)) (lebesgue N) → MemLp v 2 (lebesgue N) →
    massL2 (v-rho)<δ → |localLq (2/p) v-1|<δ →
    densityRestoringQuotient p v alpha ≤ densityRestoringQuotient p rho alpha
end TF45
end
end Prior45LocalDefs

-- Adapted from Goldbach Proofs Tf045.LocalFirst (Apache-2.0).
section Prior45LocalFirst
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
end
end Prior45LocalFirst

-- Adapted from Goldbach Proofs Tf045.LocalZero (Apache-2.0).
section Prior45LocalZero
noncomputable section
open MeasureTheory Filter Set TfcTf000 TfcTf000.CriticalProfile
open scoped Topology ENNReal
namespace TF45

variable {N:ℕ} {p alpha:ℝ} {rho:Profile N} {S:Set (Space N)}

/- Zero-density test. The scalar jet at the origin follows the slope argument
   in Tf042.Variation (Goldbach Proofs, Apache 2.0). -/
lemma zeroJet {m:ℝ} (hm:1 < m) (hrho:MemLp rho (ENNReal.ofReal m) (lebesgue N))
    (hS:MeasurableSet S) (hSf:lebesgue N S ≠ ∞) (hZ:∀ x∈S,rho x=0) :
    HasDerivAt (fun t=>localLq m (indicatorPerturbation rho S t)) 0 0 := by
  have h0 := sub_pos.mpr hm
  have hm' := zero_lt_one.trans hm
  have h : HasDerivAt (fun t:ℝ=>|t|^m) 0 0 := by
    rw [hasDerivAt_iff_tendsto_slope_zero]
    simp only [zero_add,abs_zero,Real.zero_rpow hm'.ne',sub_zero,smul_eq_mul]
    rw [tendsto_zero_iff_norm_tendsto_zero]
    have hlim : Tendsto (fun y : ℝ => |y|^(m-1)) (𝓝[≠] 0) (𝓝 0) := by
      simpa only [abs_zero,Real.zero_rpow h0.ne'] using
        ((show Tendsto (fun x : ℝ => x) (𝓝 0) (𝓝 0) from tendsto_id).abs.rpow_const
          (Or.inr (show 0 ≤ m-1 from h0.le))).mono_left (show 𝓝[≠] (0:ℝ) ≤ 𝓝 0 from nhdsWithin_le_nhds)
    apply hlim.congr'
    filter_upwards [self_mem_nhdsWithin] with y hy
    have hy' : y ≠ 0 := hy
    rw [Real.norm_eq_abs,abs_mul,abs_inv,abs_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _),
      Real.rpow_sub_one (abs_ne_zero.mpr hy'),div_eq_inv_mul]
  let c := ∫x,densityIndicator S x ∂lebesgue N
  have h' := (h.mul_const c).const_add (localLq m rho)
  rw [zero_mul] at h'
  apply h'.congr_of_eventuallyEq
  filter_upwards with t
  have hi : Integrable (densityIndicator S) (lebesgue N) :=
    (integrableOn_const hSf).integrable_indicator hS
  unfold localLq c
  rw [←integral_const_mul,←integral_add (finite_power_integrable hm' hrho) (hi.const_mul _)]
  apply integral_congr_ae
  filter_upwards with x
  by_cases hx:x∈S
  · simp [absPow,indicatorPerturbation,densityIndicator,hx,hZ x hx,Real.zero_rpow hm'.ne']
  simp [absPow,indicatorPerturbation,densityIndicator,hx]

lemma zeroResidual (hN:1≤N) (hp:1<p) (hp':p<2) (ha:0<alpha) (haN:alpha<N)
    (hac:alpha<N*(p-1)) (hrho:DensityClass N (2/p) rho) (hmax:LocalQ p alpha rho)
    (hS:MeasurableSet S) (hSf:lebesgue N S ≠ ∞) (hZ:∀x∈S,rho x=0) :
    (∫ x in S, SmallSetInteraction.densityPotential N alpha rho x ∂lebesgue N) ≤ 0 := by
  have hp0 := zero_lt_one.trans hp
  have hparams := criticalParameters_isAdmissible hN hp ha haN hac
  let A := fun t=>localLq (2/p) (indicatorPerturbation rho S t)
  let B := fun t=>massL2 (indicatorPerturbation rho S t)
  let a := p * alpha / ((N:ℝ)*(p-1))
  let b := 1-alpha/((N:ℝ)*(p-1))
  have hA : HasDerivAt A 0 0 := zeroJet ((one_lt_div hp0).mpr hp') hrho.memLp_m hS hSf hZ
  have hB : HasDerivAt B 0 0 := by
    have hh : MemLp rho (ENNReal.ofReal (2:ℝ)) (lebesgue N) := by simpa using hrho.memLp_two
    simpa only [B,localLq,absPow,Real.rpow_two,massL2] using zeroJet (by norm_num : (1:ℝ)<2) hh hS hSf hZ
  have hA0 : A 0 = 1 := by simpa only [A,indicatorPerturbation_zero] using hrho.moment_m
  have hB0 : B 0 = 1 := by simpa only [B,indicatorPerturbation_zero] using hrho.moment_two
  have hd := (hA.rpow_const (p:=a) (Or.inl (by rw [hA0];norm_num))).mul
    (hB.rpow_const (p:=b) (Or.inl (by rw [hB0];norm_num)))
  have hnum := rieszDensityEnergy_indicator_hasDerivAt_zero hparams
    hrho.nonnegative hrho.memLp_m hrho.memLp_two hS hSf
  let F := fun t=>densityRestoringQuotient p (indicatorPerturbation rho S t) alpha
  let J := ∫ x in S, SmallSetInteraction.densityPotential N alpha rho x ∂lebesgue N
  have hdF : HasDerivAt F (2*J) 0 := by
    have hq := hnum.fun_div hd (by simp [hA0,hB0])
    simp only [Pi.mul_apply,zero_mul,mul_zero,add_zero,sub_zero,hA0,hB0,Real.one_rpow,mul_one,one_pow,div_one] at hq
    exact hq
  have H : ∀ᶠ t in 𝓝[>] (0:ℝ), F t ≤ F 0 := by
    filter_upwards [(localIndicator hrho hmax hS hSf hA.continuousAt).filter_mono
      nhdsWithin_le_nhds,self_mem_nhdsWithin] with t ht ht'
    unfold F
    rw [indicatorPerturbation_zero]
    apply ht
    filter_upwards [hrho.nonnegative] with x hx
    exact add_nonneg hx (mul_nonneg (le_of_lt (show 0<t from ht')) (densityIndicator_nonnegative S x))
  have ht := (hasDerivAt_iff_tendsto_slope_zero.mp hdF).mono_left (nhdsGT_le_nhdsNE 0)
  have hle : 2*J ≤ 0 := by
    apply le_of_tendsto ht
    filter_upwards [H,self_mem_nhdsWithin] with t ht ht'
    simpa only [zero_add,smul_eq_mul] using
      mul_nonpos_of_nonneg_of_nonpos (inv_nonneg.mpr (le_of_lt (show 0<t from ht'))) (sub_nonpos.mpr ht)
  exact nonpos_of_mul_nonpos_right hle two_pos
end TF45
end
end Prior45LocalZero

-- Adapted from Goldbach Proofs Tf045.LocalEL (Apache-2.0).
section Prior45LocalEL
noncomputable section
open MeasureTheory Filter Set TfcTf000 TfcTf000.CriticalProfile
open scoped Topology ENNReal
namespace TF45


theorem localPositive {N:ℕ} (hN:1≤N) {p alpha:ℝ} (hp:1<p) (hp':p<2) (ha:0<alpha) (haN:alpha<N)
    (hac:alpha<N*(p-1)) {rho:Profile N} (hrho:DensityClass N (2/p) rho) (hmeas:Measurable rho)
    (hmax:LocalQ p alpha rho) : ∀ᵐ x ∂volume, 0<rho x := by
  have hp0 := zero_lt_one.trans hp
  have : NeZero N := ⟨by omega⟩
  have : IsFiniteMeasureOnCompacts (lebesgue N) := by unfold lebesgue; infer_instance
  let U := SmallSetInteraction.densityPotential N alpha rho
  have hu : ∀ᵐ x ∂lebesgue N, 0<U x := by
    filter_upwards [hrho.root_potential_integrable_ae hN hp ha haN hac] with x hx
    unfold U
    rw [← densityRoot_potential_eq hp0 hrho.nonnegative alpha x]
    let G := fun y:Space N => rieszKernel N alpha (x-y)*absPow (N:=N) p (densityRoot (N:=N) p rho) y
    change 0 < ∫ y, G y ∂lebesgue N
    have hgn (y:Space N) : 0≤G y := mul_nonneg (rieszKernel_nonneg ha haN _) (Real.rpow_nonneg (abs_nonneg _) _)
    refine lt_of_le_of_ne (integral_nonneg hgn) ?_
    intro he
    have hh : G =ᵐ[lebesgue N] 0 := (integral_eq_zero_iff_of_nonneg_ae (.of_forall hgn) hx).mp he.symm
    apply hrho.root_nonzero hp0
    have haw:∀ᵐ y ∂lebesgue N, y≠x := (volume : Measure (Space N)).ae_ne x
    filter_upwards [hh,haw] with y hy hne
    change densityRoot (N:=N) p rho y = 0
    by_contra hn
    exact (mul_pos (rieszKernel_pos_of_ne_zero ha haN (sub_ne_zero.mpr hne.symm)) (Real.rpow_pos_of_pos (abs_pos.mpr hn) p)).ne' hy
  have hball (n:ℕ) : ∀ᵐ x ∂lebesgue N, x ∈ Metric.ball (0:Space N) (n:ℝ) → rho x ≠ 0 := by
    let S := Metric.ball (0:Space N) (n:ℝ) ∩ {x|rho x=0}
    have hS : MeasurableSet S := measurableSet_ball.inter (hmeas (measurableSet_singleton _))
    have hSf : lebesgue N S ≠ ∞ := ((measure_mono (show S ⊆ Metric.ball (0:Space N) (n:ℝ) from inter_subset_left)).trans_lt measure_ball_lt_top).ne
    have hI:IntegrableOn U S (lebesgue N) := (indicator_mixed_pair_eq_setPotential
      (criticalParameters_isAdmissible hN hp ha haN hac) hrho.nonnegative hrho.memLp_m hrho.memLp_two hS hSf).1
    have hn : ∀ᵐ x ∂(lebesgue N).restrict S, 0≤U x := ae_restrict_of_ae (hu.mono fun _ h=>h.le)
    have h0 : U =ᵐ[(lebesgue N).restrict S] 0 :=
      (integral_eq_zero_iff_of_nonneg_ae hn hI).mp (le_antisymm
        (zeroResidual hN hp hp' ha haN hac hrho hmax hS hSf (fun _ hx=>hx.2)) (integral_nonneg_of_ae hn))
    filter_upwards [hu,(ae_restrict_iff' hS).mp h0] with x hx hh
    exact fun h1 h2 => hx.ne' (hh ⟨h1,h2⟩)
  change ∀ᵐ x ∂lebesgue N, 0<rho x
  filter_upwards [ae_all_iff.mpr hball,hrho.nonnegative] with x hx hn
  obtain ⟨n,hn'⟩ := exists_nat_gt ‖x‖
  exact lt_of_le_of_ne hn (hx n (by simpa only [Metric.mem_ball, dist_zero_right] using hn')).symm

theorem localEL {N:ℕ} (hN:1≤N) {p alpha:ℝ} (hp:1<p) (hp':p<2) (ha:0<alpha) (haN:alpha<N)
    (hac:alpha<N*(p-1)) {rho:Profile N} (hrho:DensityClass N (2/p) rho) (hmeas:Measurable rho)
    (hmax:LocalQ p alpha rho) :
    let w := densityRoot (N:=N) p rho
    let params := AlphaZero.zeroParameters N p (2*p) alpha
    let u := criticalPhysicalProfile N p alpha w
    (∀ᵐ x ∂volume, 0<rho x) ∧ IsSolution params u ∧ IsPohozaevCompetitor params u ∧
    AlphaZero.quotient params u = AlphaZero.quotient params w ∧
    p * AlphaZero.localExponent params * massL2 u = AlphaZero.massExponent params * localLq (N:=N) (2*p) u := by
  have hp0:=zero_lt_one.trans hp
  exact ⟨localPositive hN hp hp' ha haN hac hrho hmeas hmax,
     criticalPhysicalProfile_data hN hp ha haN hac (hrho.root_admissible hp0 alpha)
       (densityRoot_nonnegative p rho) (hrho.root_nonzero hp0)
       (hrho.root_massL2 hp0) (hrho.root_localLq hp0)
       (local_root_euler hN hp ha haN hac hrho hmeas hmax)⟩

end TF45
end
end Prior45LocalEL
