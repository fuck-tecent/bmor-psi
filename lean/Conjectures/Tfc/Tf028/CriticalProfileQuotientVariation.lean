import Conjectures.Tfc.Tf028.CriticalProfilePositivePowerJet
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.LocalExtr.Basic

-- Adapted from the Goldbach Proofs TFC v4.32.1 reference archive.

-- Adapted from the Goldbach Proofs TFC v4.32.1 reference archive.
-- Archive SHA-256 b1f082414b94cc6c0210d0cf51048eb5cbfed47415b2aca43a0674907a70a9e0.


/-!
# Actual quotient stationarity on the original finite positive levels

F042 / TF029, original Section 1, (1.4). The numerator and both moments
have their TRUE integral jets. The exact original restoring denominator
therefore has a true quotient jet. Its local maximum is derived from the
literal full nonradial density supremum, through actual path legality and
the paid two-moment normalization. Stationarity is a conclusion, never an
input. Every positive exponent, including m=2/p<1, is retained. The local
potential and negative level power are integrable before the set-integral
Euler residual is used. This supporting consumer asserts no original
physical ground or nonvacuous limiting attainment.
-/

noncomputable section
open MeasureTheory Filter Set
open scoped Topology ENNReal

namespace TfcTf000.CriticalProfile

theorem indicatorPerturbation_zero {N : ℕ} (rho : Profile N) (S : Set (Space N)) :
    indicatorPerturbation rho S 0 = rho := by
  simp only [indicatorPerturbation, zero_smul, add_zero]

/-- No variation on a zero density is differentiated. The actual finite
positive-level path stays nonnegative on a two-sided interval about zero. -/
theorem indicatorPerturbation_nonnegative_of_levels {N : ℕ} {rho : Profile N}
    (hnn : NonnegativeAE rho) {delta M : ℝ} (hd : 0 < delta)
    {S : Set (Space N)}
    (hlevels : ∀ᵐ x ∂lebesgue N, x ∈ S → delta ≤ rho x ∧ rho x ≤ M)
    {t : ℝ} (ht : t ∈ Ioo (-(delta / 2)) (delta / 2)) :
    NonnegativeAE (indicatorPerturbation rho S t) := by
  classical
  filter_upwards [hnn, hlevels] with x hx hxlevels
  by_cases hxS : x ∈ S
  · have hpos : 0 < rho x + t := by
      have hlo := (hxlevels hxS).1
      have htlo := ht.1
      linarith
    simpa only [indicatorPerturbation, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
      densityIndicator, indicator_of_mem hxS, mul_one] using hpos.le
  · simpa only [indicatorPerturbation, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
      densityIndicator, indicator_of_notMem hxS, mul_zero, add_zero] using hx

/-- Genuine finite-set integrability of the level derivative power. This
also pays negative r-1; no global L1 or zero-density derivative is needed. -/
theorem positive_level_power_integrableOn {N : ℕ} {r : ℝ} (hr : 0 < r)
    {rho : Profile N} (hrho : AEStronglyMeasurable rho (lebesgue N))
    {delta M : ℝ} (hd : 0 < delta) (hdM : delta ≤ M)
    {S : Set (Space N)} (hS : MeasurableSet S) (hSf : lebesgue N S ≠ ∞)
    (hlevels : ∀ᵐ x ∂lebesgue N, x ∈ S → delta ≤ rho x ∧ rho x ≤ M) :
    IntegrableOn (fun x => rho x ^ (r - 1)) S (lebesgue N) := by
  classical
  let g : Profile N := S.indicator (fun x => r * rho x ^ (r - 1))
  let bound : Profile N := S.indicator (fun _ => positivePowerBound r delta M)
  have hgmeas : AEStronglyMeasurable g (lebesgue N) := by
    have hm : AEMeasurable (fun x : Space N => r * rho x ^ (r - 1)) (lebesgue N) := by
      convert aemeasurable_const.mul (hrho.aemeasurable.pow_const (r - 1)) using 1 <;> rfl
    exact (hm.indicator hS).aestronglyMeasurable
  have hboundI : Integrable bound (lebesgue N) :=
    (integrableOn_const hSf).integrable_indicator hS
  have hbound : ∀ᵐ x ∂lebesgue N, ‖g x‖ ≤ bound x := by
    filter_upwards [hlevels] with x hx
    by_cases hxS : x ∈ S
    · have hlo : delta / 2 ≤ rho x := by linarith [(hx hxS).1]
      have hhi : rho x ≤ M + delta / 2 := by linarith [(hx hxS).2]
      simpa only [g, bound, indicator_of_mem hxS] using
        positive_power_derivative_bound hr hd hdM hlo hhi
    · simp only [g, bound, indicator_of_notMem hxS, norm_zero, le_refl]
  have hscaled : IntegrableOn (fun x => r * rho x ^ (r - 1)) S (lebesgue N) :=
    (integrable_indicator_iff hS).mp (hboundI.mono' hgmeas hbound)
  exact (integrable_const_mul_iff (isUnit_iff_ne_zero.mpr hr.ne') _).mp hscaled

/-- Literal derivative value of the original density restoring quotient. -/
def densityVariationSlope (N : ℕ) (p alpha : ℝ) (rho : Profile N) (S : Set (Space N)) : ℝ :=
  2 * (∫ x in S, SmallSetInteraction.densityPotential N alpha rho x ∂lebesgue N) -
    rieszDensityEnergy N alpha rho *
      ((p * alpha / ((N : ℝ) * (p - 1))) * (2 / p) *
          (∫ x in S, rho x ^ (2 / p - 1) ∂lebesgue N) +
        (1 - alpha / ((N : ℝ) * (p - 1))) * 2 * (∫ x in S, rho x ∂lebesgue N))

/-- Actual numerator, two-power and m-power derivatives give the TRUE
derivative of the original two-moment quotient, with both denominator terms. -/
theorem DensityClass.restoringQuotient_indicator_hasDerivAt_zero {N : ℕ} (hN : 1 ≤ N)
    {p alpha : ℝ} (hp : 1 < p) (ha : 0 < alpha) (haN : alpha < (N : ℝ))
    (hac : alpha < (N : ℝ) * (p - 1)) {rho : Profile N}
    (hrho : DensityClass N (2 / p) rho) {delta M : ℝ} (hd : 0 < delta) (hdM : delta ≤ M)
    {S : Set (Space N)} (hS : MeasurableSet S) (hSf : lebesgue N S ≠ ∞)
    (hlevels : ∀ᵐ x ∂lebesgue N, x ∈ S → delta ≤ rho x ∧ rho x ≤ M) :
    HasDerivAt (fun t => densityRestoringQuotient p (indicatorPerturbation rho S t) alpha)
      (densityVariationSlope N p alpha rho S) 0 := by
  have hp0 : 0 < p := zero_lt_one.trans hp
  have hparams := criticalParameters_isAdmissible hN hp ha haN hac
  let A : ℝ → ℝ := fun t => localLq (2 / p) (indicatorPerturbation rho S t)
  let B : ℝ → ℝ := fun t => massL2 (indicatorPerturbation rho S t)
  let IA : ℝ := ∫ x in S, rho x ^ (2 / p - 1) ∂lebesgue N
  let IB : ℝ := ∫ x in S, rho x ∂lebesgue N
  let eA : ℝ := p * alpha / ((N : ℝ) * (p - 1))
  let eB : ℝ := 1 - alpha / ((N : ℝ) * (p - 1))
  have hA : HasDerivAt A ((2 / p) * IA) 0 :=
    localLq_indicator_hasDerivAt_zero (div_pos two_pos hp0) hrho.memLp_m hd hdM hS hSf hlevels
  have hB : HasDerivAt B (2 * IB) 0 := by
    have hmem : MemLp rho (ENNReal.ofReal (2 : ℝ)) (lebesgue N) := by
      simpa only [ENNReal.ofReal_ofNat] using hrho.memLp_two
    have hraw := localLq_indicator_hasDerivAt_zero (by norm_num : (0 : ℝ) < 2)
      hmem hd hdM hS hSf hlevels
    have hfun : B = fun t : ℝ => localLq (2 : ℝ) (indicatorPerturbation rho S t) := by
      funext t
      simp only [B, massL2, localLq, absPow, Real.rpow_two]
    rw [hfun]
    simpa only [IB, show (2 : ℝ) - 1 = 1 by norm_num, Real.rpow_one] using hraw
  have hAz : A 0 = 1 := by
    simpa only [A, indicatorPerturbation_zero] using hrho.moment_m
  have hBz : B 0 = 1 := by
    simpa only [B, indicatorPerturbation_zero] using hrho.moment_two
  have hAp : HasDerivAt (fun t => A t ^ eA) (eA * (2 / p) * IA) 0 := by
    have h := hA.rpow_const (p := eA) (Or.inl (by rw [hAz]; norm_num))
    convert h using 1 <;> first | rfl | (simp only [hAz, Real.one_rpow, mul_one]; ring)
  have hBp : HasDerivAt (fun t => B t ^ eB) (eB * 2 * IB) 0 := by
    have h := hB.rpow_const (p := eB) (Or.inl (by rw [hBz]; norm_num))
    convert h using 1 <;> first | rfl | (simp only [hBz, Real.one_rpow, mul_one]; ring)
  let den : ℝ → ℝ := fun t => A t ^ eA * B t ^ eB
  have hden : HasDerivAt den (eA * (2 / p) * IA + eB * 2 * IB) 0 := by
    convert hAp.mul hBp using 1 <;> first | rfl |
      simp only [hAz, hBz, Real.one_rpow, mul_one, one_mul]
  have hdenz : den 0 = 1 := by simp only [den, hAz, hBz, Real.one_rpow, one_mul]
  have hnum := rieszDensityEnergy_indicator_hasDerivAt_zero hparams
    hrho.nonnegative hrho.memLp_m hrho.memLp_two hS hSf
  have hquot := hnum.fun_div hden (by rw [hdenz]; norm_num)
  change HasDerivAt
    (fun t => densityRestoringQuotient p (indicatorPerturbation rho S t) alpha) _ 0 at hquot
  simpa only [densityVariationSlope, indicatorPerturbation_zero, hdenz, mul_one,
    one_pow, div_one, eA, eB, IA, IB] using hquot

/-- The ACTUAL full-class maximizer makes the legal original quotient
locally maximal. Neither stationarity nor a maximizing limit is assumed. -/
theorem DensityClass.restoringQuotient_indicator_isLocalMax {N : ℕ} (hN : 1 ≤ N)
    {p alpha : ℝ} (hp : 1 < p) (ha : 0 < alpha) (haN : alpha < (N : ℝ))
    (hac : alpha < (N : ℝ) * (p - 1)) {rho : Profile N}
    (hrho : DensityClass N (2 / p) rho)
    (hmax : rieszDensityEnergy N alpha rho = unitDensitySupremum N p alpha)
    {delta M : ℝ} (hd : 0 < delta) {S : Set (Space N)}
    (hS : MeasurableSet S) (hSf : lebesgue N S ≠ ∞)
    (hlevels : ∀ᵐ x ∂lebesgue N, x ∈ S → delta ≤ rho x ∧ rho x ≤ M) :
    IsLocalMax (fun t => densityRestoringQuotient p (indicatorPerturbation rho S t) alpha) 0 := by
  have hparams := criticalParameters_isAdmissible hN hp ha haN hac
  have hnum := rieszDensityEnergy_indicator_hasDerivAt_zero hparams
    hrho.nonnegative hrho.memLp_m hrho.memLp_two hS hSf
  have hE0 : 0 < rieszDensityEnergy N alpha (indicatorPerturbation rho S 0) := by
    rw [indicatorPerturbation_zero]
    exact hrho.rieszDensityEnergy_pos hN hp ha haN hac
  have hEpos : ∀ᶠ t in 𝓝 (0 : ℝ), 0 <
      rieszDensityEnergy N alpha (indicatorPerturbation rho S t) :=
    hnum.continuousAt.tendsto.eventually (lt_mem_nhds hE0)
  have hsmall : ∀ᶠ t in 𝓝 (0 : ℝ), t ∈ Ioo (-(delta / 2)) (delta / 2) :=
    Ioo_mem_nhds (by linarith) (half_pos hd)
  have hzero : densityRestoringQuotient p (indicatorPerturbation rho S 0) alpha =
      unitDensitySupremum N p alpha := by
    simp only [densityRestoringQuotient, indicatorPerturbation_zero,
      AlphaZero.criticalTrialDenominator, hrho.moment_m, hrho.moment_two,
      Real.one_rpow, one_mul, div_one]
    exact hmax
  change ∀ᶠ t in 𝓝 (0 : ℝ), densityRestoringQuotient p (indicatorPerturbation rho S t) alpha ≤
    densityRestoringQuotient p (indicatorPerturbation rho S 0) alpha
  filter_upwards [hsmall, hEpos] with t ht hEt
  have hNN := indicatorPerturbation_nonnegative_of_levels hrho.nonnegative hd hlevels ht
  have hm : MemLp (indicatorPerturbation rho S t) (ENNReal.ofReal (2 / p)) (lebesgue N) :=
    hrho.memLp_m.add ((densityIndicator_memLp hS hSf _).const_smul t)
  have h2 : MemLp (indicatorPerturbation rho S t) 2 (lebesgue N) :=
    hrho.memLp_two.add ((densityIndicator_memLp hS hSf 2).const_smul t)
  obtain ⟨hApos, hBpos, tau, htau, hrestored⟩ :=
    partial_density_normalizing_trial hN hp ha haN hac hNN hm h2 hEt
  rw [hzero]
  calc
    densityRestoringQuotient p (indicatorPerturbation rho S t) alpha =
        rieszDensityEnergy N alpha tau := hrestored.symm
    _ ≤ unitDensitySupremum N p alpha := htau.rieszDensityEnergy_le_supremum hN hp ha haN hac

/-- Fermat's theorem is applied only AFTER the actual original quotient
jet and actual full-class local maximum have both been proved. -/
theorem DensityClass.densityVariationSlope_eq_zero {N : ℕ} (hN : 1 ≤ N)
    {p alpha : ℝ} (hp : 1 < p) (ha : 0 < alpha) (haN : alpha < (N : ℝ))
    (hac : alpha < (N : ℝ) * (p - 1)) {rho : Profile N}
    (hrho : DensityClass N (2 / p) rho)
    (hmax : rieszDensityEnergy N alpha rho = unitDensitySupremum N p alpha)
    {delta M : ℝ} (hd : 0 < delta) (hdM : delta ≤ M)
    {S : Set (Space N)} (hS : MeasurableSet S) (hSf : lebesgue N S ≠ ∞)
    (hlevels : ∀ᵐ x ∂lebesgue N, x ∈ S → delta ≤ rho x ∧ rho x ≤ M) :
    densityVariationSlope N p alpha rho S = 0 := by
  have hlocal := hrho.restoringQuotient_indicator_isLocalMax hN hp ha haN hac hmax hd hS hSf hlevels
  have hjet := hrho.restoringQuotient_indicator_hasDerivAt_zero hN hp ha haN hac hd hdM hS hSf hlevels
  exact hlocal.hasDerivAt_eq_zero hjet

/-- The literal density Euler residual, before positive-level exhaustion. -/
def densityEulerResidual (N : ℕ) (p alpha : ℝ) (rho : Profile N) : Profile N := fun x =>
  2 * SmallSetInteraction.densityPotential N alpha rho x -
    rieszDensityEnergy N alpha rho *
      ((p * alpha / ((N : ℝ) * (p - 1))) * (2 / p) * rho x ^ (2 / p - 1) +
        (1 - alpha / ((N : ℝ) * (p - 1))) * 2 * rho x)

/-- Actual integrability and zero set integral of the source Euler residual
on EVERY finite measurable positive level subset; no Euler premise. -/
theorem DensityClass.eulerResidual_integrableOn_and_integral_zero {N : ℕ} (hN : 1 ≤ N)
    {p alpha : ℝ} (hp : 1 < p) (ha : 0 < alpha) (haN : alpha < (N : ℝ))
    (hac : alpha < (N : ℝ) * (p - 1)) {rho : Profile N}
    (hrho : DensityClass N (2 / p) rho)
    (hmax : rieszDensityEnergy N alpha rho = unitDensitySupremum N p alpha)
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
    convert hfirst.add hsecond using 1 <;> rfl
  have hres := (hV.const_mul 2).sub (hinner.const_mul (rieszDensityEnergy N alpha rho))
  refine ⟨?_, ?_⟩
  · convert hres using 1 <;> rfl
  · have hI : (∫ x in S, densityEulerResidual N p alpha rho x ∂lebesgue N) =
        densityVariationSlope N p alpha rho S := by
      change (∫ x in S, 2 * SmallSetInteraction.densityPotential N alpha rho x -
        rieszDensityEnergy N alpha rho *
          (eA * (2 / p) * rho x ^ (2 / p - 1) + eB * 2 * rho x) ∂lebesgue N) = _
      rw [integral_sub (hV.const_mul 2) (hinner.const_mul (rieszDensityEnergy N alpha rho)),
        integral_const_mul, integral_const_mul, integral_add hfirst hsecond,
        integral_const_mul, integral_const_mul]
      rfl
    exact hI.trans (hrho.densityVariationSlope_eq_zero hN hp ha haN hac hmax hd hdM hS hSf hlevels)

end TfcTf000.CriticalProfile
