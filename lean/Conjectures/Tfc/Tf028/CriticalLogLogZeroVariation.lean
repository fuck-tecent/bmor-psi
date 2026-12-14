import Conjectures.Tfc.Tf028.CriticalLogMassPath
import Conjectures.Tfc.Tf028.CriticalLogZeroVariation
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Tactic.Ring

-- Adapted from the Goldbach Proofs TFC v4.32.1 reference archive.

/-!
# True one-sided logarithmic insertion on the density zero set

F045 / TF028, original (4.2). The generic actual zero-set beta moment,
valid for every beta>1, supplies a scalar extension on the insertion side.
The genuine logarithmic jet and same actual mass normalization give its
true slope. Full-class minimality, path legality and the positive tangent
cone derive the sign; no zero-set law or Euler input is supplied.
-/

noncomputable section
open MeasureTheory Filter Set
open scoped Topology ENNReal

namespace TfcTf000.CriticalLog

def logEulerLambda (N : ℕ) (beta : ℝ) (rho : Profile N) : ℝ :=
  2 * logPairEnergy rho - logMu N beta * beta

def logEulerResidual (N : ℕ) (beta : ℝ) (rho : Profile N) : Profile N :=
  fun x => 2 * logPotential rho x - logMu N beta * beta * rho x ^ (beta - 1) -
    logEulerLambda N beta rho

/-- Only the insertion side is subsequently proved equal to the actual
path. Its extension on negative t is used for the scalar derivative only. -/
def zeroMassIndicatorFreeEnergy (N : ℕ) (beta : ℝ) (rho : Profile N)
    (S : Set (Space N)) (t : ℝ) : ℝ :=
  logMu N beta * (indicatorMass S t)⁻¹ ^ beta * (1 + t ^ beta * (lebesgue N).real S) -
    (indicatorMass S t)⁻¹ ^ 2 * logPairEnergy (CriticalProfile.indicatorPerturbation rho S t)

/-- The actual source insertion moment pays the equality on t>=0. -/
theorem DensityClass.zeroMassIndicatorFreeEnergy_eq_actual {N : ℕ}
    {beta : ℝ} (hb : 1 < beta) {rho : Profile N} (hrho : DensityClass N beta rho)
    {S : Set (Space N)} (hS : MeasurableSet S) (hSf : lebesgue N S ≠ ∞)
    (hzero : ∀ᵐ x ∂lebesgue N, x ∈ S → rho x = 0) {t : ℝ} (ht : 0 ≤ t) :
    zeroMassIndicatorFreeEnergy N beta rho S t = massIndicatorFreeEnergy N beta rho S t := by
  have hB := localLq_zero_set_indicator (zero_lt_one.trans hb) hrho.memLp_beta hS hSf hzero ht
  rw [hrho.beta_moment] at hB
  unfold zeroMassIndicatorFreeEnergy massIndicatorFreeEnergy
  rw [hB]

/-- The beta>1 zero-power derivative and actual logarithmic integral jet
give the TRUE slope of the one-sided normalized path extension. -/
theorem DensityClass.zeroMassIndicatorFreeEnergy_hasDerivAt_zero {N : ℕ} (hN : 1 ≤ N)
    {beta : ℝ} (hb : 1 < beta) {rho : Profile N} (hrho : DensityClass N beta rho)
    (hlog : FiniteLogMoment rho) {S : Set (Space N)}
    (hS : MeasurableSet S) (hSf : lebesgue N S ≠ ∞) {R : ℝ}
    (hbounded : ∀ x ∈ S, ‖x‖ ≤ R) :
    HasDerivAt (zeroMassIndicatorFreeEnergy N beta rho S)
      (-2 * (∫ x in S, logPotential rho x ∂lebesgue N) +
        logEulerLambda N beta rho * (lebesgue N).real S) 0 := by
  let m : ℝ := (lebesgue N).real S
  let A : ℝ → ℝ := indicatorMass S
  let c : ℝ → ℝ := fun t => (A t)⁻¹
  let B : ℝ → ℝ := fun t => 1 + t ^ beta * m
  let J : ℝ → ℝ := fun t => logPairEnergy (CriticalProfile.indicatorPerturbation rho S t)
  let IV : ℝ := ∫ x in S, logPotential rho x ∂lebesgue N
  have hAz : A 0 = 1 := by simp only [A, indicatorMass, zero_mul, add_zero]
  have hcz : c 0 = 1 := by simp only [c, hAz, inv_one]
  have hBz : B 0 = 1 := by
    simp only [B, Real.zero_rpow (zero_lt_one.trans hb).ne', zero_mul, add_zero]
  have hJz : J 0 = logPairEnergy rho := by
    simp only [J, CriticalProfile.indicatorPerturbation_zero]
  have hA : HasDerivAt A m 0 := by
    convert (hasDerivAt_const 0 (1 : ℝ)).add ((hasDerivAt_id 0).mul_const m) using 1 <;>
      first | rfl | ring
  have hc : HasDerivAt c (-m) 0 := by
    have h := hA.inv (by rw [hAz]; norm_num)
    convert h using 1 <;> first | rfl | simp only [hAz, one_pow, div_one]
  have hcb : HasDerivAt (fun t => c t ^ beta) (-beta * m) 0 := by
    have h := hc.rpow_const (p := beta) (Or.inl (by rw [hcz]; norm_num))
    convert h using 1 <;> first | rfl | (simp only [hcz, Real.one_rpow, mul_one]; ring)
  have hc2 : HasDerivAt (fun t => c t ^ 2) (-2 * m) 0 := by
    have h := hc.pow 2
    convert h using 1 <;> first | rfl |
      (simp only [hcz, one_pow, Nat.cast_ofNat, one_mul, mul_one]; ring)
  have hpow : HasDerivAt (fun t : ℝ => t ^ beta) 0 0 := by
    simpa only [Real.zero_rpow (sub_pos.mpr hb).ne', mul_zero] using
      (Real.hasDerivAt_rpow_const (x := 0) (p := beta) (Or.inr hb.le))
  have hB : HasDerivAt B 0 0 := by
    convert (hasDerivAt_const 0 (1 : ℝ)).add (hpow.mul_const m) using 1 <;>
      first | rfl | ring
  have hJ : HasDerivAt J (2 * IV) 0 :=
    logPairEnergy_indicator_hasDerivAt_zero hN hb hrho.memLp_one hrho.memLp_beta hlog
      hS hSf hbounded
  have h := ((hcb.mul hB).const_mul (logMu N beta)).sub (hc2.mul hJ)
  have hjet : HasDerivAt
      (fun t : ℝ => logMu N beta * (c t ^ beta * B t) - c t ^ 2 * J t)
      (-2 * IV + logEulerLambda N beta rho * m) 0 := by
    convert h using 1 <;> first | rfl |
      (simp only [hcz, hBz, hJz, logEulerLambda, Real.one_rpow,
        one_pow, one_mul, mul_one, mul_zero]; ring)
  have heq : (fun t : ℝ => logMu N beta * (c t ^ beta * B t) - c t ^ 2 * J t) =
      zeroMassIndicatorFreeEnergy N beta rho S := by
    funext t
    dsimp only [zeroMassIndicatorFreeEnergy, c, A, B, J]
    ring
  rw [heq] at hjet
  exact hjet

/-- Actual insertion legality and full-class comparison give a local
minimum on Ici 0. Negative insertion is never used as a competitor. -/
theorem IsGlobalMaximizer.zeroMassIndicatorFreeEnergy_isLocalMinOn {N : ℕ} (hN : 1 ≤ N)
    {beta : ℝ} (hb : 1 < beta) {rho : Profile N} (hmax : IsGlobalMaximizer N beta rho)
    {S : Set (Space N)} (hS : MeasurableSet S) (hSf : lebesgue N S ≠ ∞) {R : ℝ}
    (hbounded : ∀ x ∈ S, ‖x‖ ≤ R)
    (hzero : ∀ᵐ x ∂lebesgue N, x ∈ S → rho x = 0) :
    IsLocalMinOn (zeroMassIndicatorFreeEnergy N beta rho S) (Ici 0) 0 := by
  have hlog := hmax.1.finite_log_moment hmax.2.1
  have hFz : zeroMassIndicatorFreeEnergy N beta rho S 0 =
      logMu N beta - logPairEnergy rho := by
    simp only [zeroMassIndicatorFreeEnergy, indicatorMass, zero_mul, add_zero, inv_one,
      Real.one_rpow, one_pow, Real.zero_rpow (zero_lt_one.trans hb).ne',
      CriticalProfile.indicatorPerturbation_zero, mul_one, one_mul]
  change ∀ᶠ t in 𝓝[Ici (0 : ℝ)] 0, zeroMassIndicatorFreeEnergy N beta rho S 0 ≤
    zeroMassIndicatorFreeEnergy N beta rho S t
  filter_upwards [(indicatorMass_positive_eventually S).filter_mono nhdsWithin_le_nhds,
    self_mem_nhdsWithin] with t hAt ht
  have ht0 : 0 ≤ t := ht
  have hvnn : NonnegativeAE (CriticalProfile.indicatorPerturbation rho S t) := by
    filter_upwards [hmax.1.nonnegative] with x hx
    change 0 ≤ rho x at hx
    change 0 ≤ rho x + t * CriticalProfile.densityIndicator S x
    exact add_nonneg hx (mul_nonneg ht0 (CriticalProfile.densityIndicator_nonnegative S x))
  obtain ⟨hfnn, hf1, hfb, hmass, _hlog, hfinite, heq⟩ :=
    hmax.1.massIndicatorPath_data hN hb hlog hS hSf hbounded hAt hvnn
  rw [hFz, hmax.1.zeroMassIndicatorFreeEnergy_eq_actual hb hS hSf hzero ht0, heq]
  exact hmax.finite_mass_freeEnergy_minimum hN hb hfnn hf1 hfb hmass hfinite

/-- The one-sided derivative sign is a conclusion of actual local
minimality and the positive tangent cone, not a complementarity premise. -/
theorem IsGlobalMaximizer.zero_log_variation {N : ℕ} (hN : 1 ≤ N)
    {beta : ℝ} (hb : 1 < beta) {rho : Profile N} (hmax : IsGlobalMaximizer N beta rho)
    {S : Set (Space N)} (hS : MeasurableSet S) (hSf : lebesgue N S ≠ ∞) {R : ℝ}
    (hbounded : ∀ x ∈ S, ‖x‖ ≤ R)
    (hzero : ∀ᵐ x ∂lebesgue N, x ∈ S → rho x = 0) :
    0 ≤ -2 * (∫ x in S, logPotential rho x ∂lebesgue N) +
      logEulerLambda N beta rho * (lebesgue N).real S := by
  have hmin := hmax.zeroMassIndicatorFreeEnergy_isLocalMinOn hN hb hS hSf hbounded hzero
  have hjet := hmax.1.zeroMassIndicatorFreeEnergy_hasDerivAt_zero hN hb
    (hmax.1.finite_log_moment hmax.2.1) hS hSf hbounded
  have hcone : (1 : ℝ) ∈ posTangentConeAt (Ici (0 : ℝ)) (0 : ℝ) := by
    apply mem_posTangentConeAt_of_segment_subset
    rw [zero_add, segment_eq_Icc (by norm_num : (0 : ℝ) ≤ 1)]
    intro z hz
    exact hz.1
  have hsign := hmin.hasFDerivWithinAt_nonneg hjet.hasFDerivAt.hasFDerivWithinAt hcone
  simpa only [ContinuousLinearMap.toSpanSingleton_apply_one] using hsign

/-- Actual finite-test integrability and the insertion sign are paid
before the later bounded-set AE exhaustion. -/
theorem IsGlobalMaximizer.zero_log_residual_integral_nonneg {N : ℕ} (hN : 1 ≤ N)
    {beta : ℝ} (hb : 1 < beta) {rho : Profile N} (hmax : IsGlobalMaximizer N beta rho)
    {S : Set (Space N)} (hS : MeasurableSet S) (hSf : lebesgue N S ≠ ∞) {R : ℝ}
    (hbounded : ∀ x ∈ S, ‖x‖ ≤ R)
    (hzero : ∀ᵐ x ∂lebesgue N, x ∈ S → rho x = 0) :
    IntegrableOn (fun x => logEulerLambda N beta rho - 2 * logPotential rho x) S (lebesgue N) ∧
      0 ≤ ∫ x in S, logEulerLambda N beta rho - 2 * logPotential rho x ∂lebesgue N := by
  have hV : IntegrableOn (logPotential rho) S (lebesgue N) :=
    (logMixedPairEnergy_indicator_eq_setPotential hN hb hmax.1.memLp_one hmax.1.memLp_beta
      (hmax.1.finite_log_moment hmax.2.1) hS hSf hbounded).1
  have hconst : IntegrableOn (fun _x : Space N => logEulerLambda N beta rho) S (lebesgue N) :=
    integrableOn_const hSf
  have hI : IntegrableOn (fun x => logEulerLambda N beta rho - 2 * logPotential rho x)
      S (lebesgue N) := hconst.sub (hV.const_mul 2)
  have hIntegral : (∫ x in S, logEulerLambda N beta rho - 2 * logPotential rho x ∂lebesgue N) =
      -2 * (∫ x in S, logPotential rho x ∂lebesgue N) +
        logEulerLambda N beta rho * (lebesgue N).real S := by
    rw [integral_sub hconst (hV.const_mul 2), setIntegral_const, integral_const_mul]
    simp only [smul_eq_mul]
    ring
  refine ⟨hI, ?_⟩
  rw [hIntegral]
  exact hmax.zero_log_variation hN hb hS hSf hbounded hzero

end TfcTf000.CriticalLog
