import Conjectures.Tfc.Tf028.CriticalLogLogVariation
import Conjectures.Tfc.Tf028.CriticalProfileQuotientVariation
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Tactic.Ring

-- Adapted from the Goldbach Proofs TFC v4.32.1 reference archive.

/-!
# True mass-normalized logarithmic variation and positive-level stationarity

F045 / TF028, original (4.1)-(4.2). The internal indicator path is
normalized by its actual mass. Genuine L1/Lbeta and logarithmic moments
pay its far finiteness before the full mass-one free-energy comparison.
The actual beta and logarithmic integral jets give its true derivative.
Local minimality and positive-level stationarity are conclusions. No
height, support, density L2, row finiteness or Euler premise is added.
-/

noncomputable section
open MeasureTheory Filter Set
open scoped Topology ENNReal

namespace TfcTf000.CriticalLog

local instance (N : ℕ) : SFinite (lebesgue N) := by
  unfold lebesgue
  infer_instance

def indicatorMass {N : ℕ} (S : Set (Space N)) (t : ℝ) : ℝ :=
  1 + t * (lebesgue N).real S

def massIndicatorPath {N : ℕ} (rho : Profile N) (S : Set (Space N)) (t : ℝ) : Profile N :=
  P2Mass.amplitude (indicatorMass S t)⁻¹ (CriticalProfile.indicatorPerturbation rho S t)

/-- The local scalar extension agrees with the actual free energy on the
positive-mass interval. No legality outside that interval is asserted. -/
def massIndicatorFreeEnergy (N : ℕ) (beta : ℝ) (rho : Profile N)
    (S : Set (Space N)) (t : ℝ) : ℝ :=
  logMu N beta * (indicatorMass S t)⁻¹ ^ beta *
      localLq beta (CriticalProfile.indicatorPerturbation rho S t) -
    (indicatorMass S t)⁻¹ ^ 2 * logPairEnergy (CriticalProfile.indicatorPerturbation rho S t)

/-- The weighted moment is proved by the literal finite-set addition. -/
theorem indicatorPerturbation_log_moment {N : ℕ} {rho : Profile N}
    (hlog : FiniteLogMoment rho) {S : Set (Space N)}
    (hS : MeasurableSet S) (hSf : lebesgue N S ≠ ∞) {R : ℝ}
    (hbounded : ∀ x ∈ S, ‖x‖ ≤ R) (t : ℝ) :
    FiniteLogMoment (CriticalProfile.indicatorPerturbation rho S t) := by
  have hb := densityIndicator_finite_log_moment hS hSf hbounded
  apply (hlog.add (hb.const_mul t)).congr
  apply Eventually.of_forall
  intro x
  change Real.log (2 + ‖x‖) * rho x +
      t * (Real.log (2 + ‖x‖) * CriticalProfile.densityIndicator S x) =
    Real.log (2 + ‖x‖) * (rho x + t * CriticalProfile.densityIndicator S x)
  ring

theorem indicatorMass_positive_eventually {N : ℕ} (S : Set (Space N)) :
    ∀ᶠ t in 𝓝 (0 : ℝ), 0 < indicatorMass S t := by
  have hc : Continuous (indicatorMass S) :=
    continuous_const.add (continuous_id.mul_const ((lebesgue N).real S))
  exact hc.continuousAt.tendsto.eventually (lt_mem_nhds (by
    simp only [indicatorMass, zero_mul, add_zero]
    exact zero_lt_one))

theorem massIndicatorPath_zero {N : ℕ} (rho : Profile N) (S : Set (Space N)) :
    massIndicatorPath rho S 0 = rho := by
  funext x
  simp only [massIndicatorPath, indicatorMass, zero_mul, add_zero, inv_one,
    CriticalProfile.indicatorPerturbation_zero, P2Mass.amplitude, one_mul]

/-- The actual legal mass-one path and all required finiteness are paid
before it is used as a full-class free-energy competitor. -/
theorem DensityClass.massIndicatorPath_data {N : ℕ} (hN : 1 ≤ N)
    {beta : ℝ} (hb : 1 < beta) {rho : Profile N} (hrho : DensityClass N beta rho)
    (hlog : FiniteLogMoment rho) {S : Set (Space N)}
    (hS : MeasurableSet S) (hSf : lebesgue N S ≠ ∞) {R : ℝ}
    (hbounded : ∀ x ∈ S, ‖x‖ ≤ R) {t : ℝ}
    (hA : 0 < indicatorMass S t)
    (hvnn : NonnegativeAE (CriticalProfile.indicatorPerturbation rho S t)) :
    NonnegativeAE (massIndicatorPath rho S t) ∧
      MemLp (massIndicatorPath rho S t) 1 (lebesgue N) ∧
      MemLp (massIndicatorPath rho S t) (ENNReal.ofReal beta) (lebesgue N) ∧
      (∫ x, massIndicatorPath rho S t x ∂lebesgue N) = 1 ∧
      FiniteLogMoment (massIndicatorPath rho S t) ∧
      FiniteFarEnergy (massIndicatorPath rho S t) ∧
      massIndicatorFreeEnergy N beta rho S t =
        logMu N beta * localLq beta (massIndicatorPath rho S t) -
          logPairEnergy (massIndicatorPath rho S t) := by
  let v : Profile N := CriticalProfile.indicatorPerturbation rho S t
  let c : ℝ := (indicatorMass S t)⁻¹
  have hc : 0 < c := inv_pos.mpr hA
  have hv1 : MemLp v 1 (lebesgue N) :=
    hrho.memLp_one.add ((CriticalProfile.densityIndicator_memLp hS hSf 1).const_smul t)
  have hvb : MemLp v (ENNReal.ofReal beta) (lebesgue N) :=
    hrho.memLp_beta.add ((CriticalProfile.densityIndicator_memLp hS hSf _).const_smul t)
  have hvl : FiniteLogMoment v := indicatorPerturbation_log_moment hlog hS hSf hbounded t
  have hfnn : NonnegativeAE (massIndicatorPath rho S t) := by
    filter_upwards [hvnn] with x hx
    change 0 ≤ v x at hx
    change 0 ≤ c * v x
    exact mul_nonneg hc.le hx
  have hf1 : MemLp (massIndicatorPath rho S t) 1 (lebesgue N) := hv1.const_mul c
  have hfb : MemLp (massIndicatorPath rho S t) (ENNReal.ofReal beta) (lebesgue N) :=
    hvb.const_mul c
  have hbI : Integrable (CriticalProfile.densityIndicator S) (lebesgue N) :=
    memLp_one_iff_integrable.mp (CriticalProfile.densityIndicator_memLp hS hSf 1)
  have hbi : (∫ x, CriticalProfile.densityIndicator S x ∂lebesgue N) =
      (lebesgue N).real S := by
    rw [CriticalProfile.densityIndicator, integral_indicator hS, setIntegral_const]
    simp only [smul_eq_mul, mul_one]
  have hvi : (∫ x, v x ∂lebesgue N) = indicatorMass S t := by
    calc
      _ = (∫ x, rho x ∂lebesgue N) +
          (∫ x, t * CriticalProfile.densityIndicator S x ∂lebesgue N) :=
        integral_add (memLp_one_iff_integrable.mp hrho.memLp_one) (hbI.const_mul t)
      _ = _ := by rw [hrho.mass, integral_const_mul, hbi]; rfl
  have hfi : (∫ x, massIndicatorPath rho S t x ∂lebesgue N) = 1 := by
    change (∫ x, (indicatorMass S t)⁻¹ * v x ∂lebesgue N) = 1
    rw [integral_const_mul, hvi, inv_mul_cancel₀ hA.ne']
  have hfl : FiniteLogMoment (massIndicatorPath rho S t) := by
    apply (hvl.const_mul c).congr
    exact Eventually.of_forall fun x => by
      change c * (Real.log (2 + ‖x‖) * v x) = Real.log (2 + ‖x‖) * (c * v x)
      ring
  have hfI : Integrable (massIndicatorPath rho S t) (lebesgue N) :=
    memLp_one_iff_integrable.mp hf1
  have hfFar : FiniteFarEnergy (massIndicatorPath rho S t) :=
    finite_far_of_pair_integrable hfnn
      (far_pair_integrable_of_log_moments hfI hfI hfl hfl)
  refine ⟨hfnn, hf1, hfb, hfi, hfl, hfFar, ?_⟩
  simp only [massIndicatorPath,
    P2Mass.localLq_amplitude beta (CriticalProfile.indicatorPerturbation rho S t)
      (inv_pos.mpr hA).le, logPairEnergy_amplitude, massIndicatorFreeEnergy]
  ring

/-- The TRUE moment and log-pair jets give the derivative of the exact
locally legal mass-one free-energy path. -/
theorem DensityClass.massIndicatorFreeEnergy_hasDerivAt_zero {N : ℕ} (hN : 1 ≤ N)
    {beta : ℝ} (hb : 1 < beta) {rho : Profile N} (hrho : DensityClass N beta rho)
    (hlog : FiniteLogMoment rho) {delta M : ℝ} (hd : 0 < delta) (hdM : delta ≤ M)
    {S : Set (Space N)} (hS : MeasurableSet S) (hSf : lebesgue N S ≠ ∞) {R : ℝ}
    (hbounded : ∀ x ∈ S, ‖x‖ ≤ R)
    (hlevels : ∀ᵐ x ∂lebesgue N, x ∈ S → delta ≤ rho x ∧ rho x ≤ M) :
    HasDerivAt (massIndicatorFreeEnergy N beta rho S)
      (logMu N beta * beta * (∫ x in S, rho x ^ (beta - 1) ∂lebesgue N) -
        2 * (∫ x in S, logPotential rho x ∂lebesgue N) +
        (2 * logPairEnergy rho - logMu N beta * beta) * (lebesgue N).real S) 0 := by
  let m : ℝ := (lebesgue N).real S
  let A : ℝ → ℝ := indicatorMass S
  let c : ℝ → ℝ := fun t => (A t)⁻¹
  let B : ℝ → ℝ := fun t => localLq beta (CriticalProfile.indicatorPerturbation rho S t)
  let J : ℝ → ℝ := fun t => logPairEnergy (CriticalProfile.indicatorPerturbation rho S t)
  let IB : ℝ := ∫ x in S, rho x ^ (beta - 1) ∂lebesgue N
  let IV : ℝ := ∫ x in S, logPotential rho x ∂lebesgue N
  have hAz : A 0 = 1 := by simp only [A, indicatorMass, zero_mul, add_zero]
  have hcz : c 0 = 1 := by simp only [c, hAz, inv_one]
  have hBz : B 0 = 1 := by
    simpa only [B, CriticalProfile.indicatorPerturbation_zero] using hrho.beta_moment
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
  have hB : HasDerivAt B (beta * IB) 0 :=
    CriticalProfile.localLq_indicator_hasDerivAt_zero (zero_lt_one.trans hb)
      hrho.memLp_beta hd hdM hS hSf hlevels
  have hJ : HasDerivAt J (2 * IV) 0 :=
    logPairEnergy_indicator_hasDerivAt_zero hN hb hrho.memLp_one hrho.memLp_beta hlog
      hS hSf hbounded
  have h := ((hcb.mul hB).const_mul (logMu N beta)).sub (hc2.mul hJ)
  have hjet : HasDerivAt
      (fun t : ℝ => logMu N beta * (c t ^ beta * B t) - c t ^ 2 * J t)
      (logMu N beta * beta * IB - 2 * IV +
        (2 * logPairEnergy rho - logMu N beta * beta) * m) 0 := by
    convert h using 1 <;> first | rfl |
      (simp only [hcz, hBz, hJz, Real.one_rpow, one_pow, one_mul, mul_one]; ring)
  have heq : (fun t : ℝ => logMu N beta * (c t ^ beta * B t) - c t ^ 2 * J t) =
      massIndicatorFreeEnergy N beta rho S := by
    funext t
    dsimp only [massIndicatorFreeEnergy, c, A, B, J]
    ring
  rw [heq] at hjet
  exact hjet

/-- Two-sided local minimality is derived from the full original extended
comparison and actual path legality; it is not an Euler input. -/
theorem IsGlobalMaximizer.massIndicatorFreeEnergy_isLocalMin {N : ℕ} (hN : 1 ≤ N)
    {beta : ℝ} (hb : 1 < beta) {rho : Profile N} (hmax : IsGlobalMaximizer N beta rho)
    {delta M : ℝ} (hd : 0 < delta) (hdM : delta ≤ M)
    {S : Set (Space N)} (hS : MeasurableSet S) (hSf : lebesgue N S ≠ ∞) {R : ℝ}
    (hbounded : ∀ x ∈ S, ‖x‖ ≤ R)
    (hlevels : ∀ᵐ x ∂lebesgue N, x ∈ S → delta ≤ rho x ∧ rho x ≤ M) :
    IsLocalMin (massIndicatorFreeEnergy N beta rho S) 0 := by
  have hlog := hmax.1.finite_log_moment hmax.2.1
  have hinterval : Ioo (-(delta / 2)) (delta / 2) ∈ 𝓝 (0 : ℝ) :=
    Ioo_mem_nhds (by linarith) (half_pos hd)
  have hFz : massIndicatorFreeEnergy N beta rho S 0 = logMu N beta - logPairEnergy rho := by
    simp only [massIndicatorFreeEnergy, indicatorMass, zero_mul, add_zero, inv_one,
      Real.one_rpow, one_pow, CriticalProfile.indicatorPerturbation_zero,
      hmax.1.beta_moment, mul_one, one_mul]
  change ∀ᶠ t in 𝓝 (0 : ℝ), massIndicatorFreeEnergy N beta rho S 0 ≤
    massIndicatorFreeEnergy N beta rho S t
  filter_upwards [indicatorMass_positive_eventually S, hinterval] with t hAt ht
  have hvnn := CriticalProfile.indicatorPerturbation_nonnegative_of_levels
    hmax.1.nonnegative hd hlevels ht
  obtain ⟨hfnn, hf1, hfb, hmass, _hlog, hfinite, heq⟩ :=
    hmax.1.massIndicatorPath_data hN hb hlog hS hSf hbounded hAt hvnn
  rw [hFz, heq]
  exact hmax.finite_mass_freeEnergy_minimum hN hb hfnn hf1 hfb hmass hfinite

/-- Actual positive-level stationarity of the true logarithmic functional. -/
theorem IsGlobalMaximizer.positive_log_variation {N : ℕ} (hN : 1 ≤ N)
    {beta : ℝ} (hb : 1 < beta) {rho : Profile N} (hmax : IsGlobalMaximizer N beta rho)
    {delta M : ℝ} (hd : 0 < delta) (hdM : delta ≤ M)
    {S : Set (Space N)} (hS : MeasurableSet S) (hSf : lebesgue N S ≠ ∞) {R : ℝ}
    (hbounded : ∀ x ∈ S, ‖x‖ ≤ R)
    (hlevels : ∀ᵐ x ∂lebesgue N, x ∈ S → delta ≤ rho x ∧ rho x ≤ M) :
    logMu N beta * beta * (∫ x in S, rho x ^ (beta - 1) ∂lebesgue N) -
      2 * (∫ x in S, logPotential rho x ∂lebesgue N) +
      (2 * logPairEnergy rho - logMu N beta * beta) * (lebesgue N).real S = 0 := by
  have hmin := hmax.massIndicatorFreeEnergy_isLocalMin hN hb hd hdM hS hSf hbounded hlevels
  have hjet := hmax.1.massIndicatorFreeEnergy_hasDerivAt_zero hN hb
    (hmax.1.finite_log_moment hmax.2.1) hd hdM hS hSf hbounded hlevels
  exact hmin.hasDerivAt_eq_zero hjet

end TfcTf000.CriticalLog
