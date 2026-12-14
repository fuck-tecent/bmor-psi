import Conjectures.Tfc.Tf001.OuterShell
import Conjectures.Tfc.Tf028.CriticalLogFixedAlphaAttainment
import Conjectures.Tfc.Tf028.CriticalLogFixedAlphaContinuity
import Conjectures.Tfc.Tf028.CriticalProfileIndicatorVariation
import Conjectures.Tfc.Tf028.CriticalProfileQuotientVariation
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.LocalExtr.Basic

-- Adapted from the Goldbach Proofs TFC v4.32.1 reference archive.

section



noncomputable section
open MeasureTheory Filter Set
open scoped Topology ENNReal

namespace TfcTf000.CriticalLog

local instance (N : ℕ) : SFinite (lebesgue N) := by
  unfold lebesgue
  infer_instance

/-- Positive Gamma multiplication transports actual signed pair integrability. -/
theorem partial_riesz_pair_integrable {N : ℕ} (hN : 1 ≤ N)
    {beta epsilon : ℝ} (hb : 1 < beta) (he : 0 < epsilon)
    (hedual : epsilon * dualExponent beta < (N : ℝ)) {rho : Profile N}
    (h1 : MemLp rho 1 (lebesgue N))
    (hbeta : MemLp rho (ENNReal.ofReal beta) (lebesgue N)) :
    Integrable (AlphaZero.pairIntegrand (rieszKernel N ((N : ℝ) - epsilon)) rho rho)
      ((lebesgue N).prod (lebesgue N)) := by
  have hraw := partial_raw_pair_integrable hN hb he hedual h1 hbeta
  apply (hraw.const_mul (rieszConstant N ((N : ℝ) - epsilon))).congr
  exact Eventually.of_forall fun z => by
    simp only [AlphaZero.pairIntegrand, rieszKernel_eq_gamma_raw]
    ring

/-- The association identity has no q field in its kernel or measure.
The physical parameters in every later application remain q=2beta. -/
private theorem pairEnergy_eq_physical_coulombPair {N : ℕ}
    (beta epsilon : ℝ) (f g : Profile N) :
    AlphaZero.pairEnergy (rieszKernel N ((N : ℝ) - epsilon)) f g =
      coulombPair (AlphaZero.zeroParameters N 2 (2 * beta) ((N : ℝ) - epsilon)) f g := by
  exact CriticalProfile.riesz_pairEnergy_eq_coulombPair 2 ((N : ℝ) - epsilon) f g

/-- The true L1/Lbeta envelope pays all finite indicator pieces, even beta<2. -/
theorem density_indicator_coulomb_data {N : ℕ} (hN : 1 ≤ N)
    {beta epsilon : ℝ} (hb : 1 < beta) (he : 0 < epsilon)
    (hedual : epsilon * dualExponent beta < (N : ℝ)) {rho : Profile N}
    (hnn : NonnegativeAE rho) (h1 : MemLp rho 1 (lebesgue N))
    (hbeta : MemLp rho (ENNReal.ofReal beta) (lebesgue N))
    {S : Set (Space N)} (hS : MeasurableSet S) (hSf : lebesgue N S ≠ ∞) :
    Integrable (coulombPairIntegrand
      (AlphaZero.zeroParameters N 2 (2 * beta) ((N : ℝ) - epsilon)) rho rho)
        ((lebesgue N).prod (lebesgue N)) ∧
      Integrable (coulombPairIntegrand
        (AlphaZero.zeroParameters N 2 (2 * beta) ((N : ℝ) - epsilon))
        rho (CriticalProfile.densityIndicator S)) ((lebesgue N).prod (lebesgue N)) ∧
      Integrable (coulombPairIntegrand
        (AlphaZero.zeroParameters N 2 (2 * beta) ((N : ℝ) - epsilon))
        (CriticalProfile.densityIndicator S) (CriticalProfile.densityIndicator S))
        ((lebesgue N).prod (lebesgue N)) := by
  let params : Parameters := AlphaZero.zeroParameters N 2 (2 * beta) ((N : ℝ) - epsilon)
  let b : Profile N := CriticalProfile.densityIndicator S
  let H : Profile N := rho + b
  have hparams : params.IsAdmissible :=
    p2_parameters_admissible hN hb he (epsilon_lt_dimension_of_dual hb he hedual) hedual
  have hbLp (e : ENNReal) : MemLp b e (lebesgue N) :=
    CriticalProfile.densityIndicator_memLp hS hSf e
  have hbNN (x : Space N) : 0 ≤ b x := CriticalProfile.densityIndicator_nonnegative S x
  have hHraw := partial_riesz_pair_integrable hN hb he hedual
    (h1.add (hbLp 1)) (hbeta.add (hbLp _))
  have hH : Integrable (coulombPairIntegrand params H H)
      ((lebesgue N).prod (lebesgue N)) := hHraw.congr (Eventually.of_forall fun z => by
    change H z.1 * rieszKernel N ((N : ℝ) - epsilon) (z.1 - z.2) * H z.2 =
      H z.1 * (rieszKernel N ((N : ℝ) - epsilon) (z.1 - z.2) * H z.2)
    ring)
  have hrhoH : ∀ᵐ x ∂lebesgue N, 0 ≤ rho x ∧ rho x ≤ H x := by
    filter_upwards [hnn] with x hx
    exact ⟨hx, le_add_of_nonneg_right (hbNN x)⟩
  have hbH : ∀ᵐ x ∂lebesgue N, 0 ≤ b x ∧ b x ≤ H x := by
    filter_upwards [hnn] with x hx
    exact ⟨hbNN x, le_add_of_nonneg_left hx⟩
  exact ⟨OuterShell.coulombPair_integrable_of_nonneg_le hparams hH h1.aestronglyMeasurable h1.aestronglyMeasurable hrhoH hrhoH,
    OuterShell.coulombPair_integrable_of_nonneg_le hparams hH h1.aestronglyMeasurable (hbLp 1).aestronglyMeasurable hrhoH hbH,
    OuterShell.coulombPair_integrable_of_nonneg_le hparams hH (hbLp 1).aestronglyMeasurable (hbLp 1).aestronglyMeasurable hbH hbH⟩

/-- Exact actual quadratic law from the already proved finite bilinear expansion. -/
theorem rieszDensityEnergy_indicator_quadratic {N : ℕ} (hN : 1 ≤ N)
    {beta epsilon : ℝ} (hb : 1 < beta) (he : 0 < epsilon)
    (hedual : epsilon * dualExponent beta < (N : ℝ)) {rho : Profile N}
    (hnn : NonnegativeAE rho) (h1 : MemLp rho 1 (lebesgue N))
    (hbeta : MemLp rho (ENNReal.ofReal beta) (lebesgue N))
    {S : Set (Space N)} (hS : MeasurableSet S) (hSf : lebesgue N S ≠ ∞) (t : ℝ) :
    CriticalProfile.rieszDensityEnergy N ((N : ℝ) - epsilon)
      (CriticalProfile.indicatorPerturbation rho S t) =
    CriticalProfile.rieszDensityEnergy N ((N : ℝ) - epsilon) rho +
      2 * t * AlphaZero.pairEnergy (rieszKernel N ((N : ℝ) - epsilon))
        rho (CriticalProfile.densityIndicator S) +
      t ^ 2 * CriticalProfile.rieszDensityEnergy N ((N : ℝ) - epsilon)
        (CriticalProfile.densityIndicator S) := by
  let params : Parameters := AlphaZero.zeroParameters N 2 (2 * beta) ((N : ℝ) - epsilon)
  let b : Profile N := CriticalProfile.densityIndicator S
  obtain ⟨hff, hfb, hbb⟩ := density_indicator_coulomb_data hN hb he hedual hnn h1 hbeta hS hSf
  have hft : Integrable (coulombPairIntegrand params rho (t • b))
      ((lebesgue N).prod (lebesgue N)) :=
    (hfb.const_mul t).congr (Eventually.of_forall fun z => by
      change t * (rho z.1 * (rieszKernel N ((N : ℝ) - epsilon) (z.1 - z.2) * b z.2)) =
        rho z.1 * (rieszKernel N ((N : ℝ) - epsilon) (z.1 - z.2) * (t * b z.2))
      ring)
  have htt : Integrable (coulombPairIntegrand params (t • b) (t • b))
      ((lebesgue N).prod (lebesgue N)) :=
    (hbb.const_mul (t ^ 2)).congr (Eventually.of_forall fun z => by
      change t ^ 2 * (b z.1 * (rieszKernel N ((N : ℝ) - epsilon) (z.1 - z.2) * b z.2)) =
        (t * b z.1) * (rieszKernel N ((N : ℝ) - epsilon) (z.1 - z.2) * (t * b z.2))
      ring)
  have hexp := coulombPair_add_self (params := params) hff hft htt
  have hcrossScale : coulombPair params rho (t • b) = t * coulombPair params rho b := by
    change coulombPair params rho (fun x => t * b x) = t * coulombPair params rho b
    convert coulombPair_smul_right params t rho b using 1 <;> rfl
  have hselfLeft : coulombPair params (t • b) (t • b) =
      t * coulombPair params b (t • b) := by
    change coulombPair params (fun x => t * b x) (fun x => t * b x) =
      t * coulombPair params b (fun x => t * b x)
    convert coulombPair_smul_left params t b (fun x => t * b x) using 1 <;> rfl
  have hselfRight : coulombPair params b (t • b) = t * coulombPair params b b := by
    change coulombPair params b (fun x => t * b x) = t * coulombPair params b b
    convert coulombPair_smul_right params t b b using 1 <;> rfl
  have hselfScale : coulombPair params (t • b) (t • b) =
      t * (t * coulombPair params b b) :=
    hselfLeft.trans (congrArg (fun a : ℝ => t * a) hselfRight)
  have hscaled :
      coulombPair params rho rho + 2 * coulombPair params rho (t • b) +
        coulombPair params (t • b) (t • b) =
      coulombPair params rho rho + 2 * (t * coulombPair params rho b) +
        t * (t * coulombPair params b b) :=
    congrArg₂ (fun a d : ℝ => coulombPair params rho rho + 2 * a + d)
      hcrossScale hselfScale
  have hpair (f g : Profile N) :
      AlphaZero.pairEnergy (rieszKernel N ((N : ℝ) - epsilon)) f g =
        coulombPair params f g := pairEnergy_eq_physical_coulombPair beta epsilon f g
  simp only [CriticalProfile.rieszDensityEnergy, CriticalProfile.indicatorPerturbation]
  rw [hpair, hpair, hpair, hpair]
  change coulombPair params (rho + t • b) (rho + t • b) =
    coulombPair params rho rho + 2 * t * coulombPair params rho b +
      t ^ 2 * coulombPair params b b
  calc
    _ = coulombPair params rho rho + 2 * (t * coulombPair params rho b) +
        t * (t * coulombPair params b b) := hexp.trans hscaled
    _ = _ := by ring

/-- Actual finite-set Fubini pays the potential coefficient on every such set. -/
theorem indicator_mixed_pair_eq_setPotential {N : ℕ} (hN : 1 ≤ N)
    {beta epsilon : ℝ} (hb : 1 < beta) (he : 0 < epsilon)
    (hedual : epsilon * dualExponent beta < (N : ℝ)) {rho : Profile N}
    (hnn : NonnegativeAE rho) (h1 : MemLp rho 1 (lebesgue N))
    (hbeta : MemLp rho (ENNReal.ofReal beta) (lebesgue N))
    {S : Set (Space N)} (hS : MeasurableSet S) (hSf : lebesgue N S ≠ ∞) :
    IntegrableOn (SmallSetInteraction.densityPotential N ((N : ℝ) - epsilon) rho) S (lebesgue N) ∧
      AlphaZero.pairEnergy (rieszKernel N ((N : ℝ) - epsilon))
        rho (CriticalProfile.densityIndicator S) =
        ∫ x in S, SmallSetInteraction.densityPotential N ((N : ℝ) - epsilon) rho x ∂lebesgue N := by
  classical
  let params : Parameters := AlphaZero.zeroParameters N 2 (2 * beta) ((N : ℝ) - epsilon)
  let b : Profile N := CriticalProfile.densityIndicator S
  let F : Space N × Space N → ℝ := fun z =>
    b z.1 * (rieszKernel N ((N : ℝ) - epsilon) (z.1 - z.2) * rho z.2)
  have hcross := (density_indicator_coulomb_data hN hb he hedual hnn h1 hbeta hS hSf).2.1
  have hswap : Integrable F ((lebesgue N).prod (lebesgue N)) :=
    coulombPair_integrable_swap hcross
  have hrow (x : Space N) :
      (∫ y, F (x, y) ∂lebesgue N) =
        S.indicator (SmallSetInteraction.densityPotential N ((N : ℝ) - epsilon) rho) x := by
    change (∫ y, b x * (rieszKernel N ((N : ℝ) - epsilon) (x - y) * rho y) ∂lebesgue N) = _
    rw [integral_const_mul]
    by_cases hx : x ∈ S
    · simp only [b, CriticalProfile.densityIndicator, indicator_of_mem hx, one_mul,
        SmallSetInteraction.densityPotential]
    · simp only [b, CriticalProfile.densityIndicator, indicator_of_notMem hx, zero_mul]
  have hI : Integrable
      (S.indicator (SmallSetInteraction.densityPotential N ((N : ℝ) - epsilon) rho)) (lebesgue N) :=
    hswap.integral_prod_left.congr (Eventually.of_forall hrow)
  refine ⟨(integrable_indicator_iff hS).mp hI, ?_⟩
  refine (pairEnergy_eq_physical_coulombPair beta epsilon rho b).trans ((coulombPair_symm params rho b).trans ?_)
  change (∫ z, F z ∂((lebesgue N).prod (lebesgue N))) = _
  rw [integral_prod _ hswap]
  calc
    _ = ∫ x, S.indicator (SmallSetInteraction.densityPotential N ((N : ℝ) - epsilon) rho) x
        ∂lebesgue N := integral_congr_ae (Eventually.of_forall hrow)
    _ = _ := integral_indicator hS

/-- This is the actual interaction derivative, not a formal named expression. -/
theorem rieszDensityEnergy_indicator_hasDerivAt_zero {N : ℕ} (hN : 1 ≤ N)
    {beta epsilon : ℝ} (hb : 1 < beta) (he : 0 < epsilon)
    (hedual : epsilon * dualExponent beta < (N : ℝ)) {rho : Profile N}
    (hnn : NonnegativeAE rho) (h1 : MemLp rho 1 (lebesgue N))
    (hbeta : MemLp rho (ENNReal.ofReal beta) (lebesgue N))
    {S : Set (Space N)} (hS : MeasurableSet S) (hSf : lebesgue N S ≠ ∞) :
    HasDerivAt (fun t => CriticalProfile.rieszDensityEnergy N ((N : ℝ) - epsilon)
      (CriticalProfile.indicatorPerturbation rho S t))
      (2 * ∫ x in S, SmallSetInteraction.densityPotential N ((N : ℝ) - epsilon) rho x
        ∂lebesgue N) 0 := by
  have hcross := (indicator_mixed_pair_eq_setPotential hN hb he hedual hnn h1 hbeta hS hSf).2
  let E := CriticalProfile.rieszDensityEnergy N ((N : ℝ) - epsilon) rho
  let L := AlphaZero.pairEnergy (rieszKernel N ((N : ℝ) - epsilon))
    rho (CriticalProfile.densityIndicator S)
  let B := CriticalProfile.rieszDensityEnergy N ((N : ℝ) - epsilon) (CriticalProfile.densityIndicator S)
  have hpoly : HasDerivAt (fun t : ℝ => E + 2 * t * L + t ^ 2 * B) (2 * L) 0 := by
    have h := ((hasDerivAt_const 0 E).add ((hasDerivAt_id 0).const_mul (2 * L))).add
      (((hasDerivAt_id 0).pow 2).mul_const B)
    change HasDerivAt (fun t : ℝ => E + 2 * L * t + t ^ 2 * B)
      (0 + 2 * L * 1 + (2 : ℝ) * (0 : ℝ) ^ (2 - 1 : ℕ) * 1 * B) 0 at h
    have h' : HasDerivAt (fun t : ℝ => E + 2 * L * t + t ^ 2 * B) (2 * L) 0 := by
      convert h using 1 <;> first | rfl | norm_num
    have heq : (fun t : ℝ => E + 2 * L * t + t ^ 2 * B) =
        (fun t : ℝ => E + 2 * t * L + t ^ 2 * B) := by
      funext t
      ring
    rw [heq] at h'
    exact h'
  have hactual : HasDerivAt (fun t => CriticalProfile.rieszDensityEnergy N ((N : ℝ) - epsilon)
      (CriticalProfile.indicatorPerturbation rho S t)) (2 * L) 0 :=
    hpoly.congr_of_eventuallyEq (Eventually.of_forall fun t =>
      rieszDensityEnergy_indicator_quadratic hN hb he hedual hnn h1 hbeta hS hSf t)
  simpa only [L, hcross] using hactual

end TfcTf000.CriticalLog
end
end


section

/-!
# Actual changed-moment density quotient stationarity

F045 / TF028, original Sections 1-2. The numerator retains the exact
Gamma/Riesz energy; the true source moments are localLq 1 and localLq beta.
Frozen all-r positive-range integral jets pay their actual derivatives.
Each legal two-sided nearby path is restored by the SAME original two-moment
gauge and compared with the FULL nonradial supremum. Local maximality and
Fermat stationarity are conclusions. Every beta>1, including beta<2,
remains. No density L2, bounded support or Euler premise is introduced.
Zero-set complementarity and physical-ground existence are separate inputs
still to be derived, not conclusions of this supporting module.
-/

noncomputable section
open MeasureTheory Filter Set
open scoped Topology ENNReal

namespace TfcTf000.CriticalLog

def densityRestoringQuotient (N : ℕ) (beta epsilon : ℝ) (rho : Profile N) : ℝ :=
  CriticalProfile.rieszDensityEnergy N ((N : ℝ) - epsilon) rho /
    densityTrialDenominator N beta epsilon (localLq 1 rho) (localLq beta rho)

def densityVariationSlope (N : ℕ) (beta epsilon : ℝ)
    (rho : Profile N) (S : Set (Space N)) : ℝ :=
  2 * (∫ x in S, SmallSetInteraction.densityPotential N ((N : ℝ) - epsilon) rho x ∂lebesgue N) -
    CriticalProfile.rieszDensityEnergy N ((N : ℝ) - epsilon) rho *
      (densityMassExponent N beta epsilon * (∫ _x in S, (1 : ℝ) ∂lebesgue N) +
        densityLocalExponent N beta epsilon * beta *
          (∫ x in S, rho x ^ (beta - 1) ∂lebesgue N))

/-- The already proved actual root laws identify the literal density mass moment. -/
theorem DensityClass.localLq_one_eq_one {N : ℕ} {beta : ℝ} {rho : Profile N}
    (hrho : DensityClass N beta rho) : localLq 1 rho = 1 := by
  rw [← partial_p2_root_massL2 hrho.nonnegative]
  exact hrho.root_massL2

/-- Both genuine moment jets and the actual interaction jet pay the source quotient jet. -/
theorem DensityClass.restoringQuotient_indicator_hasDerivAt_zero {N : ℕ}
    (hN : 1 ≤ N) {beta epsilon : ℝ} (hb : 1 < beta) (he : 0 < epsilon)
    (hedual : epsilon * dualExponent beta < (N : ℝ)) {rho : Profile N}
    (hrho : DensityClass N beta rho) {delta M : ℝ} (hd : 0 < delta) (hdM : delta ≤ M)
    {S : Set (Space N)} (hS : MeasurableSet S) (hSf : lebesgue N S ≠ ∞)
    (hlevels : ∀ᵐ x ∂lebesgue N, x ∈ S → delta ≤ rho x ∧ rho x ≤ M) :
    HasDerivAt (fun t => densityRestoringQuotient N beta epsilon
      (CriticalProfile.indicatorPerturbation rho S t))
      (densityVariationSlope N beta epsilon rho S) 0 := by
  let A : ℝ → ℝ := fun t => localLq 1 (CriticalProfile.indicatorPerturbation rho S t)
  let B : ℝ → ℝ := fun t => localLq beta (CriticalProfile.indicatorPerturbation rho S t)
  let IA : ℝ := ∫ _x in S, (1 : ℝ) ∂lebesgue N
  let IB : ℝ := ∫ x in S, rho x ^ (beta - 1) ∂lebesgue N
  let a : ℝ := densityMassExponent N beta epsilon
  let b : ℝ := densityLocalExponent N beta epsilon
  have hmemOne : MemLp rho (ENNReal.ofReal (1 : ℝ)) (lebesgue N) := by
    simpa only [ENNReal.ofReal_one] using hrho.memLp_one
  have hA : HasDerivAt A IA 0 := by
    have hraw := CriticalProfile.localLq_indicator_hasDerivAt_zero
      (by norm_num : (0 : ℝ) < 1) hmemOne hd hdM hS hSf hlevels
    simpa only [A, IA, show (1 : ℝ) - 1 = 0 by norm_num,
      Real.rpow_zero, one_mul] using hraw
  have hB : HasDerivAt B (beta * IB) 0 :=
    CriticalProfile.localLq_indicator_hasDerivAt_zero (zero_lt_one.trans hb)
      hrho.memLp_beta hd hdM hS hSf hlevels
  have hAz : A 0 = 1 := by
    simpa only [A, CriticalProfile.indicatorPerturbation_zero] using hrho.localLq_one_eq_one
  have hBz : B 0 = 1 := by
    simpa only [B, CriticalProfile.indicatorPerturbation_zero] using hrho.beta_moment
  have hAp : HasDerivAt (fun t => A t ^ a) (a * IA) 0 := by
    have h := hA.rpow_const (p := a) (Or.inl (by rw [hAz]; norm_num))
    convert h using 1 <;> first | rfl | (simp only [hAz, Real.one_rpow, mul_one]; ring)
  have hBp : HasDerivAt (fun t => B t ^ b) (b * beta * IB) 0 := by
    have h := hB.rpow_const (p := b) (Or.inl (by rw [hBz]; norm_num))
    convert h using 1 <;> first | rfl | (simp only [hBz, Real.one_rpow, mul_one]; ring)
  let den : ℝ → ℝ := fun t => A t ^ a * B t ^ b
  have hden : HasDerivAt den (a * IA + b * beta * IB) 0 := by
    convert hAp.mul hBp using 1 <;> first | rfl |
      simp only [hAz, hBz, Real.one_rpow, mul_one, one_mul]
  have hdenz : den 0 = 1 := by simp only [den, hAz, hBz, Real.one_rpow, one_mul]
  have hnum := rieszDensityEnergy_indicator_hasDerivAt_zero hN hb he hedual
    hrho.nonnegative hrho.memLp_one hrho.memLp_beta hS hSf
  have hquot := hnum.fun_div hden (by rw [hdenz]; norm_num)
  change HasDerivAt (fun t => densityRestoringQuotient N beta epsilon
    (CriticalProfile.indicatorPerturbation rho S t)) _ 0 at hquot
  simpa only [densityVariationSlope, CriticalProfile.indicatorPerturbation_zero,
    hdenz, mul_one, one_pow, div_one, a, b, IA, IB] using hquot

/-- Actual legal restoration of every nearby path derives full-class local maximality. -/
theorem DensityClass.restoringQuotient_indicator_isLocalMax {N : ℕ}
    (hN : 1 ≤ N) {beta epsilon : ℝ} (hb : 1 < beta) (he : 0 < epsilon)
    (hedual : epsilon * dualExponent beta < (N : ℝ)) {rho : Profile N}
    (hrho : DensityClass N beta rho)
    (hmax : rawDensityEnergy epsilon rho = unitDensitySupremum N beta epsilon)
    {delta M : ℝ} (hd : 0 < delta) {S : Set (Space N)}
    (hS : MeasurableSet S) (hSf : lebesgue N S ≠ ∞)
    (hlevels : ∀ᵐ x ∂lebesgue N, x ∈ S → delta ≤ rho x ∧ rho x ≤ M) :
    IsLocalMax (fun t => densityRestoringQuotient N beta epsilon
      (CriticalProfile.indicatorPerturbation rho S t)) 0 := by
  let Gamma : ℝ := rieszConstant N ((N : ℝ) - epsilon)
  have heN := epsilon_lt_dimension_of_dual hb he hedual
  have hGamma : 0 < Gamma := rieszConstant_pos (sub_pos.mpr heN) (sub_lt_self _ he)
  have hnum := rieszDensityEnergy_indicator_hasDerivAt_zero hN hb he hedual
    hrho.nonnegative hrho.memLp_one hrho.memLp_beta hS hSf
  have hE0 : 0 < CriticalProfile.rieszDensityEnergy N ((N : ℝ) - epsilon)
      (CriticalProfile.indicatorPerturbation rho S 0) := by
    rw [CriticalProfile.indicatorPerturbation_zero, rieszDensityEnergy_eq_gamma_raw, hmax]
    exact mul_pos hGamma (unitDensitySupremum_pos hN hb he hedual)
  have hEpos : ∀ᶠ t in 𝓝 (0 : ℝ),
      0 < CriticalProfile.rieszDensityEnergy N ((N : ℝ) - epsilon)
        (CriticalProfile.indicatorPerturbation rho S t) :=
    hnum.continuousAt.tendsto.eventually (lt_mem_nhds hE0)
  have hsmall : ∀ᶠ t in 𝓝 (0 : ℝ), t ∈ Ioo (-(delta / 2)) (delta / 2) :=
    Ioo_mem_nhds (by linarith) (half_pos hd)
  have hzero : densityRestoringQuotient N beta epsilon
      (CriticalProfile.indicatorPerturbation rho S 0) =
      Gamma * unitDensitySupremum N beta epsilon := by
    simp only [densityRestoringQuotient, CriticalProfile.indicatorPerturbation_zero,
      densityTrialDenominator, hrho.localLq_one_eq_one, hrho.beta_moment,
      Real.one_rpow, one_mul, div_one]
    calc
      _ = Gamma * rawDensityEnergy epsilon rho := rieszDensityEnergy_eq_gamma_raw epsilon rho
      _ = Gamma * unitDensitySupremum N beta epsilon :=
        congrArg (fun e : ℝ => Gamma * e) hmax
  change ∀ᶠ t in 𝓝 (0 : ℝ), densityRestoringQuotient N beta epsilon
    (CriticalProfile.indicatorPerturbation rho S t) ≤
      densityRestoringQuotient N beta epsilon (CriticalProfile.indicatorPerturbation rho S 0)
  filter_upwards [hsmall, hEpos] with t ht hEt
  have hNN := CriticalProfile.indicatorPerturbation_nonnegative_of_levels hrho.nonnegative hd hlevels ht
  have h1 : MemLp (CriticalProfile.indicatorPerturbation rho S t) 1 (lebesgue N) :=
    hrho.memLp_one.add ((CriticalProfile.densityIndicator_memLp hS hSf 1).const_smul t)
  have hbeta : MemLp (CriticalProfile.indicatorPerturbation rho S t)
      (ENNReal.ofReal beta) (lebesgue N) :=
    hrho.memLp_beta.add ((CriticalProfile.densityIndicator_memLp hS hSf _).const_smul t)
  have hRawPos : 0 < rawDensityEnergy epsilon (CriticalProfile.indicatorPerturbation rho S t) := by
    rw [rieszDensityEnergy_eq_gamma_raw] at hEt
    by_contra! hnonpos
    exact (not_lt_of_ge (mul_nonpos_of_nonneg_of_nonpos hGamma.le hnonpos)) hEt
  obtain ⟨_hApos, _hBpos, hgauge, hrestored⟩ :=
    densityGauge_data hN hb he hedual hNN h1 hbeta hRawPos
  rw [hzero]
  calc
    densityRestoringQuotient N beta epsilon (CriticalProfile.indicatorPerturbation rho S t) =
        Gamma * rawDensityEnergy epsilon (CriticalProfile.indicatorPerturbation rho S t) /
          densityTrialDenominator N beta epsilon
            (localLq 1 (CriticalProfile.indicatorPerturbation rho S t))
            (localLq beta (CriticalProfile.indicatorPerturbation rho S t)) := by
      rw [densityRestoringQuotient, rieszDensityEnergy_eq_gamma_raw]
    _ = Gamma * (rawDensityEnergy epsilon (CriticalProfile.indicatorPerturbation rho S t) /
          densityTrialDenominator N beta epsilon
            (localLq 1 (CriticalProfile.indicatorPerturbation rho S t))
            (localLq beta (CriticalProfile.indicatorPerturbation rho S t))) := mul_div_assoc _ _ _
    _ = Gamma * rawDensityEnergy epsilon
        (densityGauge beta epsilon (CriticalProfile.indicatorPerturbation rho S t)) :=
      congrArg (fun e : ℝ => Gamma * e) hrestored.symm
    _ ≤ Gamma * unitDensitySupremum N beta epsilon :=
      mul_le_mul_of_nonneg_left
        (hgauge.rawDensityEnergy_le_unitDensitySupremum hN hb he hedual) hGamma.le

/-- Fermat is used only after the actual integral jet and actual local maximum. -/
theorem DensityClass.densityVariationSlope_eq_zero {N : ℕ}
    (hN : 1 ≤ N) {beta epsilon : ℝ} (hb : 1 < beta) (he : 0 < epsilon)
    (hedual : epsilon * dualExponent beta < (N : ℝ)) {rho : Profile N}
    (hrho : DensityClass N beta rho)
    (hmax : rawDensityEnergy epsilon rho = unitDensitySupremum N beta epsilon)
    {delta M : ℝ} (hd : 0 < delta) (hdM : delta ≤ M)
    {S : Set (Space N)} (hS : MeasurableSet S) (hSf : lebesgue N S ≠ ∞)
    (hlevels : ∀ᵐ x ∂lebesgue N, x ∈ S → delta ≤ rho x ∧ rho x ≤ M) :
    densityVariationSlope N beta epsilon rho S = 0 := by
  have hlocal := hrho.restoringQuotient_indicator_isLocalMax hN hb he hedual hmax hd hS hSf hlevels
  have hjet := hrho.restoringQuotient_indicator_hasDerivAt_zero hN hb he hedual hd hdM hS hSf hlevels
  exact hlocal.hasDerivAt_eq_zero hjet

def densityEulerResidual (N : ℕ) (beta epsilon : ℝ) (rho : Profile N) : Profile N := fun x =>
  2 * SmallSetInteraction.densityPotential N ((N : ℝ) - epsilon) rho x -
    CriticalProfile.rieszDensityEnergy N ((N : ℝ) - epsilon) rho *
      (densityMassExponent N beta epsilon +
        densityLocalExponent N beta epsilon * beta * rho x ^ (beta - 1))

/-- Every finite positive-level subset has a genuinely integrable, zero-mean residual. -/
theorem DensityClass.eulerResidual_integrableOn_and_integral_zero {N : ℕ}
    (hN : 1 ≤ N) {beta epsilon : ℝ} (hb : 1 < beta) (he : 0 < epsilon)
    (hedual : epsilon * dualExponent beta < (N : ℝ)) {rho : Profile N}
    (hrho : DensityClass N beta rho)
    (hmax : rawDensityEnergy epsilon rho = unitDensitySupremum N beta epsilon)
    {delta M : ℝ} (hd : 0 < delta) (hdM : delta ≤ M)
    {S : Set (Space N)} (hS : MeasurableSet S) (hSf : lebesgue N S ≠ ∞)
    (hlevels : ∀ᵐ x ∂lebesgue N, x ∈ S → delta ≤ rho x ∧ rho x ≤ M) :
    IntegrableOn (densityEulerResidual N beta epsilon rho) S (lebesgue N) ∧
      (∫ x in S, densityEulerResidual N beta epsilon rho x ∂lebesgue N) = 0 := by
  let a : ℝ := densityMassExponent N beta epsilon
  let b : ℝ := densityLocalExponent N beta epsilon
  let D : ℝ := CriticalProfile.rieszDensityEnergy N ((N : ℝ) - epsilon) rho
  have hV := (indicator_mixed_pair_eq_setPotential hN hb he hedual
    hrho.nonnegative hrho.memLp_one hrho.memLp_beta hS hSf).1
  have hpow := CriticalProfile.positive_level_power_integrableOn (zero_lt_one.trans hb)
    hrho.memLp_one.aestronglyMeasurable hd hdM hS hSf hlevels
  have hconst : IntegrableOn (fun _x : Space N => a) S (lebesgue N) := integrableOn_const hSf
  have hpower : IntegrableOn (fun x : Space N => b * beta * rho x ^ (beta - 1)) S (lebesgue N) :=
    hpow.const_mul (b * beta)
  have hinner : IntegrableOn (fun x : Space N => a + b * beta * rho x ^ (beta - 1))
      S (lebesgue N) := by
    convert hconst.add hpower using 1 <;> rfl
  have hres := (hV.const_mul 2).sub (hinner.const_mul D)
  refine ⟨?_, ?_⟩
  · convert hres using 1 <;> rfl
  · have hconstI : (∫ _x in S, a ∂lebesgue N) =
        a * (∫ _x in S, (1 : ℝ) ∂lebesgue N) := by
      calc
        _ = ∫ _x in S, a * (1 : ℝ) ∂lebesgue N :=
          integral_congr_ae (Eventually.of_forall fun _x => (mul_one a).symm)
        _ = _ := integral_const_mul a _
    have hI : (∫ x in S, densityEulerResidual N beta epsilon rho x ∂lebesgue N) =
        densityVariationSlope N beta epsilon rho S := by
      change (∫ x in S,
        2 * SmallSetInteraction.densityPotential N ((N : ℝ) - epsilon) rho x -
          D * (a + b * beta * rho x ^ (beta - 1)) ∂lebesgue N) = _
      rw [integral_sub (hV.const_mul 2) (hinner.const_mul D),
        integral_const_mul, integral_const_mul, integral_add hconst hpower,
        hconstI, integral_const_mul]
      rfl
    exact hI.trans (hrho.densityVariationSlope_eq_zero hN hb he hedual hmax hd hdM hS hSf hlevels)

end TfcTf000.CriticalLog
end
end
