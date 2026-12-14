import Conjectures.Tfc.Tf039.AlphaZeroCriticalSeparation
import Conjectures.Tfc.Tf039.CriticalProfileGroundNormalization
import Conjectures.Tfc.Tf039.CriticalProfileMomentRecovery
import Conjectures.Tfc.Tf039.CriticalProfilePowerConvergence

-- Adapted from the Goldbach Proofs TFC v4.32.1 reference archive.

-- Adapted from the Goldbach Proofs TFC v4.32.1 reference archive.
-- Archive SHA-256 b1f082414b94cc6c0210d0cf51048eb5cbfed47415b2aca43a0674907a70a9e0.


/-!
# The original every-ground density/root limits on one actual subsequence

F042 / TF029, original Sections 6 and 7. Actual moment recovery and full
nonradial maximization are paid by the original-ground consumer, not supplied
as target hypotheses. The all-positive-exponent Fatou/Scheffe argument pays
the m<1 passage. Literal roots, their finite domains and AE convergence pay
both root norm limits. The actual original-state separation excludes the ball.
Finite-alpha existence and nonvacuous attainment are separate obligations;
this every-supplied-ground theorem does not replace either of those targets.
-/

noncomputable section
open MeasureTheory Filter Set
open scoped Topology ENNReal

namespace TfcTf000.CriticalProfile

/-- The actual source gauge preserves pointwise nonnegativity. -/
theorem normalizedProfile_nonnegative {params : Parameters} (hparams : params.IsAdmissible)
    {v : Profile params.N} (hv : AdmissibleFunction params v) (hvz : NonzeroAE v)
    (hvn : ∀ x, 0 ≤ v x) : ∀ x, 0 ≤ AlphaZero.normalizedProfile params v x := by
  intro x
  rw [AlphaZero.normalizedProfile_apply]
  exact mul_nonneg (AlphaZero.normalizingAmplitude_pos hparams hv hvz).le (hvn _)

/-- Every original's paid canonical centered representative is pointwise
nonnegative before powering; no radiality or positivity premise is added. -/
theorem centeredNormalizedRoot_nonnegative {N : ℕ} {p alpha : ℝ} {u : Profile N}
    (hu : IsGroundState (AlphaZero.zeroParameters N p (2 * p) alpha) u) :
    ∀ x, 0 ≤ centeredNormalizedRoot N p alpha u x := by
  have hrepr := OriginalRearrangement.original_ground_rearrangement hu
  have hraw := normalizedProfile_nonnegative hrepr.1.isAdmissible
    hrepr.1.isPohozaevCompetitor.1 hrepr.1.isPohozaevCompetitor.2.1
    hrepr.2.1.target_nonnegative
  exact Eq.mp (by rfl) hraw

/-- The literal positive root inverts the density of a nonnegative profile. -/
theorem densityRoot_absPow_eq {N : ℕ} {p : ℝ} (hp : 0 < p)
    {w : Profile N} (hw : ∀ x, 0 ≤ w x) : densityRoot p (absPow p w) = w := by
  funext x
  simp only [densityRoot, absPow,
    abs_of_nonneg (Real.rpow_nonneg (abs_nonneg (w x)) p)]
  rw [← Real.rpow_mul (abs_nonneg (w x)), mul_one_div_cancel hp.ne',
    Real.rpow_one, abs_of_nonneg (hw x)]

/-- The original third final target. ANY original states and ANY admissible
alpha sequence yield the SAME strict subsequence for all four limits and
actual full-class maximizing status. The first limit is a finite power
integral, retaining every m<1 sector; no Banach Lm norm is introduced. -/
theorem every_original_ground_sequence_critical_profile {N : ℕ} (hN : 1 ≤ N)
    {p : ℝ} (hp : 1 < p) {alpha : ℕ → ℝ} {u : ℕ → Profile N}
    (hadom : ∀ n, 0 < alpha n ∧ alpha n < min (N : ℝ) ((N : ℝ) * (p - 1)))
    (ha : Tendsto alpha atTop (𝓝 (0 : ℝ)))
    (hu : ∀ n, IsGroundState (AlphaZero.zeroParameters N p (2 * p) (alpha n)) (u n)) :
    ∃ sigma : ℕ → ℕ, StrictMono sigma ∧ ∃ rho : Profile N,
      CenteredRadial rho ∧ IsGlobalMaximizer N (2 / p) rho ∧
      Tendsto (fun n => localLq (N := N) (2 / p)
        (centeredNormalizedDensity N p (alpha (sigma n)) (u (sigma n)) - rho))
        atTop (𝓝 (0 : ℝ)) ∧
      Tendsto (fun n => eLpNorm
        (centeredNormalizedDensity N p (alpha (sigma n)) (u (sigma n)) - rho)
        2 (lebesgue N)) atTop (𝓝 (0 : ℝ≥0∞)) ∧
      Tendsto (fun n => eLpNorm
        (centeredNormalizedRoot N p (alpha (sigma n)) (u (sigma n)) - densityRoot p rho)
        2 (lebesgue N)) atTop (𝓝 (0 : ℝ≥0∞)) ∧
      Tendsto (fun n => eLpNorm
        (centeredNormalizedRoot N p (alpha (sigma n)) (u (sigma n)) - densityRoot p rho)
        (ENNReal.ofReal (2 * p)) (lebesgue N)) atTop (𝓝 (0 : ℝ≥0∞)) ∧
      ¬ rho =ᵐ[lebesgue N] AlphaZero.ballTrial N := by
  obtain ⟨sigma, hsigma, rho, hradial, hmax, hmeas, hpoint, hstrong⟩ :=
    every_original_ground_maximizing_subsequence hN hp ha hu
  have hppos : 0 < p := zero_lt_one.trans hp
  have hmpos : 0 < 2 / p := div_pos two_pos hppos
  have hqpos : 0 < 2 * p := mul_pos two_pos hppos
  let f : ℕ → Profile N := fun n => centeredNormalizedDensity N p (alpha (sigma n)) (u (sigma n))
  have hfclass (n : ℕ) : DensityClass N (2 / p) (f n) :=
    every_original_centered_density_class (hu (sigma n))
  have hrho : DensityClass N (2 / p) rho := hmax.1
  have hpointF : ∀ᵐ x ∂lebesgue N, Tendsto (fun n => f n x) atTop (𝓝 (rho x)) := hpoint
  have hE_m : Tendsto (fun n => localLq (2 / p) (f n - rho)) atTop (𝓝 (0 : ℝ)) :=
    unit_power_error_tendsto hmpos (fun n => (hfclass n).nonnegative) hrho.nonnegative
      (fun n => (hfclass n).memLp_m) hrho.memLp_m
      (fun n => (hfclass n).moment_m) hrho.moment_m hpointF
  have hE_2 : Tendsto (fun n => localLq (2 : ℝ) (f n - rho)) atTop (𝓝 (0 : ℝ)) := by
    simpa only [localLq, absPow, Real.rpow_two, massL2] using hstrong
  have hfDiff2 : ∀ᶠ n in atTop,
      MemLp (f n - rho) (ENNReal.ofReal (2 : ℝ)) (lebesgue N) :=
    Eventually.of_forall fun n => by
      simpa only [ENNReal.ofReal_ofNat] using (hfclass n).memLp_two.sub hrho.memLp_two
  have hD_2 : Tendsto (fun n => eLpNorm (f n - rho) 2 (lebesgue N))
      atTop (𝓝 (0 : ℝ≥0∞)) := by
    simpa only [ENNReal.ofReal_ofNat] using
      eLpNorm_tendsto_zero_of_power_error (by norm_num : (0 : ℝ) < 2) hfDiff2 hE_2
  let R : ℕ → Profile N := fun n => densityRoot p (f n)
  have hRn (n : ℕ) : NonnegativeAE (R n) :=
    Eventually.of_forall fun x => densityRoot_nonnegative p (f n) x
  have hrootN : NonnegativeAE (densityRoot p rho) :=
    Eventually.of_forall fun x => densityRoot_nonnegative p rho x
  have hRpoint : ∀ᵐ x ∂lebesgue N, Tendsto (fun n => R n x) atTop
      (𝓝 (densityRoot p rho x)) := by
    filter_upwards [hpointF] with x hx
    exact hx.abs.rpow_const (Or.inr (one_div_pos.mpr hppos).le)
  have hR2 (n : ℕ) : MemLp (R n) (ENNReal.ofReal (2 : ℝ)) (lebesgue N) := by
    simpa only [ENNReal.ofReal_ofNat] using (hfclass n).root_memLp_two hppos
  have hroot2 : MemLp (densityRoot p rho) (ENNReal.ofReal (2 : ℝ)) (lebesgue N) := by
    simpa only [ENNReal.ofReal_ofNat] using hrho.root_memLp_two hppos
  have hRM2 (n : ℕ) : localLq (2 : ℝ) (R n) = 1 := by
    simpa only [localLq, absPow, Real.rpow_two, massL2] using (hfclass n).root_massL2 hppos
  have hrootM2 : localLq (2 : ℝ) (densityRoot p rho) = 1 := by
    simpa only [localLq, absPow, Real.rpow_two, massL2] using hrho.root_massL2 hppos
  have hRE2 : Tendsto (fun n => localLq (2 : ℝ) (R n - densityRoot p rho)) atTop
      (𝓝 (0 : ℝ)) :=
    unit_power_error_tendsto (by norm_num) hRn hrootN hR2 hroot2 hRM2 hrootM2 hRpoint
  have hREq : Tendsto (fun n => localLq (2 * p) (R n - densityRoot p rho)) atTop
      (𝓝 (0 : ℝ)) :=
    unit_power_error_tendsto hqpos hRn hrootN
      (fun n => (hfclass n).root_memLp_2p hppos) (hrho.root_memLp_2p hppos)
      (fun n => (hfclass n).root_localLq hppos) (hrho.root_localLq hppos) hRpoint
  have hRN2 : Tendsto (fun n => eLpNorm (R n - densityRoot p rho) 2 (lebesgue N))
      atTop (𝓝 (0 : ℝ≥0∞)) := by
    simpa only [ENNReal.ofReal_ofNat] using
      eLpNorm_tendsto_zero_of_power_error (by norm_num : (0 : ℝ) < 2)
        (Eventually.of_forall fun n => (hR2 n).sub hroot2) hRE2
  have hRNq : Tendsto (fun n => eLpNorm (R n - densityRoot p rho)
      (ENNReal.ofReal (2 * p)) (lebesgue N)) atTop (𝓝 (0 : ℝ≥0∞)) :=
    eLpNorm_tendsto_zero_of_power_error hqpos
      (Eventually.of_forall fun n => ((hfclass n).root_memLp_2p hppos).sub
        (hrho.root_memLp_2p hppos)) hREq
  have hrootEq (n : ℕ) : R n = centeredNormalizedRoot N p (alpha (sigma n)) (u (sigma n)) := by
    change densityRoot p (absPow p
      (centeredNormalizedRoot N p (alpha (sigma n)) (u (sigma n)))) = _
    exact densityRoot_absPow_eq hppos (centeredNormalizedRoot_nonnegative (hu (sigma n)))
  have hRN2actual : Tendsto (fun n => eLpNorm
      (centeredNormalizedRoot N p (alpha (sigma n)) (u (sigma n)) - densityRoot p rho)
      2 (lebesgue N)) atTop (𝓝 (0 : ℝ≥0∞)) := by
    apply hRN2.congr'
    exact Eventually.of_forall fun n => congrArg
      (fun w : Profile N => eLpNorm (w - densityRoot p rho) 2 (lebesgue N)) (hrootEq n)
  have hRNqactual : Tendsto (fun n => eLpNorm
      (centeredNormalizedRoot N p (alpha (sigma n)) (u (sigma n)) - densityRoot p rho)
      (ENNReal.ofReal (2 * p)) (lebesgue N)) atTop (𝓝 (0 : ℝ≥0∞)) := by
    apply hRNq.congr'
    exact Eventually.of_forall fun n => congrArg
      (fun w : Profile N => eLpNorm (w - densityRoot p rho)
        (ENNReal.ofReal (2 * p)) (lebesgue N)) (hrootEq n)
  have hnonball : ¬ rho =ᵐ[lebesgue N] AlphaZero.ballTrial N := by
    intro hball
    have heq (n : ℕ) : massL2 (f n - rho) = massL2 (f n - AlphaZero.ballTrial N) :=
      massL2_congr_ae ((EventuallyEq.rfl : f n =ᵐ[lebesgue N] f n).sub hball)
    have hballLimit : Tendsto (fun n => massL2 (f n - AlphaZero.ballTrial N)) atTop
        (𝓝 (0 : ℝ)) := hstrong.congr' (Eventually.of_forall heq)
    let v : ℕ → Profile N := fun n => OriginalRearrangement.schwarzRearrangement (u (sigma n))
    have hv (n : ℕ) : IsGroundState (AlphaZero.zeroParameters N p (2 * p) (alpha (sigma n))) (v n) :=
      (OriginalRearrangement.original_ground_rearrangement (hu (sigma n))).1
    have hballActual : Tendsto (fun n => massL2 (N := N)
        (absPow (N := N) p (AlphaZero.normalizedProfile
          (AlphaZero.zeroParameters N p (2 * p) (alpha (sigma n))) (v n)) - AlphaZero.ballTrial N))
        atTop (𝓝 (0 : ℝ)) := by
      exact Eq.mp (by rfl) hballLimit
    exact AlphaZero.original_critical_sequence_no_ball_limit hN hp
      (ha.comp hsigma.tendsto_atTop) hv hballActual
  exact ⟨sigma, hsigma, rho, hradial, hmax, hE_m, hD_2, hRN2actual, hRNqactual, hnonball⟩

end TfcTf000.CriticalProfile
