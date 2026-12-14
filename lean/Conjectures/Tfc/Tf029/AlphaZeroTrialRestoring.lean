import Conjectures.Tfc.Tf029.AlphaZeroTrialVariation
import Conjectures.Tfc.Tf029.AlphaZeroTrialMoments
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

-- Adapted from the Goldbach Proofs TFC v4.32.1 reference archive.
-- Archive SHA-256 b1f082414b94cc6c0210d0cf51048eb5cbfed47415b2aca43a0674907a70a9e0.


/-!
# Exact original two-moment restoring cost and a strictly improving trial

F040, original (6.6)-(6.7). The actual arbitrary-p original quotient is
specialized at q=2p, preserving the Gamma prefactor and N>=1,p>1 scope.
Actual fixed-trial expansion and the genuine scalar denominator derivative
give the restored interaction's full-real alpha first-order limit. The
proved true moment derivatives and true critical-form derivative then
give a strictly positive restored first variation. One actual legal small
trial is selected; neither its legality nor improvement is a premise.
-/

noncomputable section
open MeasureTheory Filter Set
open scoped Topology ENNReal

namespace TfcTf000.AlphaZero

def criticalTrialDenominator (N : ℕ) (p A B alpha : ℝ) : ℝ :=
  A ^ (p * alpha / ((N : ℝ) * (p - 1))) * B ^ (1 - alpha / ((N : ℝ) * (p - 1)))

def criticalTrialQuotient (N : ℕ) (p t alpha : ℝ) : ℝ :=
  pairEnergy (rieszKernel N alpha) (perturbedBall N t) (perturbedBall N t) /
    criticalTrialDenominator N p (massL2 (trialRoot N p t)) (massL2 (perturbedBall N t)) alpha

def trialRestoredCriticalForm (N : ℕ) (p t : ℝ) : ℝ :=
  criticalForm (perturbedBall N t) / massL2 (perturbedBall N t) +
    (Real.log (massL2 (perturbedBall N t)) - p * Real.log (massL2 (trialRoot N p t))) /
      ((N : ℝ) * (p - 1))

theorem critical_massExponent {N : ℕ} (hN : 1 ≤ N) {p : ℝ} (hp : 1 < p) (alpha : ℝ) :
    massExponent (zeroParameters N p (2 * p) alpha) = p * alpha / ((N : ℝ) * (p - 1)) := by
  have hn : (0 : ℝ) < N := by exact_mod_cast Nat.lt_of_lt_of_le Nat.zero_lt_one hN
  have hp0 : p - 1 ≠ 0 := (sub_pos.mpr hp).ne'
  have hq : 2 * p - 2 ≠ 0 := by linarith
  dsimp only [massExponent, zeroParameters]
  field_simp [hn.ne', hp0, hq]
  <;> ring

theorem critical_localExponent {N : ℕ} (hN : 1 ≤ N) {p : ℝ} (hp : 1 < p) (alpha : ℝ) :
    localExponent (zeroParameters N p (2 * p) alpha) = 1 - alpha / ((N : ℝ) * (p - 1)) := by
  have hn : (0 : ℝ) < N := by exact_mod_cast Nat.lt_of_lt_of_le Nat.zero_lt_one hN
  have hp0 : p - 1 ≠ 0 := (sub_pos.mpr hp).ne'
  have hq : 2 * p - 2 ≠ 0 := by linarith
  dsimp only [localExponent, zeroParameters]
  field_simp [hn.ne', hp0, hq]
  <;> ring

theorem criticalTrialDenominator_zero (N : ℕ) (p A B : ℝ) :
    criticalTrialDenominator N p A B 0 = B := by
  simp only [criticalTrialDenominator, mul_zero, zero_div, sub_zero,
    Real.rpow_zero, Real.rpow_one, one_mul]

theorem criticalTrialDenominator_pos (N : ℕ) (p : ℝ) {A B : ℝ}
    (hA : 0 < A) (hB : 0 < B) (alpha : ℝ) : 0 < criticalTrialDenominator N p A B alpha :=
  mul_pos (Real.rpow_pos_of_pos hA _) (Real.rpow_pos_of_pos hB _)

theorem criticalTrialDenominator_hasDerivAt_zero (N : ℕ) (p : ℝ) {A B : ℝ}
    (hA : 0 < A) (hB : 0 < B) :
    HasDerivAt (criticalTrialDenominator N p A B)
      (B * (p * Real.log A - Real.log B) / ((N : ℝ) * (p - 1))) 0 := by
  let d : ℝ := (N : ℝ) * (p - 1)
  have hEA : HasDerivAt (fun alpha : ℝ => p * alpha / d) (p / d) 0 := by
    have hmul : HasDerivAt (fun alpha : ℝ => p * alpha) p 0 := hasDerivAt_const_mul p
    exact hmul.div_const d
  have hEB : HasDerivAt (fun alpha : ℝ => 1 - alpha / d) (-(1 / d)) 0 := by
    have hraw : HasDerivAt (fun alpha : ℝ => 1 - alpha / d) ((0 : ℝ) - 1 / d) 0 :=
      Eq.mp (by rfl) ((hasDerivAt_const (0 : ℝ) (1 : ℝ)).sub
        ((hasDerivAt_id (0 : ℝ)).div_const d))
    simpa only [zero_sub] using hraw
  have h := (hEA.const_rpow hA).mul (hEB.const_rpow hB)
  change HasDerivAt (criticalTrialDenominator N p A B) _ 0 at h
  convert h using 1 <;>
    simp only [mul_zero, zero_div, sub_zero, Real.rpow_zero, Real.rpow_one, one_mul, mul_one, d] <;> ring

/-- The scalar step uses a genuine difference-quotient limit, since the
totalized Gamma energy at alpha=0 is not its alpha-downarrow-zero value. -/
theorem critical_quotient_first_order_tendsto {N : ℕ} (hN : 1 ≤ N)
    {p : ℝ} (hp : 1 < p) {A B J : ℝ} (hA : 0 < A) (hB : 0 < B)
    {D : ℝ → ℝ} (hD : Tendsto (fun alpha : ℝ => (D alpha - B) / alpha)
      (𝓝[>] (0 : ℝ)) (𝓝 J)) :
    Tendsto (fun alpha : ℝ => (D alpha / criticalTrialDenominator N p A B alpha - 1) / alpha)
      (𝓝[>] (0 : ℝ)) (𝓝 (J / B + (Real.log B - p * Real.log A) / ((N : ℝ) * (p - 1)))) := by
  let X := criticalTrialDenominator N p A B
  let d : ℝ := (N : ℝ) * (p - 1)
  let L : ℝ := B * (p * Real.log A - Real.log B) / d
  have hx : HasDerivAt X L 0 := criticalTrialDenominator_hasDerivAt_zero N p hA hB
  have hx0 : X 0 = B := criticalTrialDenominator_zero N p A B
  have hs : Tendsto (fun alpha : ℝ => (X alpha - B) / alpha) (𝓝[>] (0 : ℝ)) (𝓝 L) := by
    simpa only [zero_add, hx0, smul_eq_mul, div_eq_mul_inv, mul_comm] using hx.tendsto_slope_zero_right
  have hX : Tendsto X (𝓝[>] (0 : ℝ)) (𝓝 B) := by
    simpa only [hx0] using hx.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  have hlim := (hD.sub hs).div hX hB.ne'
  have hNr : (0 : ℝ) < N := by exact_mod_cast Nat.lt_of_lt_of_le Nat.zero_lt_one hN
  have hd : 0 < d := mul_pos hNr (sub_pos.mpr hp)
  have hvalue : (J - L) / B = J / B + (Real.log B - p * Real.log A) / d := by
    dsimp only [L]
    field_simp [hB.ne', hd.ne']
    <;> ring
  rw [hvalue] at hlim
  apply hlim.congr'
  filter_upwards [self_mem_nhdsWithin] with alpha ha
  have hxpos : 0 < X alpha := criticalTrialDenominator_pos N p hA hB alpha
  change ((D alpha - B) / alpha - (X alpha - B) / alpha) / X alpha =
    (D alpha / X alpha - 1) / alpha
  field_simp [(show 0 < alpha from ha).ne', hxpos.ne']
  <;> ring

/-- Exact binding to the ACTUAL original normalized trial interaction;
both constraints and the full-real own-P legality were paid by TrialRoot. -/
theorem criticalTrial_normalized_interaction_eq {N : ℕ} (hN : 1 ≤ N) {p alpha t : ℝ}
    (hp : 1 < p) (hparams : (zeroParameters N p (2 * p) alpha).IsAdmissible)
    (ht : |t| * interiorPerturbationBound N ≤ 1 / 2) :
    interaction (zeroParameters N p (2 * p) alpha)
      (normalizedProfile (zeroParameters N p (2 * p) alpha) (trialRoot N p t)) =
      criticalTrialQuotient N p t alpha := by
  let params := zeroParameters N p (2 * p) alpha
  have hp0 : 0 < p := zero_lt_one.trans hp
  have hv : AdmissibleFunction params (trialRoot N p t) := trialRoot_admissible hN hp0 ht
  have hn : NonzeroAE (trialRoot N p t) := trialRoot_nonzero hN hp0 ht
  rw [normalizedProfile_interaction_eq_quotient hparams hv hn]
  change interaction params (trialRoot N p t) /
    (massL2 (trialRoot N p t) ^ massExponent params *
      localLq (2 * p) (trialRoot N p t) ^ localExponent params) = criticalTrialQuotient N p t alpha
  have hD : interaction params (trialRoot N p t) =
      pairEnergy (rieszKernel N alpha) (perturbedBall N t) (perturbedBall N t) :=
    trialRoot_interaction hparams ht
  rw [hD, trialRoot_critical_localLq hp0, critical_massExponent hN hp alpha,
    critical_localExponent hN hp alpha]
  rfl

theorem criticalTrialQuotient_first_order_tendsto {N : ℕ} (hN : 1 ≤ N) {p t : ℝ}
    (hp : 1 < p) (ht : |t| * interiorPerturbationBound N ≤ 1 / 2) :
    Tendsto (fun alpha : ℝ => (criticalTrialQuotient N p t alpha - 1) / alpha)
      (𝓝[>] (0 : ℝ)) (𝓝 (trialRestoredCriticalForm N p t)) := by
  have hp0 : 0 < p := zero_lt_one.trans hp
  have hv : AdmissibleFunction (zeroParameters N p (2 * p) 0) (trialRoot N p t) :=
    trialRoot_admissible hN hp0 ht
  have hn : NonzeroAE (trialRoot N p t) := trialRoot_nonzero hN hp0 ht
  have hA : 0 < massL2 (trialRoot N p t) := hv.massL2_pos hn
  have hB : 0 < massL2 (perturbedBall N t) := by
    rw [perturbedBall_massL2_quadratic hN t]
    have h := mul_nonneg (sq_nonneg t) (massL2_nonneg (interiorPerturbation N))
    linarith
  exact critical_quotient_first_order_tendsto hN hp hA hB
    (perturbedBall_pairEnergy_first_order_tendsto hN t)

theorem perturbedBall_zero (N : ℕ) : perturbedBall N 0 = ballTrial N := by
  funext x
  simp only [perturbedBall, Pi.add_apply, P2Mass.amplitude, zero_mul, add_zero]

theorem trialRoot_massL2_zero {N : ℕ} (hN : 1 ≤ N) {p : ℝ} (hp : 0 < p) :
    massL2 (trialRoot N p 0) = 1 := by
  rw [trialRoot_massL2, perturbedBall_zero]
  exact ballTrial_localLq hN (div_pos (by norm_num) hp)

theorem trialRestoredCriticalForm_zero {N : ℕ} (hN : 1 ≤ N) {p : ℝ} (hp : 0 < p) :
    trialRestoredCriticalForm N p 0 = criticalForm (ballTrial N) := by
  unfold trialRestoredCriticalForm
  rw [trialRoot_massL2_zero hN hp, perturbedBall_zero, ballTrial_massL2 hN]
  simp only [div_one, Real.log_one, mul_zero, sub_self, zero_div, add_zero]

/-- True first variation of the ACTUAL original restoring coefficient,
including every p>2 sector. Both moment derivatives are actually zero. -/
theorem trialRestoredCriticalForm_hasDerivAt_zero {N : ℕ} (hN : 1 ≤ N) {p : ℝ} (hp : 0 < p) :
    HasDerivAt (trialRestoredCriticalForm N p) (2 * interiorSignedPairing N) 0 := by
  have hA := (trialRoot_moments_hasDerivAt_zero hN hp).1
  have hB := perturbedBall_massL2_hasDerivAt_zero hN
  have hAz := trialRoot_massL2_zero hN hp
  have hBz : massL2 (perturbedBall N 0) = 1 := by rw [perturbedBall_zero, ballTrial_massL2 hN]
  have hAn : massL2 (trialRoot N p 0) ≠ 0 := by rw [hAz]; norm_num
  have hBn : massL2 (perturbedBall N 0) ≠ 0 := by rw [hBz]; norm_num
  have hJ := (perturbedBall_criticalForm_hasDerivAt_zero hN).div hB hBn
  have hlog := ((hB.log hBn).sub ((hA.log hAn).const_mul p)).div_const ((N : ℝ) * (p - 1))
  have h := hJ.add hlog
  change HasDerivAt (trialRestoredCriticalForm N p) _ 0 at h
  simpa only [hAz, hBz, mul_one, div_one, mul_zero, zero_mul, sub_zero, zero_sub,
    one_pow, zero_div, add_zero] using h

/-- One actual source-legal fixed small trial STRICTLY improves the restored
critical coefficient of the ball. This is derived, not a target premise. -/
theorem exists_strictly_improving_critical_trial {N : ℕ} (hN : 1 ≤ N) {p : ℝ} (hp : 1 < p) :
    ∃ t : ℝ, 0 < t ∧ |t| * interiorPerturbationBound N ≤ 1 / 2 ∧
      criticalForm (ballTrial N) < trialRestoredCriticalForm N p t := by
  have hp0 : 0 < p := zero_lt_one.trans hp
  have hd := trialRestoredCriticalForm_hasDerivAt_zero hN hp0
  have hP := interiorSignedPairing_pos hN
  have hs : Tendsto (fun t : ℝ => (trialRestoredCriticalForm N p t - criticalForm (ballTrial N)) / t)
      (𝓝[>] (0 : ℝ)) (𝓝 (2 * interiorSignedPairing N)) := by
    simpa only [zero_add, trialRestoredCriticalForm_zero hN hp0, smul_eq_mul,
      div_eq_mul_inv, mul_comm] using hd.tendsto_slope_zero_right
  have hpos : ∀ᶠ t in 𝓝[>] (0 : ℝ), 0 <
      (trialRestoredCriticalForm N p t - criticalForm (ballTrial N)) / t :=
    hs.eventually (lt_mem_nhds (mul_pos (show (0 : ℝ) < 2 from two_pos) hP))
  have hC := interiorPerturbationBound_pos hN
  have hsmall : ∀ᶠ t in 𝓝[>] (0 : ℝ), t < (1 / 2 : ℝ) / interiorPerturbationBound N :=
    (gt_mem_nhds (div_pos (by norm_num) hC)).filter_mono nhdsWithin_le_nhds
  have hpositive : ∀ᶠ t in 𝓝[>] (0 : ℝ), 0 < t := self_mem_nhdsWithin
  obtain ⟨t, ht, htsmall, htpos⟩ := (hpositive.and (hsmall.and hpos)).exists
  have ht0 : 0 < t := ht
  have hbound : |t| * interiorPerturbationBound N ≤ 1 / 2 := by
    rw [abs_of_pos ht0]
    exact ((lt_div_iff₀ hC).mp htsmall).le
  refine ⟨t, ht0, hbound, ?_⟩
  have hdifference : 0 < trialRestoredCriticalForm N p t - criticalForm (ballTrial N) :=
    (div_pos_iff_of_pos_right ht0).mp htpos
  exact sub_pos.mp hdifference

end TfcTf000.AlphaZero
