import Conjectures.Tfc.Tf028.AlphaZeroTrialRoot
import Conjectures.Tfc.Tf028.AlphaZeroTrialVariation
import Mathlib.Analysis.Calculus.Deriv.Abs
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

-- Adapted from the Goldbach Proofs TFC v4.32.1 reference archive.

-- Adapted from the Goldbach Proofs TFC v4.32.1 reference archive.

section

-- Adapted from the Goldbach Proofs TFC v4.32.1 reference archive.
-- Archive SHA-256 b1f082414b94cc6c0210d0cf51048eb5cbfed47415b2aca43a0674907a70a9e0.


/-!
# Actual positive-power moments of the separated indicator trial

F040, original Section 6, using the approved concrete indicator adaptation.
The integral moment is computed from the actual nested ball pieces for
every positive exponent, including m=2/p<1. This is a scalar identity on
finite supports, not differentiation in a quasi-Banach space. Its genuine
derivative at t=0 is zero because both pieces have unit signed mass.
The source root and critical L2p moments consume this exact integral formula.
-/

noncomputable section
open MeasureTheory Filter Set
open scoped Topology ENNReal

namespace TfcTf000.AlphaZero

def trialMomentCurve (N : ℕ) (m t : ℝ) : ℝ :=
  1 + innerTrialMass N * (|1 + t / innerTrialMass N| ^ m - 1) +
    outerTrialMass N * (|1 - t / outerTrialMass N| ^ m - 1)

/-- A literal pointwise partition of the actual trial density. The exterior
is zero, and every positive exponent of zero is treated explicitly. -/
theorem perturbedBall_power_identity {N : ℕ} {m : ℝ} (hm : 0 < m) (t : ℝ) :
    absPow (N := N) m (perturbedBall N t) =
      ballTrial N +
        P2Mass.amplitude (|1 + t / innerTrialMass N| ^ m - 1) (scaledBall N (1 / 4)) +
        P2Mass.amplitude (|1 - t / outerTrialMass N| ^ m - 1)
          (scaledBall N (3 / 4) - scaledBall N (1 / 2)) := by
  funext x
  have hR := unitRadius_pos N
  have scaled_mem (k : ℝ) (hx : x ∈ Metric.ball (0 : Space N) (k * unitRadius N)) :
      scaledBall N k x = 1 := by
    simpa only [scaledBall, TfcTf000.ballIndicator] using
      (indicator_of_mem hx (fun _ : Space N => (1 : ℝ)))
  have scaled_not_mem (k : ℝ) (hx : x ∉ Metric.ball (0 : Space N) (k * unitRadius N)) :
      scaledBall N k x = 0 := by
    simpa only [scaledBall, TfcTf000.ballIndicator] using
      (indicator_of_notMem hx (fun _ : Space N => (1 : ℝ)))
  have ball_mem (hx : x ∈ Metric.ball (0 : Space N) (unitRadius N)) :
      ballTrial N x = 1 := by
    simpa only [ballTrial, TfcTf000.ballIndicator] using
      (indicator_of_mem hx (fun _ : Space N => (1 : ℝ)))
  have ball_not_mem (hx : x ∉ Metric.ball (0 : Space N) (unitRadius N)) :
      ballTrial N x = 0 := by
    simpa only [ballTrial, TfcTf000.ballIndicator] using
      (indicator_of_notMem hx (fun _ : Space N => (1 : ℝ)))
  by_cases h1 : x ∈ Metric.ball (0 : Space N) ((1 / 4 : ℝ) * unitRadius N)
  · have hx1 : ‖x‖ < (1 / 4 : ℝ) * unitRadius N := by
      simpa only [Metric.mem_ball, dist_zero_right] using h1
    have h2 : x ∈ Metric.ball (0 : Space N) ((1 / 2 : ℝ) * unitRadius N) := by
      simp only [Metric.mem_ball, dist_zero_right]; linarith
    have h3 : x ∈ Metric.ball (0 : Space N) ((3 / 4 : ℝ) * unitRadius N) := by
      simp only [Metric.mem_ball, dist_zero_right]; linarith
    have hB : x ∈ Metric.ball (0 : Space N) (unitRadius N) := by
      simp only [Metric.mem_ball, dist_zero_right]; linarith
    simp only [absPow, perturbedBall, interiorPerturbation, Pi.add_apply, Pi.sub_apply,
      P2Mass.amplitude]
    rw [scaled_mem (1 / 4) h1, scaled_mem (1 / 2) h2, scaled_mem (3 / 4) h3, ball_mem hB]
    simp only [sub_self, mul_zero, sub_zero, mul_one, one_mul, add_zero, one_div, div_eq_mul_inv]
    ring
  · by_cases h3 : x ∈ Metric.ball (0 : Space N) ((3 / 4 : ℝ) * unitRadius N)
    · have hx3 : ‖x‖ < (3 / 4 : ℝ) * unitRadius N := by
        simpa only [Metric.mem_ball, dist_zero_right] using h3
      have hB : x ∈ Metric.ball (0 : Space N) (unitRadius N) := by
        simp only [Metric.mem_ball, dist_zero_right]; linarith
      by_cases h2 : x ∈ Metric.ball (0 : Space N) ((1 / 2 : ℝ) * unitRadius N)
      · simp only [absPow, perturbedBall, interiorPerturbation, Pi.add_apply, Pi.sub_apply,
          P2Mass.amplitude, scaled_not_mem _ h1, scaled_mem _ h2, scaled_mem _ h3, ball_mem hB,
          sub_self, mul_zero, zero_sub, neg_zero, add_zero, abs_one, Real.one_rpow]
      · simp only [absPow, perturbedBall, interiorPerturbation, Pi.add_apply, Pi.sub_apply,
          P2Mass.amplitude]
        rw [scaled_not_mem (1 / 4) h1, scaled_not_mem (1 / 2) h2, scaled_mem (3 / 4) h3, ball_mem hB]
        simp only [mul_zero, zero_sub, sub_zero, mul_one, one_mul, add_zero, one_div, div_eq_mul_inv]
        have heq : 1 + t * -(outerTrialMass N)⁻¹ = 1 - t * (outerTrialMass N)⁻¹ := by ring
        rw [heq]
        ring
    · have h2 : x ∉ Metric.ball (0 : Space N) ((1 / 2 : ℝ) * unitRadius N) := by
        intro hx2
        have hn : ‖x‖ < (1 / 2 : ℝ) * unitRadius N := by
          simpa only [Metric.mem_ball, dist_zero_right] using hx2
        apply h3
        simp only [Metric.mem_ball, dist_zero_right]
        linarith
      by_cases hB : x ∈ Metric.ball (0 : Space N) (unitRadius N)
      · simp only [absPow, perturbedBall, interiorPerturbation, Pi.add_apply, Pi.sub_apply,
          P2Mass.amplitude, scaled_not_mem _ h1, scaled_not_mem _ h2, scaled_not_mem _ h3,
          ball_mem hB, sub_self, mul_zero, sub_zero, add_zero, abs_one, Real.one_rpow]
      · simp only [absPow, perturbedBall, interiorPerturbation, Pi.add_apply, Pi.sub_apply,
          P2Mass.amplitude, scaled_not_mem _ h1, scaled_not_mem _ h2, scaled_not_mem _ h3,
          ball_not_mem hB, sub_self, mul_zero, sub_zero, add_zero, abs_zero,
          Real.zero_rpow hm.ne']

theorem perturbedBall_power_integrable {N : ℕ} {m : ℝ} (hm : 0 < m) (t : ℝ) :
    Integrable (absPow (N := N) m (perturbedBall N t)) (lebesgue N) := by
  rw [perturbedBall_power_identity hm t]
  exact ((ballTrial_integrable N).add
    ((scaledBall_integrable N (1 / 4)).const_mul _)).add
      (((scaledBall_integrable N (3 / 4)).sub (scaledBall_integrable N (1 / 2))).const_mul _)

/-- The source moment is an actual finite integral, computed rather than
provided as a Taylor or convergence assumption. -/
theorem perturbedBall_localLq_eq_curve {N : ℕ} (hN : 1 ≤ N) {m : ℝ}
    (hm : 0 < m) (t : ℝ) :
    localLq m (perturbedBall N t) = trialMomentCurve N m t := by
  change (∫ x, absPow m (perturbedBall N t) x ∂lebesgue N) = _
  rw [perturbedBall_power_identity hm t]
  let ai := |1 + t / innerTrialMass N| ^ m - 1
  let ao := |1 - t / outerTrialMass N| ^ m - 1
  have hi : Integrable (P2Mass.amplitude ai (scaledBall N (1 / 4))) (lebesgue N) :=
    (scaledBall_integrable N (1 / 4)).const_mul ai
  have ho : Integrable (P2Mass.amplitude ao (scaledBall N (3 / 4) - scaledBall N (1 / 2)))
      (lebesgue N) :=
    ((scaledBall_integrable N (3 / 4)).sub (scaledBall_integrable N (1 / 2))).const_mul ao
  change (∫ x, (ballTrial N + P2Mass.amplitude ai (scaledBall N (1 / 4)) +
    P2Mass.amplitude ao (scaledBall N (3 / 4) - scaledBall N (1 / 2))) x ∂lebesgue N) = _
  change (∫ x, (ballTrial N + P2Mass.amplitude ai (scaledBall N (1 / 4))) x +
    P2Mass.amplitude ao (scaledBall N (3 / 4) - scaledBall N (1 / 2)) x ∂lebesgue N) = _
  rw [integral_add ((ballTrial_integrable N).add hi) ho]
  change (∫ x, ballTrial N x + P2Mass.amplitude ai (scaledBall N (1 / 4)) x ∂lebesgue N) +
    (∫ x, P2Mass.amplitude ao (scaledBall N (3 / 4) - scaledBall N (1 / 2)) x ∂lebesgue N) = _
  rw [integral_add (ballTrial_integrable N) hi]
  change (∫ x, ballTrial N x ∂lebesgue N) +
    (∫ x, ai * scaledBall N (1 / 4) x ∂lebesgue N) +
    (∫ x, ao * (scaledBall N (3 / 4) x - scaledBall N (1 / 2) x) ∂lebesgue N) = _
  rw [integral_const_mul, integral_const_mul,
    integral_sub (scaledBall_integrable N (3 / 4)) (scaledBall_integrable N (1 / 2)),
    scaledBall_integral hN (by norm_num : (0 : ℝ) < 1 / 4),
    scaledBall_integral hN (by norm_num : (0 : ℝ) < 3 / 4),
    scaledBall_integral hN (by norm_num : (0 : ℝ) < 1 / 2)]
  have hb := perturbedBall_integral_one hN (0 : ℝ)
  have hfun : perturbedBall N 0 = ballTrial N := by
    funext x; simp only [perturbedBall, Pi.add_apply, P2Mass.amplitude, zero_mul, add_zero]
  rw [hfun] at hb
  rw [hb]
  dsimp only [ai, ao, trialMomentCurve, innerTrialMass, outerTrialMass]
  ring

theorem trialMomentCurve_zero (N : ℕ) (m : ℝ) : trialMomentCurve N m 0 = 1 := by
  simp only [trialMomentCurve, zero_div, add_zero, sub_zero, abs_one, Real.one_rpow,
    sub_self, mul_zero]

private theorem affine_abs_power_deriv (a m : ℝ) :
    HasDerivAt (fun t : ℝ => |1 + a * t| ^ m) (a * m) 0 := by
  have ha : HasDerivAt (fun t : ℝ => 1 + a * t) a 0 := by
    have hraw : HasDerivAt (fun t : ℝ => 1 + a * t) (a * (1 : ℝ)) 0 :=
      Eq.mp (by rfl) (((hasDerivAt_id (0 : ℝ)).const_mul a).const_add 1)
    simpa only [mul_one] using hraw
  have habs : HasDerivAt (fun t : ℝ => |1 + a * t|) a 0 := by
    simpa only [Function.comp_def, one_mul] using
      (hasDerivAt_abs_pos (by norm_num : (0 : ℝ) < 1 + a * (0 : ℝ))).comp (0 : ℝ) ha
  have hpow := habs.rpow_const (p := m) (Or.inl (by norm_num : |1 + a * (0 : ℝ)| ≠ 0))
  simpa only [mul_zero, add_zero, abs_one, Real.one_rpow, mul_one] using hpow

/-- A genuine scalar derivative, valid for every positive m including
m<1, since the two scalar bases are 1 at zero. -/
theorem trialMomentCurve_hasDerivAt_zero {N : ℕ} (hN : 1 ≤ N) (m : ℝ) :
    HasDerivAt (trialMomentCurve N m) 0 0 := by
  have hi := ((affine_abs_power_deriv (innerTrialMass N)⁻¹ m).sub_const 1).const_mul
    (innerTrialMass N)
  have ho := ((affine_abs_power_deriv (-(outerTrialMass N)⁻¹) m).sub_const 1).const_mul
    (outerTrialMass N)
  have hsum := (hi.const_add 1).add ho
  change HasDerivAt (fun t : ℝ =>
    1 + innerTrialMass N * (|1 + (innerTrialMass N)⁻¹ * t| ^ m - 1) +
    outerTrialMass N * (|1 + -(outerTrialMass N)⁻¹ * t| ^ m - 1))
    (innerTrialMass N * ((innerTrialMass N)⁻¹ * m) +
      outerTrialMass N * (-(outerTrialMass N)⁻¹ * m)) 0 at hsum
  have heq : (fun t : ℝ => 1 + innerTrialMass N * (|1 + (innerTrialMass N)⁻¹ * t| ^ m - 1) +
      outerTrialMass N * (|1 + -(outerTrialMass N)⁻¹ * t| ^ m - 1)) = trialMomentCurve N m := by
    funext t
    have h1 : 1 + (innerTrialMass N)⁻¹ * t = 1 + t / innerTrialMass N := by ring
    have h2 : 1 + -(outerTrialMass N)⁻¹ * t = 1 - t / outerTrialMass N := by ring
    simp only [h1, h2, trialMomentCurve]
  rw [heq] at hsum
  have hderiv : innerTrialMass N * ((innerTrialMass N)⁻¹ * m) +
      outerTrialMass N * (-(outerTrialMass N)⁻¹ * m) = 0 := by
    field_simp [(innerTrialMass_pos N).ne', (outerTrialMass_pos hN).ne']
    <;> ring
  simpa only [hderiv] using hsum

theorem perturbedBall_localLq_hasDerivAt_zero {N : ℕ} (hN : 1 ≤ N) {m : ℝ}
    (hm : 0 < m) : HasDerivAt (fun t : ℝ => localLq m (perturbedBall N t)) 0 0 := by
  have heq : (fun t : ℝ => localLq m (perturbedBall N t)) = trialMomentCurve N m :=
    funext (perturbedBall_localLq_eq_curve hN hm)
  rw [heq]
  exact trialMomentCurve_hasDerivAt_zero hN m

theorem perturbedBall_massL2_hasDerivAt_zero {N : ℕ} (hN : 1 ≤ N) :
    HasDerivAt (fun t : ℝ => massL2 (perturbedBall N t)) 0 0 := by
  have heq : (fun t : ℝ => massL2 (perturbedBall N t)) =
      fun t : ℝ => localLq (2 : ℝ) (perturbedBall N t) := by
    funext t
    simp only [massL2, localLq, absPow, Real.rpow_two]
  rw [heq]
  exact perturbedBall_localLq_hasDerivAt_zero hN (by norm_num : (0 : ℝ) < 2)

theorem trialRoot_moments_hasDerivAt_zero {N : ℕ} (hN : 1 ≤ N) {p : ℝ} (hp : 0 < p) :
    HasDerivAt (fun t : ℝ => massL2 (trialRoot N p t)) 0 0 ∧
      HasDerivAt (fun t : ℝ => localLq (2 * p) (trialRoot N p t)) 0 0 := by
  constructor
  · have heq := funext (trialRoot_massL2 (N := N) p)
    rw [heq]
    exact perturbedBall_localLq_hasDerivAt_zero hN (div_pos (by norm_num) hp)
  · have heq : (fun t : ℝ => localLq (2 * p) (trialRoot N p t)) =
        (fun t : ℝ => massL2 (perturbedBall N t)) :=
      funext (fun t => trialRoot_critical_localLq (N := N) (t := t) hp)
    rw [heq]
    exact perturbedBall_massL2_hasDerivAt_zero hN

end TfcTf000.AlphaZero
end
end


section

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
end
end
