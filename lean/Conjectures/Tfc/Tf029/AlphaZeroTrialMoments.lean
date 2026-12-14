import Conjectures.Tfc.Tf029.AlphaZeroTrialRoot
import Mathlib.Analysis.Calculus.Deriv.Abs
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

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
