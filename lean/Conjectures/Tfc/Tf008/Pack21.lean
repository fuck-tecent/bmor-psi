import Mathlib.Analysis.Calculus.Deriv.Abs
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Deriv
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Tactic
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Constructions.HaarToSphere
import Conjectures.Tfc.Tf008.Pack09
import Conjectures.Tfc.Tf008.Pack18
import Conjectures.Tfc.Tf008.Pack20

-- Ported from the official TFC Apache-2.0 4.32.1 reference archive
-- (commit 243c7a8980cd5688cb28803d8a461ec88d290945) to the 4.36.0 toolchain.

noncomputable section

section S01
/-!
# Actual positive-power moments of the separated indicator trial

F040, original Section 6, using the approved concrete indicator adaptation.
The integral moment is computed from the actual nested ball pieces for
every positive exponent, including m=2/p<1. This is a scalar identity on
finite supports, not differentiation in a quasi-Banach space. Its genuine
derivative at t=0 is zero because both pieces have unit signed mass.
The source root and critical L2p moments consume this exact integral formula.
-/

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
end S01

section S02
/-!
# Strictly positive actual finite-part pairing of the concrete trial

F040, original (6.3)-(6.5), with the approved separated-indicator adaptation.
The actual logarithmic ball row is bounded on the trial's compact interior
support, and all three product integrals are proved finite. The normalized
inner-ball average is greater than the normalized outer-annulus average.
This gives a strictly positive actual signed pairing, in every N>=1.
The equality of this pairing with the critical quadratic form's cross term
remains the following cutoff/Fubini consumer; it is not assumed here.
-/

open MeasureTheory Set Filter

namespace TfcTf000.AlphaZero

def ballLogValue (N : ℕ) (x : Space N) : ℝ :=
  firstCoefficient N + Real.log (unitRadius N ^ 2 - ‖x‖ ^ 2) / 2

def ballLogInteriorBound (N : ℕ) : ℝ :=
  |firstCoefficient N| + |Real.log ((7 / 16 : ℝ) * unitRadius N ^ 2)| +
    |Real.log (unitRadius N ^ 2)| + 1

def interiorSignedPairing (N : ℕ) : ℝ :=
  ∫ x, interiorPerturbation N x * ballLogValue N x ∂lebesgue N

theorem ballLogValue_measurable (N : ℕ) : Measurable (ballLogValue N) :=
  measurable_const.add
    ((measurable_const.sub (measurable_norm.pow_const (2 : ℕ))).log.div_const 2)

theorem ballLogInteriorBound_nonneg (N : ℕ) : 0 ≤ ballLogInteriorBound N := by
  dsimp only [ballLogInteriorBound]
  positivity

/-- The actual row is uniformly bounded only on the fixed interior support.
No global bound on the logarithm at the sphere is asserted. -/
theorem ballLogValue_abs_le_on_interior {N : ℕ} {x : Space N}
    (hx : ‖x‖ ≤ (3 / 4 : ℝ) * unitRadius N) :
    |ballLogValue N x| ≤ ballLogInteriorBound N := by
  have hR := unitRadius_pos N
  have hlow : (0 : ℝ) < (7 / 16 : ℝ) * unitRadius N ^ 2 := by positivity
  have hgap : (7 / 16 : ℝ) * unitRadius N ^ 2 ≤ unitRadius N ^ 2 - ‖x‖ ^ 2 := by
    nlinarith [norm_nonneg x]
  have hupper : unitRadius N ^ 2 - ‖x‖ ^ 2 ≤ unitRadius N ^ 2 := by nlinarith
  have hloglow := Real.log_le_log hlow hgap
  have hlogup := Real.log_le_log (hlow.trans_le hgap) hupper
  have hlogabs : |Real.log (unitRadius N ^ 2 - ‖x‖ ^ 2)| ≤
      |Real.log ((7 / 16 : ℝ) * unitRadius N ^ 2)| + |Real.log (unitRadius N ^ 2)| := by
    rw [abs_le]
    constructor
    · linarith [neg_abs_le (Real.log ((7 / 16 : ℝ) * unitRadius N ^ 2)),
        abs_nonneg (Real.log (unitRadius N ^ 2))]
    · linarith [le_abs_self (Real.log (unitRadius N ^ 2)),
        abs_nonneg (Real.log ((7 / 16 : ℝ) * unitRadius N ^ 2))]
  have hsum := abs_add_le (firstCoefficient N) (Real.log (unitRadius N ^ 2 - ‖x‖ ^ 2) / 2)
  rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)] at hsum
  change |firstCoefficient N + Real.log (unitRadius N ^ 2 - ‖x‖ ^ 2) / 2| ≤ _
  dsimp only [ballLogInteriorBound]
  linarith [abs_nonneg (Real.log ((7 / 16 : ℝ) * unitRadius N ^ 2)),
    abs_nonneg (Real.log (unitRadius N ^ 2))]

theorem scaledBall_log_integrable {N : ℕ} {k : ℝ} (hk : k ≤ 3 / 4) :
    Integrable (fun x => scaledBall N k x * ballLogValue N x) (lebesgue N) := by
  have hmajor := (scaledBall_integrable N k).norm.const_mul (ballLogInteriorBound N)
  apply hmajor.mono'
    ((scaledBall_measurable N k).mul (ballLogValue_measurable N)).aestronglyMeasurable
  apply Eventually.of_forall
  intro x
  change ‖scaledBall N k x * ballLogValue N x‖ ≤
    ballLogInteriorBound N * ‖scaledBall N k x‖
  by_cases hx : x ∈ Metric.ball (0 : Space N) (k * unitRadius N)
  · have hn : ‖x‖ < k * unitRadius N := by
      simpa only [Metric.mem_ball, dist_zero_right] using hx
    have hinside : ‖x‖ ≤ (3 / 4 : ℝ) * unitRadius N :=
      hn.le.trans (mul_le_mul_of_nonneg_right hk (unitRadius_pos N).le)
    have hb : scaledBall N k x = 1 := by
      simpa only [scaledBall, TfcTf000.ballIndicator] using
        (indicator_of_mem hx (fun _ : Space N => (1 : ℝ)))
    simpa only [hb, one_mul, norm_one, mul_one, Real.norm_eq_abs] using
      ballLogValue_abs_le_on_interior hinside
  · have hb : scaledBall N k x = 0 := by
      simpa only [scaledBall, TfcTf000.ballIndicator] using
        (indicator_of_notMem hx (fun _ : Space N => (1 : ℝ)))
    simp only [hb, zero_mul, norm_zero, mul_zero, le_refl]

theorem interiorPerturbation_log_integrable (N : ℕ) :
    Integrable (fun x => interiorPerturbation N x * ballLogValue N x) (lebesgue N) := by
  have hmajor := (interiorPerturbation_integrable N).norm.const_mul (ballLogInteriorBound N)
  apply hmajor.mono'
    ((interiorPerturbation_measurable N).mul (ballLogValue_measurable N)).aestronglyMeasurable
  apply Eventually.of_forall
  intro x
  change ‖interiorPerturbation N x * ballLogValue N x‖ ≤
    ballLogInteriorBound N * ‖interiorPerturbation N x‖
  by_cases hx : (3 / 4 : ℝ) * unitRadius N ≤ ‖x‖
  · simp only [interiorPerturbation_support hx, zero_mul, norm_zero, mul_zero, le_refl]
  · have hlog := ballLogValue_abs_le_on_interior (le_of_lt (lt_of_not_ge hx))
    rw [Real.norm_eq_abs, abs_mul, Real.norm_eq_abs]
    simpa only [mul_comm] using mul_le_mul_of_nonneg_left hlog (abs_nonneg (interiorPerturbation N x))

theorem innerBall_log_lower {N : ℕ} {x : Space N}
    (hx : ‖x‖ < (1 / 4 : ℝ) * unitRadius N) :
    firstCoefficient N + Real.log ((15 / 16 : ℝ) * unitRadius N ^ 2) / 2 ≤ ballLogValue N x := by
  have hR := unitRadius_pos N
  have hp : (0 : ℝ) < (15 / 16 : ℝ) * unitRadius N ^ 2 := by positivity
  have hgap : (15 / 16 : ℝ) * unitRadius N ^ 2 ≤ unitRadius N ^ 2 - ‖x‖ ^ 2 := by
    nlinarith [norm_nonneg x]
  have hl := Real.log_le_log hp hgap
  dsimp only [ballLogValue]
  linarith

theorem outerAnnulus_log_upper {N : ℕ} {x : Space N}
    (hlo : (1 / 2 : ℝ) * unitRadius N ≤ ‖x‖)
    (hhi : ‖x‖ < (3 / 4 : ℝ) * unitRadius N) :
    ballLogValue N x ≤ firstCoefficient N + Real.log ((3 / 4 : ℝ) * unitRadius N ^ 2) / 2 := by
  have hR := unitRadius_pos N
  have hgap : 0 < unitRadius N ^ 2 - ‖x‖ ^ 2 := by nlinarith [norm_nonneg x]
  have hup : unitRadius N ^ 2 - ‖x‖ ^ 2 ≤ (3 / 4 : ℝ) * unitRadius N ^ 2 := by
    nlinarith [norm_nonneg x]
  have hl := Real.log_le_log hgap hup
  dsimp only [ballLogValue]
  linarith

theorem outerAnnulus_nonnegative (N : ℕ) (x : Space N) :
    0 ≤ scaledBall N (3 / 4) x - scaledBall N (1 / 2) x := by
  have hR := unitRadius_pos N
  by_cases h2 : x ∈ Metric.ball (0 : Space N) ((1 / 2 : ℝ) * unitRadius N)
  · have hn : ‖x‖ < (1 / 2 : ℝ) * unitRadius N := by
      simpa only [Metric.mem_ball, dist_zero_right] using h2
    have h3 : x ∈ Metric.ball (0 : Space N) ((3 / 4 : ℝ) * unitRadius N) := by
      simp only [Metric.mem_ball, dist_zero_right]; linarith
    simp only [scaledBall, TfcTf000.ballIndicator, indicator_of_mem h2, indicator_of_mem h3,
      sub_self, le_refl]
  · have hz : scaledBall N (1 / 2) x = 0 := by
      simpa only [scaledBall, TfcTf000.ballIndicator] using
        (indicator_of_notMem h2 (fun _ : Space N => (1 : ℝ)))
    rw [hz, sub_zero]
    exact (scaledBall_bounds N (3 / 4) x).1

theorem interiorSignedPairing_eq_averages (N : ℕ) :
    interiorSignedPairing N =
      (∫ x, scaledBall N (1 / 4) x * ballLogValue N x ∂lebesgue N) / innerTrialMass N -
      (∫ x, (scaledBall N (3 / 4) x - scaledBall N (1 / 2) x) * ballLogValue N x
        ∂lebesgue N) / outerTrialMass N := by
  have hi := scaledBall_log_integrable (N := N) (by norm_num : (1 / 4 : ℝ) ≤ 3 / 4)
  have ho : Integrable (fun x => (scaledBall N (3 / 4) x - scaledBall N (1 / 2) x) *
      ballLogValue N x) (lebesgue N) := by
    apply ((scaledBall_log_integrable (N := N) (le_refl (3 / 4 : ℝ))).sub
      (scaledBall_log_integrable (N := N) (by norm_num : (1 / 2 : ℝ) ≤ 3 / 4))).congr
    exact Eventually.of_forall fun x => by simp only [Pi.sub_apply]; ring
  have heq : (fun x => interiorPerturbation N x * ballLogValue N x) =
      fun x => 1 / innerTrialMass N * (scaledBall N (1 / 4) x * ballLogValue N x) -
        1 / outerTrialMass N * ((scaledBall N (3 / 4) x - scaledBall N (1 / 2) x) * ballLogValue N x) := by
    funext x
    simp only [interiorPerturbation, Pi.sub_apply, P2Mass.amplitude]
    ring
  unfold interiorSignedPairing
  rw [heq, integral_sub (hi.const_mul _) (ho.const_mul _), integral_const_mul, integral_const_mul]
  ring

/-- The signed pairing of the ACTUAL mean-zero trial with the ACTUAL ball
logarithmic row is strictly positive; no positive cross-term is a premise. -/
theorem interiorSignedPairing_pos {N : ℕ} (hN : 1 ≤ N) : 0 < interiorSignedPairing N := by
  let Li := firstCoefficient N + Real.log ((15 / 16 : ℝ) * unitRadius N ^ 2) / 2
  let Lo := firstCoefficient N + Real.log ((3 / 4 : ℝ) * unitRadius N ^ 2) / 2
  have hi := scaledBall_log_integrable (N := N) (by norm_num : (1 / 4 : ℝ) ≤ 3 / 4)
  have ho : Integrable (fun x => (scaledBall N (3 / 4) x - scaledBall N (1 / 2) x) *
      ballLogValue N x) (lebesgue N) := by
    apply ((scaledBall_log_integrable (N := N) (le_refl (3 / 4 : ℝ))).sub
      (scaledBall_log_integrable (N := N) (by norm_num : (1 / 2 : ℝ) ≤ 3 / 4))).congr
    exact Eventually.of_forall fun x => by simp only [Pi.sub_apply]; ring
  have hinner := integral_mono_ae ((scaledBall_integrable N (1 / 4)).const_mul Li) hi
    (Eventually.of_forall fun x => by
      by_cases hx : x ∈ Metric.ball (0 : Space N) ((1 / 4 : ℝ) * unitRadius N)
      · have hn : ‖x‖ < (1 / 4 : ℝ) * unitRadius N := by
          simpa only [Metric.mem_ball, dist_zero_right] using hx
        have hb : scaledBall N (1 / 4) x = 1 := by
          simpa only [scaledBall, TfcTf000.ballIndicator] using
            (indicator_of_mem hx (fun _ : Space N => (1 : ℝ)))
        simpa only [hb, one_mul, mul_one, Li] using innerBall_log_lower hn
      · have hb : scaledBall N (1 / 4) x = 0 := by
          simpa only [scaledBall, TfcTf000.ballIndicator] using
            (indicator_of_notMem hx (fun _ : Space N => (1 : ℝ)))
        simp only [hb, zero_mul, mul_zero, le_refl])
  have houter := integral_mono_ae ho
    (((scaledBall_integrable N (3 / 4)).sub (scaledBall_integrable N (1 / 2))).const_mul Lo)
    (Eventually.of_forall fun x => by
      have hR := unitRadius_pos N
      by_cases h2 : x ∈ Metric.ball (0 : Space N) ((1 / 2 : ℝ) * unitRadius N)
      · have hn : ‖x‖ < (1 / 2 : ℝ) * unitRadius N := by
          simpa only [Metric.mem_ball, dist_zero_right] using h2
        have h3 : x ∈ Metric.ball (0 : Space N) ((3 / 4 : ℝ) * unitRadius N) := by
          simp only [Metric.mem_ball, dist_zero_right]; linarith
        simp only [scaledBall, TfcTf000.ballIndicator, indicator_of_mem h2, indicator_of_mem h3,
          Pi.sub_apply, sub_self, zero_mul, mul_zero, le_refl]
      · by_cases h3 : x ∈ Metric.ball (0 : Space N) ((3 / 4 : ℝ) * unitRadius N)
        · have hn3 : ‖x‖ < (3 / 4 : ℝ) * unitRadius N := by
            simpa only [Metric.mem_ball, dist_zero_right] using h3
          have hn2 : (1 / 2 : ℝ) * unitRadius N ≤ ‖x‖ := by
            simpa only [Metric.mem_ball, dist_zero_right, not_lt] using h2
          simpa only [scaledBall, TfcTf000.ballIndicator, indicator_of_notMem h2, indicator_of_mem h3,
            Pi.sub_apply, sub_zero, one_mul, mul_one, Lo] using outerAnnulus_log_upper hn2 hn3
        · simp only [scaledBall, TfcTf000.ballIndicator, indicator_of_notMem h2, indicator_of_notMem h3,
            Pi.sub_apply, sub_self, zero_mul, mul_zero, le_refl])
  rw [integral_const_mul, scaledBall_integral hN (by norm_num : (0 : ℝ) < 1 / 4)] at hinner
  change Li * innerTrialMass N ≤ _ at hinner
  simp only [Pi.sub_apply] at houter
  rw [integral_const_mul, integral_sub (scaledBall_integrable N (3 / 4))
    (scaledBall_integrable N (1 / 2)), scaledBall_integral hN (by norm_num : (0 : ℝ) < 3 / 4),
    scaledBall_integral hN (by norm_num : (0 : ℝ) < 1 / 2)] at houter
  change _ ≤ Lo * outerTrialMass N at houter
  have hI : Li ≤ (∫ x, scaledBall N (1 / 4) x * ballLogValue N x ∂lebesgue N) / innerTrialMass N :=
    (le_div_iff₀ (innerTrialMass_pos N)).mpr hinner
  have hO : (∫ x, (scaledBall N (3 / 4) x - scaledBall N (1 / 2) x) * ballLogValue N x
      ∂lebesgue N) / outerTrialMass N ≤ Lo :=
    (div_le_iff₀ (outerTrialMass_pos hN)).mpr houter
  have hR := unitRadius_pos N
  have hp : (0 : ℝ) < (3 / 4 : ℝ) * unitRadius N ^ 2 := by positivity
  have hgap : (3 / 4 : ℝ) * unitRadius N ^ 2 < (15 / 16 : ℝ) * unitRadius N ^ 2 := by nlinarith
  have hlog := Real.log_lt_log hp hgap
  have hstrict : Lo < Li := by dsimp only [Lo, Li]; linarith
  rw [interiorSignedPairing_eq_averages]
  linarith

end TfcTf000.AlphaZero
end S02

section S03
/-!
# The actual original Newton inverse radius

F027 / G2--G4 prerequisite. The inverse is constructed from the actual ray
potential on nonnegative radii. Global continuity, positivity, decay and
strict decrease pay its range and both inverse identities. Genuine continuous
derivatives and their strict negative sign pay the inverse function theorem.
No inverse profile, derivative, or level-radius relation is assumed.
-/



open Set Filter MeasureTheory
open scoped Topology

namespace TfcTf000.NewtonInverseRadius

open TfcTf000.NewtonRepresentation TfcTf000.NewtonDifferentiation TfcTf000.NewtonMonotonicity TfcTf000.NewtonCompact

def rayPotential (params : Parameters) (u : Profile params.N)
    (theta : UnitSphere params.N) (r : ℝ) : ℝ :=
  potential params u (r • theta.1)

/-- Only the actual positive level range carries claims about this inverse. -/
def inverseRadius (params : Parameters) (u : Profile params.N)
    (theta : UnitSphere params.N) : ℝ → ℝ :=
  Function.invFunOn (rayPotential params u theta) (Ici (0 : ℝ))

/-- Original whole-space density integrability and the weak radial witness
pay actual ray decay. There is no presumed tail in the range construction. -/
theorem ground_ray_tendsto_zero {params : Parameters} {u : Profile params.N}
    (hu : IsGroundState params u) (w : TfcTf000.RadialBoundary.WeakRadialWitness u)
    (theta : UnitSphere params.N) :
    Tendsto (rayPotential params u theta) atTop (𝓝 0) := by
  have hid : Tendsto (fun r : ℝ => r) atTop atTop := tendsto_id
  have hn : Tendsto (fun r : ℝ => ‖r • theta.1‖) atTop atTop := by
    apply hid.congr'
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with r hr
    exact (TfcTf000.NewtonRepresentation.norm_positive_smul_sphere theta hr).symm
  have hline : Tendsto (fun r : ℝ => r • theta.1) atTop (cocompact (Space params.N)) := by
    simpa only [Metric.cobounded_eq_cocompact] using tendsto_norm_atTop_iff_cobounded.mp hn
  exact (hu.isSolution.potential_tendsto_zero_of_weakRadial hu.isAdmissible w).comp hline

/-- The actual image contains every level in (0,V(0)], by the intermediate
value theorem and the proved zero tail. The chosen inverse has that value. -/
theorem ground_inverseRadius_mem_and_right {params : Parameters} {u : Profile params.N}
    (hu : IsGroundState params u) (w : TfcTf000.RadialBoundary.WeakRadialWitness u)
    (theta : UnitSphere params.N) {t : ℝ} (ht : 0 < t)
    (htA : t ≤ potential params u 0) :
    0 ≤ inverseRadius params u theta t ∧
      rayPotential params u theta (inverseRadius params u theta t) = t := by
  have hsmall : ∀ᶠ b : ℝ in atTop, rayPotential params u theta b < t :=
    (ground_ray_tendsto_zero hu w theta).eventually (Iio_mem_nhds ht)
  obtain ⟨b, hb, hbt⟩ := ((eventually_gt_atTop (0 : ℝ)).and hsmall).exists
  have hray : Continuous (fun r : ℝ => r • theta.1) := by fun_prop
  have hc : ContinuousOn (rayPotential params u theta) (Icc (0 : ℝ) b) :=
    ((hu.isSolution.potential_continuous hu.isAdmissible).comp hray).continuousOn
  have hmem : t ∈ Icc (rayPotential params u theta b) (rayPotential params u theta 0) :=
    ⟨hbt.le, by simpa only [rayPotential, zero_smul] using htA⟩
  obtain ⟨r, hr, heq⟩ := intermediate_value_Icc' hb.le hc hmem
  have hi := Function.invFunOn_pos (f := rayPotential params u theta) (s := Ici (0 : ℝ))
    (b := t) ⟨r, mem_Ici.mpr hr.1, heq⟩
  simpa only [inverseRadius, mem_Ici] using hi

/-- Strict decrease of the actual Newton potential pays the left inverse
on every nonnegative radius, including the center and the support sphere. -/
theorem ground_inverseRadius_left {params : Parameters} {u : Profile params.N}
    (hu : IsGroundState params u) (hN : 3 ≤ params.N) (ha : params.alpha = 2)
    (w : TfcTf000.RadialBoundary.WeakRadialWitness u) (theta : UnitSphere params.N)
    {r : ℝ} (hr : 0 ≤ r) :
    inverseRadius params u theta (rayPotential params u theta r) = r := by
  change Function.invFunOn (fun s : ℝ => potential params u (s • theta.1))
    (Ici (0 : ℝ)) (potential params u (r • theta.1)) = r
  exact (ground_potential_strictAntiOn hu hN ha w theta).injOn.leftInvOn_invFunOn
    (mem_Ici.mpr hr)

/-- Every level strictly below the center has a genuinely positive radius. -/
theorem ground_inverseRadius_pos {params : Parameters} {u : Profile params.N}
    (hu : IsGroundState params u) (w : TfcTf000.RadialBoundary.WeakRadialWitness u)
    (theta : UnitSphere params.N) {t : ℝ} (ht : 0 < t)
    (htA : t < potential params u 0) : 0 < inverseRadius params u theta t := by
  have hi := ground_inverseRadius_mem_and_right hu w theta ht htA.le
  by_contra hnot
  have hz : inverseRadius params u theta t = 0 := le_antisymm (le_of_not_gt hnot) hi.1
  have heq : potential params u 0 = t := by
    simpa only [hz, rayPotential, zero_smul] using hi.2
  exact (not_le_of_gt htA) heq.le

/-- The constructed inverse radius is strictly inside the ACTUAL compact
support when its level is strictly above the fixed compact boundary level. -/
theorem ground_inverseRadius_lt_support {params : Parameters} {u : Profile params.N}
    (hu : IsGroundState params u) (hN : 3 ≤ params.N) (ha : params.alpha = 2)
    (w : TfcTf000.RadialBoundary.WeakRadialWitness u) (hp2 : 2 ≤ params.p)
    (theta : UnitSphere params.N) {t : ℝ} (ht : compactLevel params < t)
    (htA : t < potential params u 0) : inverseRadius params u theta t < w.supportRadius := by
  have hb := ground_compact_boundary hu w hp2 theta
  have ht0 := (ground_compact_level_pos hu w hp2 theta).trans ht
  have hi := ground_inverseRadius_mem_and_right hu w theta ht0 htA.le
  apply lt_of_not_ge
  intro hRr
  have hval := (ground_potential_strictAntiOn hu hN ha w theta).antitoneOn
    (mem_Ici.mpr hb.1.le) (mem_Ici.mpr hi.1) hRr
  change rayPotential params u theta (inverseRadius params u theta t) ≤
    potential params u (w.supportRadius • theta.1) at hval
  rw [hi.2, hb.2] at hval
  exact (not_le_of_gt ht) hval

private theorem ground_ray_hasStrictDerivAt {params : Parameters} {u : Profile params.N}
    (hu : IsGroundState params u) (hN : 3 ≤ params.N) (ha : params.alpha = 2)
    (w : TfcTf000.RadialBoundary.WeakRadialWitness u) (theta : UnitSphere params.N)
    {r : ℝ} (hr : 0 < r) :
    HasStrictDerivAt (rayPotential params u theta) (deriv (rayPotential params u theta) r) r := by
  have hd : ∀ᶠ s : ℝ in 𝓝 r,
      HasDerivAt (rayPotential params u theta) (deriv (rayPotential params u theta) s) s := by
    filter_upwards [Ioi_mem_nhds hr] with s hs
    exact (solution_potential_hasDerivAt hu.isSolution hu.isAdmissible hN ha w theta
      (mem_Ioi.mp hs)).differentiableAt.hasDerivAt
  exact hasStrictDerivAt_of_hasDerivAt_of_continuousAt hd
    (solution_potential_deriv_continuousAt hu.isSolution hu.isAdmissible hN ha w theta hr)

/-- The strict inverse function theorem applies to the actual potential and
proved inverse identity; no desired inverse derivative is a premise. -/
theorem ground_inverseRadius_hasStrictDerivAt {params : Parameters} {u : Profile params.N}
    (hu : IsGroundState params u) (hN : 3 ≤ params.N) (ha : params.alpha = 2)
    (w : TfcTf000.RadialBoundary.WeakRadialWitness u) (theta : UnitSphere params.N)
    {t : ℝ} (ht : 0 < t) (htA : t < potential params u 0) :
    HasStrictDerivAt (inverseRadius params u theta)
      (deriv (rayPotential params u theta) (inverseRadius params u theta t))⁻¹ t := by
  let r := inverseRadius params u theta t
  have hi := ground_inverseRadius_mem_and_right hu w theta ht htA.le
  have hr : 0 < r := ground_inverseRadius_pos hu w theta ht htA
  have hd := ground_ray_hasStrictDerivAt hu hN ha w theta hr
  have hn : deriv (rayPotential params u theta) r < 0 :=
    ground_potential_deriv_neg hu hN ha w theta hr
  have hleft : ∀ᶠ s : ℝ in 𝓝 r,
      inverseRadius params u theta (rayPotential params u theta s) = s := by
    filter_upwards [Ioi_mem_nhds hr] with s hs
    exact ground_inverseRadius_left hu hN ha w theta (mem_Ioi.mp hs).le
  have h := hd.to_local_left_inverse hn.ne hleft
  have heq : rayPotential params u theta r = t := hi.2
  rwa [heq] at h

/-- The actual inverse strictly decreases on its complete positive range. -/
theorem ground_inverseRadius_strictAntiOn {params : Parameters} {u : Profile params.N}
    (hu : IsGroundState params u) (hN : 3 ≤ params.N) (ha : params.alpha = 2)
    (w : TfcTf000.RadialBoundary.WeakRadialWitness u) (theta : UnitSphere params.N) :
    StrictAntiOn (inverseRadius params u theta) (Ioc (0 : ℝ) (potential params u 0)) := by
  intro a ha' b hb hab
  have hia := ground_inverseRadius_mem_and_right hu w theta ha'.1 ha'.2
  have hib := ground_inverseRadius_mem_and_right hu w theta hb.1 hb.2
  by_contra hnot
  have horder : inverseRadius params u theta a ≤ inverseRadius params u theta b :=
    le_of_not_gt hnot
  have hval := (ground_potential_strictAntiOn hu hN ha w theta).antitoneOn
    (mem_Ici.mpr hia.1) (mem_Ici.mpr hib.1) horder
  change rayPotential params u theta (inverseRadius params u theta b) ≤
    rayPotential params u theta (inverseRadius params u theta a) at hval
  rw [hia.2, hib.2] at hval
  exact (not_le_of_gt hab) hval

/-- The actual center level has inverse radius zero. -/
theorem ground_inverseRadius_center {params : Parameters} {u : Profile params.N}
    (hu : IsGroundState params u) (hN : 3 ≤ params.N) (ha : params.alpha = 2)
    (w : TfcTf000.RadialBoundary.WeakRadialWitness u) (theta : UnitSphere params.N) :
    inverseRadius params u theta (potential params u 0) = 0 := by
  simpa only [rayPotential, zero_smul] using
    ground_inverseRadius_left hu hN ha w theta (r := 0) (le_refl 0)

/-- The actual inverse tends to zero as source levels approach the center
from below; no endpoint inverse continuity is supplied as a premise. -/
theorem ground_inverseRadius_tendsto_center {params : Parameters} {u : Profile params.N}
    (hu : IsGroundState params u) (hN : 3 ≤ params.N) (ha : params.alpha = 2)
    (w : TfcTf000.RadialBoundary.WeakRadialWitness u) (theta : UnitSphere params.N) :
    Tendsto (inverseRadius params u theta) (𝓝[<] potential params u 0) (𝓝 0) := by
  apply Metric.tendsto_nhds.2
  intro eps heps
  have heV : rayPotential params u theta eps < potential params u 0 :=
    ground_potential_center_gt hu hN ha w theta heps
  have hVe : 0 < rayPotential params u theta eps :=
    hu.isSolution.potential_pos hu.isAdmissible _
  filter_upwards [self_mem_nhdsWithin,
    (eventually_gt_nhds heV).filter_mono nhdsWithin_le_nhds] with t ht hVt
  have htA : t < potential params u 0 := mem_Iio.mp ht
  have hi := ground_inverseRadius_mem_and_right hu w theta (hVe.trans hVt) htA.le
  have hr : inverseRadius params u theta t < eps := by
    apply lt_of_not_ge
    intro her
    have hval := (ground_potential_strictAntiOn hu hN ha w theta).antitoneOn
      (mem_Ici.mpr heps.le) (mem_Ici.mpr hi.1) her
    change rayPotential params u theta (inverseRadius params u theta t) ≤
      rayPotential params u theta eps at hval
    rw [hi.2] at hval
    exact (not_le_of_gt hVt) hval
  simpa only [dist_zero_right, Real.norm_eq_abs, abs_of_nonneg hi.1] using hr

/-- The actual compact boundary level has the actual support radius as inverse. -/
theorem ground_inverseRadius_compact_boundary {params : Parameters} {u : Profile params.N}
    (hu : IsGroundState params u) (hN : 3 ≤ params.N) (ha : params.alpha = 2)
    (w : TfcTf000.RadialBoundary.WeakRadialWitness u) (hp2 : 2 ≤ params.p)
    (theta : UnitSphere params.N) :
    inverseRadius params u theta (compactLevel params) = w.supportRadius := by
  have hb := ground_compact_boundary hu w hp2 theta
  have hl := ground_inverseRadius_left hu hN ha w theta hb.1.le
  change inverseRadius params u theta (potential params u (w.supportRadius • theta.1)) =
    w.supportRadius at hl
  rwa [hb.2] at hl

/-- The actual inverse diverges as positive levels tend to zero. Its compact
exterior values are genuine Newton values, not a second prescribed profile. -/
theorem ground_inverseRadius_tendsto_zero {params : Parameters} {u : Profile params.N}
    (hu : IsGroundState params u) (hN : 3 ≤ params.N) (ha : params.alpha = 2)
    (w : TfcTf000.RadialBoundary.WeakRadialWitness u) (theta : UnitSphere params.N) :
    Tendsto (inverseRadius params u theta) (𝓝[>] 0) atTop := by
  apply tendsto_atTop.2
  intro M
  let b : ℝ := max M 1
  have hb : 0 < b := lt_of_lt_of_le (by norm_num : (0 : ℝ) < 1) (le_max_right M 1)
  have hVb : 0 < rayPotential params u theta b :=
    hu.isSolution.potential_pos hu.isAdmissible _
  have hAb : rayPotential params u theta b < potential params u 0 :=
    ground_potential_center_gt hu hN ha w theta hb
  filter_upwards [self_mem_nhdsWithin,
    (eventually_lt_nhds hVb).filter_mono nhdsWithin_le_nhds] with t ht htb
  have ht0 : 0 < t := mem_Ioi.mp ht
  have hi := ground_inverseRadius_mem_and_right hu w theta ht0 (htb.trans hAb).le
  have hbr : b < inverseRadius params u theta t := by
    apply lt_of_not_ge
    intro hrb
    have hval := (ground_potential_strictAntiOn hu hN ha w theta).antitoneOn
      (mem_Ici.mpr hi.1) (mem_Ici.mpr hb.le) hrb
    change rayPotential params u theta b ≤
      rayPotential params u theta (inverseRadius params u theta t) at hval
    rw [hi.2] at hval
    exact (not_le_of_gt htb) hval
  exact (le_max_left M 1).trans hbr.le

/-- The actual compact inverse tends to the actual support radius at its
lower source level, including the p=2 non-Lipschitz reaction endpoint. -/
theorem ground_inverseRadius_tendsto_compact_boundary {params : Parameters} {u : Profile params.N}
    (hu : IsGroundState params u) (hN : 3 ≤ params.N) (ha : params.alpha = 2)
    (w : TfcTf000.RadialBoundary.WeakRadialWitness u) (hp2 : 2 ≤ params.p)
    (theta : UnitSphere params.N) :
    Tendsto (inverseRadius params u theta) (𝓝[>] compactLevel params) (𝓝 w.supportRadius) := by
  have hd := ground_inverseRadius_hasStrictDerivAt hu hN ha w theta
    (ground_compact_level_pos hu w hp2 theta)
    (ground_compact_center_gt_level hu hN ha w hp2 theta)
  simpa only [ground_inverseRadius_compact_boundary hu hN ha w hp2 theta] using
    hd.hasDerivAt.continuousAt.tendsto.mono_left nhdsWithin_le_nhds

end TfcTf000.NewtonInverseRadius
end S03

section S04
/-!
# The actual inverse reaction and original Newton equation

F027 / G1.5--G1.7. The frozen original inverse branches determine the density
reaction in all three p regimes. The original Gamma potential, genuine center
density limit, interior ODE, and compact level pay its actual consumers.
The arbitrary extension of the inverse outside its source ray is unused.
No reaction continuity across a jump, prescribed center density, ODE, or
boundary data are introduced as hypotheses of the original ground consumers.
-/



open Set Filter MeasureTheory
open scoped Topology ContDiff

namespace TfcTf000.NewtonReaction

open TfcTf000.BoundaryScalar TfcTf000.OriginalPositiveInverse
open TfcTf000.NewtonRadial TfcTf000.NewtonRepresentation TfcTf000.NewtonDifferentiation
open TfcTf000.NewtonInterior TfcTf000.NewtonCompact TfcTf000.NewtonCenterSecond

/-- The exact common lower source level in the three original regimes. -/
def sourceLevel (params : Parameters) : ℝ :=
  if params.p < 2 then 0 else compactLevel params

/-- The actual inverse-branch density on the source interior level ray.
No property is asserted at levels outside that ray. -/
def sourceReaction (params : Parameters) (t : ℝ) : ℝ :=
  if params.p < 2 then branchDensity params.p params.q 0 t
  else if params.p = 2 then (quadraticInverse params.q t) ^ (2 : ℕ)
  else branchDensity params.p params.q (jumpValue params.p params.q) t

/-- The quadratic branch is exactly the power stated in the source proof. -/
theorem sourceReaction_eq_quadratic {params : Parameters} (hp2 : params.p = 2)
    {t : ℝ} (ht : 1 < t) :
    sourceReaction params t = (t - 1) ^ (2 / (params.q - 2)) := by
  have hn : ¬ params.p < 2 := by rw [hp2]; exact lt_irrefl 2
  rw [sourceReaction, if_neg hn, if_pos hp2, quadraticInverse,
    max_eq_left (sub_pos.mpr ht).le]
  calc
    _ = (t - 1) ^ ((params.q - 2)⁻¹ * (2 : ℝ)) :=
      (Real.rpow_mul_natCast (sub_pos.mpr ht).le (params.q - 2)⁻¹ 2).symm
    _ = _ := by congr 1; simp only [div_eq_mul_inv]; ring

/-- Every actual source reaction is smooth strictly above its lower level.
The p=2 endpoint need not have a locally Lipschitz derivative. -/
theorem sourceReaction_contDiffAt {params : Parameters} (hp : params.IsAdmissible)
    {t : ℝ} (ht : sourceLevel params < t) :
    ContDiffAt ℝ ∞ (sourceReaction params) t := by
  rcases lt_trichotomy params.p 2 with hp2 | hp2 | hp2
  · have ht0 : 0 < t := by simpa only [sourceLevel, if_pos hp2] using ht
    have hb : boundaryNonlinearity params.p params.q 0 < t := by
      rw [boundary_zero_p_lt_two hp2 hp.q_gt_p]
      exact ht0
    have heq : sourceReaction params = branchDensity params.p params.q 0 := by
      funext y
      simp only [sourceReaction, if_pos hp2]
    rw [heq]
    exact branchDensity_contDiffAt (show (0 : ℝ) ≤ 0 from le_rfl)
        (boundary_strictMonoOn_le_two hp2.le hp.q_gt_p)
        (boundary_continuous_le_two hp2.le hp.q_gt_p).continuousOn hp.q_gt_p
        (fun s hs => boundary_derivative_pos_le_two hp2.le hp.q_gt_p hs) hb
  · have hn : ¬ params.p < 2 := by rw [hp2]; exact lt_irrefl 2
    have ht1 : 1 < t := by
      simpa only [sourceLevel, if_neg hn, compactLevel, if_pos hp2] using ht
    have heq : sourceReaction params = (fun y : ℝ => (quadraticInverse params.q y) ^ (2 : ℕ)) := by
      funext y
      simp only [sourceReaction, if_neg hn, if_pos hp2]
    rw [heq]
    exact (quadraticInverse_contDiffAt hp.q_gt_two ht1).pow 2
  · have hn : ¬ params.p < 2 := not_lt_of_ge hp2.le
    have hb : boundaryNonlinearity params.p params.q (jumpValue params.p params.q) < t := by
      simpa only [sourceLevel, if_neg hn, compactLevel, if_neg (ne_of_gt hp2)] using ht
    have heq : sourceReaction params = branchDensity params.p params.q (jumpValue params.p params.q) := by
      funext y
      simp only [sourceReaction, if_neg hn, if_neg (ne_of_gt hp2)]
    rw [heq]
    exact jump_branchDensity_contDiffAt hp2 hp.q_gt_p hb

/-- The reaction is positive throughout the actual open source level ray. -/
theorem sourceReaction_pos {params : Parameters} (hp : params.IsAdmissible)
    {t : ℝ} (ht : sourceLevel params < t) : 0 < sourceReaction params t := by
  rcases lt_trichotomy params.p 2 with hp2 | hp2 | hp2
  · have ht0 : 0 < t := by simpa only [sourceLevel, if_pos hp2] using ht
    have hb : boundaryNonlinearity params.p params.q 0 < t := by
      rw [boundary_zero_p_lt_two hp2 hp.q_gt_p]
      exact ht0
    have hs := branchInverse_gt (boundary_strictMonoOn_le_two hp2.le hp.q_gt_p)
      (boundary_continuous_le_two hp2.le hp.q_gt_p).continuousOn hp.q_gt_p hb
    simpa only [sourceReaction, if_pos hp2, branchDensity] using
      Real.rpow_pos_of_pos hs params.p
  · have hn : ¬ params.p < 2 := by rw [hp2]; exact lt_irrefl 2
    have ht1 : 1 < t := by
      simpa only [sourceLevel, if_neg hn, compactLevel, if_pos hp2] using ht
    rw [sourceReaction, if_neg hn, if_pos hp2, quadraticInverse,
      max_eq_left (sub_pos.mpr ht1).le]
    exact pow_pos (Real.rpow_pos_of_pos (sub_pos.mpr ht1) _) 2
  · have hn : ¬ params.p < 2 := not_lt_of_ge hp2.le
    have hb : boundaryNonlinearity params.p params.q (jumpValue params.p params.q) < t := by
      simpa only [sourceLevel, if_neg hn, compactLevel, if_neg (ne_of_gt hp2)] using ht
    have hL := TfcTf000.Endpoint.jumpValue_pos hp2 hp.q_gt_p
    have hc : ContinuousOn (boundaryNonlinearity params.p params.q)
        (Ici (jumpValue params.p params.q)) := by
      intro s hs
      exact (hasDerivAt_boundaryNonlinearity (hL.trans_le hs)).continuousAt.continuousWithinAt
    have hs := branchInverse_gt (TfcTf000.Endpoint.boundary_strictMonoOn_jump_branch hp2 hp.q_gt_p)
      hc hp.q_gt_p hb
    simpa only [sourceReaction, if_neg hn, if_neg (ne_of_gt hp2), branchDensity] using
      Real.rpow_pos_of_pos (hL.trans hs) params.p

/-- Frozen original branch capture identifies the literal radial density
with the reaction of the ACTUAL potential at each positive interior radius. -/
theorem ground_density_eq_reaction {params : Parameters} {u : Profile params.N}
    (hu : IsGroundState params u) (w : TfcTf000.RadialBoundary.WeakRadialWitness u)
    (theta : UnitSphere params.N) {r : ℝ} (hr : 0 < r)
    (hi : params.p < 2 ∨ r < w.supportRadius) :
    |w.radial r| ^ params.p = sourceReaction params (potential params u (r • theta.1)) := by
  have hn := norm_positive_smul_sphere theta hr
  rw [abs_of_nonneg (w.nonnegative r hr)]
  rcases lt_trichotomy params.p 2 with hp2 | hp2 | hp2
  · have heq : w.radial r = branchInverse params.p params.q 0
        (potential params u (r • theta.1)) := by
      simpa only [hn] using ground_radial_inverse_p_lt_two w hu hp2
        (x := r • theta.1) (by rwa [hn])
    simp only [sourceReaction, if_pos hp2, branchDensity]
    exact congrArg (fun s : ℝ => s ^ params.p) heq
  · have hnot : ¬ params.p < 2 := by rw [hp2]; exact lt_irrefl 2
    have hrR := hi.resolve_left hnot
    have heq : w.radial r = quadraticInverse params.q (potential params u (r • theta.1)) := by
      simpa only [hn] using ground_radial_inverse_p_eq_two w hu hp2
        (x := r • theta.1) (by rwa [hn]) (by rwa [hn])
    rw [sourceReaction, if_neg hnot, if_pos hp2]
    simp only [hp2, Real.rpow_ofNat]
    exact congrArg (fun s : ℝ => s ^ (2 : ℕ)) heq
  · have hnot : ¬ params.p < 2 := not_lt_of_ge hp2.le
    have hrR := hi.resolve_left hnot
    have heq : w.radial r = branchInverse params.p params.q (jumpValue params.p params.q)
        (potential params u (r • theta.1)) := by
      simpa only [hn] using ground_radial_inverse_p_gt_two w hu hp2
        (x := r • theta.1) (by rwa [hn]) (by rwa [hn])
    simp only [sourceReaction, if_neg hnot, if_neg (ne_of_gt hp2), branchDensity]
    exact congrArg (fun s : ℝ => s ^ params.p) heq

/-- The actual center lies strictly above the fixed source level. -/
theorem ground_center_above_sourceLevel {params : Parameters} {u : Profile params.N}
    (hu : IsGroundState params u) (hN : 3 ≤ params.N) (ha : params.alpha = 2)
    (w : TfcTf000.RadialBoundary.WeakRadialWitness u) (theta : UnitSphere params.N) :
    sourceLevel params < potential params u 0 := by
  by_cases hp2 : params.p < 2
  · simpa only [sourceLevel, if_pos hp2] using
      hu.isSolution.potential_pos hu.isAdmissible (0 : Space params.N)
  · simpa only [sourceLevel, if_neg hp2] using
      ground_compact_center_gt_level hu hN ha w (le_of_not_gt hp2) theta

/-- Actual positive interior values lie strictly above the fixed source level. -/
theorem ground_potential_above_sourceLevel {params : Parameters} {u : Profile params.N}
    (hu : IsGroundState params u) (hN : 3 ≤ params.N) (ha : params.alpha = 2)
    (w : TfcTf000.RadialBoundary.WeakRadialWitness u) (theta : UnitSphere params.N)
    {r : ℝ} (hr : 0 < r) (hi : params.p < 2 ∨ r < w.supportRadius) :
    sourceLevel params < potential params u (r • theta.1) := by
  by_cases hp2 : params.p < 2
  · simpa only [sourceLevel, if_pos hp2] using
      hu.isSolution.potential_pos hu.isAdmissible (r • theta.1)
  · simpa only [sourceLevel, if_neg hp2] using
      ground_compact_potential_gt_level hu hN ha w (le_of_not_gt hp2) theta hr
        (hi.resolve_left hp2)

/-- The source center density is the reaction of the genuine center potential;
no prescribed value of the weak radial witness at zero is used. -/
theorem ground_density_tendsto_center_reaction {params : Parameters} {u : Profile params.N}
    (hu : IsGroundState params u) (hN : 3 ≤ params.N) (ha : params.alpha = 2)
    (w : TfcTf000.RadialBoundary.WeakRadialWitness u) (theta : UnitSphere params.N) :
    Tendsto (fun r : ℝ => |w.radial r| ^ params.p) (𝓝[>] 0)
      (𝓝 (sourceReaction params (potential params u 0))) := by
  have hray : Continuous (fun r : ℝ => r • theta.1) := by fun_prop
  have hvAt : ContinuousAt (fun r : ℝ => potential params u (r • theta.1)) 0 :=
    ((hu.isSolution.potential_continuous hu.isAdmissible).comp hray).continuousAt
  have hV : Tendsto (fun r : ℝ => potential params u (r • theta.1))
      (𝓝[>] 0) (𝓝 (potential params u 0)) := by
    simpa only [zero_smul] using
      hvAt.tendsto.mono_left nhdsWithin_le_nhds
  have hF := (sourceReaction_contDiffAt hu.isAdmissible
    (ground_center_above_sourceLevel hu hN ha w theta)).continuousAt.tendsto.comp hV
  have hi : ∀ᶠ r : ℝ in 𝓝[>] 0, params.p < 2 ∨ r < w.supportRadius := by
    by_cases hp2 : params.p < 2
    · exact Eventually.of_forall (fun _ => Or.inl hp2)
    · have hR := (ground_compact_boundary hu w (le_of_not_gt hp2) theta).1
      exact ((eventually_lt_nhds hR).filter_mono nhdsWithin_le_nhds).mono
        (fun _ hrR => Or.inr hrR)
  apply hF.congr'
  filter_upwards [self_mem_nhdsWithin, hi] with r hr hri
  exact (ground_density_eq_reaction hu w theta (mem_Ioi.mp hr) hri).symm

/-- The original integrated-slope center expansion has the exact reaction
coefficient used by G2.5, without an asymptotic premise. -/
theorem ground_deriv_div_tendsto_center_reaction {params : Parameters} {u : Profile params.N}
    (hu : IsGroundState params u) (hN : 3 ≤ params.N) (ha : params.alpha = 2)
    (w : TfcTf000.RadialBoundary.WeakRadialWitness u) (theta : UnitSphere params.N) :
    Tendsto (fun r : ℝ => deriv (fun t : ℝ => potential params u (t • theta.1)) r / r)
      (𝓝[>] 0) (𝓝 (-sourceReaction params (potential params u 0) / (params.N : ℝ))) := by
  have ht := radialSlope_div_tendsto_origin (by omega : 1 ≤ params.N)
    (solution_radialMass_integrable hu.isSolution hu.isAdmissible hN w)
    (ground_density_tendsto_center_reaction hu hN ha w theta)
  apply ht.congr'
  filter_upwards [self_mem_nhdsWithin] with r hr
  rw [(solution_potential_hasDerivAt hu.isSolution hu.isAdmissible hN ha w theta
    (mem_Ioi.mp hr)).deriv]

/-- The actual second ray derivative at zero has the fixed source coefficient. -/
theorem ground_hasDerivAt_deriv_center_reaction {params : Parameters} {u : Profile params.N}
    (hu : IsGroundState params u) (hN : 3 ≤ params.N) (ha : params.alpha = 2)
    (w : TfcTf000.RadialBoundary.WeakRadialWitness u) (theta : UnitSphere params.N) :
    HasDerivAt (deriv (fun t : ℝ => potential params u (t • theta.1)))
      (-sourceReaction params (potential params u 0) / (params.N : ℝ)) 0 := by
  obtain ⟨L, hL, hlim, hd⟩ := ground_potential_hasDerivAt_deriv_zero hu hN ha w theta
  have heq := tendsto_nhds_unique hlim (ground_density_tendsto_center_reaction hu hN ha w theta)
  rwa [heq] at hd

/-- The actual interior second derivative obeys the exact inverse-reaction
equation, not merely a presumed abstract radial ODE. -/
theorem ground_hasDerivAt_deriv_reaction {params : Parameters} {u : Profile params.N}
    (hu : IsGroundState params u) (hN : 3 ≤ params.N) (ha : params.alpha = 2)
    (w : TfcTf000.RadialBoundary.WeakRadialWitness u) (theta : UnitSphere params.N)
    {r : ℝ} (hr : 0 < r) (hi : params.p < 2 ∨ r < w.supportRadius) :
    HasDerivAt (deriv (fun t : ℝ => potential params u (t • theta.1)))
      (-((params.N : ℝ) - 1) / r * deriv (fun t : ℝ => potential params u (t • theta.1)) r -
        sourceReaction params (potential params u (r • theta.1))) r := by
  rw [← ground_density_eq_reaction hu w theta hr hi]
  exact ground_potential_hasDerivAt_deriv_interior hu hN ha w theta hr hi

/-- Literal G1.6/G1.3 on the actual entire or compact interior, in all
original admissible p/q sectors. No original ground uniqueness is claimed. -/
theorem ground_radial_reaction_ode {params : Parameters} {u : Profile params.N}
    (hu : IsGroundState params u) (hN : 3 ≤ params.N) (ha : params.alpha = 2)
    (w : TfcTf000.RadialBoundary.WeakRadialWitness u) (theta : UnitSphere params.N)
    {r : ℝ} (hr : 0 < r) (hi : params.p < 2 ∨ r < w.supportRadius) :
    deriv (deriv (fun t : ℝ => potential params u (t • theta.1))) r +
      ((params.N : ℝ) - 1) / r * deriv (fun t : ℝ => potential params u (t • theta.1)) r +
      sourceReaction params (potential params u (r • theta.1)) = 0 := by
  rw [(ground_hasDerivAt_deriv_reaction hu hN ha w theta hr hi).deriv]
  ring

end TfcTf000.NewtonReaction
end S04

section S05
/-!
# Actual spatial far tail of the original weighted extension energy

F044 / TF006. A compact source gives an actual uniform positive-height
gradient tail. The exact norm-power tail is integrable by the proved Haar
polar formula, including N=1. The original hypotheses imply
2*alpha < N+2; hence the squared tail integrates in space and its boundary
weight integrates over (0,1]. This completes only the near-height part.
-/

open MeasureTheory Set Filter
open scoped Topology

namespace TfcTf000.P2Fractional

open RadialBoundary

def energySpatialTailCoefficient (N : ℕ) (alpha : ℝ) : ℝ :=
  rieszConstant N alpha * ((N : ℝ) - alpha) *
    (1 / 2 : ℝ) ^ (alpha - (N : ℝ) - 1)

/-- Genuine spatial tail integrability for the exact arbitrary real power. -/
theorem norm_rpow_spatial_tail_integrable {N : ℕ} (hN : 1 ≤ N) {e R : ℝ}
    (hR : 0 < R) (he : (N : ℝ) + e < 0) :
    IntegrableOn (fun x : Space N => ‖x‖ ^ e)
      (Metric.closedBall (0 : Space N) R)ᶜ (lebesgue N) := by
  letI : (lebesgue N).IsAddHaarMeasure := by unfold lebesgue; infer_instance
  letI : Nonempty (Fin N) := ⟨⟨0, Nat.lt_of_lt_of_le Nat.zero_lt_one hN⟩⟩
  let f : ℝ → ℝ := (Ioi R).indicator (fun r : ℝ => r ^ e)
  have hexp : (N : ℝ) - 1 + e < -1 := by linarith
  have htail : IntegrableOn (fun r : ℝ => r ^ ((N : ℝ) - 1 + e)) (Ioi R) volume :=
    integrableOn_Ioi_rpow_of_lt hexp hR
  have hscalar : Integrable ((Ioi R).indicator
      (fun r : ℝ => r ^ ((N : ℝ) - 1 + e))) volume :=
    htail.integrable_indicator measurableSet_Ioi
  have hweighted : IntegrableOn (fun r : ℝ => r ^ (N - 1) * f r) (Ioi 0) volume := by
    apply hscalar.integrableOn.congr_fun _ measurableSet_Ioi
    intro r hr
    by_cases hrR : r ∈ Ioi R
    · simp only [f, indicator_of_mem hrR]
      rw [← Real.rpow_natCast r (N - 1), Nat.cast_sub hN, Nat.cast_one,
        ← Real.rpow_add (mem_Ioi.mp hr)]
    · simp only [f, indicator_of_notMem hrR, mul_zero]
  have hradial : Integrable (fun x : Space N => f ‖x‖) (lebesgue N) :=
    (integrable_fun_norm_addHaar (lebesgue N)).2
      (by simpa [Space, smul_eq_mul] using hweighted)
  apply (integrable_indicator_iff measurableSet_closedBall.compl).1
  apply hradial.congr
  filter_upwards [] with x
  by_cases hx : x ∈ (Metric.closedBall (0 : Space N) R)ᶜ
  · have hxR : ‖x‖ ∈ Ioi R := by
      simpa only [mem_compl_iff, Metric.mem_closedBall, dist_zero_right, not_le, mem_Ioi] using hx
    simp only [f, indicator_of_mem hxR, indicator_of_mem hx]
  · have hxR : ‖x‖ ∉ Ioi R := by
      simpa only [mem_compl_iff, Metric.mem_closedBall, dist_zero_right, not_le, mem_Ioi] using hx
    simp only [f, indicator_of_notMem hxR, indicator_of_notMem hx]

private theorem rieszGradientEnvelope_source_tail {N : ℕ} {alpha R : ℝ}
    (ha : 0 < alpha) (haN : alpha < (N : ℝ)) (hR : 0 < R)
    (x z : Space N) (hx : 2 * R ≤ ‖x‖) (hz : ‖z‖ < R) {y : ℝ} (hy : 0 < y) :
    rieszGradientEnvelope N alpha (x - z) y ≤
      energySpatialTailCoefficient N alpha * ‖x‖ ^ (alpha - (N : ℝ) - 1) := by
  have hxpos : 0 < ‖x‖ := by linarith
  have hhpos : 0 < ‖x‖ / 2 := half_pos hxpos
  have hdist : ‖x‖ / 2 ≤ ‖x - z‖ := by
    have h := norm_sub_norm_le x z
    linarith
  have hbase : (‖x‖ / 2) ^ 2 ≤ ‖x - z‖ ^ 2 + y ^ 2 :=
    (pow_le_pow_left₀ hhpos.le hdist 2).trans (le_add_of_nonneg_right (sq_nonneg y))
  have hpow := Real.rpow_le_rpow_of_nonpos (sq_pos_of_pos hhpos) hbase
    (by linarith : (alpha - (N : ℝ) - 1) / 2 ≤ 0)
  have heq : ((‖x‖ / 2) ^ 2) ^ ((alpha - (N : ℝ) - 1) / 2) =
      (1 / 2 : ℝ) ^ (alpha - (N : ℝ) - 1) * ‖x‖ ^ (alpha - (N : ℝ) - 1) := by
    rw [← Real.rpow_natCast (‖x‖ / 2) 2, ← Real.rpow_mul hhpos.le]
    have he : (2 : ℝ) * ((alpha - (N : ℝ) - 1) / 2) = alpha - (N : ℝ) - 1 := by ring
    norm_num only [Nat.cast_ofNat]
    rw [he]
    have hh : ‖x‖ / 2 = (1 / 2 : ℝ) * ‖x‖ := by ring
    rw [hh, Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 1 / 2) (norm_nonneg x)]
  have hc : 0 ≤ rieszConstant N alpha * ((N : ℝ) - alpha) :=
    mul_nonneg (rieszConstant_pos ha haN).le (sub_pos.mpr haN).le
  unfold rieszGradientEnvelope energySpatialTailCoefficient
  exact (mul_le_mul_of_nonneg_left (hpow.trans_eq heq) hc).trans_eq (by ring)

/-- Both literal derivatives have the same compact-source spatial decay for every y>0. -/
theorem rieszExtension_gradient_spatial_tail_bound {N : ℕ} {alpha R : ℝ}
    (ha : 0 < alpha) (haN : alpha < (N : ℝ)) {rho : Profile N}
    (hrho : Integrable rho (lebesgue N)) (hR : 0 < R)
    (hsupp : ∀ z : Space N, R ≤ ‖z‖ → rho z = 0)
    (x : Space N) (hx : 2 * R ≤ ‖x‖) {y : ℝ} (hy : 0 < y) :
    ‖fderiv ℝ (fun z : Space N => rieszExtension alpha rho z y) x‖ ≤
        energySpatialTailCoefficient N alpha * (∫ z, ‖rho z‖ ∂lebesgue N) *
          ‖x‖ ^ (alpha - (N : ℝ) - 1) ∧
    ‖deriv (fun t : ℝ => rieszExtension alpha rho x t) y‖ ≤
        energySpatialTailCoefficient N alpha * (∫ z, ‖rho z‖ ∂lebesgue N) *
          ‖x‖ ^ (alpha - (N : ℝ) - 1) := by
  let C : ℝ := energySpatialTailCoefficient N alpha * ‖x‖ ^ (alpha - (N : ℝ) - 1)
  have hmajor : Integrable (fun z : Space N => C * ‖rho z‖) (lebesgue N) :=
    hrho.norm.const_mul C
  have hG := extendedRieszSpatialGradient_row_integrable ha haN hrho x hy
  have hD := (rieszExtension_hasDerivAt_height ha haN hrho x hy).1
  have henv (z : Space N) (hz : rho z ≠ 0) :
      rieszGradientEnvelope N alpha (x - z) y ≤ C := by
    have hzR : ‖z‖ < R := lt_of_not_ge fun hzR => hz (hsupp z hzR)
    exact rieszGradientEnvelope_source_tail ha haN hR x z hx hzR hy
  constructor
  · rw [rieszExtension_fderiv_spatial ha haN hrho x hy]
    calc
      _ ≤ ∫ z, ‖rho z • extendedRieszSpatialGradient N alpha (x - z) y‖ ∂lebesgue N :=
        norm_integral_le_integral_norm _
      _ ≤ ∫ z, C * ‖rho z‖ ∂lebesgue N := by
        apply integral_mono_ae hG.norm hmajor
        apply Eventually.of_forall
        intro z
        change ‖rho z • extendedRieszSpatialGradient N alpha (x - z) y‖ ≤ C * ‖rho z‖
        by_cases hz : rho z = 0
        · simp only [hz, zero_smul, norm_zero, mul_zero, le_refl]
        · rw [norm_smul, mul_comm]
          exact mul_le_mul_of_nonneg_right
            ((extendedRieszSpatialGradient_energy_bound ha haN (x - z) hy).trans (henv z hz))
            (norm_nonneg _)
      _ = _ := by rw [integral_const_mul]; dsimp only [C]; ring
  · rw [rieszExtension_deriv_height ha haN hrho x hy]
    calc
      _ ≤ ∫ z, ‖extendedRieszHeightDerivative N alpha (x - z) y * rho z‖ ∂lebesgue N :=
        norm_integral_le_integral_norm _
      _ ≤ ∫ z, C * ‖rho z‖ ∂lebesgue N := by
        apply integral_mono_ae hD.norm hmajor
        apply Eventually.of_forall
        intro z
        change ‖extendedRieszHeightDerivative N alpha (x - z) y * rho z‖ ≤ C * ‖rho z‖
        by_cases hz : rho z = 0
        · simp only [hz, mul_zero, norm_zero, le_refl]
        · rw [norm_mul]
          exact mul_le_mul_of_nonneg_right
            ((extendedRieszHeightDerivative_energy_bound ha haN (x - z) hy).trans (henv z hz))
            (norm_nonneg _)
      _ = _ := by rw [integral_const_mul]; dsimp only [C]; ring

/-- The true original compact source discharges the far-space assumptions. -/
theorem ground_weightedGradientEnergy_near_compl_closedBall_integrable {params : Parameters}
    (hp : OriginalSlice params) {u : Profile params.N}
    (w : WeakRadialWitness u) (hu : IsGroundState params u) :
    ∃ L : ℝ, 0 < L ∧
      Integrable
        (weightedGradientEnergyDensity params.alpha (plasmaDensity (params := params) w))
        (((lebesgue params.N).restrict (Metric.closedBall (0 : Space params.N) L)ᶜ).prod
          (volume.restrict (Ioc (0 : ℝ) 1))) := by
  let R : ℝ := |w.supportRadius| + 1
  let L : ℝ := 2 * R
  let e : ℝ := params.alpha - (params.N : ℝ) - 1
  let C : ℝ := energySpatialTailCoefficient params.N params.alpha *
    (∫ z, ‖plasmaDensity (params := params) w z‖ ∂lebesgue params.N)
  let mu : Measure (Space params.N) :=
    (lebesgue params.N).restrict (Metric.closedBall (0 : Space params.N) L)ᶜ
  have hR : 0 < R := by dsimp only [R]; linarith [abs_nonneg w.supportRadius]
  have hL : 0 < L := by dsimp only [L]; positivity
  have ha := hp.isAdmissible.alpha_pos
  have haN := hp.isAdmissible.alpha_lt_N
  have ha2 : params.alpha < 2 := hp.2.2.1
  have he : (params.N : ℝ) + 2 * e < 0 := by dsimp only [e]; linarith
  have hX := (norm_rpow_spatial_tail_integrable hp.1 hL he).const_mul (2 * C ^ 2)
  have hY : IntegrableOn (fun y : ℝ => y ^ (1 - params.alpha)) (Ioc 0 1) :=
    (intervalIntegral.intervalIntegrable_rpow' (a := (0 : ℝ)) (b := 1) (by linarith : -1 < 1 - params.alpha)).1
  have hM := ground_weightedGradientEnergyDensity_aestronglyMeasurable hp w hu mu
    (T := Ioc (0 : ℝ) 1) measurableSet_Ioc (fun y hy => (mem_Ioc.mp hy).1)
  have hAE_X : ∀ᵐ p : Space params.N × ℝ ∂mu.prod (volume.restrict (Ioc (0 : ℝ) 1)),
      p.1 ∈ (Metric.closedBall (0 : Space params.N) L)ᶜ :=
    (Measure.ae_prod_iff_ae_ae (measurableSet_closedBall.compl.preimage measurable_fst)).2 (by
      filter_upwards [ae_restrict_mem measurableSet_closedBall.compl] with x hx
      exact Eventually.of_forall fun _ => hx)
  have hAE_Y : ∀ᵐ p : Space params.N × ℝ ∂mu.prod (volume.restrict (Ioc (0 : ℝ) 1)),
      p.2 ∈ Ioc (0 : ℝ) 1 :=
    (Measure.ae_prod_iff_ae_ae (measurableSet_Ioc.preimage measurable_snd)).2
      (Eventually.of_forall fun _ => ae_restrict_mem measurableSet_Ioc)
  refine ⟨L, hL, ?_⟩
  apply (hX.mul_prod hY).mono' hM
  filter_upwards [hAE_X, hAE_Y] with p hx hy
  have hypos : 0 < p.2 := (mem_Ioc.mp hy).1
  have hxnorm : L < ‖p.1‖ := by
    simpa only [mem_compl_iff, Metric.mem_closedBall, dist_zero_right, not_le] using hx
  have hsupp : ∀ z : Space params.N, R ≤ ‖z‖ → plasmaDensity (params := params) w z = 0 := by
    intro z hz
    apply plasmaDensity_zero_exterior w
    have hw := le_abs_self w.supportRadius
    dsimp only [R] at hz
    linarith
  have h := rieszExtension_gradient_spatial_tail_bound ha haN
    (plasmaDensity_integrable w hu hp.p_eq_two) hR hsupp p.1 hxnorm.le hypos
  have hG := pow_le_pow_left₀ (norm_nonneg _) h.1 2
  have hD := pow_le_pow_left₀ (norm_nonneg _) h.2 2
  have hpow : (C * ‖p.1‖ ^ e) ^ 2 = C ^ 2 * ‖p.1‖ ^ (2 * e) := by
    rw [mul_pow, ← Real.rpow_natCast (‖p.1‖ ^ e) 2, ← Real.rpow_mul (norm_nonneg _)]
    congr 2
    ring
  rw [Real.norm_eq_abs, abs_of_nonneg
    (weightedGradientEnergyDensity_nonneg params.alpha (plasmaDensity (params := params) w) p.1 hypos)]
  change p.2 ^ (1 - params.alpha) *
    (‖fderiv ℝ (fun z : Space params.N =>
        rieszExtension params.alpha (plasmaDensity (params := params) w) z p.2) p.1‖ ^ 2 +
      ‖deriv (fun t : ℝ => rieszExtension params.alpha (plasmaDensity (params := params) w) p.1 t) p.2‖ ^ 2) ≤
    (2 * C ^ 2 * ‖p.1‖ ^ (2 * e)) * p.2 ^ (1 - params.alpha)
  have hs := mul_le_mul_of_nonneg_left (add_le_add hG hD)
    (Real.rpow_nonneg hypos.le (1 - params.alpha))
  change _ ≤ p.2 ^ (1 - params.alpha) * ((C * ‖p.1‖ ^ e) ^ 2 + (C * ‖p.1‖ ^ e) ^ 2) at hs
  rw [hpow] at hs
  exact hs.trans_eq (by ring)

/-- Full space, but still only 0<y<=1: no large-height energy is inferred. -/
theorem ground_weightedGradientEnergy_near_integrable {params : Parameters}
    (hp : OriginalSlice params) {u : Profile params.N}
    (w : WeakRadialWitness u) (hu : IsGroundState params u) :
    Integrable
      (weightedGradientEnergyDensity params.alpha (plasmaDensity (params := params) w))
      ((lebesgue params.N).prod (volume.restrict (Ioc (0 : ℝ) 1))) := by
  letI : SFinite (lebesgue params.N) := by unfold lebesgue; infer_instance
  obtain ⟨L, hL, hfar⟩ := ground_weightedGradientEnergy_near_compl_closedBall_integrable hp w hu
  have hnear := ground_weightedGradientEnergy_near_closedBall_integrable hp w hu L
  have hsum := hnear.add_measure hfar
  rw [← Measure.add_prod, Measure.restrict_add_restrict_compl measurableSet_closedBall] at hsum
  exact hsum

end TfcTf000.P2Fractional
end S05
