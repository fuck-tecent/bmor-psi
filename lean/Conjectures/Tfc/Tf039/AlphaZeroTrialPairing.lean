import Conjectures.Tfc.Tf039.AlphaZeroBallFinitePart
import Conjectures.Tfc.Tf039.AlphaZeroTrialRoot
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

-- Adapted from the Goldbach Proofs TFC v4.32.1 reference archive.

-- Adapted from the Goldbach Proofs TFC v4.32.1 reference archive.
-- Archive SHA-256 b1f082414b94cc6c0210d0cf51048eb5cbfed47415b2aca43a0674907a70a9e0.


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

noncomputable section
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
