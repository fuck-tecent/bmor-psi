import Conjectures.Tfc.Tf039.AlphaZeroCutoffForm
import Conjectures.Tfc.Tf039.AlphaZeroTrialPairing
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.Tactic.Ring

-- Adapted from the Goldbach Proofs TFC v4.32.1 reference archive.

-- Adapted from the Goldbach Proofs TFC v4.32.1 reference archive.
-- Archive SHA-256 b1f082414b94cc6c0210d0cf51048eb5cbfed47415b2aca43a0674907a70a9e0.


/-!
# Genuine critical-form variation of the actual interior trial

F040, original (6.2)-(6.5). Actual bounded cutoff product integrability
pays bilinearity and Fubini. Its mixed ball row is the actual finite-part
row, with zero mean canceling the cutoff constant. Taking the paid actual
cutoff limits proves the exact critical-form quadratic law and its true
derivative 2 times the strictly positive actual pairing. No cross-form,
variation or improvement is supplied as a target assumption.
-/

noncomputable section
open MeasureTheory Set Filter
open scoped Topology ENNReal

namespace TfcTf000.AlphaZero

local instance (N : ℕ) : (lebesgue N).IsAddHaarMeasure := by
  unfold lebesgue
  infer_instance

local instance (N : ℕ) : SFinite (lebesgue N) := by
  unfold lebesgue
  infer_instance

theorem pairEnergy_even_swap {N : ℕ} {K : Profile N}
    (hK : ∀ z, K (-z) = K z) (f g : Profile N) : pairEnergy K g f = pairEnergy K f g := by
  unfold pairEnergy
  calc
    _ = ∫ z, pairIntegrand K f g z.swap ∂(lebesgue N).prod (lebesgue N) := by
      apply integral_congr_ae
      exact Eventually.of_forall fun z => by
        change g z.1 * K (z.1 - z.2) * f z.2 = f z.2 * K (z.2 - z.1) * g z.1
        have he : z.2 - z.1 = -(z.1 - z.2) := by abel
        rw [he, hK]
        ring
    _ = _ := integral_prod_swap _

theorem cutoff_pairEnergy_quadratic {N : ℕ} {delta : ℝ} (hd : 0 < delta)
    {f g : Profile N} (hf : Measurable f) (hg : Measurable g)
    (hf1 : Integrable f (lebesgue N)) (hg1 : Integrable g (lebesgue N)) (t : ℝ) :
    pairEnergy (criticalCutoffKernel N delta) (f + P2Mass.amplitude t g) (f + P2Mass.amplitude t g) =
      pairEnergy (criticalCutoffKernel N delta) f f +
        2 * t * pairEnergy (criticalCutoffKernel N delta) f g +
        t ^ 2 * pairEnergy (criticalCutoffKernel N delta) g g := by
  let K := criticalCutoffKernel N delta
  have hff := cutoff_pair_integrable hd hf hf hf1 hf1
  have hfg := cutoff_pair_integrable hd hf hg hf1 hg1
  have hgf := cutoff_pair_integrable hd hg hf hg1 hf1
  have hgg := cutoff_pair_integrable hd hg hg hg1 hg1
  have hexp : pairIntegrand K (f + P2Mass.amplitude t g) (f + P2Mass.amplitude t g) =
      fun z => pairIntegrand K f f z + t * pairIntegrand K f g z +
        t * pairIntegrand K g f z + t ^ 2 * pairIntegrand K g g z := by
    funext z
    simp only [pairIntegrand, Pi.add_apply, P2Mass.amplitude]
    ring
  change (∫ z, pairIntegrand K (f + P2Mass.amplitude t g) (f + P2Mass.amplitude t g) z
    ∂(lebesgue N).prod (lebesgue N)) = _
  have hsum1 : Integrable (fun z : Space N × Space N =>
      pairIntegrand K f f z + t * pairIntegrand K f g z)
      ((lebesgue N).prod (lebesgue N)) :=
    (hff.add (hfg.const_mul t)).congr (Eventually.of_forall fun _ => rfl)
  have hsum2 : Integrable (fun z : Space N × Space N =>
      pairIntegrand K f f z + t * pairIntegrand K f g z + t * pairIntegrand K g f z)
      ((lebesgue N).prod (lebesgue N)) :=
    (hsum1.add (hgf.const_mul t)).congr (Eventually.of_forall fun _ => rfl)
  rw [hexp]
  change (∫ z, (pairIntegrand K f f z + t * pairIntegrand K f g z +
    t * pairIntegrand K g f z) + t ^ 2 * pairIntegrand K g g z
    ∂(lebesgue N).prod (lebesgue N)) = _
  rw [integral_add hsum2 (hgg.const_mul (t ^ 2)),
    integral_add hsum1 (hgf.const_mul t), integral_add hff (hfg.const_mul t),
    integral_const_mul, integral_const_mul, integral_const_mul]
  change pairEnergy K f f + t * pairEnergy K f g + t * pairEnergy K g f + t ^ 2 * pairEnergy K g g = _
  dsimp only [K]
  rw [pairEnergy_even_swap (criticalCutoffKernel_even N delta) f g]
  ring

theorem massL2_add_amplitude_quadratic {N : ℕ} {f g : Profile N}
    (hf : MemLp f 2 (lebesgue N)) (hg : MemLp g 2 (lebesgue N)) (t : ℝ) :
    massL2 (f + P2Mass.amplitude t g) = massL2 f +
      2 * t * (∫ x, f x * g x ∂lebesgue N) + t ^ 2 * massL2 g := by
  have hff := hf.integrable_sq
  have hgg := hg.integrable_sq
  have hfg : Integrable (fun x => f x * g x) (lebesgue N) :=
    (hf.integrable_mul hg).congr (Eventually.of_forall fun _ => rfl)
  calc
    _ = ∫ x, f x ^ 2 + (2 * t) * (f x * g x) + t ^ 2 * g x ^ 2 ∂lebesgue N := by
      apply integral_congr_ae
      exact Eventually.of_forall fun x => by
        change |f x + t * g x| ^ 2 = f x ^ 2 + (2 * t) * (f x * g x) + t ^ 2 * g x ^ 2
        rw [sq_abs]
        ring
    _ = _ := by
      have hsum : Integrable (fun x : Space N => f x ^ 2 + (2 * t) * (f x * g x))
          (lebesgue N) :=
        (hff.add (hfg.const_mul (2 * t))).congr (Eventually.of_forall fun _ => rfl)
      rw [integral_add hsum (hgg.const_mul (t ^ 2)),
        integral_add hff (hfg.const_mul (2 * t)), integral_const_mul, integral_const_mul]
      simp only [massL2, sq_abs]

theorem ballTrial_mul_interiorPerturbation (N : ℕ) (x : Space N) :
    ballTrial N x * interiorPerturbation N x = interiorPerturbation N x := by
  by_cases hx : x ∈ volumeOneBall N
  · have hb : ballTrial N x = 1 := by
      simpa only [ballTrial, TfcTf000.ballIndicator, volumeOneBall] using
        (indicator_of_mem hx (fun _ : Space N => (1 : ℝ)))
    rw [hb, one_mul]
  · have hn : unitRadius N ≤ ‖x‖ := by
      simpa only [volumeOneBall, Metric.mem_ball, dist_zero_right, not_lt] using hx
    have hR := unitRadius_pos N
    have hh := interiorPerturbation_support (show (3 / 4 : ℝ) * unitRadius N ≤ ‖x‖ by linarith)
    rw [hh, mul_zero]

theorem perturbedBall_massL2_quadratic {N : ℕ} (hN : 1 ≤ N) (t : ℝ) :
    massL2 (perturbedBall N t) = 1 + t ^ 2 * massL2 (interiorPerturbation N) := by
  have hcross : (∫ x, ballTrial N x * interiorPerturbation N x ∂lebesgue N) = 0 := by
    calc
      _ = ∫ x, interiorPerturbation N x ∂lebesgue N :=
        integral_congr_ae (Eventually.of_forall (ballTrial_mul_interiorPerturbation N))
      _ = 0 := interiorPerturbation_integral_zero hN
  have h := massL2_add_amplitude_quadratic (ballTrial_memLp N 2) (interiorPerturbation_memLp N 2) t
  simpa only [perturbedBall, hcross, ballTrial_massL2 hN, mul_zero, add_zero] using h

/-- Actual cutoff Fubini row after an actual reflection/translation change
of variables. The product finiteness is paid before changing integral order. -/
theorem cutoff_mixed_ball_row {N : ℕ} {delta : ℝ} (hd : 0 < delta) :
    pairEnergy (criticalCutoffKernel N delta) (interiorPerturbation N) (ballTrial N) =
      ∫ x, interiorPerturbation N x * cutoffBallIntegral N (unitRadius N) delta x ∂lebesgue N := by
  have hint := cutoff_pair_integrable hd (interiorPerturbation_measurable N) (ballTrial_measurable N)
    (interiorPerturbation_integrable N) (ballTrial_integrable N)
  have hrow (x : Space N) :
      (∫ y, criticalCutoffKernel N delta (x - y) * ballTrial N y ∂lebesgue N) =
        cutoffBallIntegral N (unitRadius N) delta x := by
    let F : Profile N := fun z => criticalCutoffKernel N delta z * ballTrial N (x - z)
    calc
      _ = ∫ y, F (x - y) ∂lebesgue N := by
        apply integral_congr_ae
        exact Eventually.of_forall fun y => by
          change criticalCutoffKernel N delta (x - y) * ballTrial N y =
            criticalCutoffKernel N delta (x - y) * ballTrial N (x - (x - y))
          have he : x - (x - y) = y := by abel
          rw [he]
      _ = ∫ z, F z ∂lebesgue N := integral_sub_left_eq_self F (lebesgue N) x
      _ = _ := by
        unfold cutoffBallIntegral
        apply integral_congr_ae
        exact Eventually.of_forall fun z => by
          by_cases hc : delta < ‖z‖ <;> by_cases hB : ‖x - z‖ < unitRadius N <;>
            simp [F, criticalCutoffKernel, cutoffBallIntegrand, ballTrial, TfcTf000.ballIndicator,
              Metric.mem_ball, dist_zero_right, hc, hB]
  unfold pairEnergy
  rw [integral_prod _ hint]
  apply integral_congr_ae
  exact Eventually.of_forall fun x => by
    change (∫ y, interiorPerturbation N x * criticalCutoffKernel N delta (x - y) * ballTrial N y
      ∂lebesgue N) = interiorPerturbation N x * cutoffBallIntegral N (unitRadius N) delta x
    have heq : (fun y => interiorPerturbation N x * criticalCutoffKernel N delta (x - y) * ballTrial N y) =
        fun y => interiorPerturbation N x * (criticalCutoffKernel N delta (x - y) * ballTrial N y) := by
      funext y; ring
    rw [heq, integral_const_mul, hrow]

/-- The actual mean-zero trial cancels the cutoff logarithmic constant.
The mixed pair coefficient is exactly omega times the strictly positive
actual signed finite-part pairing for every sufficiently small cutoff. -/
theorem cutoff_mixed_ball_pairing {N : ℕ} (hN : 1 ≤ N) {delta : ℝ}
    (hd : 0 < delta) (hdR : delta < unitRadius N / 4) :
    pairEnergy (criticalCutoffKernel N delta) (ballTrial N) (interiorPerturbation N) =
      sphereCoefficient N * interiorSignedPairing N := by
  rw [← pairEnergy_even_swap (criticalCutoffKernel_even N delta), cutoff_mixed_ball_row hd]
  have heq : (fun x => interiorPerturbation N x * cutoffBallIntegral N (unitRadius N) delta x) =
      fun x => sphereCoefficient N * (interiorPerturbation N x * ballLogValue N x) -
        (sphereCoefficient N * (firstCoefficient N + Real.log delta)) * interiorPerturbation N x := by
    funext x
    by_cases hx : (3 / 4 : ℝ) * unitRadius N ≤ ‖x‖
    · simp only [interiorPerturbation_support hx, zero_mul, mul_zero, sub_zero]
    · have hR := unitRadius_pos N
      have hn : ‖x‖ < (3 / 4 : ℝ) * unitRadius N := lt_of_not_ge hx
      have hin : ‖x‖ < unitRadius N := by linarith
      have hclear : delta < unitRadius N - ‖x‖ := by linarith
      rw [cutoffBallIntegral_exact hN hR hd hin hclear]
      dsimp only [ballLogValue]
      ring
  rw [heq, integral_sub ((interiorPerturbation_log_integrable N).const_mul _)
    ((interiorPerturbation_integrable N).const_mul _), integral_const_mul, integral_const_mul,
    interiorPerturbation_integral_zero hN, mul_zero, sub_zero]
  rfl

theorem perturbedBall_renormalizedCutoffEnergy_quadratic {N : ℕ} (hN : 1 ≤ N) {delta : ℝ}
    (hd : 0 < delta) (hdR : delta < unitRadius N / 4) (t : ℝ) :
    renormalizedCutoffEnergy delta (perturbedBall N t) =
      renormalizedCutoffEnergy delta (ballTrial N) + 2 * t * interiorSignedPairing N +
        t ^ 2 * renormalizedCutoffEnergy delta (interiorPerturbation N) := by
  have hpair := cutoff_pairEnergy_quadratic hd (ballTrial_measurable N) (interiorPerturbation_measurable N)
    (ballTrial_integrable N) (interiorPerturbation_integrable N) t
  change pairEnergy (criticalCutoffKernel N delta) (perturbedBall N t) (perturbedBall N t) = _ at hpair
  rw [cutoff_mixed_ball_pairing hN hd hdR] at hpair
  dsimp only [renormalizedCutoffEnergy]
  rw [hpair, perturbedBall_massL2_quadratic hN t, ballTrial_massL2 hN]
  field_simp [(sphereCoefficient_pos hN).ne']
  <;> ring

/-- Exact original quadratic critical-form variation of the concrete trial,
derived from ACTUAL cutoff integral limits and paid mixed Fubini. -/
theorem perturbedBall_criticalForm_quadratic {N : ℕ} (hN : 1 ≤ N) (t : ℝ) :
    criticalForm (perturbedBall N t) = criticalForm (ballTrial N) +
      2 * t * interiorSignedPairing N + t ^ 2 * criticalForm (interiorPerturbation N) := by
  have hb := renormalizedCutoffEnergy_tendsto hN (ballTrial_measurable N)
    (ballTrial_memLp N 2) (ballTrial_integrable N) (ballTrial_translationError_linear hN)
  have hh := renormalizedCutoffEnergy_tendsto hN (interiorPerturbation_measurable N)
    (interiorPerturbation_memLp N 2) (interiorPerturbation_integrable N)
    (interiorPerturbation_translationError_linear hN)
  have ht := renormalizedCutoffEnergy_tendsto hN (perturbedBall_measurable N t)
    (perturbedBall_memLp N t 2) (perturbedBall_integrable N t) (perturbedBall_translationError_linear hN t)
  have hright := (hb.add_const (2 * t * interiorSignedPairing N)).add (hh.const_mul (t ^ 2))
  have hsame : Tendsto (fun delta : ℝ => renormalizedCutoffEnergy delta (perturbedBall N t))
      (𝓝[>] (0 : ℝ)) (𝓝 (criticalForm (ballTrial N) + 2 * t * interiorSignedPairing N +
        t ^ 2 * criticalForm (interiorPerturbation N))) := by
    apply hright.congr'
    have hsmall : ∀ᶠ delta in 𝓝[>] (0 : ℝ), delta < unitRadius N / 4 :=
      (gt_mem_nhds (div_pos (unitRadius_pos N) (by norm_num : (0 : ℝ) < 4))).filter_mono nhdsWithin_le_nhds
    filter_upwards [self_mem_nhdsWithin, hsmall] with delta hd hdR
    exact (perturbedBall_renormalizedCutoffEnergy_quadratic hN hd hdR t).symm
  exact tendsto_nhds_unique ht hsame

/-- A genuine derivative of the ACTUAL original critical quadratic form.
Its positivity is supplied by the paid actual signed pairing, not assumed. -/
theorem perturbedBall_criticalForm_hasDerivAt_zero {N : ℕ} (hN : 1 ≤ N) :
    HasDerivAt (fun t : ℝ => criticalForm (perturbedBall N t)) (2 * interiorSignedPairing N) 0 := by
  have heq : (fun t : ℝ => criticalForm (perturbedBall N t)) =
      fun t => criticalForm (ballTrial N) + 2 * t * interiorSignedPairing N +
        t ^ 2 * criticalForm (interiorPerturbation N) :=
    funext (perturbedBall_criticalForm_quadratic hN)
  rw [heq]
  have hlin := ((hasDerivAt_id (0 : ℝ)).const_mul 2).mul_const (interiorSignedPairing N)
  have hquad := ((hasDerivAt_id (0 : ℝ)).pow 2).mul_const (criticalForm (interiorPerturbation N))
  have h := (hlin.const_add (criticalForm (ballTrial N))).add hquad
  change HasDerivAt (fun t : ℝ => criticalForm (ballTrial N) + 2 * t * interiorSignedPairing N +
    t ^ 2 * criticalForm (interiorPerturbation N)) _ 0 at h
  convert h using 1 <;> norm_num

end TfcTf000.AlphaZero
