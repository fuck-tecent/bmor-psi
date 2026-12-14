import Mathlib.MeasureTheory.Group.Integral
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Tactic.Ring
import Mathlib.Tactic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Conjectures.Tfc.Tf008.Pack01
import Conjectures.Tfc.Tf008.Pack19
import Conjectures.Tfc.Tf008.Pack21

-- Ported from the official TFC Apache-2.0 4.32.1 reference archive
-- (commit 243c7a8980cd5688cb28803d8a461ec88d290945) to the 4.36.0 toolchain.

noncomputable section

section S01
/-!
# Genuine critical-form variation of the actual interior trial

F040, original (6.2)-(6.5). Actual bounded cutoff product integrability
pays bilinearity and Fubini. Its mixed ball row is the actual finite-part
row, with zero mean canceling the cutoff constant. Taking the paid actual
cutoff limits proves the exact critical-form quadratic law and its true
derivative 2 times the strictly positive actual pairing. No cross-form,
variation or improvement is supplied as a target assumption.
-/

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
end S01

section S02
/-!
# The actual original Newton equations in the level variable

F027 / G2.4. Genuine inverse-radius derivatives and the actual interior
reaction ODE give the level slope, second-radius equation, and mass equation.
The mass is identified with the actual integrated original density. No
inverse ODE, prescribed inverse profile, or level differential equation is
accepted as an input to an original ground consumer.
-/



open Set Filter MeasureTheory
open scoped Topology

namespace TfcTf000.NewtonInverseEquation

open TfcTf000.NewtonRepresentation TfcTf000.NewtonRadial TfcTf000.NewtonDifferentiation
open TfcTf000.NewtonMonotonicity TfcTf000.NewtonCompact TfcTf000.NewtonReaction TfcTf000.NewtonInverseRadius

def inverseSpeed (params : Parameters) (u : Profile params.N)
    (theta : UnitSphere params.N) (t : ℝ) : ℝ :=
  -deriv (rayPotential params u theta) (inverseRadius params u theta t)

def inverseMass (params : Parameters) (u : Profile params.N)
    (theta : UnitSphere params.N) (t : ℝ) : ℝ :=
  (inverseRadius params u theta t) ^ ((params.N : ℝ) - 1) * inverseSpeed params u theta t

private theorem interior_inputs {params : Parameters} {u : Profile params.N}
    (hu : IsGroundState params u) (hN : 3 ≤ params.N) (ha : params.alpha = 2)
    (w : TfcTf000.RadialBoundary.WeakRadialWitness u) (theta : UnitSphere params.N)
    {t : ℝ} (ht : sourceLevel params < t) (htA : t < potential params u 0) :
    0 < t ∧ 0 < inverseRadius params u theta t ∧
      (params.p < 2 ∨ inverseRadius params u theta t < w.supportRadius) := by
  by_cases hp2 : params.p < 2
  · have ht0 : 0 < t := by simpa only [sourceLevel, if_pos hp2] using ht
    exact ⟨ht0, ground_inverseRadius_pos hu w theta ht0 htA, Or.inl hp2⟩
  · have hpc := le_of_not_gt hp2
    have htc : compactLevel params < t := by simpa only [sourceLevel, if_neg hp2] using ht
    have ht0 := (ground_compact_level_pos hu w hpc theta).trans htc
    exact ⟨ht0, ground_inverseRadius_pos hu w theta ht0 htA,
      Or.inr (ground_inverseRadius_lt_support hu hN ha w hpc theta htc htA)⟩

/-- The level speed is the actual strictly positive negative ray derivative. -/
theorem ground_inverseSpeed_pos {params : Parameters} {u : Profile params.N}
    (hu : IsGroundState params u) (hN : 3 ≤ params.N) (ha : params.alpha = 2)
    (w : TfcTf000.RadialBoundary.WeakRadialWitness u) (theta : UnitSphere params.N)
    {t : ℝ} (ht : 0 < t) (htA : t < potential params u 0) :
    0 < inverseSpeed params u theta t :=
  neg_pos.mpr (ground_potential_deriv_neg hu hN ha w theta
    (ground_inverseRadius_pos hu w theta ht htA))

/-- The actual level-radius derivative is -1/w. -/
theorem ground_inverseRadius_hasDerivAt {params : Parameters} {u : Profile params.N}
    (hu : IsGroundState params u) (hN : 3 ≤ params.N) (ha : params.alpha = 2)
    (w : TfcTf000.RadialBoundary.WeakRadialWitness u) (theta : UnitSphere params.N)
    {t : ℝ} (ht : 0 < t) (htA : t < potential params u 0) :
    HasDerivAt (inverseRadius params u theta) (-1 / inverseSpeed params u theta t) t := by
  apply (ground_inverseRadius_hasStrictDerivAt hu hN ha w theta ht htA).hasDerivAt.congr_deriv
  simp only [inverseSpeed, div_neg, neg_div, one_div, neg_neg]

/-- Differentiate the genuine level speed using the actual original
interior equation and the already constructed inverse radius. -/
theorem ground_inverseSpeed_hasDerivAt {params : Parameters} {u : Profile params.N}
    (hu : IsGroundState params u) (hN : 3 ≤ params.N) (ha : params.alpha = 2)
    (w : TfcTf000.RadialBoundary.WeakRadialWitness u) (theta : UnitSphere params.N)
    {t : ℝ} (ht : sourceLevel params < t) (htA : t < potential params u 0) :
    HasDerivAt (inverseSpeed params u theta)
      (((params.N : ℝ) - 1) / inverseRadius params u theta t -
        sourceReaction params t / inverseSpeed params u theta t) t := by
  have hi := interior_inputs hu hN ha w theta ht htA
  have hd := ground_hasDerivAt_deriv_reaction hu hN ha w theta hi.2.1 hi.2.2
  have hir := ground_inverseRadius_hasDerivAt hu hN ha w theta hi.1 htA
  have heq : potential params u (inverseRadius params u theta t • theta.1) = t :=
    (ground_inverseRadius_mem_and_right hu w theta hi.1 htA.le).2
  have hn : deriv (rayPotential params u theta) (inverseRadius params u theta t) < 0 :=
    ground_potential_deriv_neg hu hN ha w theta hi.2.1
  apply (hd.neg.comp t hir).congr_deriv
  change -(-((params.N : ℝ) - 1) / inverseRadius params u theta t *
      deriv (rayPotential params u theta) (inverseRadius params u theta t) -
      sourceReaction params (potential params u (inverseRadius params u theta t • theta.1))) *
      (-1 / inverseSpeed params u theta t) = _
  rw [heq]
  simp only [inverseSpeed]
  field_simp [hn.ne, hi.2.1.ne'] <;> ring

/-- The literal constructed inverse has the genuine second derivative
specified by the source inverse ODE, at every actual interior level. -/
theorem ground_inverseRadius_hasDerivAt_deriv {params : Parameters} {u : Profile params.N}
    (hu : IsGroundState params u) (hN : 3 ≤ params.N) (ha : params.alpha = 2)
    (w : TfcTf000.RadialBoundary.WeakRadialWitness u) (theta : UnitSphere params.N)
    {t : ℝ} (ht : sourceLevel params < t) (htA : t < potential params u 0) :
    HasDerivAt (deriv (inverseRadius params u theta))
      (((params.N : ℝ) - 1) / inverseRadius params u theta t *
          (deriv (inverseRadius params u theta) t) ^ 2 +
        sourceReaction params t * (deriv (inverseRadius params u theta) t) ^ 3) t := by
  have hi := interior_inputs hu hN ha w theta ht htA
  have hw := ground_inverseSpeed_pos hu hN ha w theta hi.1 htA
  have hg := (hasDerivAt_const t (-1 : ℝ)).div
    (ground_inverseSpeed_hasDerivAt hu hN ha w theta ht htA) hw.ne'
  have hc :
      (0 * inverseSpeed params u theta t - (-1) *
        (((params.N : ℝ) - 1) / inverseRadius params u theta t -
          sourceReaction params t / inverseSpeed params u theta t)) /
          (inverseSpeed params u theta t) ^ 2 =
      ((params.N : ℝ) - 1) / inverseRadius params u theta t *
          (deriv (inverseRadius params u theta) t) ^ 2 +
        sourceReaction params t * (deriv (inverseRadius params u theta) t) ^ 3 := by
    rw [(ground_inverseRadius_hasDerivAt hu hN ha w theta hi.1 htA).deriv]
    field_simp [hw.ne', hi.2.1.ne'] <;> ring
  apply (hg.congr_deriv hc).congr_of_eventuallyEq
  filter_upwards [Ioi_mem_nhds hi.1, Iio_mem_nhds htA] with s hs hsA
  exact (ground_inverseRadius_hasDerivAt hu hN ha w theta (mem_Ioi.mp hs) (mem_Iio.mp hsA)).deriv

/-- The source inverse second-radius equation is a conclusion for the actual
original ground potential, not an abstract shooting-class premise. -/
theorem ground_inverseRadius_ode {params : Parameters} {u : Profile params.N}
    (hu : IsGroundState params u) (hN : 3 ≤ params.N) (ha : params.alpha = 2)
    (w : TfcTf000.RadialBoundary.WeakRadialWitness u) (theta : UnitSphere params.N)
    {t : ℝ} (ht : sourceLevel params < t) (htA : t < potential params u 0) :
    deriv (deriv (inverseRadius params u theta)) t =
      ((params.N : ℝ) - 1) / inverseRadius params u theta t *
          (deriv (inverseRadius params u theta) t) ^ 2 +
        sourceReaction params t * (deriv (inverseRadius params u theta) t) ^ 3 :=
  (ground_inverseRadius_hasDerivAt_deriv hu hN ha w theta ht htA).deriv

/-- The level mass is the actual integrated original radial density. -/
theorem ground_inverseMass_eq_actualMass {params : Parameters} {u : Profile params.N}
    (hu : IsGroundState params u) (hN : 3 ≤ params.N) (ha : params.alpha = 2)
    (w : TfcTf000.RadialBoundary.WeakRadialWitness u) (theta : UnitSphere params.N)
    {t : ℝ} (ht : 0 < t) (htA : t < potential params u 0) :
    inverseMass params u theta t =
      radialMass params.N (fun s => |w.radial s| ^ params.p) (inverseRadius params u theta t) := by
  have hr := ground_inverseRadius_pos hu w theta ht htA
  change (inverseRadius params u theta t) ^ ((params.N : ℝ) - 1) *
    -deriv (fun r : ℝ => potential params u (r • theta.1)) (inverseRadius params u theta t) = _
  rw [solution_potential_deriv hu.isSolution hu.isAdmissible hN ha w theta hr]
  field_simp [(Real.rpow_pos_of_pos hr ((params.N : ℝ) - 1)).ne'] <;> ring

/-- Positivity of the original integrated mass in the actual level variable. -/
theorem ground_inverseMass_pos {params : Parameters} {u : Profile params.N}
    (hu : IsGroundState params u) (hN : 3 ≤ params.N) (ha : params.alpha = 2)
    (w : TfcTf000.RadialBoundary.WeakRadialWitness u) (theta : UnitSphere params.N)
    {t : ℝ} (ht : 0 < t) (htA : t < potential params u 0) :
    0 < inverseMass params u theta t := by
  rw [ground_inverseMass_eq_actualMass hu hN ha w theta ht htA]
  exact ground_radialMass_pos hu hN w (ground_inverseRadius_pos hu w theta ht htA)

/-- The actual source mass satisfies the G2.4 level differential equation. -/
theorem ground_inverseMass_hasDerivAt {params : Parameters} {u : Profile params.N}
    (hu : IsGroundState params u) (hN : 3 ≤ params.N) (ha : params.alpha = 2)
    (w : TfcTf000.RadialBoundary.WeakRadialWitness u) (theta : UnitSphere params.N)
    {t : ℝ} (ht : sourceLevel params < t) (htA : t < potential params u 0) :
    HasDerivAt (inverseMass params u theta)
      (-sourceReaction params t / (inverseSpeed params u theta t) ^ 2 *
        inverseMass params u theta t) t := by
  have hi := interior_inputs hu hN ha w theta ht htA
  have hw := ground_inverseSpeed_pos hu hN ha w theta hi.1 htA
  have hr := ground_inverseRadius_hasDerivAt hu hN ha w theta hi.1 htA
  have hp := hr.rpow_const (p := (params.N : ℝ) - 1) (Or.inl hi.2.1.ne')
  apply (hp.mul (ground_inverseSpeed_hasDerivAt hu hN ha w theta ht htA)).congr_deriv
  change ((-1 / inverseSpeed params u theta t) * ((params.N : ℝ) - 1) *
      (inverseRadius params u theta t) ^ (((params.N : ℝ) - 1) - 1)) * inverseSpeed params u theta t +
      (inverseRadius params u theta t) ^ ((params.N : ℝ) - 1) *
        (((params.N : ℝ) - 1) / inverseRadius params u theta t -
          sourceReaction params t / inverseSpeed params u theta t) = _
  rw [Real.rpow_sub hi.2.1, Real.rpow_one]
  simp only [inverseMass]
  field_simp [hw.ne', hi.2.1.ne'] <;> ring

/-- The exact logarithmic mass derivative used in G2.4. -/
theorem ground_inverseMass_log_deriv {params : Parameters} {u : Profile params.N}
    (hu : IsGroundState params u) (hN : 3 ≤ params.N) (ha : params.alpha = 2)
    (w : TfcTf000.RadialBoundary.WeakRadialWitness u) (theta : UnitSphere params.N)
    {t : ℝ} (ht : sourceLevel params < t) (htA : t < potential params u 0) :
    deriv (inverseMass params u theta) t / inverseMass params u theta t =
      -sourceReaction params t / (inverseSpeed params u theta t) ^ 2 := by
  have hi := interior_inputs hu hN ha w theta ht htA
  have hm := ground_inverseMass_pos hu hN ha w theta hi.1 htA
  rw [(ground_inverseMass_hasDerivAt hu hN ha w theta ht htA).deriv]
  exact mul_div_cancel_right₀ _ hm.ne'

end TfcTf000.NewtonInverseEquation
end S02

section S03
/-!
# The actual normalized reaction primitive in all original Newton regimes

F027 / G2.1. The actual inverse amplitude determines the source primitive.
Its derivative is proved to be the actual reaction, its lower constant is
proved zero, and FTC identifies it with the literal integral from beta.
The p>2 lower constant uses the already proved exact J-STRICT jump law.
No primitive identity, integration constant or abstract H/F datum is assumed.
-/



open Set Filter MeasureTheory
open scoped Topology ContDiff

namespace TfcTf000.NewtonPrimitive

open TfcTf000.BoundaryScalar TfcTf000.OriginalPositiveInverse
open TfcTf000.NewtonCompact TfcTf000.NewtonReaction TfcTf000.NewtonPohozaev

def sourceAmplitude (params : Parameters) (t : ℝ) : ℝ :=
  if params.p < 2 then branchInverse params.p params.q 0 t
  else if params.p = 2 then quadraticInverse params.q t
  else branchInverse params.p params.q (jumpValue params.p params.q) t

def sourcePrimitive (params : Parameters) (t : ℝ) : ℝ :=
  amplitudePrimitive params.p params.q (sourceAmplitude params t)

def sourceRatio (params : Parameters) (t : ℝ) : ℝ :=
  sourcePrimitive params t / sourceReaction params t

/-- This equality is literal for the chosen branch definitions, including
their unused defaults outside the source level ray. -/
theorem sourceReaction_eq_amplitude_power (params : Parameters) (t : ℝ) :
    sourceReaction params t = (sourceAmplitude params t) ^ params.p := by
  by_cases hp2 : params.p < 2
  · simp only [sourceReaction, sourceAmplitude, if_pos hp2, branchDensity]
  · by_cases heq : params.p = 2
    · simp [sourceReaction, sourceAmplitude, hp2, heq]
    · simp only [sourceReaction, sourceAmplitude, if_neg hp2, if_neg heq, branchDensity]

/-- The frozen original branch theorems pay the positive amplitude, right
inverse, nondegenerate scalar derivative and smooth inverse above beta. -/
theorem sourceAmplitude_branch_properties {params : Parameters} (hp : params.IsAdmissible)
    {t : ℝ} (ht : sourceLevel params < t) :
    0 < sourceAmplitude params t ∧
      boundaryNonlinearity params.p params.q (sourceAmplitude params t) = t ∧
      0 < deriv (boundaryNonlinearity params.p params.q) (sourceAmplitude params t) ∧
      ContDiffAt ℝ ∞ (sourceAmplitude params) t := by
  rcases lt_trichotomy params.p 2 with hp2 | hp2 | hp2
  · have hm := boundary_strictMonoOn_le_two hp2.le hp.q_gt_p
    have hc : ContinuousOn (boundaryNonlinearity params.p params.q) (Ici 0) :=
      (boundary_continuous_le_two hp2.le hp.q_gt_p).continuousOn
    have hb : boundaryNonlinearity params.p params.q 0 < t := by
      rw [boundary_zero_p_lt_two hp2 hp.q_gt_p]
      simpa only [sourceLevel, if_pos hp2] using ht
    have hs := branchInverse_gt hm hc hp.q_gt_p hb
    have heq : sourceAmplitude params = branchInverse params.p params.q 0 := by
      funext y
      simp only [sourceAmplitude, if_pos hp2]
    simp only [heq]
    exact ⟨hs, (branchInverse_mem_and_right hm hc hp.q_gt_p hb.le).2,
      boundary_derivative_pos_le_two hp2.le hp.q_gt_p hs,
      branchInverse_contDiffAt (show (0 : ℝ) ≤ 0 from le_rfl) hm hc hp.q_gt_p
        (fun s hs' => boundary_derivative_pos_le_two hp2.le hp.q_gt_p hs') hb⟩
  · have hn : ¬ params.p < 2 := by rw [hp2]; exact lt_irrefl 2
    have ht1 : 1 < t := by
      simpa only [sourceLevel, if_neg hn, compactLevel, if_pos hp2] using ht
    have hs : 0 < quadraticInverse params.q t := by
      rw [quadraticInverse, max_eq_left (sub_pos.mpr ht1).le]
      exact Real.rpow_pos_of_pos (sub_pos.mpr ht1) _
    have hright : boundaryNonlinearity params.p params.q (quadraticInverse params.q t) = t := by
      rw [hp2, boundaryNonlinearity, quadraticInverse,
        max_eq_left (sub_pos.mpr ht1).le, sub_self, Real.rpow_zero,
        Real.rpow_inv_rpow (sub_pos.mpr ht1).le (sub_pos.mpr hp.q_gt_two).ne']
      ring
    have heq : sourceAmplitude params = quadraticInverse params.q := by
      funext y
      simp only [sourceAmplitude, if_neg hn, if_pos hp2]
    simp only [heq]
    exact ⟨hs, hright, boundary_derivative_pos_le_two hp2.le hp.q_gt_p hs,
      quadraticInverse_contDiffAt hp.q_gt_two ht1⟩
  · have hn : ¬ params.p < 2 := not_lt_of_ge hp2.le
    have hL := TfcTf000.Endpoint.jumpValue_pos hp2 hp.q_gt_p
    have hm := TfcTf000.Endpoint.boundary_strictMonoOn_jump_branch hp2 hp.q_gt_p
    have hc : ContinuousOn (boundaryNonlinearity params.p params.q)
        (Ici (jumpValue params.p params.q)) := by
      intro s hs
      exact (hasDerivAt_boundaryNonlinearity (hL.trans_le hs)).continuousAt.continuousWithinAt
    have hb : boundaryNonlinearity params.p params.q (jumpValue params.p params.q) < t := by
      simpa only [sourceLevel, if_neg hn, compactLevel, if_neg (ne_of_gt hp2)] using ht
    have hs := branchInverse_gt hm hc hp.q_gt_p hb
    have heq : sourceAmplitude params = branchInverse params.p params.q (jumpValue params.p params.q) := by
      funext y
      simp only [sourceAmplitude, if_neg hn, if_neg (ne_of_gt hp2)]
    simp only [heq]
    exact ⟨hL.trans hs, (branchInverse_mem_and_right hm hc hp.q_gt_p hb.le).2,
      TfcTf000.Endpoint.boundary_derivative_pos_on_jump_branch hp2 hp.q_gt_p hs.le,
      jump_branch_contDiffAt hp2 hp.q_gt_p hb⟩

/-- Original inverse continuity includes the actual lower endpoint. -/
theorem sourceAmplitude_continuousOn {params : Parameters} (hp : params.IsAdmissible) :
    ContinuousOn (sourceAmplitude params) (Ici (sourceLevel params)) := by
  rcases lt_trichotomy params.p 2 with hp2 | hp2 | hp2
  · have heq : sourceAmplitude params = branchInverse params.p params.q 0 := by
      funext y; simp only [sourceAmplitude, if_pos hp2]
    rw [heq]
    simpa only [sourceLevel, if_pos hp2, boundary_zero_p_lt_two hp2 hp.q_gt_p] using
      branchInverse_continuousOn (boundary_strictMonoOn_le_two hp2.le hp.q_gt_p)
        (boundary_continuous_le_two hp2.le hp.q_gt_p).continuousOn hp.q_gt_p
  · have hn : ¬ params.p < 2 := by rw [hp2]; exact lt_irrefl 2
    have heq : sourceAmplitude params = quadraticInverse params.q := by
      funext y; simp only [sourceAmplitude, if_neg hn, if_pos hp2]
    rw [heq]
    exact (quadraticInverse_continuous hp.q_gt_two).continuousOn
  · have hn : ¬ params.p < 2 := not_lt_of_ge hp2.le
    have heq : sourceAmplitude params = branchInverse params.p params.q (jumpValue params.p params.q) := by
      funext y; simp only [sourceAmplitude, if_neg hn, if_neg (ne_of_gt hp2)]
    rw [heq]
    simpa only [sourceLevel, if_neg hn, compactLevel, if_neg (ne_of_gt hp2)] using
      jump_branch_continuousOn hp2 hp.q_gt_p

/-- The actual amplitude inverse derivative is obtained from its proved
right identity and smoothness; no inverse derivative is prescribed. -/
theorem sourceAmplitude_hasDerivAt {params : Parameters} (hp : params.IsAdmissible)
    {t : ℝ} (ht : sourceLevel params < t) :
    HasDerivAt (sourceAmplitude params)
      (deriv (boundaryNonlinearity params.p params.q) (sourceAmplitude params t))⁻¹ t := by
  have hs := sourceAmplitude_branch_properties hp ht
  have hd := (hs.2.2.2.differentiableAt (by simp)).hasDerivAt
  have hf := (hasDerivAt_boundaryNonlinearity (p := params.p) (q := params.q) hs.1).differentiableAt.hasDerivAt
  have hi : HasDerivAt (fun y : ℝ => y)
      (deriv (boundaryNonlinearity params.p params.q) (sourceAmplitude params t) *
        deriv (sourceAmplitude params) t) t := by
    apply (hf.comp t hd).congr_of_eventuallyEq
    filter_upwards [Ioi_mem_nhds ht] with y hy
    exact (sourceAmplitude_branch_properties hp (mem_Ioi.mp hy)).2.1.symm
  have hmul := hi.deriv
  simp only [deriv_id''] at hmul
  apply hd.congr_deriv
  rw [← one_div]
  apply (eq_div_iff hs.2.2.1.ne').mpr
  simpa only [mul_comm] using hmul.symm

/-- The actual reaction derivative follows from the genuine inverse branch. -/
theorem sourceReaction_hasDerivAt {params : Parameters} (hp : params.IsAdmissible)
    {t : ℝ} (ht : sourceLevel params < t) :
    HasDerivAt (sourceReaction params)
      (params.p * (sourceAmplitude params t) ^ (params.p - 1) /
        deriv (boundaryNonlinearity params.p params.q) (sourceAmplitude params t)) t := by
  have hs := sourceAmplitude_branch_properties hp ht
  have hd := (sourceAmplitude_hasDerivAt hp ht).rpow_const (p := params.p) (Or.inl hs.1.ne')
  have hd' : HasDerivAt (fun y : ℝ => (sourceAmplitude params y) ^ params.p)
      (params.p * (sourceAmplitude params t) ^ (params.p - 1) /
        deriv (boundaryNonlinearity params.p params.q) (sourceAmplitude params t)) t := by
    apply hd.congr_deriv
    simp only [div_eq_mul_inv]
    ring
  exact hd'.congr_of_eventuallyEq
    (Eventually.of_forall (fun y => sourceReaction_eq_amplitude_power params y))

private theorem amplitudeDerivative_eq_density_mul {p q s : ℝ} (hs : 0 < s) :
    (2 - p) * s + (q - p) * s ^ (q - 1) =
      s ^ p * deriv (boundaryNonlinearity p q) s := by
  have hp : s ^ p * s ^ (1 - p) = s := by
    rw [← Real.rpow_add hs]
    have he : p + (1 - p) = 1 := by ring
    rw [he, Real.rpow_one]
  have hq : s * s ^ (q - 2) = s ^ (q - 1) := by
    calc
      _ = s ^ (1 : ℝ) * s ^ (q - 2) := by rw [Real.rpow_one]
      _ = _ := by rw [← Real.rpow_add hs]; congr 1; ring
  rw [(hasDerivAt_boundaryNonlinearity hs).deriv]
  symm
  calc
    _ = s * (-(p - 2) + (q - p) * s ^ (q - 2)) := by rw [← mul_assoc, hp]
    _ = (2 - p) * s + (q - p) * (s * s ^ (q - 2)) := by ring
    _ = _ := by rw [hq]

/-- Chain rule gives the actual normalized primitive derivative H'=F. -/
theorem sourcePrimitive_hasDerivAt {params : Parameters} (hp : params.IsAdmissible)
    {t : ℝ} (ht : sourceLevel params < t) :
    HasDerivAt (sourcePrimitive params) (sourceReaction params t) t := by
  have hs := sourceAmplitude_branch_properties hp ht
  have hq : params.q ≠ 0 := (lt_trans (by norm_num : (0 : ℝ) < 2) hp.q_gt_two).ne'
  change HasDerivAt ((amplitudePrimitive params.p params.q) ∘ sourceAmplitude params) _ t
  apply ((amplitudePrimitive_hasDerivAt hs.1 hq).comp t
    (sourceAmplitude_hasDerivAt hp ht)).congr_deriv
  rw [amplitudeDerivative_eq_density_mul hs.1, sourceReaction_eq_amplitude_power,
    mul_assoc, mul_inv_cancel₀ hs.2.2.1.ne', mul_one]

/-- The lower integration constant is zero in EACH original regime. -/
theorem sourcePrimitive_at_sourceLevel {params : Parameters} (hp : params.IsAdmissible) :
    sourcePrimitive params (sourceLevel params) = 0 := by
  have hq : params.q ≠ 0 := (lt_trans (by norm_num : (0 : ℝ) < 2) hp.q_gt_two).ne'
  rcases lt_trichotomy params.p 2 with hp2 | hp2 | hp2
  · have hl := branchInverse_left (boundary_strictMonoOn_le_two hp2.le hp.q_gt_p)
      (show (0 : ℝ) ≤ 0 from le_rfl)
    rw [boundary_zero_p_lt_two hp2 hp.q_gt_p] at hl
    rw [sourcePrimitive, sourceLevel, if_pos hp2, sourceAmplitude, if_pos hp2, hl]
    simp only [amplitudePrimitive, zero_pow (by norm_num : (2 : ℕ) ≠ 0),
      Real.zero_rpow hq, mul_zero, add_zero]
  · have hn : ¬ params.p < 2 := by rw [hp2]; exact lt_irrefl 2
    rw [sourcePrimitive, sourceLevel, if_neg hn, compactLevel, if_pos hp2,
      sourceAmplitude, if_neg hn, if_pos hp2, quadraticInverse_at_one hp.q_gt_two]
    simp only [amplitudePrimitive, zero_pow (by norm_num : (2 : ℕ) ≠ 0),
      Real.zero_rpow hq, mul_zero, add_zero]
  · have hn : ¬ params.p < 2 := not_lt_of_ge hp2.le
    rw [sourcePrimitive, sourceLevel, if_neg hn, compactLevel, if_neg (ne_of_gt hp2),
      sourceAmplitude, if_neg hn, if_neg (ne_of_gt hp2), (jump_branch_at_boundary hp2 hp.q_gt_p).1]
    exact amplitudePrimitive_at_jumpValue hp2 hp.q_gt_p

/-- The actual primitive remains continuous at its normalized lower endpoint. -/
theorem sourcePrimitive_continuousOn {params : Parameters} (hp : params.IsAdmissible) :
    ContinuousOn (sourcePrimitive params) (Ici (sourceLevel params)) := by
  have hq : 0 ≤ params.q := le_trans (by norm_num : (0 : ℝ) ≤ 2) hp.q_gt_two.le
  have hc : Continuous (amplitudePrimitive params.p params.q) := by
    change Continuous (fun s : ℝ => (2 - params.p) / 2 * s ^ (2 : ℕ) +
      (params.q - params.p) / params.q * s ^ params.q)
    exact ((continuous_id.pow 2).const_mul ((2 - params.p) / 2)).add
      ((continuous_id.rpow_const (fun _ => Or.inr hq)).const_mul ((params.q - params.p) / params.q))
  change ContinuousOn ((amplitudePrimitive params.p params.q) ∘ sourceAmplitude params) _
  exact hc.comp_continuousOn (sourceAmplitude_continuousOn hp)

/-- The inverse reaction is continuous from its actual lower level. It is
not extended by zero across a p>2 jump in this statement. -/
theorem sourceReaction_continuousOn {params : Parameters} (hp : params.IsAdmissible) :
    ContinuousOn (sourceReaction params) (Ici (sourceLevel params)) := by
  have heq : sourceReaction params = (fun y : ℝ => (sourceAmplitude params y) ^ params.p) := by
    funext y
    exact sourceReaction_eq_amplitude_power params y
  rw [heq]
  exact (sourceAmplitude_continuousOn hp).rpow_const (fun _ _ => Or.inr hp.p_pos.le)

/-- The source algebraic primitive equals the literal normalized reaction
integral. This proves the exact G2.1 normalization rather than assuming it. -/
theorem sourcePrimitive_eq_integral {params : Parameters} (hp : params.IsAdmissible)
    {t : ℝ} (ht : sourceLevel params ≤ t) :
    sourcePrimitive params t = ∫ y in sourceLevel params..t, sourceReaction params y := by
  have hsub : Icc (sourceLevel params) t ⊆ Ici (sourceLevel params) :=
    fun _ hx => mem_Ici.mpr hx.1
  have hi : IntervalIntegrable (sourceReaction params) volume (sourceLevel params) t :=
    ((sourceReaction_continuousOn hp).mono hsub).intervalIntegrable_of_Icc ht
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ht
    ((sourcePrimitive_continuousOn hp).mono hsub)
    (fun y hy => sourcePrimitive_hasDerivAt hp hy.1) hi
  rw [sourcePrimitive_at_sourceLevel hp, sub_zero] at h
  exact h.symm

/-- Positivity of the ACTUAL normalized primitive above its source level. -/
theorem sourcePrimitive_pos {params : Parameters} (hp : params.IsAdmissible)
    {t : ℝ} (ht : sourceLevel params < t) : 0 < sourcePrimitive params t := by
  have hm : StrictMonoOn (sourcePrimitive params) (Ici (sourceLevel params)) := by
    apply strictMonoOn_of_deriv_pos (convex_Ici _) (sourcePrimitive_continuousOn hp)
    intro y hy
    have hy' : sourceLevel params < y := by simpa only [interior_Ici, mem_Ioi] using hy
    rw [(sourcePrimitive_hasDerivAt hp hy').deriv]
    exact sourceReaction_pos hp hy'
  have h := hm (mem_Ici.mpr (le_refl (sourceLevel params))) (mem_Ici.mpr ht.le) ht
  simpa only [sourcePrimitive_at_sourceLevel hp] using h

/-- K is the literal ratio H/F and has the actual derivative required by
the frozen Pohozaev identity, with genuine primitive and reaction inputs. -/
theorem sourceRatio_hasDerivAt {params : Parameters} (hp : params.IsAdmissible)
    {t : ℝ} (ht : sourceLevel params < t) :
    HasDerivAt (sourceRatio params)
      (1 - sourcePrimitive params t * deriv (sourceReaction params) t /
        (sourceReaction params t) ^ 2) t := by
  exact primitive_ratio_hasDerivAt (sourcePrimitive_hasDerivAt hp ht)
    ((sourceReaction_contDiffAt hp ht).differentiableAt (by simp)).hasDerivAt
    (sourceReaction_pos hp ht).ne'

/-- The normalized ratio vanishes at the lower endpoint in every regime. -/
theorem sourceRatio_at_sourceLevel {params : Parameters} (hp : params.IsAdmissible) :
    sourceRatio params (sourceLevel params) = 0 := by
  simp only [sourceRatio, sourcePrimitive_at_sourceLevel hp, zero_div]

end TfcTf000.NewtonPrimitive
end S03
