import Conjectures.Tfc.Tf039.AlphaZeroInteriorTrial
import Mathlib.Tactic.Ring

-- Adapted from the Goldbach Proofs TFC v4.32.1 reference archive.

-- Adapted from the Goldbach Proofs TFC v4.32.1 reference archive.
-- Archive SHA-256 b1f082414b94cc6c0210d0cf51048eb5cbfed47415b2aca43a0674907a70a9e0.


/-!
# The concrete interior trial is legal in the original L2 intersection Lq domain

F040, original Section 6. The density perturbation has its actual positive
range on a proved scalar neighborhood. Its literal 1/p root is measurable,
bounded on the same finite ball and zero outside. Direct domination pays
all Lr memberships, without using a Banach Lm argument when 2/p<1. The
original p-th density, L2 moment, critical L2p moment and Gamma interaction
are identified with their actual density quantities. Neither admissibility
nor the density/root relation is supplied as a target premise.
-/

noncomputable section
open MeasureTheory Set Filter
open scoped Topology ENNReal

namespace TfcTf000.AlphaZero

def trialRoot (N : ℕ) (p t : ℝ) : Profile N :=
  absPow p⁻¹ (perturbedBall N t)

/-- The actual positive range is proved only on the ball; the density is
identically zero on its exterior. This distinction is needed for m<1. -/
theorem perturbedBall_positive_range {N : ℕ} (hN : 1 ≤ N) {t : ℝ}
    (ht : |t| * interiorPerturbationBound N ≤ 1 / 2)
    {x : Space N} (hx : x ∈ volumeOneBall N) :
    1 / 2 ≤ perturbedBall N t x ∧ perturbedBall N t x ≤ 3 / 2 := by
  have hproduct : |t * interiorPerturbation N x| ≤ 1 / 2 := by
    rw [abs_mul]
    exact (mul_le_mul_of_nonneg_left (interiorPerturbation_abs_le hN x) (abs_nonneg t)).trans ht
  have hb : ballTrial N x = 1 := by
    simpa only [ballTrial, TfcTf000.ballIndicator, volumeOneBall] using
      (indicator_of_mem hx (fun _ : Space N => (1 : ℝ)))
  simp only [perturbedBall, Pi.add_apply, P2Mass.amplitude, hb]
  constructor <;> linarith [(abs_le.mp hproduct).1, (abs_le.mp hproduct).2]

theorem perturbedBall_integral_one {N : ℕ} (hN : 1 ≤ N) (t : ℝ) :
    (∫ x, perturbedBall N t x ∂lebesgue N) = 1 := by
  change (∫ x, ballTrial N x + t * interiorPerturbation N x ∂lebesgue N) = 1
  rw [integral_add (ballTrial_integrable N) ((interiorPerturbation_integrable N).const_mul t),
    integral_const_mul, interiorPerturbation_integral_zero hN, mul_zero, add_zero]
  have h := scaledBall_integral hN (by norm_num : (0 : ℝ) < 1)
  simpa only [scaledBall, one_mul, ballTrial, one_pow] using h

theorem trialRoot_measurable (N : ℕ) (p t : ℝ) : Measurable (trialRoot N p t) :=
  ((measurable_abs.comp (perturbedBall_measurable N t)).pow_const p⁻¹)

/-- The explicit original root is controlled by a constant times the actual
finite-volume ball indicator. This pays Lr membership also for r<1. -/
theorem trialRoot_memLp {N : ℕ} (hN : 1 ≤ N) {p t : ℝ} (hp : 0 < p)
    (ht : |t| * interiorPerturbationBound N ≤ 1 / 2) (r : ℝ≥0∞) :
    MemLp (trialRoot N p t) r (lebesgue N) := by
  let D : ℝ := (2 : ℝ) ^ p⁻¹
  have hD : 0 ≤ D := Real.rpow_nonneg (by norm_num) _
  apply ((ballTrial_memLp N r).const_mul D).mono'
    (trialRoot_measurable N p t).aestronglyMeasurable
  apply Eventually.of_forall
  intro x
  by_cases hx : x ∈ volumeOneBall N
  · have hb : ballTrial N x = 1 := by
      simpa only [ballTrial, TfcTf000.ballIndicator, volumeOneBall] using
        (indicator_of_mem hx (fun _ : Space N => (1 : ℝ)))
    have hr := perturbedBall_bounds hN ht x
    have habs : |perturbedBall N t x| ≤ 2 := by rw [abs_of_nonneg hr.1]; linarith
    have hpow := Real.rpow_le_rpow (abs_nonneg (perturbedBall N t x)) habs (inv_pos.mpr hp).le
    simpa only [P2Mass.amplitude, trialRoot, absPow, Real.norm_eq_abs,
      abs_of_nonneg (Real.rpow_nonneg (abs_nonneg (perturbedBall N t x)) _), hb, mul_one, D] using hpow
  · have hn : unitRadius N ≤ ‖x‖ := by
      simpa only [volumeOneBall, Metric.mem_ball, dist_zero_right, not_lt] using hx
    have hz := perturbedBall_zero_outside t hn
    have hb : ballTrial N x = 0 := by
      simpa only [ballTrial, TfcTf000.ballIndicator, volumeOneBall] using
        (indicator_of_notMem hx (fun _ : Space N => (1 : ℝ)))
    simp only [trialRoot, absPow, hz, abs_zero, Real.zero_rpow (inv_pos.mpr hp).ne',
      norm_zero, P2Mass.amplitude, hb, mul_zero, le_refl]

theorem trialRoot_admissible {params : Parameters} (hN : 1 ≤ params.N)
    (hp : 0 < params.p) {t : ℝ}
    (ht : |t| * interiorPerturbationBound params.N ≤ 1 / 2) :
    AdmissibleFunction params (trialRoot params.N params.p t) :=
  ⟨trialRoot_memLp hN hp ht 2, trialRoot_memLp hN hp ht (ENNReal.ofReal params.q)⟩

theorem trialRoot_nonnegative (N : ℕ) (p t : ℝ) (x : Space N) :
    0 ≤ trialRoot N p t x := Real.rpow_nonneg (abs_nonneg _) _

/-- The original p-th density is exactly the concrete positive perturbation. -/
theorem trialRoot_density {N : ℕ} (hN : 1 ≤ N) {p t : ℝ} (hp : 0 < p)
    (ht : |t| * interiorPerturbationBound N ≤ 1 / 2) :
    absPow (N := N) p (trialRoot N p t) = perturbedBall N t := by
  funext x
  have hnn := (perturbedBall_bounds hN ht x).1
  dsimp only [trialRoot, absPow]
  rw [abs_of_nonneg (Real.rpow_nonneg (abs_nonneg (perturbedBall N t x)) _),
    ← Real.rpow_mul (abs_nonneg (perturbedBall N t x)),
    inv_mul_cancel₀ hp.ne', Real.rpow_one, abs_of_nonneg hnn]

theorem trialRoot_nonzero {N : ℕ} (hN : 1 ≤ N) {p t : ℝ} (hp : 0 < p)
    (ht : |t| * interiorPerturbationBound N ≤ 1 / 2) :
    NonzeroAE (trialRoot N p t) := by
  intro hz
  have hrho : perturbedBall N t =ᵐ[lebesgue N] (0 : Profile N) := by
    filter_upwards [hz] with x hx
    have hd := congrFun (trialRoot_density hN hp ht) x
    change |trialRoot N p t x| ^ p = perturbedBall N t x at hd
    have hx0 : trialRoot N p t x = 0 := hx
    rw [hx0, abs_zero, Real.zero_rpow hp.ne'] at hd
    exact hd.symm
  have hzero : (∫ x, perturbedBall N t x ∂lebesgue N) = 0 := integral_eq_zero_of_ae hrho
  rw [perturbedBall_integral_one hN t] at hzero
  norm_num at hzero

theorem trialRoot_massL2 {N : ℕ} (p t : ℝ) :
    massL2 (trialRoot N p t) = localLq (2 / p) (perturbedBall N t) := by
  unfold massL2 localLq trialRoot absPow
  apply integral_congr_ae
  exact Eventually.of_forall fun x => by
    change abs (abs (perturbedBall N t x) ^ p⁻¹) ^ 2 = abs (perturbedBall N t x) ^ (2 / p)
    rw [abs_of_nonneg (Real.rpow_nonneg (abs_nonneg (perturbedBall N t x)) _),
      ← Real.rpow_two, ← Real.rpow_mul (abs_nonneg (perturbedBall N t x))]
    congr 1
    ring

theorem trialRoot_critical_localLq {N : ℕ} {p t : ℝ} (hp : 0 < p) :
    localLq (2 * p) (trialRoot N p t) = massL2 (perturbedBall N t) := by
  unfold localLq massL2 trialRoot absPow
  apply integral_congr_ae
  exact Eventually.of_forall fun x => by
    change abs (abs (perturbedBall N t x) ^ p⁻¹) ^ (2 * p) = abs (perturbedBall N t x) ^ 2
    rw [abs_of_nonneg (Real.rpow_nonneg (abs_nonneg (perturbedBall N t x)) _),
      ← Real.rpow_mul (abs_nonneg (perturbedBall N t x))]
    have hexp : p⁻¹ * (2 * p) = (2 : ℝ) := by field_simp [hp.ne']
    rw [hexp, Real.rpow_two]

/-- The literal original Gamma interaction, after paid root admissibility,
is the actual signed-density pair quantity used by the fixed trial expansion. -/
theorem trialRoot_interaction {params : Parameters} (hparams : params.IsAdmissible)
    {t : ℝ} (ht : |t| * interiorPerturbationBound params.N ≤ 1 / 2) :
    interaction params (trialRoot params.N params.p t) =
      pairEnergy (rieszKernel params.N params.alpha)
        (perturbedBall params.N t) (perturbedBall params.N t) := by
  have hv := trialRoot_admissible hparams.1 hparams.p_pos ht
  have h := interaction_eq_pairEnergy hparams hv
  rw [trialRoot_density hparams.1 hparams.p_pos ht] at h
  exact h

/-- The concrete trial is transported by the already proved ORIGINAL
two-moment normalization and all-real own-P comparison. No constraint,
restoration or admissibility of this profile is supplied as a premise. -/
theorem trialRoot_normalized_comparison {params : Parameters} {u : Profile params.N}
    (hu : IsGroundState params u) {t : ℝ}
    (ht : |t| * interiorPerturbationBound params.N ≤ 1 / 2) :
    let v := normalizedProfile params (trialRoot params.N params.p t)
    AdmissibleFunction params v ∧ NonzeroAE v ∧ massL2 v = 1 ∧
      localLq params.q v = 1 ∧
      interaction params v ≤ interaction params (normalizedProfile params u) := by
  have hp := hu.isAdmissible
  have hv := trialRoot_admissible hp.1 hp.p_pos ht
  have hn := trialRoot_nonzero hp.1 hp.p_pos ht
  have hA := normalizedProfile_massL2 hp hv hn
  have hB := normalizedProfile_localLq hp hv hn
  have hnorm := normalizedProfile_admissible hp hv hn
  exact ⟨hnorm, normalizedProfile_nonzero hp hv hn, hA, hB,
    ground_normalized_interaction_ge hu hnorm hA hB⟩

end TfcTf000.AlphaZero
