import Conjectures.Tfc.Tf028.AlphaZeroCorrelationIntegral
import Conjectures.Tfc.Tf028.AlphaZeroQuotient
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

-- Adapted from the Goldbach Proofs TFC v4.32.1 reference archive.

-- Adapted from the Goldbach Proofs TFC v4.32.1 reference archive.

-- Adapted from the Goldbach Proofs TFC v4.32.1 reference archive.
-- Archive SHA-256 b1f082414b94cc6c0210d0cf51048eb5cbfed47415b2aca43a0674907a70a9e0.


/-!
# The legal volume-one centered ball and its actual correlation

F040, source Sections 1, 2 and 3.3. The radius is defined from the canonical
Euclidean Lebesgue volume, and its volume and both trial moments are proved.
Every original ground is compared against this actual real admissible trial
through the paid original quotient theorem. Correlation continuity at zero
is proved by dominated convergence for the literal ball indicator; no
approximate-identity or ball-selection hypothesis is inserted.
-/

noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal Topology

namespace TfcTf000.AlphaZero

local instance (N : ℕ) : (lebesgue N).IsAddHaarMeasure := by
  unfold lebesgue
  infer_instance

local instance (N : ℕ) : IsFiniteMeasureOnCompacts (lebesgue N) := by
  unfold lebesgue
  infer_instance

def unitVolume (N : ℕ) : ℝ := (lebesgue N).real (Metric.ball (0 : Space N) 1)

def unitRadius (N : ℕ) : ℝ := (1 / unitVolume N) ^ ((N : ℝ)⁻¹)

def volumeOneBall (N : ℕ) : Set (Space N) := Metric.ball 0 (unitRadius N)

def ballTrial (N : ℕ) : Profile N := TfcTf000.ballIndicator N (unitRadius N)

theorem unitVolume_pos (N : ℕ) : 0 < unitVolume N :=
  ENNReal.toReal_pos (Metric.measure_ball_pos (lebesgue N) 0 zero_lt_one).ne'
    measure_ball_lt_top.ne

theorem unitRadius_pos (N : ℕ) : 0 < unitRadius N :=
  Real.rpow_pos_of_pos (div_pos zero_lt_one (unitVolume_pos N)) _

theorem unitRadius_root {N : ℕ} (hN : 1 ≤ N) : unitRadius N ^ N = 1 / unitVolume N := by
  have hn : (0 : ℝ) < N := by exact_mod_cast Nat.lt_of_lt_of_le Nat.zero_lt_one hN
  rw [← Real.rpow_natCast]
  exact Real.rpow_inv_rpow (div_pos zero_lt_one (unitVolume_pos N)).le hn.ne'

theorem volumeOneBall_real {N : ℕ} (hN : 1 ≤ N) : (lebesgue N).real (volumeOneBall N) = 1 := by
  have h := Measure.addHaar_ball_of_pos (lebesgue N) (0 : Space N) (unitRadius_pos N)
  have hreal : (lebesgue N).real (volumeOneBall N) = unitRadius N ^ N * unitVolume N := by
    simpa only [measureReal_def, finrank_euclideanSpace_fin, ENNReal.toReal_mul,
      ENNReal.toReal_ofReal (pow_nonneg (unitRadius_pos N).le _),
      volumeOneBall, unitVolume] using congrArg ENNReal.toReal h
  rw [hreal, unitRadius_root hN]
  field_simp [(unitVolume_pos N).ne']

theorem ballTrial_bounds (N : ℕ) (x : Space N) : 0 ≤ ballTrial N x ∧ ballTrial N x ≤ 1 := by
  by_cases hx : x ∈ volumeOneBall N
  · simp only [ballTrial, TfcTf000.ballIndicator, volumeOneBall] at hx ⊢
    simp only [indicator_of_mem hx, zero_le_one, le_refl, and_self]
  · simp only [ballTrial, TfcTf000.ballIndicator, volumeOneBall] at hx ⊢
    simp only [indicator_of_notMem hx, le_refl, zero_le_one, and_self]

theorem ballTrial_measurable (N : ℕ) : Measurable (ballTrial N) :=
  measurable_const.indicator measurableSet_ball

theorem ballTrial_memLp (N : ℕ) (r : ℝ≥0∞) : MemLp (ballTrial N) r (lebesgue N) :=
  TfcTf000.ballIndicator_memLp N r (unitRadius N)

theorem ballTrial_integrable (N : ℕ) : Integrable (ballTrial N) (lebesgue N) :=
  memLp_one_iff_integrable.mp (ballTrial_memLp N 1)

theorem ballTrial_absPow {N : ℕ} {r : ℝ} (hr : 0 < r) : absPow r (ballTrial N) = ballTrial N := by
  funext x
  by_cases hx : x ∈ volumeOneBall N
  · have hxb : x ∈ Metric.ball (0 : Space N) (unitRadius N) := hx
    simp only [ballTrial, TfcTf000.ballIndicator, indicator_of_mem hxb, absPow, abs_one, Real.one_rpow]
  · have hxb : x ∉ Metric.ball (0 : Space N) (unitRadius N) := hx
    simp only [ballTrial, TfcTf000.ballIndicator, indicator_of_notMem hxb, absPow, abs_zero, Real.zero_rpow hr.ne']

theorem ballTrial_localLq {N : ℕ} (hN : 1 ≤ N) {r : ℝ} (hr : 0 < r) :
    localLq r (ballTrial N) = 1 := by
  unfold localLq
  rw [ballTrial_absPow hr]
  change (∫ x, (volumeOneBall N).indicator (fun _ => (1 : ℝ)) x ∂lebesgue N) = 1
  rw [integral_indicator_const (1 : ℝ)
    (show MeasurableSet (volumeOneBall N) from measurableSet_ball),
    smul_eq_mul, mul_one, volumeOneBall_real hN]

theorem ballTrial_massL2 {N : ℕ} (hN : 1 ≤ N) : massL2 (ballTrial N) = 1 := by
  simpa only [localLq, absPow, Real.rpow_two, massL2] using
    ballTrial_localLq hN (by norm_num : (0 : ℝ) < 2)

theorem ballTrial_admissible (params : Parameters) : AdmissibleFunction params (ballTrial params.N) :=
  ⟨ballTrial_memLp _ _, ballTrial_memLp _ _⟩

theorem ballTrial_nonzero {N : ℕ} (hN : 1 ≤ N) : NonzeroAE (ballTrial N) := by
  intro hz
  have h := massL2_congr_ae hz
  rw [ballTrial_massL2 hN] at h
  have hzero : massL2 (0 : Profile N) = 0 := by simp [massL2]
  exact one_ne_zero (h.trans hzero)

/-- The source's lower trial comparison is a genuine consequence of every
original full-real own-P ground, not a supplied normalized maximum. -/
theorem ground_normalized_ball_comparison {params : Parameters} {u : Profile params.N}
    (hu : IsGroundState params u) :
    interaction params (ballTrial params.N) ≤ interaction params (normalizedProfile params u) :=
  ground_normalized_interaction_ge hu (ballTrial_admissible params)
    (ballTrial_massL2 hu.isAdmissible.1) (ballTrial_localLq hu.isAdmissible.1 hu.isAdmissible.q_pos)

/-- Literal ball correlation tends to its unit moment by actual DCT.
No sphere-boundary convention or discontinuous a.e. limit is assumed. -/
theorem ballTrial_correlation_tendsto_zero {N : ℕ} (hN : 1 ≤ N) :
    Tendsto (correlation (ballTrial N)) (𝓝 (0 : Space N)) (𝓝 (1 : ℝ)) := by
  have hmeas : ∀ z : Space N, AEStronglyMeasurable
      (fun x => ballTrial N x * ballTrial N (x - z)) (lebesgue N) := fun z =>
    ((ballTrial_measurable N).mul
      ((ballTrial_measurable N).comp (measurable_id.sub measurable_const))).aestronglyMeasurable
  have hdom : ∀ z : Space N, ∀ x : Space N,
      ‖ballTrial N x * ballTrial N (x - z)‖ ≤ ballTrial N x := by
    intro z x
    have hx := ballTrial_bounds N x
    have hxz := ballTrial_bounds N (x - z)
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hx.1 hxz.1)]
    simpa only [mul_one] using mul_le_mul_of_nonneg_left hxz.2 hx.1
  have hlim : ∀ᵐ x ∂lebesgue N, Tendsto
      (fun z : Space N => ballTrial N x * ballTrial N (x - z))
      (𝓝 0) (𝓝 (ballTrial N x * ballTrial N x)) := by
    apply Eventually.of_forall
    intro x
    by_cases hx : x ∈ volumeOneBall N
    · have hcont : Continuous (fun z : Space N => x - z) := continuous_const.sub continuous_id
      have hx0 : x - (0 : Space N) ∈ volumeOneBall N := by simpa only [sub_zero] using hx
      have hevent : ∀ᶠ z : Space N in 𝓝 0, x - z ∈ volumeOneBall N :=
        hcont.continuousAt.tendsto.eventually (Metric.isOpen_ball.mem_nhds hx0)
      apply tendsto_const_nhds.congr'
      filter_upwards [hevent] with z hz
      simp only [ballTrial, TfcTf000.ballIndicator, volumeOneBall] at hx hz ⊢
      simp only [indicator_of_mem hx, indicator_of_mem hz]
    · simp only [ballTrial, TfcTf000.ballIndicator, volumeOneBall] at hx ⊢
      simp only [indicator_of_notMem hx, zero_mul]
      exact tendsto_const_nhds
  have h := tendsto_integral_filter_of_dominated_convergence (ballTrial N)
    (Eventually.of_forall hmeas) (Eventually.of_forall fun z => Eventually.of_forall (hdom z))
    (ballTrial_integrable N) hlim
  have htarget : (∫ x, ballTrial N x * ballTrial N x ∂lebesgue N) = 1 := by
    have hzero := correlation_zero (ballTrial N)
    simpa only [correlation, sub_zero, ballTrial_massL2 hN] using hzero
  have h' : Tendsto (fun z : Space N => ∫ x, ballTrial N x * ballTrial N (x - z) ∂lebesgue N)
      (𝓝 0) (𝓝 (1 : ℝ)) := by simpa only [htarget] using h
  exact h'.congr' (Eventually.of_forall fun z => rfl)

/-- Genuine compact correlation support from the actual two ball factors. -/
theorem ballTrial_correlation_eq_zero_of_norm_ge {N : ℕ} {z : Space N}
    (hz : 2 * unitRadius N ≤ ‖z‖) : correlation (ballTrial N) z = 0 := by
  apply integral_eq_zero_of_ae
  apply Eventually.of_forall
  intro x
  change ballTrial N x * ballTrial N (x - z) = 0
  by_cases hx : x ∈ volumeOneBall N
  · have hxz : x - z ∉ volumeOneBall N := by
      intro hxz
      have hxn : ‖x‖ < unitRadius N := by simpa only [volumeOneBall, Metric.mem_ball, dist_zero_right] using hx
      have hxzn : ‖x - z‖ < unitRadius N := by
        simpa only [volumeOneBall, Metric.mem_ball, dist_zero_right] using hxz
      have hsum : ‖z‖ ≤ ‖x‖ + ‖x - z‖ := by simpa only [sub_sub_cancel] using norm_sub_le x (x - z)
      linarith
    simp only [ballTrial, TfcTf000.ballIndicator, volumeOneBall] at hxz ⊢
    simp only [indicator_of_notMem hxz, mul_zero]
  · simp only [ballTrial, TfcTf000.ballIndicator, volumeOneBall] at hx ⊢
    simp only [indicator_of_notMem hx, zero_mul]

end TfcTf000.AlphaZero
