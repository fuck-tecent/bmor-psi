import Conjectures.Tfc.Tf010.AlphaZeroFixedTrialFirstOrder
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

-- Adapted from the Goldbach Proofs TFC v4.32.1 reference archive.

-- Adapted from the Goldbach Proofs TFC v4.32.1 reference archive.

section

-- Adapted from the Goldbach Proofs TFC v4.32.1 reference archive.
-- Archive SHA-256 b1f082414b94cc6c0210d0cf51048eb5cbfed47415b2aca43a0674907a70a9e0.


/-!
# Concrete separated interior indicator perturbation

F040, original Section 6, with the explicitly recorded and approved
smooth-bump-to-indicator adaptation. Two unit-mass radial pieces are a ball
of relative radius 1/4 and the annulus from 1/2 to 3/4 of the same original
volume-one radius. Their actual difference has zero integral, finite L1/L2
moments and a proved linear translation error. Every fixed perturbed ball
therefore pays the actual Gamma first-order expansion inputs. Positivity
is paid on the explicit small scalar interval. The finite-part pairing,
scalar moment variation and exact restoration remain separate consumers.
-/

noncomputable section
open MeasureTheory Set Filter
open scoped Topology ENNReal

namespace TfcTf000.AlphaZero

def scaledBall (N : ℕ) (k : ℝ) : Profile N :=
  TfcTf000.ballIndicator N (k * unitRadius N)

theorem scaledBall_bounds (N : ℕ) (k : ℝ) (x : Space N) :
    0 ≤ scaledBall N k x ∧ scaledBall N k x ≤ 1 := by
  by_cases hx : x ∈ Metric.ball (0 : Space N) (k * unitRadius N)
  · simp only [scaledBall, TfcTf000.ballIndicator, indicator_of_mem hx, zero_le_one, le_refl, and_self]
  · simp only [scaledBall, TfcTf000.ballIndicator, indicator_of_notMem hx, le_refl, zero_le_one, and_self]

theorem scaledBall_measurable (N : ℕ) (k : ℝ) : Measurable (scaledBall N k) :=
  measurable_const.indicator measurableSet_ball

theorem scaledBall_memLp (N : ℕ) (k : ℝ) (r : ℝ≥0∞) : MemLp (scaledBall N k) r (lebesgue N) :=
  TfcTf000.ballIndicator_memLp N r _

theorem scaledBall_integrable (N : ℕ) (k : ℝ) : Integrable (scaledBall N k) (lebesgue N) :=
  memLp_one_iff_integrable.mp (scaledBall_memLp N k 1)

theorem scaledBall_eq_dilate {N : ℕ} {k : ℝ} (hk : 0 < k) :
    scaledBall N k = dilate k (ballTrial N) := by
  funext x
  have hnorm : ‖k⁻¹ • x‖ < unitRadius N ↔ ‖x‖ < k * unitRadius N := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hk)]
    have hdiv : k⁻¹ * ‖x‖ = ‖x‖ / k := by ring
    rw [hdiv, div_lt_iff₀ hk]
    simp only [mul_comm]
  have hmem : x ∈ Metric.ball (0 : Space N) (k * unitRadius N) ↔
      k⁻¹ • x ∈ Metric.ball (0 : Space N) (unitRadius N) := by
    simpa only [Metric.mem_ball, dist_zero_right] using hnorm.symm
  by_cases hx : x ∈ Metric.ball (0 : Space N) (k * unitRadius N)
  · simp only [scaledBall, dilate, ballTrial, TfcTf000.ballIndicator, indicator_of_mem hx,
      indicator_of_mem (hmem.mp hx)]
  · have hxt : k⁻¹ • x ∉ Metric.ball (0 : Space N) (unitRadius N) :=
      fun h => hx (hmem.mpr h)
    simp only [scaledBall, dilate, ballTrial, TfcTf000.ballIndicator,
      indicator_of_notMem hx, indicator_of_notMem hxt]

theorem scaledBall_massL2 {N : ℕ} (hN : 1 ≤ N) {k : ℝ} (hk : 0 < k) :
    massL2 (scaledBall N k) = k ^ N := by
  rw [scaledBall_eq_dilate hk, massL2_dilate _ hk, ballTrial_massL2 hN, mul_one]

theorem scaledBall_integral {N : ℕ} (hN : 1 ≤ N) {k : ℝ} (hk : 0 < k) :
    (∫ x, scaledBall N k x ∂lebesgue N) = k ^ N := by
  calc
    _ = massL2 (scaledBall N k) := by
      apply integral_congr_ae
      exact Eventually.of_forall fun x => by
        by_cases hx : x ∈ Metric.ball (0 : Space N) (k * unitRadius N)
        · simp only [scaledBall, TfcTf000.ballIndicator, indicator_of_mem hx, abs_one, one_pow]
        · simp only [scaledBall, TfcTf000.ballIndicator, indicator_of_notMem hx, abs_zero, zero_pow (by decide : (2 : ℕ) ≠ 0)]
    _ = _ := scaledBall_massL2 hN hk

theorem scaledBall_zero_of_radius_le {N : ℕ} (k : ℝ) {x : Space N}
    (hx : k * unitRadius N ≤ ‖x‖) : scaledBall N k x = 0 := by
  have hn : x ∉ Metric.ball (0 : Space N) (k * unitRadius N) := by
    simpa only [Metric.mem_ball, dist_zero_right, not_lt] using hx
  simpa only [scaledBall, TfcTf000.ballIndicator] using
    (indicator_of_notMem hn (fun _ : Space N => (1 : ℝ)))

private theorem massL2_add_le {N : ℕ} {f g : Profile N}
    (hf : MemLp f 2 (lebesgue N)) (hg : MemLp g 2 (lebesgue N)) :
    massL2 (f + g) ≤ 2 * massL2 f + 2 * massL2 g := by
  have hIf : Integrable (fun x => |f x| ^ 2) (lebesgue N) := by
    simpa only [Real.norm_eq_abs] using hf.integrable_norm_pow (p := 2) (by decide : (2 : ℕ) ≠ 0)
  have hIg : Integrable (fun x => |g x| ^ 2) (lebesgue N) := by
    simpa only [Real.norm_eq_abs] using hg.integrable_norm_pow (p := 2) (by decide : (2 : ℕ) ≠ 0)
  have hIs : Integrable (fun x => |(f + g) x| ^ 2) (lebesgue N) := by
    simpa only [Real.norm_eq_abs] using (hf.add hg).integrable_norm_pow (p := 2) (by decide : (2 : ℕ) ≠ 0)
  have hmajor : Integrable (fun x => 2 * |f x| ^ 2 + 2 * |g x| ^ 2) (lebesgue N) :=
    ((hIf.const_mul 2).add (hIg.const_mul 2)).congr (Eventually.of_forall fun x => rfl)
  have hle := integral_mono_ae hIs hmajor (Eventually.of_forall fun x => by
    simp only [Pi.add_apply, sq_abs]
    nlinarith [sq_nonneg (f x - g x)])
  rw [integral_add (hIf.const_mul 2) (hIg.const_mul 2), integral_const_mul, integral_const_mul] at hle
  exact hle

theorem translationError_amplitude {N : ℕ} (c : ℝ) (f : Profile N) (z : Space N) :
    translationError (P2Mass.amplitude c f) z = c ^ 2 * translationError f z := by
  have heq : P2Mass.amplitude c f - translate z (P2Mass.amplitude c f) =
      P2Mass.amplitude c (f - translate z f) := by
    funext x
    simp only [P2Mass.amplitude, translate, Pi.sub_apply]
    ring
  change massL2 (P2Mass.amplitude c f - translate z (P2Mass.amplitude c f)) = _
  rw [heq, P2Mass.massL2_amplitude]
  rfl

theorem translationError_dilate {N : ℕ} {t : ℝ} (ht : 0 < t) (f : Profile N) (z : Space N) :
    translationError (dilate t f) z = t ^ N * translationError f (t⁻¹ • z) := by
  have heq : dilate t f - translate z (dilate t f) =
      dilate t (f - translate (t⁻¹ • z) f) := by
    funext x
    simp only [dilate, translate, Pi.sub_apply, smul_sub]
  change massL2 (dilate t f - translate z (dilate t f)) = _
  rw [heq, massL2_dilate _ ht]
  rfl

theorem translationError_add_le {N : ℕ} {f g : Profile N}
    (hf : MemLp f 2 (lebesgue N)) (hg : MemLp g 2 (lebesgue N)) (z : Space N) :
    translationError (f + g) z ≤ 2 * translationError f z + 2 * translationError g z := by
  have heq : (f + g) - translate z (f + g) =
      (f - translate z f) + (g - translate z g) := by
    funext x
    simp only [translate, Pi.add_apply, Pi.sub_apply]
    ring
  change massL2 ((f + g) - translate z (f + g)) ≤ _
  rw [heq]
  exact massL2_add_le (hf.sub (memLp_translate hf z)) (hg.sub (memLp_translate hg z))

theorem translationError_sub_le {N : ℕ} {f g : Profile N}
    (hf : MemLp f 2 (lebesgue N)) (hg : MemLp g 2 (lebesgue N)) (z : Space N) :
    translationError (f - g) z ≤ 2 * translationError f z + 2 * translationError g z := by
  have heq : f - g = f + P2Mass.amplitude (-1) g := by
    funext x
    simp only [Pi.sub_apply, Pi.add_apply, P2Mass.amplitude]
    ring
  rw [heq]
  have h := translationError_add_le hf (hg.const_mul (-1 : ℝ)) z
  change translationError (f + P2Mass.amplitude (-1) g) z ≤
    2 * translationError f z + 2 * translationError (P2Mass.amplitude (-1) g) z at h
  rw [translationError_amplitude] at h
  norm_num at h
  exact h

def scaledBallLinearConstant (N : ℕ) (k : ℝ) : ℝ :=
  k ^ N * ballLayerConstant N * k⁻¹

theorem scaledBall_translationError_linear {N : ℕ} (hN : 1 ≤ N) {k : ℝ}
    (hk : 0 < k) (z : Space N) :
    translationError (scaledBall N k) z ≤ scaledBallLinearConstant N k * ‖z‖ := by
  rw [scaledBall_eq_dilate hk, translationError_dilate hk]
  have h := mul_le_mul_of_nonneg_left (ballTrial_translationError_linear hN (k⁻¹ • z))
    (pow_pos hk N).le
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hk)] at h
  simpa only [scaledBallLinearConstant, mul_assoc] using h

def innerTrialMass (N : ℕ) : ℝ := (1 / 4 : ℝ) ^ N
def outerTrialMass (N : ℕ) : ℝ := (3 / 4 : ℝ) ^ N - (1 / 2 : ℝ) ^ N

theorem innerTrialMass_pos (N : ℕ) : 0 < innerTrialMass N := pow_pos (by norm_num) N

theorem outerTrialMass_pos {N : ℕ} (hN : 1 ≤ N) : 0 < outerTrialMass N :=
  sub_pos.mpr (pow_lt_pow_left₀ (by norm_num : (1 / 2 : ℝ) < 3 / 4)
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by omega : N ≠ 0))

def interiorPerturbation (N : ℕ) : Profile N :=
  P2Mass.amplitude (1 / innerTrialMass N) (scaledBall N (1 / 4)) -
    P2Mass.amplitude (1 / outerTrialMass N) (scaledBall N (3 / 4) - scaledBall N (1 / 2))

def interiorPerturbationBound (N : ℕ) : ℝ := 1 / innerTrialMass N + 2 / outerTrialMass N

def interiorPerturbationLinearConstant (N : ℕ) : ℝ :=
  2 * (1 / innerTrialMass N) ^ 2 * scaledBallLinearConstant N (1 / 4) +
    2 * (1 / outerTrialMass N) ^ 2 *
      (2 * scaledBallLinearConstant N (3 / 4) + 2 * scaledBallLinearConstant N (1 / 2))

theorem interiorPerturbation_measurable (N : ℕ) : Measurable (interiorPerturbation N) :=
  (measurable_const.mul (scaledBall_measurable N (1 / 4))).sub
    (measurable_const.mul ((scaledBall_measurable N (3 / 4)).sub (scaledBall_measurable N (1 / 2))))

theorem interiorPerturbation_memLp (N : ℕ) (r : ℝ≥0∞) :
    MemLp (interiorPerturbation N) r (lebesgue N) :=
  ((scaledBall_memLp N (1 / 4) r).const_mul (1 / innerTrialMass N)).sub
    (((scaledBall_memLp N (3 / 4) r).sub (scaledBall_memLp N (1 / 2) r)).const_mul
      (1 / outerTrialMass N))

theorem interiorPerturbation_integrable (N : ℕ) : Integrable (interiorPerturbation N) (lebesgue N) :=
  memLp_one_iff_integrable.mp (interiorPerturbation_memLp N 1)

/-- Actual unit-mass interior pieces, not supplied moment constraints. -/
theorem interiorPerturbation_integral_zero {N : ℕ} (hN : 1 ≤ N) :
    (∫ x, interiorPerturbation N x ∂lebesgue N) = 0 := by
  unfold interiorPerturbation P2Mass.amplitude
  simp only [Pi.sub_apply]
  have hi : Integrable (fun x : Space N => 1 / innerTrialMass N * scaledBall N (1 / 4) x)
      (lebesgue N) := (scaledBall_integrable N (1 / 4)).const_mul _
  have ho : Integrable (fun x : Space N => 1 / outerTrialMass N *
      (scaledBall N (3 / 4) x - scaledBall N (1 / 2) x)) (lebesgue N) :=
    ((scaledBall_integrable N (3 / 4)).sub (scaledBall_integrable N (1 / 2))).const_mul _
  rw [integral_sub hi ho,
    integral_const_mul, integral_const_mul,
    integral_sub (scaledBall_integrable N (3 / 4)) (scaledBall_integrable N (1 / 2)),
    scaledBall_integral hN (by norm_num : (0 : ℝ) < 1 / 4),
    scaledBall_integral hN (by norm_num : (0 : ℝ) < 3 / 4),
    scaledBall_integral hN (by norm_num : (0 : ℝ) < 1 / 2)]
  change 1 / innerTrialMass N * innerTrialMass N - 1 / outerTrialMass N * outerTrialMass N = 0
  field_simp [(innerTrialMass_pos N).ne', (outerTrialMass_pos hN).ne']
  <;> ring

theorem interiorPerturbation_support {N : ℕ} {x : Space N}
    (hx : (3 / 4 : ℝ) * unitRadius N ≤ ‖x‖) : interiorPerturbation N x = 0 := by
  have hR := unitRadius_pos N
  have h1 : (1 / 4 : ℝ) * unitRadius N ≤ ‖x‖ := by linarith
  have h2 : (1 / 2 : ℝ) * unitRadius N ≤ ‖x‖ := by linarith
  simp only [interiorPerturbation, Pi.sub_apply, P2Mass.amplitude,
    scaledBall_zero_of_radius_le (1 / 4) h1, scaledBall_zero_of_radius_le (1 / 2) h2,
    scaledBall_zero_of_radius_le (3 / 4) hx, sub_zero, mul_zero]

theorem interiorPerturbationBound_pos {N : ℕ} (hN : 1 ≤ N) :
    0 < interiorPerturbationBound N := by
  exact add_pos (div_pos zero_lt_one (innerTrialMass_pos N)) (div_pos (by norm_num) (outerTrialMass_pos hN))

theorem interiorPerturbation_abs_le {N : ℕ} (hN : 1 ≤ N) (x : Space N) :
    |interiorPerturbation N x| ≤ interiorPerturbationBound N := by
  have h1 := scaledBall_bounds N (1 / 4) x
  have h2 := scaledBall_bounds N (1 / 2) x
  have h3 := scaledBall_bounds N (3 / 4) x
  have ha : 0 < 1 / innerTrialMass N := div_pos zero_lt_one (innerTrialMass_pos N)
  have hb : 0 < 1 / outerTrialMass N := div_pos zero_lt_one (outerTrialMass_pos hN)
  have hd : |scaledBall N (3 / 4) x - scaledBall N (1 / 2) x| ≤ 2 := by
    have h : |scaledBall N (3 / 4) x - scaledBall N (1 / 2) x| ≤
        |scaledBall N (3 / 4) x| + |scaledBall N (1 / 2) x| := by
      simpa only [Real.norm_eq_abs] using
        norm_sub_le (scaledBall N (3 / 4) x) (scaledBall N (1 / 2) x)
    rw [abs_of_nonneg h3.1, abs_of_nonneg h2.1] at h
    linarith
  have hs : |(1 / innerTrialMass N) * scaledBall N (1 / 4) x -
      (1 / outerTrialMass N) * (scaledBall N (3 / 4) x - scaledBall N (1 / 2) x)| ≤
      |(1 / innerTrialMass N) * scaledBall N (1 / 4) x| +
      |(1 / outerTrialMass N) * (scaledBall N (3 / 4) x - scaledBall N (1 / 2) x)| := by
    simpa only [Real.norm_eq_abs] using
      norm_sub_le ((1 / innerTrialMass N) * scaledBall N (1 / 4) x)
        ((1 / outerTrialMass N) * (scaledBall N (3 / 4) x - scaledBall N (1 / 2) x))
  rw [abs_mul, abs_mul, abs_of_pos ha, abs_of_pos hb, abs_of_nonneg h1.1] at hs
  have hi := mul_le_mul_of_nonneg_left h1.2 ha.le
  have ho := mul_le_mul_of_nonneg_left hd hb.le
  change |(1 / innerTrialMass N) * scaledBall N (1 / 4) x -
    (1 / outerTrialMass N) * (scaledBall N (3 / 4) x - scaledBall N (1 / 2) x)| ≤ _
  dsimp only [interiorPerturbationBound]
  calc
    _ ≤ (1 / innerTrialMass N) * scaledBall N (1 / 4) x +
        (1 / outerTrialMass N) * |scaledBall N (3 / 4) x - scaledBall N (1 / 2) x| := hs
    _ ≤ (1 / innerTrialMass N) * 1 + (1 / outerTrialMass N) * 2 := add_le_add hi ho
    _ = _ := by ring

theorem interiorPerturbation_translationError_linear {N : ℕ} (hN : 1 ≤ N) (z : Space N) :
    translationError (interiorPerturbation N) z ≤ interiorPerturbationLinearConstant N * ‖z‖ := by
  let a := 1 / innerTrialMass N
  let b := 1 / outerTrialMass N
  have hsub := translationError_sub_le (scaledBall_memLp N (3 / 4) 2)
    (scaledBall_memLp N (1 / 2) 2) z
  have h3 := scaledBall_translationError_linear hN (by norm_num : (0 : ℝ) < 3 / 4) z
  have h2 := scaledBall_translationError_linear hN (by norm_num : (0 : ℝ) < 1 / 2) z
  have houter : translationError (scaledBall N (3 / 4) - scaledBall N (1 / 2)) z ≤
      (2 * scaledBallLinearConstant N (3 / 4) + 2 * scaledBallLinearConstant N (1 / 2)) * ‖z‖ := by
    linarith
  have hi := mul_le_mul_of_nonneg_left
    (scaledBall_translationError_linear hN (by norm_num : (0 : ℝ) < 1 / 4) z) (sq_nonneg a)
  have ho := mul_le_mul_of_nonneg_left houter (sq_nonneg b)
  have h := translationError_sub_le ((scaledBall_memLp N (1 / 4) 2).const_mul a)
    (((scaledBall_memLp N (3 / 4) 2).sub (scaledBall_memLp N (1 / 2) 2)).const_mul b) z
  change translationError
      (P2Mass.amplitude a (scaledBall N (1 / 4)) -
        P2Mass.amplitude b (scaledBall N (3 / 4) - scaledBall N (1 / 2))) z ≤
      2 * translationError (P2Mass.amplitude a (scaledBall N (1 / 4))) z +
        2 * translationError (P2Mass.amplitude b
          (scaledBall N (3 / 4) - scaledBall N (1 / 2))) z at h
  rw [translationError_amplitude, translationError_amplitude] at h
  change translationError (interiorPerturbation N) z ≤ _ at h
  dsimp only [interiorPerturbationLinearConstant]
  dsimp only [a, b] at hi ho h
  nlinarith

def perturbedBall (N : ℕ) (t : ℝ) : Profile N :=
  ballTrial N + P2Mass.amplitude t (interiorPerturbation N)

def perturbedBallLinearConstant (N : ℕ) (t : ℝ) : ℝ :=
  2 * ballLayerConstant N + 2 * t ^ 2 * interiorPerturbationLinearConstant N

theorem perturbedBall_measurable (N : ℕ) (t : ℝ) : Measurable (perturbedBall N t) :=
  (ballTrial_measurable N).add (measurable_const.mul (interiorPerturbation_measurable N))

theorem perturbedBall_memLp (N : ℕ) (t : ℝ) (r : ℝ≥0∞) :
    MemLp (perturbedBall N t) r (lebesgue N) :=
  (ballTrial_memLp N r).add ((interiorPerturbation_memLp N r).const_mul t)

theorem perturbedBall_integrable (N : ℕ) (t : ℝ) : Integrable (perturbedBall N t) (lebesgue N) :=
  memLp_one_iff_integrable.mp (perturbedBall_memLp N t 1)

theorem perturbedBall_zero_outside {N : ℕ} (t : ℝ) {x : Space N}
    (hx : unitRadius N ≤ ‖x‖) : perturbedBall N t x = 0 := by
  have hR := unitRadius_pos N
  have hh := interiorPerturbation_support (show (3 / 4 : ℝ) * unitRadius N ≤ ‖x‖ by linarith)
  have hb : ballTrial N x = 0 := by
    have hn : x ∉ Metric.ball (0 : Space N) (unitRadius N) := by
      simpa only [Metric.mem_ball, dist_zero_right, not_lt] using hx
    simpa only [ballTrial, TfcTf000.ballIndicator] using
      (indicator_of_notMem hn (fun _ : Space N => (1 : ℝ)))
  simp only [perturbedBall, Pi.add_apply, P2Mass.amplitude, hb, hh, mul_zero, add_zero]

theorem perturbedBall_translationError_linear {N : ℕ} (hN : 1 ≤ N) (t : ℝ) (z : Space N) :
    translationError (perturbedBall N t) z ≤ perturbedBallLinearConstant N t * ‖z‖ := by
  have h := translationError_add_le (ballTrial_memLp N 2)
    ((interiorPerturbation_memLp N 2).const_mul t) z
  change translationError (ballTrial N + P2Mass.amplitude t (interiorPerturbation N)) z ≤
    2 * translationError (ballTrial N) z +
      2 * translationError (P2Mass.amplitude t (interiorPerturbation N)) z at h
  rw [translationError_amplitude] at h
  have hi := mul_le_mul_of_nonneg_left (interiorPerturbation_translationError_linear hN z) (sq_nonneg t)
  have hb := ballTrial_translationError_linear hN z
  change translationError (perturbedBall N t) z ≤ _ at h
  dsimp only [perturbedBallLinearConstant]
  nlinarith

theorem perturbedBall_bounds {N : ℕ} (hN : 1 ≤ N) {t : ℝ}
    (ht : |t| * interiorPerturbationBound N ≤ 1 / 2) (x : Space N) :
    0 ≤ perturbedBall N t x ∧ perturbedBall N t x ≤ 3 / 2 := by
  have hR := unitRadius_pos N
  by_cases hx : x ∈ volumeOneBall N
  · have hproduct : |t * interiorPerturbation N x| ≤ 1 / 2 := by
      rw [abs_mul]
      exact (mul_le_mul_of_nonneg_left (interiorPerturbation_abs_le hN x) (abs_nonneg t)).trans ht
    have hb : ballTrial N x = 1 := by
      simpa only [ballTrial, TfcTf000.ballIndicator, volumeOneBall] using
        (indicator_of_mem hx (fun _ : Space N => (1 : ℝ)))
    simp only [perturbedBall, Pi.add_apply, P2Mass.amplitude, hb]
    constructor <;> linarith [(abs_le.mp hproduct).1, (abs_le.mp hproduct).2]
  · have hn : unitRadius N ≤ ‖x‖ := by
      simpa only [volumeOneBall, Metric.mem_ball, dist_zero_right, not_lt] using hx
    have hh := interiorPerturbation_support (show (3 / 4 : ℝ) * unitRadius N ≤ ‖x‖ by linarith)
    have hb : ballTrial N x = 0 := by
      simpa only [ballTrial, TfcTf000.ballIndicator, volumeOneBall] using
        (indicator_of_notMem hx (fun _ : Space N => (1 : ℝ)))
    simp only [perturbedBall, Pi.add_apply, P2Mass.amplitude, hb, hh, mul_zero, add_zero, le_refl]
    norm_num

/-- Every concrete fixed perturbation, even signed, pays the actual full-real
Gamma expansion. The original legal trial later chooses one positive small t. -/
theorem perturbedBall_pairEnergy_first_order_tendsto {N : ℕ} (hN : 1 ≤ N) (t : ℝ) :
    Tendsto (fun alpha : ℝ =>
      (pairEnergy (rieszKernel N alpha) (perturbedBall N t) (perturbedBall N t) -
        massL2 (perturbedBall N t)) / alpha)
      (𝓝[>] (0 : ℝ)) (𝓝 (criticalForm (perturbedBall N t))) :=
  fixedTrial_pairEnergy_first_order_tendsto hN (perturbedBall_measurable N t)
    (perturbedBall_memLp N t 2) (perturbedBall_integrable N t)
    (perturbedBall_translationError_linear hN t)

end TfcTf000.AlphaZero
end
end


section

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
end
end
