import Conjectures.Tfc.Tf005.P2MassBallPair
import Conjectures.Tfc.Tf005.P2MassHeightBalls
import Mathlib

-- Ported from the official TFC Apache-2.0 4.32.1 reference archive
-- (commit 243c7a8980cd5688cb28803d8a461ec88d290945) to the 4.36.0 toolchain.

/-!
# Actual distance thresholds and physical ball-layer pair integrals

The true closed distance tail is rescaled as a set before the product Haar
scaling law is applied. Positive ball-volume factors then cancel. Actual
inverse-volume radii, finite fixed layer-pair integrals and their probability
normalization are all proved before identifying the physical interaction.
No scaling, convexity or strictness conclusion is a hypothesis.
-/

noncomputable section
open MeasureTheory Set Filter
open scoped Pointwise Topology ENNReal

namespace TfcTf000.P2Mass

local instance (N : ℕ) : (lebesgue N).IsAddHaarMeasure := by
  unfold lebesgue
  infer_instance

local instance (N : ℕ) : SFinite (lebesgue N) := by
  unfold lebesgue
  infer_instance

def ballPairClosedDistanceSet (N : ℕ) (R r d : ℝ) : Set (Space N × Space N) :=
  ballPairDomain N R r \ {z | ‖z.1 - z.2‖ < d}

def ballPairDistanceInteraction (N : ℕ) (R r d : ℝ) : ℝ :=
  ((lebesgue N).prod (lebesgue N)).real (ballPairClosedDistanceSet N R r d) /
    ((lebesgue N).real (Metric.ball (0 : Space N) R) *
      (lebesgue N).real (Metric.ball (0 : Space N) r))

theorem ballPairClosedDistanceSet_measurable (N : ℕ) (R r d : ℝ) :
    MeasurableSet (ballPairClosedDistanceSet N R r d) :=
  (measurableSet_ball.prod measurableSet_ball).diff
    (isOpen_lt (continuous_fst.sub continuous_snd).norm continuous_const).measurableSet

theorem ballPairClosedDistanceSet_finite (N : ℕ) (R r d : ℝ) :
    ((lebesgue N).prod (lebesgue N)) (ballPairClosedDistanceSet N R r d) ≠ ∞ :=
  measure_ne_top_of_subset sdiff_subset (ballPairDomain_finite N R r)

theorem ballPairClosedDistanceSet_smul (N : ℕ) (R r : ℝ) {d : ℝ} (hd : 0 < d) :
    ballPairClosedDistanceSet N R r d = d • ballPairClosedTailSet N (R / d) (r / d) := by
  have hnorm (x : Space N) : ‖d⁻¹ • x‖ = ‖x‖ / d := by
    rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hd, div_eq_mul_inv]
    ring
  ext z
  rw [Set.mem_smul_set_iff_inv_smul_mem₀ hd.ne']
  simp only [ballPairClosedDistanceSet, ballPairClosedTailSet, ballPairDomain,
    mem_diff, mem_prod, mem_setOf_eq, Metric.mem_ball, dist_zero_right,
    Prod.smul_fst, Prod.smul_snd, ← smul_sub, hnorm,
    div_lt_div_iff_of_pos_right hd, div_lt_one hd]

theorem ballPairClosedDistanceSet_real_scale (N : ℕ) (R r : ℝ) {d : ℝ}
    (hd : 0 < d) :
    ((lebesgue N).prod (lebesgue N)).real (ballPairClosedDistanceSet N R r d) =
      d ^ (N + N) * ((lebesgue N).prod (lebesgue N)).real
        (ballPairClosedTailSet N (R / d) (r / d)) := by
  rw [ballPairClosedDistanceSet_smul N R r hd]
  have h := Measure.addHaar_smul_of_nonneg ((lebesgue N).prod (lebesgue N)) hd.le
    (ballPairClosedTailSet N (R / d) (r / d))
  change (((lebesgue N).prod (lebesgue N))
    (d • ballPairClosedTailSet N (R / d) (r / d))).toReal = _
  simpa only [measureReal_def, Module.finrank_prod, finrank_euclideanSpace_fin, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (pow_nonneg hd.le _)] using congrArg ENNReal.toReal h

theorem ballPairDistanceInteraction_eq_scale (N : ℕ) {R r d : ℝ}
    (hR : 0 < R) (hr : 0 < r) (hd : 0 < d) :
    ballPairDistanceInteraction N R r d = ballPairInteraction N (R / d) (r / d) := by
  rw [ballPairDistanceInteraction, ballPairClosedDistanceSet_real_scale N R r hd,
    ballPairInteraction, ball_real_mass hR, ball_real_mass hr,
    ball_real_mass (div_pos hR hd), ball_real_mass (div_pos hr hd), div_pow, div_pow, pow_add]
  field_simp [(unitBallMass_pos N).ne', hR.ne', hr.ne', hd.ne'] <;> ring

theorem ballRadius_scaled_input {N : ℕ} (hN : 1 ≤ N) {a d : ℝ}
    (ha : 0 < a) (hd : 0 < d) :
    ballRadius N (d ^ N * a) = ballRadius N a / d := by
  apply ballRadius_eq_of_ball_mass hN (mul_pos (pow_pos hd _) ha)
    (div_pos (ballRadius_pos ha) hd)
  rw [ball_real_mass (div_pos (ballRadius_pos ha) hd), div_pow]
  have hv := ballRadius_ball_mass hN ha
  rw [ball_real_mass (ballRadius_pos ha)] at hv
  calc
    ballRadius N a ^ N / d ^ N * unitBallMass N =
        (ballRadius N a ^ N * unitBallMass N) / d ^ N := by ring
    _ = a⁻¹ / d ^ N := by rw [hv]
    _ = (d ^ N * a)⁻¹ := by rw [div_eq_mul_inv, mul_inv_rev]

private theorem ballLayer_row_integrable (N : ℕ) (k : ℝ → ℝ) (s : ℝ) :
    Integrable (ballLayer N k s) (lebesgue N) := by
  have heq : ballLayer N k s =
      (Metric.ball (0 : Space N) (ballRadius N (k s))).indicator (fun _ => k s) := by
    funext x
    simp only [ballLayer, indicator, Metric.mem_ball, dist_zero_right]
  rw [heq]
  exact (integrableOn_const measure_ball_lt_top.ne).integrable_indicator measurableSet_ball

private theorem ballLayer_pair_tail_eq_indicator (N : ℕ) (k l : ℝ → ℝ) (s t d : ℝ) :
    (fun z : Space N × Space N =>
      ballLayer N k s z.1 * ballLayer N l t z.2 *
        (if ‖z.1 - z.2‖ < d then (0 : ℝ) else 1)) =
      (ballPairClosedDistanceSet N (ballRadius N (k s)) (ballRadius N (l t)) d).indicator
        (fun _ => k s * l t) := by
  funext z
  by_cases hx : ‖z.1‖ < ballRadius N (k s)
  · by_cases hy : ‖z.2‖ < ballRadius N (l t)
    · by_cases hz : ‖z.1 - z.2‖ < d
      · simp [ballLayer, indicator, ballPairClosedDistanceSet, ballPairDomain,
          Metric.mem_ball, dist_zero_right, hx, hy, hz]
      · simp [ballLayer, indicator, ballPairClosedDistanceSet, ballPairDomain,
          Metric.mem_ball, dist_zero_right, hx, hy, hz]
    · simp [ballLayer, indicator, ballPairClosedDistanceSet, ballPairDomain,
        Metric.mem_ball, dist_zero_right, hx, hy]
  · simp [ballLayer, indicator, ballPairClosedDistanceSet, ballPairDomain,
      Metric.mem_ball, dist_zero_right, hx]

theorem ballLayer_pair_tail_integrable (N : ℕ) (k l : ℝ → ℝ) (s t d : ℝ) :
    Integrable (fun z : Space N × Space N =>
      ballLayer N k s z.1 * ballLayer N l t z.2 *
        (if ‖z.1 - z.2‖ < d then (0 : ℝ) else 1))
      ((lebesgue N).prod (lebesgue N)) := by
  rw [ballLayer_pair_tail_eq_indicator]
  exact (integrableOn_const (ballPairClosedDistanceSet_finite N _ _ d)).integrable_indicator
    (ballPairClosedDistanceSet_measurable N _ _ d)

theorem ballLayer_pair_tail_eq_distanceInteraction {N : ℕ} (hN : 1 ≤ N)
    (k l : ℝ → ℝ) {s t : ℝ} (hs : 0 < k s) (ht : 0 < l t) (d : ℝ) :
    (∫ z : Space N × Space N,
      ballLayer N k s z.1 * ballLayer N l t z.2 *
        (if ‖z.1 - z.2‖ < d then (0 : ℝ) else 1)
      ∂((lebesgue N).prod (lebesgue N))) =
      ballPairDistanceInteraction N (ballRadius N (k s)) (ballRadius N (l t)) d := by
  have hi := ballLayer_pair_tail_integrable N k l s t d
  rw [ballLayer_pair_tail_eq_indicator,
    integral_indicator_const _ (ballPairClosedDistanceSet_measurable N _ _ d), smul_eq_mul,
    ballPairDistanceInteraction, ballRadius_ball_mass hN hs, ballRadius_ball_mass hN ht]
  simp only [div_eq_mul_inv, mul_inv_rev, inv_inv] <;> ring

theorem ballLayer_pair_near_integrable (N : ℕ) (k l : ℝ → ℝ) (s t d : ℝ) :
    Integrable (fun z : Space N × Space N =>
      ballLayer N k s z.1 * ballLayer N l t z.2 *
        (if ‖z.1 - z.2‖ < d then (1 : ℝ) else 0))
      ((lebesgue N).prod (lebesgue N)) := by
  have hi := (ballLayer_row_integrable N k s).mul_prod (ballLayer_row_integrable N l t)
  have hj : Integrable (({z : Space N × Space N | ‖z.1 - z.2‖ < d}).indicator
      (fun z => ballLayer N k s z.1 * ballLayer N l t z.2))
      ((lebesgue N).prod (lebesgue N)) := hi.indicator
    (isOpen_lt (continuous_fst.sub continuous_snd).norm continuous_const).measurableSet
  apply hj.congr
  exact Filter.Eventually.of_forall (fun z => by
    by_cases hz : ‖z.1 - z.2‖ < d
    · simp only [indicator, mem_setOf_eq, if_pos hz, mul_one]
    · simp only [indicator, mem_setOf_eq, if_neg hz, mul_zero])

theorem ballLayer_pair_near_eq_one_sub_scaled_interaction {N : ℕ} (hN : 1 ≤ N)
    (k l : ℝ → ℝ) {s t d : ℝ} (hs : 0 < k s) (ht : 0 < l t) (hd : 0 < d) :
    (∫ z : Space N × Space N,
      ballLayer N k s z.1 * ballLayer N l t z.2 *
        (if ‖z.1 - z.2‖ < d then (1 : ℝ) else 0)
      ∂((lebesgue N).prod (lebesgue N))) =
      1 - ballPairInteraction N (ballRadius N (k s) / d) (ballRadius N (l t) / d) := by
  have hsum :
      (∫ z : Space N × Space N,
        ballLayer N k s z.1 * ballLayer N l t z.2 *
          (if ‖z.1 - z.2‖ < d then (1 : ℝ) else 0)
        ∂((lebesgue N).prod (lebesgue N))) +
      (∫ z : Space N × Space N,
        ballLayer N k s z.1 * ballLayer N l t z.2 *
          (if ‖z.1 - z.2‖ < d then (0 : ℝ) else 1)
        ∂((lebesgue N).prod (lebesgue N))) = 1 := by
    rw [← integral_add (ballLayer_pair_near_integrable N k l s t d)
      (ballLayer_pair_tail_integrable N k l s t d)]
    calc
      _ = ∫ z : Space N × Space N, ballLayer N k s z.1 * ballLayer N l t z.2
          ∂((lebesgue N).prod (lebesgue N)) := by
        apply integral_congr_ae
        exact Filter.Eventually.of_forall (fun z => by
          by_cases hz : ‖z.1 - z.2‖ < d <;> simp [hz])
      _ = (∫ x, ballLayer N k s x ∂lebesgue N) *
          ∫ y, ballLayer N l t y ∂lebesgue N := integral_prod_mul _ _
      _ = 1 := by rw [ballLayer_row_mass hN k hs, ballLayer_row_mass hN l ht, one_mul]
  rw [ballLayer_pair_tail_eq_distanceInteraction hN k l hs ht d,
    ballPairDistanceInteraction_eq_scale N (ballRadius_pos hs) (ballRadius_pos ht) hd] at hsum
  linarith only [hsum]

end TfcTf000.P2Mass
