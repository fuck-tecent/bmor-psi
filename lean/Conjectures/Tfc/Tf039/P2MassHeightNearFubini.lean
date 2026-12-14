import Conjectures.Tfc.Tf039.P2MassBallPair
import Conjectures.Tfc.Tf039.P2MassHeightBalls
import Conjectures.Tfc.Tf039.P2MassRieszDistanceFubini
import Mathlib

-- Adapted from the Goldbach Proofs TFC v4.32.1 reference archive.

section

-- Port of the Goldbach Proofs TFC reference archive (v4.32.1).
-- Source archive SHA-256 b1f082414b94cc6c0210d0cf51048eb5cbfed47415b2aca43a0674907a70a9e0.
-- Adapted for mathlib v4.36.0.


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
end
end


section

-- Port of the Goldbach Proofs TFC reference archive (v4.32.1).
-- Source archive SHA-256 b1f082414b94cc6c0210d0cf51048eb5cbfed47415b2aca43a0674907a70a9e0.
-- Adapted for mathlib v4.36.0.

/-!
# Actual finite height/spatial near-distance superposition

Each positive height row is a genuine uniform probability on its ball. Its
near-distance pair integral is nonnegative and at most one. Joint
measurability and the finite height square pay full product integrability
before Fubini. The physical scaled tail identification is used only after
the actual finite spatial rows have been established.

No finite height/spatial integral, physical tail formula, convexity or
strictness assertion is a premise. The algebraic product factorization is
separate from the genuine full-product L1 theorem.
-/

noncomputable section
open MeasureTheory Set Filter
open scoped Topology

namespace TfcTf000.P2Mass

local instance (N : ℕ) : SFinite (lebesgue N) := by
  unfold lebesgue
  infer_instance

def ballLayerNearIntegrand (N : ℕ) (k l : ℝ → ℝ) (d : ℝ)
    (az : (ℝ × ℝ) × (Space N × Space N)) : ℝ :=
  ballLayer N k az.1.1 az.2.1 * ballLayer N l az.1.2 az.2.2 *
    (if ‖az.2.1 - az.2.2‖ < d then 1 else 0)

private theorem ballLayer_nonnegative_of_pos {N : ℕ} (k : ℝ → ℝ)
    {s : ℝ} (hs : 0 < k s) (x : Space N) : 0 ≤ ballLayer N k s x := by
  unfold ballLayer
  split_ifs
  · exact hs.le
  · exact le_rfl

private theorem ballLayerNearIntegrand_norm_row_le {N : ℕ} (hN : 1 ≤ N)
    (k l : ℝ → ℝ) {s t : ℝ} (hs : 0 < k s) (ht : 0 < l t) (d : ℝ) :
    (∫ z : Space N × Space N, ‖ballLayerNearIntegrand N k l d ((s, t), z)‖
      ∂((lebesgue N).prod (lebesgue N))) ≤ 1 := by
  have hc (z : Space N × Space N) :
      0 ≤ ballLayer N k s z.1 * ballLayer N l t z.2 :=
    mul_nonneg (ballLayer_nonnegative_of_pos k hs z.1)
      (ballLayer_nonnegative_of_pos l ht z.2)
  have hn (z : Space N × Space N) :
      0 ≤ ballLayerNearIntegrand N k l d ((s, t), z) := by
    unfold ballLayerNearIntegrand
    split_ifs
    · simpa only [mul_one] using hc z
    · simp only [mul_zero, le_refl]
  have hi := ballLayer_pair_near_integrable N k l s t d
  have hj := ballLayer_pair_tail_integrable N k l s t d
  have hcoeff : Integrable (fun z : Space N × Space N =>
      ballLayer N k s z.1 * ballLayer N l t z.2)
      ((lebesgue N).prod (lebesgue N)) := by
    apply (hi.add hj).congr
    exact Filter.Eventually.of_forall (fun z => by
      change (ballLayer N k s z.1 * ballLayer N l t z.2 *
          (if ‖z.1 - z.2‖ < d then (1 : ℝ) else 0)) +
        (ballLayer N k s z.1 * ballLayer N l t z.2 *
          (if ‖z.1 - z.2‖ < d then (0 : ℝ) else 1)) =
        ballLayer N k s z.1 * ballLayer N l t z.2
      by_cases hz : ‖z.1 - z.2‖ < d <;> simp [hz])
  calc
    _ = ∫ z : Space N × Space N, ballLayerNearIntegrand N k l d ((s, t), z)
        ∂((lebesgue N).prod (lebesgue N)) :=
      integral_congr_ae (Filter.Eventually.of_forall (fun z => Real.norm_of_nonneg (hn z)))
    _ ≤ ∫ z : Space N × Space N, ballLayer N k s z.1 * ballLayer N l t z.2
        ∂((lebesgue N).prod (lebesgue N)) := by
      apply integral_mono_ae hi hcoeff
      exact Filter.Eventually.of_forall (fun z => by
        change (ballLayer N k s z.1 * ballLayer N l t z.2 *
          (if ‖z.1 - z.2‖ < d then (1 : ℝ) else 0)) ≤
          ballLayer N k s z.1 * ballLayer N l t z.2
        by_cases hz : ‖z.1 - z.2‖ < d
        · simp only [if_pos hz, mul_one, le_refl]
        · simpa only [if_neg hz, mul_zero] using hc z)
    _ = (∫ x, ballLayer N k s x ∂lebesgue N) *
        ∫ y, ballLayer N l t y ∂lebesgue N := integral_prod_mul _ _
    _ = 1 := by rw [ballLayer_row_mass hN k hs, ballLayer_row_mass hN l ht, one_mul]

theorem ballLayerNearIntegrand_measurable {N : ℕ} {k l : ℝ → ℝ}
    (hk : Measurable k) (hl : Measurable l) (d : ℝ) :
    Measurable (ballLayerNearIntegrand N k l d) := by
  have hgeneric {X : Type} [MeasurableSpace X]
      (f g : ℝ × X → ℝ) (h : X × X → ℝ)
      (hf : Measurable f) (hg : Measurable g) (hh : Measurable h) :
      Measurable (fun az : (ℝ × ℝ) × (X × X) =>
        f (az.1.1, az.2.1) * g (az.1.2, az.2.2) * h az.2) := by
    have hp : Measurable (fun az : (ℝ × ℝ) × (X × X) =>
        (az.1.1, az.2.1)) := measurable_fst.fst.prodMk measurable_snd.fst
    have hq : Measurable (fun az : (ℝ × ℝ) × (X × X) =>
        (az.1.2, az.2.2)) := measurable_fst.snd.prodMk measurable_snd.snd
    have hr : Measurable (fun az : (ℝ × ℝ) × (X × X) => az.2) := measurable_snd
    exact ((hf.comp hp).mul (hg.comp hq)).mul (hh.comp hr)
  have hbase₁ : Measurable (fun sx : ℝ × Space N => ballLayer N k sx.1 sx.2) :=
    ballLayer_measurable (N := N) hk
  have hbase₂ : Measurable (fun sx : ℝ × Space N => ballLayer N l sx.1 sx.2) :=
    ballLayer_measurable (N := N) hl
  have hnorm : Continuous (fun z : Space N × Space N => ‖z.1 - z.2‖) :=
    (continuous_fst.sub continuous_snd).norm
  have hset : MeasurableSet {z : Space N × Space N | ‖z.1 - z.2‖ < d} :=
    (isOpen_lt hnorm continuous_const).measurableSet
  have hnear : Measurable (fun z : Space N × Space N =>
      if ‖z.1 - z.2‖ < d then (1 : ℝ) else 0) :=
    Measurable.ite hset measurable_const measurable_const
  exact hgeneric (X := Space N) (fun sx => ballLayer N k sx.1 sx.2)
    (fun sx => ballLayer N l sx.1 sx.2)
    (fun z => if ‖z.1 - z.2‖ < d then (1 : ℝ) else 0) hbase₁ hbase₂ hnear

theorem ballLayerNearIntegrand_integrable {N : ℕ} (hN : 1 ≤ N)
    {k l : ℝ → ℝ} (hk : Measurable k) (hl : Measurable l)
    (hposk : ∀ s ∈ Ioo (0 : ℝ) 1, 0 < k s)
    (hposl : ∀ t ∈ Ioo (0 : ℝ) 1, 0 < l t) (d : ℝ) :
    Integrable (ballLayerNearIntegrand N k l d)
      (((volume.restrict (Ioo (0 : ℝ) 1)).prod
        (volume.restrict (Ioo (0 : ℝ) 1))).prod
        ((lebesgue N).prod (lebesgue N))) := by
  let tau : Measure ℝ := volume.restrict (Ioo (0 : ℝ) 1)
  letI : IsFiniteMeasure tau := by dsimp only [tau]; infer_instance
  have hm : AEStronglyMeasurable (ballLayerNearIntegrand N k l d)
      ((tau.prod tau).prod ((lebesgue N).prod (lebesgue N))) :=
    (ballLayerNearIntegrand_measurable hk hl d).aestronglyMeasurable
  have hmem : ∀ᵐ s ∂tau, s ∈ Ioo (0 : ℝ) 1 := ae_restrict_mem measurableSet_Ioo
  have hfst := (Measure.quasiMeasurePreserving_fst (μ := tau) (ν := tau)).ae hmem
  have hsnd := (Measure.quasiMeasurePreserving_snd (μ := tau) (ν := tau)).ae hmem
  apply (integrable_prod_iff hm).mpr
  refine ⟨?_, ?_⟩
  · exact Filter.Eventually.of_forall (fun a =>
      ballLayer_pair_near_integrable N k l a.1 a.2 d)
  · have hconst : Integrable (fun _ : ℝ × ℝ => (1 : ℝ)) (tau.prod tau) :=
      integrable_const _
    apply hconst.mono' hm.norm.integral_prod_right'
    filter_upwards [hfst, hsnd] with a ha₁ ha₂
    have hn : 0 ≤ ∫ z : Space N × Space N, ‖ballLayerNearIntegrand N k l d (a, z)‖
        ∂((lebesgue N).prod (lebesgue N)) := integral_nonneg (fun z => norm_nonneg _)
    rw [Real.norm_of_nonneg hn]
    exact ballLayerNearIntegrand_norm_row_le hN k l (hposk a.1 ha₁) (hposl a.2 ha₂) d

/-- Product factorization is an algebraic identity; the preceding full-product
integrability theorem is what justifies the actual finite Fubini consumer. -/
theorem ballLayerNearIntegrand_height_integral (N : ℕ) (k l : ℝ → ℝ) (d : ℝ)
    (z : Space N × Space N) :
    (∫ a : ℝ × ℝ, ballLayerNearIntegrand N k l d (a, z)
      ∂((volume.restrict (Ioo (0 : ℝ) 1)).prod (volume.restrict (Ioo (0 : ℝ) 1)))) =
      layerCurve N k z.1 * layerCurve N l z.2 *
        (if ‖z.1 - z.2‖ < d then (1 : ℝ) else 0) := by
  change (∫ a : ℝ × ℝ, (ballLayer N k a.1 z.1 * ballLayer N l a.2 z.2) *
      (if ‖z.1 - z.2‖ < d then (1 : ℝ) else 0)
      ∂((volume.restrict (Ioo (0 : ℝ) 1)).prod (volume.restrict (Ioo (0 : ℝ) 1)))) =
    (∫ s in Ioo (0 : ℝ) 1, ballLayer N k s z.1) *
      (∫ t in Ioo (0 : ℝ) 1, ballLayer N l t z.2) *
        (if ‖z.1 - z.2‖ < d then (1 : ℝ) else 0)
  rw [integral_mul_const,
    integral_prod_mul (μ := volume.restrict (Ioo (0 : ℝ) 1))
      (ν := volume.restrict (Ioo (0 : ℝ) 1))
      (fun s : ℝ => ballLayer N k s z.1) (fun t : ℝ => ballLayer N l t z.2)]

theorem layerCurve_pair_near_integrable {N : ℕ} (hN : 1 ≤ N)
    {k l : ℝ → ℝ} (hk : Measurable k) (hl : Measurable l)
    (hposk : ∀ s ∈ Ioo (0 : ℝ) 1, 0 < k s)
    (hposl : ∀ t ∈ Ioo (0 : ℝ) 1, 0 < l t) (d : ℝ) :
    Integrable (fun z : Space N × Space N =>
      layerCurve N k z.1 * layerCurve N l z.2 *
        (if ‖z.1 - z.2‖ < d then (1 : ℝ) else 0))
      ((lebesgue N).prod (lebesgue N)) := by
  apply (ballLayerNearIntegrand_integrable hN hk hl hposk hposl d).integral_prod_right.congr
  exact Filter.Eventually.of_forall (fun z => ballLayerNearIntegrand_height_integral N k l d z)

theorem layerCurve_pair_near_eq_height_pair {N : ℕ} (hN : 1 ≤ N)
    {k l : ℝ → ℝ} (hk : Measurable k) (hl : Measurable l)
    (hposk : ∀ s ∈ Ioo (0 : ℝ) 1, 0 < k s)
    (hposl : ∀ t ∈ Ioo (0 : ℝ) 1, 0 < l t) (d : ℝ) :
    (∫ z : Space N × Space N, layerCurve N k z.1 * layerCurve N l z.2 *
      (if ‖z.1 - z.2‖ < d then (1 : ℝ) else 0)
      ∂((lebesgue N).prod (lebesgue N))) =
      ∫ a : ℝ × ℝ, ∫ z : Space N × Space N,
        ballLayerNearIntegrand N k l d (a, z) ∂((lebesgue N).prod (lebesgue N))
        ∂((volume.restrict (Ioo (0 : ℝ) 1)).prod (volume.restrict (Ioo (0 : ℝ) 1))) := by
  have hi := ballLayerNearIntegrand_integrable hN hk hl hposk hposl d
  calc
    _ = ∫ z : Space N × Space N, ∫ a : ℝ × ℝ,
        ballLayerNearIntegrand N k l d (a, z)
        ∂((volume.restrict (Ioo (0 : ℝ) 1)).prod (volume.restrict (Ioo (0 : ℝ) 1)))
        ∂((lebesgue N).prod (lebesgue N)) := by
      apply integral_congr_ae
      exact Filter.Eventually.of_forall (fun z =>
        (ballLayerNearIntegrand_height_integral N k l d z).symm)
    _ = ∫ az, ballLayerNearIntegrand N k l d az
        ∂(((volume.restrict (Ioo (0 : ℝ) 1)).prod
          (volume.restrict (Ioo (0 : ℝ) 1))).prod
          ((lebesgue N).prod (lebesgue N))) := (integral_prod_symm _ hi).symm
    _ = _ := integral_prod _ hi

private theorem height_near_rows_ae {N : ℕ} (hN : 1 ≤ N) (k l : ℝ → ℝ)
    (hposk : ∀ s ∈ Ioo (0 : ℝ) 1, 0 < k s) (hposl : ∀ s ∈ Ioo (0 : ℝ) 1, 0 < l s)
    {d : ℝ} (hd : 0 < d) :
    (fun a : ℝ × ℝ => ∫ z, ballLayerNearIntegrand N k l d (a, z) ∂((lebesgue N).prod (lebesgue N)))
      =ᵐ[(volume.restrict (Ioo (0 : ℝ) 1)).prod (volume.restrict (Ioo (0 : ℝ) 1))]
    (fun a : ℝ × ℝ => 1 - ballPairInteraction N (ballRadius N (k a.1) / d) (ballRadius N (l a.2) / d)) := by
  let tau := volume.restrict (Ioo (0 : ℝ) 1)
  have hmem : ∀ᵐ s ∂tau, s ∈ Ioo (0 : ℝ) 1 := ae_restrict_mem measurableSet_Ioo
  have hfst : ∀ᵐ a : ℝ × ℝ ∂tau.prod tau, a.1 ∈ Ioo (0 : ℝ) 1 :=
    (Measure.quasiMeasurePreserving_fst (μ := tau) (ν := tau)).ae hmem
  have hsnd : ∀ᵐ a : ℝ × ℝ ∂tau.prod tau, a.2 ∈ Ioo (0 : ℝ) 1 :=
    (Measure.quasiMeasurePreserving_snd (μ := tau) (ν := tau)).ae hmem
  apply hfst.mp
  apply hsnd.mono
  intro a ha₂ ha₁
  simpa only [ballLayerNearIntegrand] using
    ballLayer_pair_near_eq_one_sub_scaled_interaction hN k l (hposk a.1 ha₁) (hposl a.2 ha₂) hd

theorem height_scaled_near_integrable {N : ℕ} (hN : 1 ≤ N)
    {k l : ℝ → ℝ} (hk : Measurable k) (hl : Measurable l)
    (hposk : ∀ s ∈ Ioo (0 : ℝ) 1, 0 < k s)
    (hposl : ∀ t ∈ Ioo (0 : ℝ) 1, 0 < l t) {d : ℝ} (hd : 0 < d) :
    Integrable (fun a : ℝ × ℝ =>
      1 - ballPairInteraction N (ballRadius N (k a.1) / d) (ballRadius N (l a.2) / d))
      ((volume.restrict (Ioo (0 : ℝ) 1)).prod (volume.restrict (Ioo (0 : ℝ) 1))) := by
  exact (ballLayerNearIntegrand_integrable hN hk hl hposk hposl d).integral_prod_left.congr
    (height_near_rows_ae hN k l hposk hposl hd)

theorem height_scaled_tail_integrable {N : ℕ} (hN : 1 ≤ N)
    {k l : ℝ → ℝ} (hk : Measurable k) (hl : Measurable l)
    (hposk : ∀ s ∈ Ioo (0 : ℝ) 1, 0 < k s)
    (hposl : ∀ t ∈ Ioo (0 : ℝ) 1, 0 < l t) {d : ℝ} (hd : 0 < d) :
    Integrable (fun a : ℝ × ℝ =>
      ballPairInteraction N (ballRadius N (k a.1) / d) (ballRadius N (l a.2) / d))
      ((volume.restrict (Ioo (0 : ℝ) 1)).prod (volume.restrict (Ioo (0 : ℝ) 1))) := by
  have hc : Integrable (fun _ : ℝ × ℝ => (1 : ℝ))
      ((volume.restrict (Ioo (0 : ℝ) 1)).prod (volume.restrict (Ioo (0 : ℝ) 1))) :=
    integrable_const _
  apply (hc.sub (height_scaled_near_integrable hN hk hl hposk hposl hd)).congr
  exact Filter.Eventually.of_forall (fun a => by
    change (1 : ℝ) - (1 - ballPairInteraction N
      (ballRadius N (k a.1) / d) (ballRadius N (l a.2) / d)) =
      ballPairInteraction N (ballRadius N (k a.1) / d) (ballRadius N (l a.2) / d)
    ring)

set_option maxHeartbeats 1200000 in
theorem densityNearDistance_layerCurve_eq_height_average {params : Parameters}
    (hN : 1 ≤ params.N) {k : ℝ → ℝ} (hk : Measurable k)
    (hpos : ∀ s ∈ Ioo (0 : ℝ) 1, 0 < k s) {d : ℝ} (hd : 0 < d) :
    densityNearDistance params (layerCurve params.N k) d =
      ∫ a : ℝ × ℝ,
        1 - ballPairInteraction params.N
          (ballRadius params.N (k a.1) / d) (ballRadius params.N (k a.2) / d)
        ∂((volume.restrict (Ioo (0 : ℝ) 1)).prod (volume.restrict (Ioo (0 : ℝ) 1))) := by
  let tau : Measure ℝ := volume.restrict (Ioo (0 : ℝ) 1)
  calc
    _ = ∫ z : Space params.N × Space params.N,
        layerCurve params.N k z.1 * layerCurve params.N k z.2 *
          (if ‖z.1 - z.2‖ < d then (1 : ℝ) else 0)
        ∂((lebesgue params.N).prod (lebesgue params.N)) := by
      apply integral_congr_ae
      exact Filter.Eventually.of_forall (fun z => by
        by_cases hz : ‖z.1 - z.2‖ < d <;> simp [hz])
    _ = ∫ a : ℝ × ℝ, ∫ z : Space params.N × Space params.N,
        ballLayerNearIntegrand params.N k k d (a, z)
        ∂((lebesgue params.N).prod (lebesgue params.N)) ∂(tau.prod tau) :=
      layerCurve_pair_near_eq_height_pair hN hk hk hpos hpos d
    _ = _ := integral_congr_ae (height_near_rows_ae hN k k hpos hpos hd)

end TfcTf000.P2Mass
end
end
