import Conjectures.Tfc.Tf005.P2MassBallCaps
import Conjectures.Tfc.Tf000.BallRadial
import Mathlib.MeasureTheory.Constructions.HaarToSphere

-- Ported from the official TFC Apache-2.0 4.32.1 reference archive
-- (commit 243c7a8980cd5688cb28803d8a461ec88d290945) to the 4.36.0 toolchain.

/-!
# The actual normalized ball-pair interaction and cap rows

The physical probability below is the product-measure volume of pairs
whose distance is at least one. The strict and closed thresholds agree
by null spheres and Fubini, proved here. Finite pair volume precedes each
integral interchange. Reflection identifies genuine cap rows; polar
coordinates supply the literal n*c_n coefficient. No Hessian or ball-
interaction derivative is a hypothesis or conclusion in this module.
-/

noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal InnerProductSpace

namespace TfcTf000.P2Mass

open HalfspacePolarization

local instance (N : ℕ) : (lebesgue N).IsAddHaarMeasure := by
  unfold lebesgue
  infer_instance

local instance (N : ℕ) : SFinite (lebesgue N) := by
  unfold lebesgue
  infer_instance

def ballPairDomain (N : ℕ) (R r : ℝ) : Set (Space N × Space N) :=
  Metric.ball (0 : Space N) R ×ˢ Metric.ball (0 : Space N) r

def ballPairNearSet (N : ℕ) (R r : ℝ) : Set (Space N × Space N) :=
  ballPairDomain N R r ∩ {z | ‖z.1 - z.2‖ < 1}

def ballPairClosedTailSet (N : ℕ) (R r : ℝ) : Set (Space N × Space N) :=
  ballPairDomain N R r \ {z | ‖z.1 - z.2‖ < 1}

def ballPairInteraction (N : ℕ) (R r : ℝ) : ℝ :=
  ((lebesgue N).prod (lebesgue N)).real (ballPairClosedTailSet N R r) /
    ((lebesgue N).real (Metric.ball (0 : Space N) R) *
      (lebesgue N).real (Metric.ball (0 : Space N) r))

theorem ballPairDomain_finite (N : ℕ) (R r : ℝ) :
    (lebesgue N).prod (lebesgue N) (ballPairDomain N R r) ≠ ∞ := by
  rw [ballPairDomain, Measure.prod_prod]
  exact ENNReal.mul_ne_top measure_ball_lt_top.ne measure_ball_lt_top.ne

theorem ballPairNearSet_measurable (N : ℕ) (R r : ℝ) :
    MeasurableSet (ballPairNearSet N R r) :=
  (measurableSet_ball.prod measurableSet_ball).inter
    (isOpen_lt (continuous_fst.sub continuous_snd).norm continuous_const).measurableSet

theorem ballPairNear_indicator_integrable (N : ℕ) (R r : ℝ) :
    Integrable ((ballPairNearSet N R r).indicator (fun _ => (1 : ℝ)))
      ((lebesgue N).prod (lebesgue N)) := by
  apply (integrable_indicator_iff (ballPairNearSet_measurable N R r)).mpr
  exact integrableOn_const
    (measure_ne_top_of_subset inter_subset_left (ballPairDomain_finite N R r))

theorem ballPairInteraction_eq_one_sub_near {N : ℕ} {R r : ℝ}
    (hR : 0 < R) (hr : 0 < r) :
    ballPairInteraction N R r = 1 -
      ((lebesgue N).prod (lebesgue N)).real (ballPairNearSet N R r) /
        ((lebesgue N).real (Metric.ball (0 : Space N) R) *
          (lebesgue N).real (Metric.ball (0 : Space N) r)) := by
  have hsum := measureReal_inter_add_sdiff
    (μ := (lebesgue N).prod (lebesgue N))
    (s := ballPairDomain N R r)
    (t := {z : Space N × Space N | ‖z.1 - z.2‖ < 1})
    (isOpen_lt (continuous_fst.sub continuous_snd).norm continuous_const).measurableSet
    (ballPairDomain_finite N R r)
  rw [ballPairDomain, measureReal_prod_prod] at hsum
  have hVR : 0 < (lebesgue N).real (Metric.ball (0 : Space N) R) :=
    ENNReal.toReal_pos (Metric.measure_ball_pos (lebesgue N) 0 hR).ne'
      measure_ball_lt_top.ne
  have hVr : 0 < (lebesgue N).real (Metric.ball (0 : Space N) r) :=
    ENNReal.toReal_pos (Metric.measure_ball_pos (lebesgue N) 0 hr).ne'
      measure_ball_lt_top.ne
  change ((lebesgue N).prod (lebesgue N)).real (ballPairNearSet N R r) +
    ((lebesgue N).prod (lebesgue N)).real (ballPairClosedTailSet N R r) =
    (lebesgue N).real (Metric.ball (0 : Space N) R) *
      (lebesgue N).real (Metric.ball (0 : Space N) r) at hsum
  have htail : ((lebesgue N).prod (lebesgue N)).real (ballPairClosedTailSet N R r) =
      (lebesgue N).real (Metric.ball (0 : Space N) R) *
        (lebesgue N).real (Metric.ball (0 : Space N) r) -
      ((lebesgue N).prod (lebesgue N)).real (ballPairNearSet N R r) := by
    linarith only [hsum]
  rw [ballPairInteraction, htail, sub_div, div_self (mul_pos hVR hVr).ne']

theorem ballPair_closed_strict_threshold {N : ℕ} (R r : ℝ) :
    ((lebesgue N).prod (lebesgue N)).real (ballPairClosedTailSet N R r) =
      ((lebesgue N).prod (lebesgue N)).real
        (ballPairDomain N R r ∩ {z | 1 < ‖z.1 - z.2‖}) := by
  have hne : ∀ᵐ z ∂(lebesgue N).prod (lebesgue N), ‖z.1 - z.2‖ ≠ 1 := by
    apply (Measure.ae_prod_iff_ae_ae
      (isClosed_eq (continuous_fst.sub continuous_snd).norm continuous_const).measurableSet.compl).mpr
    exact Eventually.of_forall fun x => by
      have hset : {y : Space N | ‖x - y‖ = 1} = Metric.sphere x 1 := by
        ext y
        simp only [mem_setOf_eq, Metric.mem_sphere, dist_eq_norm, norm_sub_rev x y]
      change ∀ᵐ y ∂lebesgue N, ‖x - y‖ ≠ 1
      rw [ae_iff]
      simpa only [not_not, hset] using
        Measure.addHaar_sphere_of_ne_zero (lebesgue N) x (one_ne_zero : (1 : ℝ) ≠ 0)
  have hsets : ballPairClosedTailSet N R r =ᵐ[(lebesgue N).prod (lebesgue N)]
      (ballPairDomain N R r ∩ {z | 1 < ‖z.1 - z.2‖} : Set (Space N × Space N)) := by
    filter_upwards [hne] with z hz
    change (z ∈ ballPairDomain N R r ∧ ¬(‖z.1 - z.2‖ < 1)) ↔
      (z ∈ ballPairDomain N R r ∧ 1 < ‖z.1 - z.2‖)
    rw [not_lt]
    exact and_congr_right (fun _ => ⟨fun h => lt_of_le_of_ne h hz.symm, fun h => h.le⟩)
  exact congrArg ENNReal.toReal (measure_congr hsets)

theorem centered_ball_intersection_same_norm {N : ℕ} (r a : ℝ)
    {x y : Space N} (hxy : ‖x‖ = ‖y‖) :
    (lebesgue N).real (Metric.ball (0 : Space N) r ∩ Metric.ball x a) =
      (lebesgue N).real (Metric.ball (0 : Space N) r ∩ Metric.ball y a) := by
  by_cases heq : x = y
  · rw [heq]
  obtain ⟨n, hn, hswap⟩ := BallRadial.exists_reflection_of_same_center_norm
    (a := (0 : Space N)) heq (by simpa only [sub_zero] using hxy)
  simp only [inner_zero_right] at hswap
  have hz : reflection n 0 (0 : Space N) = 0 := by
    simp [reflection_apply hn]
  have hnorm (z : Space N) : ‖reflection n 0 z‖ = ‖z‖ := by
    simpa only [hz, sub_zero] using reflection_sub_norm n 0 z (0 : Space N)
  have hpre : reflection n 0 ⁻¹'
      (Metric.ball (0 : Space N) r ∩ Metric.ball y a) =
        Metric.ball (0 : Space N) r ∩ Metric.ball x a := by
    ext z
    have hd : ‖reflection n 0 z - y‖ = ‖z - x‖ := by
      rw [← hswap, reflection_sub_norm]
    simp only [mem_preimage, mem_inter_iff, Metric.mem_ball, dist_eq_norm,
      sub_zero, hnorm, hd]
  have hm := (reflection_measurePreserving n 0).measure_preimage
    (s := Metric.ball (0 : Space N) r ∩ Metric.ball y a)
    ((measurableSet_ball.inter measurableSet_ball).nullMeasurableSet)
  rw [hpre] at hm
  exact congrArg ENNReal.toReal hm

theorem centered_ball_intersection_eq_cap (N : ℕ) (r : ℝ) (x : Space (N + 1)) :
    (lebesgue (N + 1)).real (Metric.ball (0 : Space (N + 1)) r ∩ Metric.ball x 1) =
      ballCapVolume N r 1 ‖x‖ := by
  have hn : ‖coordinateInsert N ‖x‖ (0 : Space N)‖ = ‖x‖ := by
    have h := coordinateInsert_norm_sq N ‖x‖ (0 : Space N)
    simp only [norm_zero, zero_pow (by decide : (2 : ℕ) ≠ 0), add_zero] at h
    nlinarith [norm_nonneg (coordinateInsert N ‖x‖ (0 : Space N)), norm_nonneg x]
  exact centered_ball_intersection_same_norm r 1 hn.symm

theorem ballPairNear_row (N : ℕ) (R r : ℝ) (x : Space N) :
    (∫ y, (ballPairNearSet N R r).indicator (fun _ => (1 : ℝ)) (x, y) ∂lebesgue N) =
      (Metric.ball (0 : Space N) R).indicator
        (fun x => (lebesgue N).real (Metric.ball (0 : Space N) r ∩ Metric.ball x 1)) x := by
  classical
  by_cases hx : x ∈ Metric.ball (0 : Space N) R
  · rw [indicator_of_mem hx]
    have heq : (fun y => (ballPairNearSet N R r).indicator (fun _ => (1 : ℝ)) (x, y)) =
        (Metric.ball (0 : Space N) r ∩ Metric.ball x 1).indicator (fun _ => (1 : ℝ)) := by
      funext y
      have hmem : (x, y) ∈ ballPairNearSet N R r ↔
          y ∈ Metric.ball (0 : Space N) r ∩ Metric.ball x 1 := by
        have hxnorm : ‖x‖ < R := by simpa only [Metric.mem_ball, dist_zero_right] using hx
        simp only [ballPairNearSet, ballPairDomain, mem_inter_iff, mem_prod,
          mem_setOf_eq, Metric.mem_ball, dist_eq_norm, sub_zero,
          norm_sub_rev x y, hxnorm, true_and]
      by_cases hy : (x, y) ∈ ballPairNearSet N R r
      · simp only [indicator_of_mem hy, indicator_of_mem (hmem.mp hy)]
      · have hyout : y ∉ Metric.ball (0 : Space N) r ∩ Metric.ball x 1 :=
          fun h => hy (hmem.mpr h)
        simp only [indicator_of_notMem hy, indicator_of_notMem hyout]
    rw [heq]
    exact integral_indicator_one (measurableSet_ball.inter measurableSet_ball)
  · rw [indicator_of_notMem hx]
    apply integral_eq_zero_of_ae
    apply Eventually.of_forall
    intro y
    have hmem : (x, y) ∉ ballPairNearSet N R r := by
      intro h
      have h3 : x ∈ Metric.ball (0 : Space N) R := by
        have h4 : x ∈ Metric.ball (0 : Space N) R ∧ y ∈ Metric.ball (0 : Space N) r := by
          simpa only [ballPairNearSet, ballPairDomain, mem_inter_iff, Set.mem_prod,
            mem_setOf_eq] using h.1
        exact h4.1
      exact hx h3
    simpa only [Pi.zero_apply] using
      (indicator_of_notMem (s := ballPairNearSet N R r) (f := fun _ => (1 : ℝ)) hmem)

theorem ballPairNear_eq_cap_integral (N : ℕ) (R r : ℝ) :
    ((lebesgue (N + 1)).prod (lebesgue (N + 1))).real
      (ballPairNearSet (N + 1) R r) =
        ∫ x in Metric.ball (0 : Space (N + 1)) R,
          ballCapVolume N r 1 ‖x‖ ∂lebesgue (N + 1) := by
  have hi := ballPairNear_indicator_integrable (N + 1) R r
  calc
    _ = ∫ z, (ballPairNearSet (N + 1) R r).indicator (fun _ => (1 : ℝ)) z
        ∂((lebesgue (N + 1)).prod (lebesgue (N + 1))) :=
      (integral_indicator_one (ballPairNearSet_measurable (N + 1) R r)).symm
    _ = ∫ x, ∫ y, (ballPairNearSet (N + 1) R r).indicator (fun _ => (1 : ℝ)) (x, y)
        ∂lebesgue (N + 1) ∂lebesgue (N + 1) := integral_prod _ hi
    _ = ∫ x in Metric.ball (0 : Space (N + 1)) R,
        (lebesgue (N + 1)).real (Metric.ball (0 : Space (N + 1)) r ∩ Metric.ball x 1)
        ∂lebesgue (N + 1) := by
      simp_rw [ballPairNear_row]
      exact integral_indicator measurableSet_ball
    _ = _ := setIntegral_congr_fun measurableSet_ball
      (fun x _ => centered_ball_intersection_eq_cap N r x)

theorem ballPair_cap_radial_integrable (N : ℕ) (R r : ℝ) :
    IntegrableOn (fun x : Space (N + 1) => ballCapVolume N r 1 ‖x‖)
      (Metric.ball (0 : Space (N + 1)) R) (lebesgue (N + 1)) := by
  have hi := (ballPairNear_indicator_integrable (N + 1) R r).integral_prod_left
  have heq : (fun x : Space (N + 1) => ∫ y,
      (ballPairNearSet (N + 1) R r).indicator (fun _ => (1 : ℝ)) (x, y) ∂lebesgue (N + 1)) =
      (Metric.ball (0 : Space (N + 1)) R).indicator
        (fun x => ballCapVolume N r 1 ‖x‖) := by
    funext x
    rw [ballPairNear_row]
    by_cases hx : x ∈ Metric.ball (0 : Space (N + 1)) R
    · rw [indicator_of_mem hx, indicator_of_mem hx]
      exact centered_ball_intersection_eq_cap N r x
    · rw [indicator_of_notMem hx, indicator_of_notMem hx]
  rw [heq] at hi
  exact (integrable_indicator_iff measurableSet_ball).mp hi

theorem ballPairNear_eq_radial_cap (N : ℕ) (R r : ℝ) :
    ((lebesgue (N + 1)).prod (lebesgue (N + 1))).real
      (ballPairNearSet (N + 1) R r) =
      ((N + 1 : ℕ) : ℝ) * unitBallMass (N + 1) *
        ∫ s in Ioo (0 : ℝ) R, s ^ N * ballCapVolume N r 1 s := by
  let f : ℝ → ℝ := (Iio R).indicator (fun s => ballCapVolume N r 1 s)
  have hrepr : (Metric.ball (0 : Space (N + 1)) R).indicator
      (fun x => ballCapVolume N r 1 ‖x‖) = fun x => f ‖x‖ := by
    funext x
    simp only [f, indicator, Metric.mem_ball, dist_zero_right, mem_Iio]
  have hscalar : (∫ s in Ioi (0 : ℝ), s ^ N * f s) =
      ∫ s in Ioo (0 : ℝ) R, s ^ N * ballCapVolume N r 1 s := by
    have heq : (fun s => s ^ N * f s) =
        (Iio R).indicator (fun s => s ^ N * ballCapVolume N r 1 s) := by
      funext s
      by_cases hs : s ∈ Iio R
      · simp only [f, indicator_of_mem hs]
      · simp only [f, indicator_of_notMem hs, mul_zero]
    rw [heq, setIntegral_indicator measurableSet_Iio]
    have hset : Ioi (0 : ℝ) ∩ Iio R = Ioo (0 : ℝ) R := by ext s; simp
    rw [hset]
  rw [ballPairNear_eq_cap_integral, ← integral_indicator measurableSet_ball,
    hrepr, integral_fun_norm_addHaar (lebesgue (N + 1)) f]
  simp only [finrank_euclideanSpace_fin, Nat.add_sub_cancel, nsmul_eq_mul,
    smul_eq_mul, hscalar]
  change ((N + 1 : ℕ) : ℝ) * (unitBallMass (N + 1) *
    ∫ s in Ioo (0 : ℝ) R, s ^ N * ballCapVolume N r 1 s) = _
  ring

end TfcTf000.P2Mass
