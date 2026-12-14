import Conjectures.Tfc.RedRadiusCompactGraph.Basic
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

noncomputable section

open MeasureTheory Set Filter
open scoped ENNReal NNReal Topology Classical

namespace RedRadius

private def signedPow (r y : ℝ) : ℝ :=
  |y| ^ (r - 2) * y

private lemma signedPow_of_nonneg {r y : ℝ} (hr : 1 < r) (hy : 0 ≤ y) :
    signedPow r y = y ^ (r - 1) := by
  unfold signedPow
  rw [abs_of_nonneg hy]
  rcases eq_or_lt_of_le hy with rfl | hpos
  · rw [mul_zero, Real.zero_rpow (by linarith)]
  · conv_rhs => rw [show r - 1 = (r - 2) + 1 by ring]
    rw [Real.rpow_add hpos, Real.rpow_one]

private lemma abs_signedPow {r y : ℝ} (hr : 2 ≤ r) :
    |signedPow r y| = |y| ^ (r - 1) := by
  unfold signedPow
  rw [abs_mul, abs_of_nonneg (Real.rpow_nonneg (abs_nonneg y) _)]
  rcases eq_or_lt_of_le (abs_nonneg y) with h0 | hpos
  · rw [← h0, mul_zero, Real.zero_rpow (by linarith)]
  · conv_rhs => rw [show r - 1 = (r - 2) + 1 by ring]
    rw [Real.rpow_add hpos, Real.rpow_one]

private lemma hasDerivAt_abs_rpow_linear {r a b t : ℝ} (hr : 2 ≤ r) :
    HasDerivAt (fun s : ℝ => |a + s * b| ^ r) (r * signedPow r (a + t * b) * b) t := by
  let y := a + t * b
  have hlin : HasDerivAt (fun s : ℝ => a + s * b) b t := by
    simpa only [one_mul] using ((hasDerivAt_id' t).mul_const b).const_add a
  rcases lt_trichotomy y 0 with hneg | hzero | hpos
  · have hev : (fun s : ℝ => |a + s * b| ^ r) =ᶠ[𝓝 t] (fun s : ℝ => (-(a + s * b)) ^ r) := by
      have hopen : ∀ᶠ s in 𝓝 t, a + s * b < 0 :=
        hlin.continuousAt.eventually (gt_mem_nhds hneg)
      filter_upwards [hopen] with s hs
      rw [abs_of_neg hs]
    have hd : HasDerivAt (fun s : ℝ => (-(a + s * b)) ^ r)
        (r * (-y) ^ (r - 1) * (-b)) t := by
      have h1 := (hlin.neg).rpow_const (p := r) (Or.inl (neg_pos.mpr hneg).ne')
      exact h1.congr_deriv (by simp only [Pi.neg_apply, y]; ring)
    refine (hd.congr_of_eventuallyEq hev).congr_deriv ?_
    unfold signedPow
    rw [abs_of_neg hneg]
    have hpow : (-y) ^ (r - 1) = (-y) ^ (r - 2) * (-y) := by
      conv_lhs => rw [show r - 1 = (r - 2) + 1 by ring]
      rw [Real.rpow_add (neg_pos.mpr hneg), Real.rpow_one]
    rw [hpow]
    ring
  · have hzero' : r * signedPow r y * b = 0 := by
      simp [signedPow, hzero]
    rw [hzero']
    rw [hasDerivAt_iff_tendsto_slope_zero]
    have hzero_at : a + t * b = 0 := hzero
    have hfn : ∀ s : ℝ, s ≠ 0 →
        s⁻¹ • (|a + (t + s) * b| ^ r - |a + t * b| ^ r) =
          s⁻¹ * |s| ^ r * |b| ^ r := by
      intro s _
      have heq : a + (t + s) * b = s * b := by linarith
      rw [heq, hzero_at, abs_zero, Real.zero_rpow (by linarith), sub_zero, abs_mul,
        Real.mul_rpow (abs_nonneg s) (abs_nonneg b), smul_eq_mul, mul_assoc]
    have hlim : Tendsto (fun s : ℝ => s⁻¹ * |s| ^ r * |b| ^ r) (𝓝[≠] 0) (nhds 0) := by
      have hnorm : Tendsto (fun s : ℝ => |s| ^ (r - 1) * |b| ^ r) (𝓝 0) (nhds 0) := by
        have h1 : Tendsto (fun s : ℝ => |s| ^ (r - 1)) (𝓝 0) (nhds 0) := by
          have hc : Continuous (fun s : ℝ => |s| ^ (r - 1)) :=
            (Real.continuous_rpow_const (by linarith)).comp continuous_abs
          simpa [abs_zero, Real.zero_rpow (by linarith : r - 1 ≠ 0)] using hc.continuousAt (x := (0 : ℝ)) |>.tendsto
        simpa [zero_mul] using h1.mul_const (|b| ^ r)
      have hnorm' : Tendsto (fun s : ℝ => |s| ^ (r - 1) * |b| ^ r) (𝓝[≠] 0) (nhds 0) :=
        hnorm.mono_left nhdsWithin_le_nhds
      refine squeeze_zero_norm' ?_ hnorm'
      filter_upwards [self_mem_nhdsWithin] with s hs
      have hspos : 0 < |s| := abs_pos.mpr hs
      rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_inv,
        abs_of_nonneg (Real.rpow_nonneg (abs_nonneg s) _),
        abs_of_nonneg (Real.rpow_nonneg (abs_nonneg b) _)]
      have hsimp : |s|⁻¹ * |s| ^ r = |s| ^ (r - 1) := by
        conv_lhs => rw [show r = 1 + (r - 1) by ring, Real.rpow_add hspos, Real.rpow_one]
        rw [← mul_assoc, inv_mul_cancel₀ hspos.ne', one_mul]
      rw [hsimp]
    exact hlim.congr' (by filter_upwards [self_mem_nhdsWithin] with s hs; exact (hfn s hs).symm)
  · have hev : (fun s : ℝ => |a + s * b| ^ r) =ᶠ[𝓝 t] (fun s : ℝ => (a + s * b) ^ r) := by
      have hopen : ∀ᶠ s in 𝓝 t, 0 < a + s * b :=
        hlin.continuousAt.eventually (lt_mem_nhds hpos)
      filter_upwards [hopen] with s hs
      rw [abs_of_pos hs]
    have hd : HasDerivAt (fun s : ℝ => (a + s * b) ^ r) (r * y ^ (r - 1) * b) t := by
      exact (hlin.rpow_const (Or.inl hpos.ne')).congr_deriv (by dsimp only [y]; ring)
    refine (hd.congr_of_eventuallyEq hev).congr_deriv ?_
    rw [signedPow_of_nonneg (by linarith) hpos.le]

private lemma memLp_of_bounded_compact {φ : X → ℝ} {B R : ℝ} (hB : 0 ≤ B) (hR : 0 < R)
    (hmeas : Measurable φ) (hbd : ∀ x, |φ x| ≤ B) (hsupp : ∀ x, R < ‖x‖ → φ x = 0)
    {r : ℝ} (hr : 0 < r) : MemLp φ (ENNReal.ofReal r) μ := by
  have hint : Integrable (fun x : X => |φ x| ^ r) μ := by
    have hdom : Integrable (Set.indicator (Metric.closedBall (0 : X) R) (fun _ => B ^ r)) μ :=
      (integrableOn_const (hs := (isCompact_closedBall (0 : X) R).measure_lt_top.ne)).integrable_indicator
        measurableSet_closedBall
    refine hdom.mono' ((continuous_abs.measurable.comp hmeas).pow_const r).aestronglyMeasurable
      (Eventually.of_forall fun x => ?_)
    rw [Real.norm_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _)]
    by_cases hx : x ∈ Metric.closedBall (0 : X) R
    · rw [Set.indicator_of_mem hx]
      exact Real.rpow_le_rpow (abs_nonneg _) (hbd x) hr.le
    · rw [Set.indicator_of_notMem hx]
      have hgt : R < ‖x‖ := by
        rw [Metric.mem_closedBall, dist_zero_right] at hx
        exact lt_of_not_ge hx
      rw [hsupp x hgt, abs_zero, Real.zero_rpow hr.ne']
  exact memLp_of_integrable_rpow hr hmeas.aestronglyMeasurable hint

private lemma memLp2_of_bounded_compact {φ : X → ℝ} {B R : ℝ} (hB : 0 ≤ B) (hR : 0 < R)
    (hmeas : Measurable φ) (hbd : ∀ x, |φ x| ≤ B) (hsupp : ∀ x, R < ‖x‖ → φ x = 0) :
    MemLp φ 2 μ := by
  have h := memLp_of_bounded_compact hB hR hmeas hbd hsupp (r := 2) (by norm_num)
  simpa only [ENNReal.ofReal_ofNat] using h

private lemma rpow_sub_one_le_one_add_rpow {x q : ℝ} (hx : 0 ≤ x) (hq : 1 ≤ q) :
    x ^ (q - 1) ≤ 1 + x ^ q := by
  rcases le_or_gt x 1 with hx1 | hx1
  · have h1 : x ^ (q - 1) ≤ 1 := Real.rpow_le_one hx hx1 (by linarith)
    linarith [Real.rpow_nonneg hx q]
  · have h2 : x ^ (q - 1) ≤ x ^ q := Real.rpow_le_rpow_of_exponent_le hx1.le (by linarith)
    linarith

private lemma hasDerivAt_mass2 {u φ : X → ℝ} {B R : ℝ} (hB : 0 ≤ B) (hR : 0 < R)
    (hu2 : MemLp u 2 μ) (hmeas : Measurable φ) (hbd : ∀ x, |φ x| ≤ B)
    (hsupp : ∀ x, R < ‖x‖ → φ x = 0) :
    HasDerivAt (fun t : ℝ => mass2 (fun x => u x + t * φ x)) (2 * ∫ x : X, u x * φ x) 0 := by
  let bound : X → ℝ := fun x =>
    Set.indicator (Metric.closedBall (0 : X) R) (fun y => 2 * (|u y| + B) * B) x
  have hbound_int : Integrable bound μ := by
    have h1 : Integrable (Set.indicator (Metric.closedBall (0 : X) R) (fun _ => (1 : ℝ))) μ :=
      (integrableOn_const (hs := (isCompact_closedBall (0 : X) R).measure_lt_top.ne)).integrable_indicator
        measurableSet_closedBall
    have hsq := integrable_sq_of_memLp hu2
    have hdom : Integrable (fun x : X => (2 * B) * (|u x| ^ (2 : ℕ) +
        (1 + B) * Set.indicator (Metric.closedBall (0 : X) R) (fun _ => (1 : ℝ)) x)) μ :=
      (hsq.add (h1.const_mul (1 + B))).const_mul (2 * B)
    refine hdom.mono' ?_ (Eventually.of_forall fun x => ?_)
    · exact (((continuous_abs.comp_aestronglyMeasurable hu2.aestronglyMeasurable).add
        aestronglyMeasurable_const).const_mul 2 |>.mul_const B).indicator measurableSet_closedBall
    · by_cases hx : x ∈ Metric.closedBall (0 : X) R
      · simp only [bound, Set.indicator_of_mem hx]
        rw [Real.norm_of_nonneg (by positivity)]
        have hu_le : |u x| ≤ |u x| ^ (2 : ℕ) + 1 := by nlinarith [sq_nonneg (|u x| - 1)]
        nlinarith [sq_nonneg (|u x|)]
      · simp only [bound, Set.indicator_of_notMem hx, norm_zero, mul_zero, add_zero]
        positivity
  have hres := hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (s := Metric.ball (0 : ℝ) 1) (Metric.ball_mem_nhds 0 zero_lt_one)
    (F := fun t x => |u x + t * φ x| ^ (2 : ℕ))
    (F' := fun t x => 2 * (u x + t * φ x) * φ x)
    (bound := bound)
    (Eventually.of_forall fun t =>
      ((hu2.aestronglyMeasurable.add (hmeas.aestronglyMeasurable.const_mul t)).norm.pow 2).congr
        (Eventually.of_forall fun x => by simp [Real.norm_eq_abs]))
    (by simpa only [zero_mul, add_zero] using integrable_sq_of_memLp hu2)
    (by
      have h0 : (fun x => 2 * (u x + 0 * φ x) * φ x) = fun x => 2 * (u x * φ x) := by
        ext x; ring
      rw [h0]
      exact (hu2.aestronglyMeasurable.mul hmeas.aestronglyMeasurable).const_mul 2)
    (Eventually.of_forall fun x t ht => by
      rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs] at ht
      by_cases hx : x ∈ Metric.closedBall (0 : X) R
      · simp only [bound, Set.indicator_of_mem hx, Real.norm_eq_abs, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
        have h1 : |u x + t * φ x| ≤ |u x| + B := by
          calc |u x + t * φ x| ≤ |u x| + |t * φ x| := abs_add_le _ _
            _ = |u x| + |t| * |φ x| := by rw [abs_mul]
            _ ≤ |u x| + 1 * B := by gcongr; exact hbd x
            _ = |u x| + B := by ring
        have h2 : |φ x| ≤ B := hbd x
        nlinarith [abs_nonneg (u x), abs_nonneg (φ x)]
      · have hgt : R < ‖x‖ := by
          rw [Metric.mem_closedBall, dist_zero_right] at hx; exact lt_of_not_ge hx
        simp [bound, hx, hsupp x hgt])
    hbound_int
    (Eventually.of_forall fun x t _ => by
      have h := hasDerivAt_abs_rpow_linear (r := 2) (a := u x) (b := φ x) (t := t) le_rfl
      have hfun : (fun s : ℝ => |u x + s * φ x| ^ (2 : ℕ)) = fun s : ℝ => |u x + s * φ x| ^ (2 : ℝ) := by
        ext s; rw [Real.rpow_two]
      rw [hfun]
      convert h using 1
      unfold signedPow
      simp)
  have hderiv := hres.2
  have heq : (∫ x : X, 2 * (u x + 0 * φ x) * φ x) = 2 * ∫ x : X, u x * φ x := by
    rw [← integral_const_mul]
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    ring
  simpa only [mass2, heq] using hderiv

private lemma hasDerivAt_massQ {q : ℝ} (hq : q ∈ I) {u φ : X → ℝ} {B R : ℝ}
    (hB : 0 ≤ B) (hR : 0 < R) (hu2 : MemLp u 2 μ) (huq : MemLp u (ENNReal.ofReal q) μ)
    (hunn : ∀ᵐ x ∂μ, 0 ≤ u x) (hmeas : Measurable φ) (hbd : ∀ x, |φ x| ≤ B)
    (hsupp : ∀ x, R < ‖x‖ → φ x = 0) :
    HasDerivAt (fun t : ℝ => massQ q (fun x => u x + t * φ x))
      (q * ∫ x : X, (u x) ^ (q - 1) * φ x) 0 := by
  have hq2 : 2 ≤ q := (q_gt_two hq).le
  have hq1 : 1 ≤ q := by linarith
  let bound : X → ℝ := fun x =>
    Set.indicator (Metric.closedBall (0 : X) R) (fun y => q * (|u y| + B) ^ (q - 1) * B) x
  have hbound_int : Integrable bound μ := by
    have h1 : Integrable (Set.indicator (Metric.closedBall (0 : X) R) (fun _ => (1 : ℝ))) μ :=
      (integrableOn_const (hs := (isCompact_closedBall (0 : X) R).measure_lt_top.ne)).integrable_indicator
        measurableSet_closedBall
    have hintq := integrable_rpow_of_memLp (q_pos hq) huq
    have hdom : Integrable (fun x : X => (q * B * (2 : ℝ) ^ (q - 1)) *
        (|u x| ^ q + (1 + B ^ (q - 1)) * Set.indicator (Metric.closedBall (0 : X) R) (fun _ => (1 : ℝ)) x)) μ :=
      (hintq.add (h1.const_mul (1 + B ^ (q - 1)))).const_mul (q * B * (2 : ℝ) ^ (q - 1))
    refine hdom.mono' ?_ (Eventually.of_forall fun x => ?_)
    · exact ((((((continuous_abs.comp_aestronglyMeasurable hu2.aestronglyMeasurable).add
        aestronglyMeasurable_const).aemeasurable.pow_const (q - 1)).aestronglyMeasurable.const_mul q).mul_const B).indicator
        measurableSet_closedBall)
    · by_cases hx : x ∈ Metric.closedBall (0 : X) R
      · simp only [bound, Set.indicator_of_mem hx]
        rw [Real.norm_of_nonneg (by positivity)]
        have hadd : (|u x| + B) ^ (q - 1) ≤ (2 : ℝ) ^ (q - 1) * (|u x| ^ (q - 1) + B ^ (q - 1)) := by
          have hmax : |u x| + B ≤ 2 * max |u x| B := by linarith [le_max_left |u x| B, le_max_right |u x| B]
          have hm0 : 0 ≤ max |u x| B := le_max_of_le_left (abs_nonneg _)
          calc (|u x| + B) ^ (q - 1) ≤ (2 * max |u x| B) ^ (q - 1) :=
                Real.rpow_le_rpow (by positivity) hmax (by linarith)
            _ = (2 : ℝ) ^ (q - 1) * (max |u x| B) ^ (q - 1) := Real.mul_rpow (by norm_num) hm0
            _ ≤ (2 : ℝ) ^ (q - 1) * (|u x| ^ (q - 1) + B ^ (q - 1)) := by
                refine mul_le_mul_of_nonneg_left ?_ (by positivity)
                rcases le_total |u x| B with hle | hle
                · rw [max_eq_right hle]; linarith [Real.rpow_nonneg (abs_nonneg (u x)) (q - 1)]
                · rw [max_eq_left hle]; linarith [Real.rpow_nonneg hB (q - 1)]
        have hpow := rpow_sub_one_le_one_add_rpow (abs_nonneg (u x)) hq1
        have hstep : (|u x| + B) ^ (q - 1) ≤ (2 : ℝ) ^ (q - 1) * (|u x| ^ q + (1 + B ^ (q - 1))) := by
          calc (|u x| + B) ^ (q - 1) ≤ (2 : ℝ) ^ (q - 1) * (|u x| ^ (q - 1) + B ^ (q - 1)) := hadd
            _ ≤ (2 : ℝ) ^ (q - 1) * (|u x| ^ q + (1 + B ^ (q - 1))) := by
                refine mul_le_mul_of_nonneg_left (by linarith) (by positivity)
        have hqB : 0 ≤ q * B := mul_nonneg (q_pos hq).le hB
        calc q * (|u x| + B) ^ (q - 1) * B
            = (q * B) * (|u x| + B) ^ (q - 1) := by ring
          _ ≤ (q * B) * ((2 : ℝ) ^ (q - 1) * (|u x| ^ q + (1 + B ^ (q - 1)))) :=
              mul_le_mul_of_nonneg_left hstep hqB
          _ = q * B * (2 : ℝ) ^ (q - 1) * (|u x| ^ q + (1 + B ^ (q - 1)) * 1) := by ring
      · simp only [bound, Set.indicator_of_notMem hx, norm_zero, mul_zero, add_zero]
        have := q_pos hq
        positivity
  have hF'_meas : AEStronglyMeasurable (fun x : X => q * signedPow q (u x + 0 * φ x) * φ x) μ := by
    have hcon : (fun x : X => q * signedPow q (u x + 0 * φ x) * φ x) =
        fun x => q * (|u x| ^ (q - 2) * u x) * φ x := by
      ext x; simp [signedPow]
    rw [hcon]
    exact (((hu2.aestronglyMeasurable.norm.aemeasurable.pow_const (q - 2)).aestronglyMeasurable.mul
      hu2.aestronglyMeasurable).const_mul q).mul hmeas.aestronglyMeasurable |>.congr
        (Eventually.of_forall fun x => by simp [Real.norm_eq_abs])
  have hres := hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (s := Metric.ball (0 : ℝ) 1) (Metric.ball_mem_nhds 0 zero_lt_one)
    (F := fun t x => |u x + t * φ x| ^ q)
    (F' := fun t x => q * signedPow q (u x + t * φ x) * φ x)
    (bound := bound)
    (Eventually.of_forall fun t =>
      (((hu2.aestronglyMeasurable.add (hmeas.aestronglyMeasurable.const_mul t)).norm.aemeasurable.pow_const q).aestronglyMeasurable).congr
        (Eventually.of_forall fun x => by simp [Real.norm_eq_abs]))
    (by simpa only [zero_mul, add_zero] using integrable_rpow_of_memLp (q_pos hq) huq)
    hF'_meas
    (Eventually.of_forall fun x t ht => by
      rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs] at ht
      by_cases hx : x ∈ Metric.closedBall (0 : X) R
      · simp only [bound, Set.indicator_of_mem hx, Real.norm_eq_abs, abs_mul,
          abs_of_nonneg (q_pos hq).le, abs_signedPow hq2]
        have h1 : |u x + t * φ x| ≤ |u x| + B := by
          calc |u x + t * φ x| ≤ |u x| + |t * φ x| := abs_add_le _ _
            _ = |u x| + |t| * |φ x| := by rw [abs_mul]
            _ ≤ |u x| + 1 * B := by gcongr; exact hbd x
            _ = |u x| + B := by ring
        have hp : |u x + t * φ x| ^ (q - 1) ≤ (|u x| + B) ^ (q - 1) :=
          Real.rpow_le_rpow (abs_nonneg _) h1 (by linarith)
        have h2 : |φ x| ≤ B := hbd x
        have hqp := (q_pos hq).le
        exact mul_le_mul (mul_le_mul_of_nonneg_left hp hqp) h2 (abs_nonneg _) (by positivity)
      · have hgt : R < ‖x‖ := by
          rw [Metric.mem_closedBall, dist_zero_right] at hx; exact lt_of_not_ge hx
        simp [bound, hx, hsupp x hgt])
    hbound_int
    (Eventually.of_forall fun x t _ => hasDerivAt_abs_rpow_linear hq2)
  have heq : (∫ x : X, q * signedPow q (u x + 0 * φ x) * φ x) =
      q * ∫ x : X, (u x) ^ (q - 1) * φ x := by
    rw [← integral_const_mul]
    refine integral_congr_ae ?_
    filter_upwards [hunn] with x hx
    rw [zero_mul, add_zero, signedPow_of_nonneg (by linarith [q_gt_two hq]) hx, mul_assoc]
  simpa only [massQ, heq] using hres.2

private lemma hasDerivAt_D {q : ℝ} (hq : q ∈ I) {u φ : X → ℝ} {B R : ℝ}
    (hB : 0 ≤ B) (hR : 0 < R) (hu2 : MemLp u 2 μ) (huq : MemLp u (ENNReal.ofReal q) μ)
    (hunn : ∀ᵐ x ∂μ, 0 ≤ u x) (hmeas : Measurable φ) (hbd : ∀ x, |φ x| ≤ B)
    (hsupp : ∀ x, R < ‖x‖ → φ x = 0) :
    HasDerivAt (fun t : ℝ => D (fun x => u x + t * φ x))
      (12 * ∫ x : X, pot u x * (u x) ^ (5 : ℝ) * φ x) 0 := by
  have hφ2 := memLp2_of_bounded_compact hB hR hmeas hbd hsupp
  have hφq := memLp_of_bounded_compact hB hR hmeas hbd hsupp (q_pos hq)
  have hD_prod : ∀ t : ℝ, D (fun x => u x + t * φ x) =
      ∫ z : X × X, K (z.1 - z.2) * (|u z.1 + t * φ z.1| ^ (6 : ℝ) * |u z.2 + t * φ z.2| ^ (6 : ℝ))
        ∂(μ.prod μ) := fun t =>
    D_eq_prod (q_gt_nine hq).le (hu2.add (hφ2.const_mul t)) (huq.add (hφq.const_mul t))
  simp_rw [hD_prod]
  let Fdom : X → ℝ := fun x => (|u x| + |φ x|) ^ (5 : ℝ) * |φ x|
  let Gdom : X → ℝ := fun x => (|u x| + |φ x|) ^ (6 : ℝ)
  have hGdom_mem : MemLp Gdom tHLS μ := by
    rw [tHLS_eq]
    have hmeasG : AEStronglyMeasurable Gdom μ :=
      (((continuous_abs.comp_aestronglyMeasurable hu2.aestronglyMeasurable).add
        (continuous_abs.measurable.comp hmeas).aestronglyMeasurable).aemeasurable.pow_const 6).aestronglyMeasurable
    refine memLp_of_integrable_rpow (by norm_num) hmeasG ?_
    have hint_u9 : Integrable (fun x => |u x| ^ (9 : ℝ)) μ :=
      integrable_rpow_between (by norm_num) (q_gt_nine hq).le hu2 huq
    have hint_φ9 : Integrable (fun x => |φ x| ^ (9 : ℝ)) μ :=
      integrable_rpow_of_memLp (by norm_num) (memLp_of_bounded_compact hB hR hmeas hbd hsupp (by norm_num))
    have hdom9 : Integrable (fun x => (2 : ℝ) ^ (9 : ℝ) * (|u x| ^ (9 : ℝ) + |φ x| ^ (9 : ℝ))) μ :=
      (hint_u9.add hint_φ9).const_mul _
    refine hdom9.mono' (hmeasG.norm.aemeasurable.pow_const (3 / 2 : ℝ)).aestronglyMeasurable (Eventually.of_forall fun x => ?_)
    rw [Real.norm_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _),
      abs_of_nonneg (Real.rpow_nonneg (add_nonneg (abs_nonneg _) (abs_nonneg _)) _),
      ← Real.rpow_mul (add_nonneg (abs_nonneg _) (abs_nonneg _)), show (6 : ℝ) * (3 / 2 : ℝ) = 9 by norm_num]
    have hm : |u x| + |φ x| ≤ 2 * max |u x| |φ x| := by
      linarith [le_max_left |u x| |φ x|, le_max_right |u x| |φ x|]
    have hm0 : 0 ≤ max |u x| |φ x| := le_max_of_le_left (abs_nonneg _)
    calc (|u x| + |φ x|) ^ (9 : ℝ) ≤ (2 * max |u x| |φ x|) ^ (9 : ℝ) :=
          Real.rpow_le_rpow (by positivity) hm (by norm_num)
      _ = (2 : ℝ) ^ (9 : ℝ) * (max |u x| |φ x|) ^ (9 : ℝ) := Real.mul_rpow (by norm_num) hm0
      _ ≤ (2 : ℝ) ^ (9 : ℝ) * (|u x| ^ (9 : ℝ) + |φ x| ^ (9 : ℝ)) := by
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          rcases le_total |u x| |φ x| with hle | hle
          · rw [max_eq_right hle]; linarith [Real.rpow_nonneg (abs_nonneg (u x)) (9 : ℝ)]
          · rw [max_eq_left hle]; linarith [Real.rpow_nonneg (abs_nonneg (φ x)) (9 : ℝ)]
  have hFdom_mem : MemLp Fdom tHLS μ := by
    rw [tHLS_eq]
    have hmeasF : AEStronglyMeasurable Fdom μ :=
      ((((continuous_abs.comp_aestronglyMeasurable hu2.aestronglyMeasurable).add
        (continuous_abs.measurable.comp hmeas).aestronglyMeasurable).aemeasurable.pow_const 5).aestronglyMeasurable.mul
        (continuous_abs.measurable.comp hmeas).aestronglyMeasurable)
    refine memLp_of_integrable_rpow (by norm_num) hmeasF ?_
    have hint_u152 : Integrable (fun x => |u x| ^ (15 / 2 : ℝ)) μ :=
      integrable_rpow_between (by norm_num) (by linarith [q_gt_nine hq]) hu2 huq
    have hint_φ152 : Integrable (fun x => |φ x| ^ (15 / 2 : ℝ)) μ :=
      integrable_rpow_of_memLp (by norm_num) (memLp_of_bounded_compact hB hR hmeas hbd hsupp (by norm_num))
    have hdom152 : Integrable (fun x => B ^ (3 / 2 : ℝ) * (2 : ℝ) ^ (15 / 2 : ℝ) *
        (|u x| ^ (15 / 2 : ℝ) + |φ x| ^ (15 / 2 : ℝ))) μ :=
      (hint_u152.add hint_φ152).const_mul _
    refine hdom152.mono' (hmeasF.norm.aemeasurable.pow_const (3 / 2 : ℝ)).aestronglyMeasurable (Eventually.of_forall fun x => ?_)
    rw [Real.norm_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _),
      abs_of_nonneg (mul_nonneg (Real.rpow_nonneg (add_nonneg (abs_nonneg _) (abs_nonneg _)) _) (abs_nonneg _)),
      Real.mul_rpow (Real.rpow_nonneg (add_nonneg (abs_nonneg _) (abs_nonneg _)) _) (abs_nonneg _),
      ← Real.rpow_mul (add_nonneg (abs_nonneg _) (abs_nonneg _)), show (5 : ℝ) * (3 / 2 : ℝ) = 15 / 2 by norm_num]
    have hm : |u x| + |φ x| ≤ 2 * max |u x| |φ x| := by
      linarith [le_max_left |u x| |φ x|, le_max_right |u x| |φ x|]
    have hm0 : 0 ≤ max |u x| |φ x| := le_max_of_le_left (abs_nonneg _)
    have hφB : |φ x| ^ (3 / 2 : ℝ) ≤ B ^ (3 / 2 : ℝ) := Real.rpow_le_rpow (abs_nonneg _) (hbd x) (by norm_num)
    have h15 : (|u x| + |φ x|) ^ (15 / 2 : ℝ) ≤ (2 : ℝ) ^ (15 / 2 : ℝ) * (|u x| ^ (15 / 2 : ℝ) + |φ x| ^ (15 / 2 : ℝ)) := by
      calc (|u x| + |φ x|) ^ (15 / 2 : ℝ) ≤ (2 * max |u x| |φ x|) ^ (15 / 2 : ℝ) :=
            Real.rpow_le_rpow (by positivity) hm (by norm_num)
        _ = (2 : ℝ) ^ (15 / 2 : ℝ) * (max |u x| |φ x|) ^ (15 / 2 : ℝ) := Real.mul_rpow (by norm_num) hm0
        _ ≤ (2 : ℝ) ^ (15 / 2 : ℝ) * (|u x| ^ (15 / 2 : ℝ) + |φ x| ^ (15 / 2 : ℝ)) := by
            refine mul_le_mul_of_nonneg_left ?_ (by positivity)
            rcases le_total |u x| |φ x| with hle | hle
            · rw [max_eq_right hle]; linarith [Real.rpow_nonneg (abs_nonneg (u x)) (15 / 2 : ℝ)]
            · rw [max_eq_left hle]; linarith [Real.rpow_nonneg (abs_nonneg (φ x)) (15 / 2 : ℝ)]
    calc (|u x| + |φ x|) ^ (15 / 2 : ℝ) * |φ x| ^ (3 / 2 : ℝ)
        ≤ ((2 : ℝ) ^ (15 / 2 : ℝ) * (|u x| ^ (15 / 2 : ℝ) + |φ x| ^ (15 / 2 : ℝ))) * B ^ (3 / 2 : ℝ) :=
          mul_le_mul h15 hφB (Real.rpow_nonneg (abs_nonneg _) _) (by positivity)
      _ = B ^ (3 / 2 : ℝ) * (2 : ℝ) ^ (15 / 2 : ℝ) * (|u x| ^ (15 / 2 : ℝ) + |φ x| ^ (15 / 2 : ℝ)) := by ring
  have hprod_FG := (hls_spec hFdom_mem hGdom_mem).1
  have hprod_GF := (hls_spec hGdom_mem hFdom_mem).1
  let bound : X × X → ℝ := fun z =>
    6 * (K (z.1 - z.2) * (Fdom z.1 * Gdom z.2) + K (z.1 - z.2) * (Gdom z.1 * Fdom z.2))
  have hbound_int : Integrable bound (μ.prod μ) := (hprod_FG.add hprod_GF).const_mul 6
  let F' : ℝ → X × X → ℝ := fun t z =>
    K (z.1 - z.2) * (6 * signedPow 6 (u z.1 + t * φ z.1) * φ z.1 * |u z.2 + t * φ z.2| ^ (6 : ℝ) +
      |u z.1 + t * φ z.1| ^ (6 : ℝ) * (6 * signedPow 6 (u z.2 + t * φ z.2) * φ z.2))
  have hK_meas : Measurable (fun z : X × X => K (z.1 - z.2)) := by
    have hK : Measurable K := by
      unfold K
      refine Measurable.ite (measurableSet_eq_fun measurable_id measurable_const) measurable_const ?_
      exact measurable_const.mul (continuous_norm.measurable.pow_const ((1 : ℝ) - ((3 : ℕ) : ℝ)))
    exact hK.comp (measurable_fst.sub measurable_snd)
  have hF0'_meas : AEStronglyMeasurable (F' 0) (μ.prod μ) := by
    have hf1 : AEStronglyMeasurable (fun x : X => 6 * signedPow 6 (u x) * φ x) μ := by
      have hcon : (fun x : X => 6 * signedPow 6 (u x) * φ x) =
          fun x => 6 * (|u x| ^ (4 : ℝ) * u x) * φ x := by
        ext x; unfold signedPow; norm_num
      rw [hcon]
      exact (((hu2.aestronglyMeasurable.norm.aemeasurable.pow_const 4).aestronglyMeasurable.mul
        hu2.aestronglyMeasurable).const_mul 6).mul hmeas.aestronglyMeasurable |>.congr
          (Eventually.of_forall fun x => by simp [Real.norm_eq_abs])
    have hf2 : AEStronglyMeasurable (fun x : X => |u x| ^ (6 : ℝ)) μ :=
      (memLp_abs_pow_six (q_gt_nine hq).le hu2 huq).aestronglyMeasurable
    have h1 := (hf1.comp_fst (ν := μ)).mul (hf2.comp_snd (μ := μ))
    have h2 := (hf2.comp_fst (ν := μ)).mul (hf1.comp_snd (μ := μ))
    refine (hK_meas.aestronglyMeasurable.mul (h1.add h2)).congr (Eventually.of_forall fun z => ?_)
    simp only [F', zero_mul, add_zero, Pi.mul_apply, Pi.add_apply]
  have hres := hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (s := Metric.ball (0 : ℝ) 1) (Metric.ball_mem_nhds 0 zero_lt_one)
    (F := fun t z => K (z.1 - z.2) * (|u z.1 + t * φ z.1| ^ (6 : ℝ) * |u z.2 + t * φ z.2| ^ (6 : ℝ)))
    (F' := F')
    (bound := bound)
    (Eventually.of_forall fun t =>
      (hls_spec (memLp_abs_pow_six (q_gt_nine hq).le (hu2.add (hφ2.const_mul t)) (huq.add (hφq.const_mul t)))
        (memLp_abs_pow_six (q_gt_nine hq).le (hu2.add (hφ2.const_mul t)) (huq.add (hφq.const_mul t)))).1.aestronglyMeasurable)
    (by
      have hi := (hls_spec (memLp_abs_pow_six (q_gt_nine hq).le hu2 huq)
        (memLp_abs_pow_six (q_gt_nine hq).le hu2 huq)).1
      simpa only [zero_mul, add_zero] using hi)
    hF0'_meas
    (Eventually.of_forall fun z t ht => by
      rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs] at ht
      have hle_pt : ∀ x : X, |u x + t * φ x| ≤ |u x| + |φ x| := fun x => by
        calc |u x + t * φ x| ≤ |u x| + |t * φ x| := abs_add_le _ _
          _ = |u x| + |t| * |φ x| := by rw [abs_mul]
          _ ≤ |u x| + 1 * |φ x| := by gcongr
          _ = |u x| + |φ x| := by ring
      have hterm1 : |6 * signedPow 6 (u z.1 + t * φ z.1) * φ z.1 * |u z.2 + t * φ z.2| ^ (6 : ℝ)| ≤
          6 * (Fdom z.1 * Gdom z.2) := by
        rw [abs_mul, abs_mul, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 6),
          abs_signedPow (by norm_num), abs_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _),
          show (6 : ℝ) - 1 = 5 by norm_num]
        have h1 : |u z.1 + t * φ z.1| ^ (5 : ℝ) ≤ (|u z.1| + |φ z.1|) ^ (5 : ℝ) :=
          Real.rpow_le_rpow (abs_nonneg _) (hle_pt z.1) (by norm_num)
        have h2 : |u z.2 + t * φ z.2| ^ (6 : ℝ) ≤ Gdom z.2 :=
          Real.rpow_le_rpow (abs_nonneg _) (hle_pt z.2) (by norm_num)
        have h1' : |u z.1 + t * φ z.1| ^ (5 : ℝ) * |φ z.1| ≤ Fdom z.1 :=
          mul_le_mul_of_nonneg_right h1 (abs_nonneg _)
        have h3 := mul_le_mul h1' h2 (Real.rpow_nonneg (abs_nonneg _) _) (by positivity)
        linarith
      have hterm2 : |(|u z.1 + t * φ z.1| ^ (6 : ℝ) * (6 * signedPow 6 (u z.2 + t * φ z.2) * φ z.2))| ≤
          6 * (Gdom z.1 * Fdom z.2) := by
        rw [abs_mul, abs_mul, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 6),
          abs_signedPow (by norm_num), abs_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _),
          show (6 : ℝ) - 1 = 5 by norm_num]
        have h1 : |u z.1 + t * φ z.1| ^ (6 : ℝ) ≤ Gdom z.1 :=
          Real.rpow_le_rpow (abs_nonneg _) (hle_pt z.1) (by norm_num)
        have h2 : |u z.2 + t * φ z.2| ^ (5 : ℝ) ≤ (|u z.2| + |φ z.2|) ^ (5 : ℝ) :=
          Real.rpow_le_rpow (abs_nonneg _) (hle_pt z.2) (by norm_num)
        have h2' : |u z.2 + t * φ z.2| ^ (5 : ℝ) * |φ z.2| ≤ Fdom z.2 :=
          mul_le_mul_of_nonneg_right h2 (abs_nonneg _)
        have h3 := mul_le_mul h1 h2' (by positivity) (by positivity)
        linarith
      dsimp only [F', bound]
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (K_nonneg _)]
      have htri := abs_add_le
        (6 * signedPow 6 (u z.1 + t * φ z.1) * φ z.1 * |u z.2 + t * φ z.2| ^ (6 : ℝ))
        (|u z.1 + t * φ z.1| ^ (6 : ℝ) * (6 * signedPow 6 (u z.2 + t * φ z.2) * φ z.2))
      have hsum : |6 * signedPow 6 (u z.1 + t * φ z.1) * φ z.1 * |u z.2 + t * φ z.2| ^ (6 : ℝ) +
          |u z.1 + t * φ z.1| ^ (6 : ℝ) * (6 * signedPow 6 (u z.2 + t * φ z.2) * φ z.2)| ≤
          6 * (Fdom z.1 * Gdom z.2 + Gdom z.1 * Fdom z.2) := by linarith
      calc K (z.1 - z.2) * |6 * signedPow 6 (u z.1 + t * φ z.1) * φ z.1 * |u z.2 + t * φ z.2| ^ (6 : ℝ) +
            |u z.1 + t * φ z.1| ^ (6 : ℝ) * (6 * signedPow 6 (u z.2 + t * φ z.2) * φ z.2)|
          ≤ K (z.1 - z.2) * (6 * (Fdom z.1 * Gdom z.2 + Gdom z.1 * Fdom z.2)) :=
            mul_le_mul_of_nonneg_left hsum (K_nonneg _)
        _ = 6 * (K (z.1 - z.2) * (Fdom z.1 * Gdom z.2) + K (z.1 - z.2) * (Gdom z.1 * Fdom z.2)) := by ring)
    hbound_int
    (Eventually.of_forall fun z t _ => by
      have hd1 := hasDerivAt_abs_rpow_linear (r := 6) (a := u z.1) (b := φ z.1) (t := t) (by norm_num)
      have hd2 := hasDerivAt_abs_rpow_linear (r := 6) (a := u z.2) (b := φ z.2) (t := t) (by norm_num)
      exact (hd1.mul hd2).const_mul (K (z.1 - z.2)))
  -- Simplify integral of F' 0 using symmetry of K and Fubini
  have hu5φ_mem : MemLp (fun x : X => (u x) ^ (5 : ℝ) * φ x) tHLS μ := by
    refine hFdom_mem.mono' ?_ ?_
    · exact ((hu2.aestronglyMeasurable.aemeasurable.pow_const 5).aestronglyMeasurable.mul
        hmeas.aestronglyMeasurable)
    · filter_upwards [hunn] with x hx
      dsimp only [Fdom]
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (Real.rpow_nonneg hx _)]
      refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
      rw [abs_of_nonneg hx]
      exact Real.rpow_le_rpow hx (le_add_of_nonneg_right (abs_nonneg _)) (by norm_num)
  have hu6_mem := memLp_abs_pow_six (q_gt_nine hq).le hu2 huq
  have hint_half1 := (hls_spec hu5φ_mem hu6_mem).1
  have hint_half2 := (hls_spec hu6_mem hu5φ_mem).1
  have hae_prod : ∀ᵐ z ∂(μ.prod μ), 0 ≤ u z.1 ∧ 0 ≤ u z.2 :=
    (Measure.quasiMeasurePreserving_fst.ae hunn).and (Measure.quasiMeasurePreserving_snd.ae hunn)
  have hI_eq : ∫ z : X × X, F' 0 z ∂(μ.prod μ) = 12 * ∫ x : X, pot u x * (u x) ^ (5 : ℝ) * φ x := by
    have hsplit : ∫ z : X × X, F' 0 z ∂(μ.prod μ) =
        6 * (∫ z : X × X, K (z.1 - z.2) * (((u z.1) ^ (5 : ℝ) * φ z.1) * |u z.2| ^ (6 : ℝ)) ∂(μ.prod μ)) +
        6 * (∫ z : X × X, K (z.1 - z.2) * (|u z.1| ^ (6 : ℝ) * ((u z.2) ^ (5 : ℝ) * φ z.2)) ∂(μ.prod μ)) := by
      rw [← integral_const_mul, ← integral_const_mul, ← integral_add (hint_half1.const_mul 6) (hint_half2.const_mul 6)]
      refine integral_congr_ae ?_
      filter_upwards [hae_prod] with z ⟨h1, h2⟩
      dsimp only [F']
      simp only [zero_mul, add_zero, signedPow_of_nonneg (by norm_num : (1 : ℝ) < 6) h1,
        signedPow_of_nonneg (by norm_num : (1 : ℝ) < 6) h2, show (6 : ℝ) - 1 = 5 by norm_num]
      ring
    have hsymm : (∫ z : X × X, K (z.1 - z.2) * (|u z.1| ^ (6 : ℝ) * ((u z.2) ^ (5 : ℝ) * φ z.2)) ∂(μ.prod μ)) =
        ∫ z : X × X, K (z.1 - z.2) * (((u z.1) ^ (5 : ℝ) * φ z.1) * |u z.2| ^ (6 : ℝ)) ∂(μ.prod μ) := by
      rw [integral_prod_symm _ hint_half2, integral_prod _ hint_half1]
      refine integral_congr_ae (Eventually.of_forall fun x => ?_)
      dsimp only
      refine integral_congr_ae (Eventually.of_forall fun y => ?_)
      dsimp only
      rw [show K (y - x) = K (x - y) by rw [← neg_sub x y, K_symm]]
      ring
    have hfub : (∫ z : X × X, K (z.1 - z.2) * (((u z.1) ^ (5 : ℝ) * φ z.1) * |u z.2| ^ (6 : ℝ)) ∂(μ.prod μ)) =
        ∫ x : X, pot u x * (u x) ^ (5 : ℝ) * φ x := by
      rw [integral_prod _ hint_half1]
      refine integral_congr_ae (Eventually.of_forall fun x => ?_)
      dsimp only [pot]
      have hpull : (∫ y : X, K (x - y) * (((u x) ^ (5 : ℝ) * φ x) * |u y| ^ (6 : ℝ))) =
          ((u x) ^ (5 : ℝ) * φ x) * ∫ y : X, K (x - y) * |u y| ^ (6 : ℝ) := by
        rw [← integral_const_mul]
        refine integral_congr_ae (Eventually.of_forall fun y => ?_)
        dsimp only
        ring
      rw [hpull]
      ring
    rw [hsplit, hsymm, hfub]
    ring
  rw [← hI_eq]
  exact hres.2

theorem ground_of_minimizer {q : ℝ} (hq : q ∈ I) {u : X → ℝ}
    (hu_adm : admissible q u) (hu_nn : ∀ᵐ x ∂μ, 0 ≤ u x)
    (hu_min : ∀ w, admissible q w → E q u ≤ E q w) :
    ground q u := by
  refine ⟨hu_adm, hu_nn, ?_, hu_min⟩
  have hu2 := hu_adm.1
  have huq := hu_adm.2.1
  have hnz := hu_adm.2.2.1
  have hP := hu_adm.2.2.2
  have hCpos : 0 < C q u := C_pos hq hu2 hnz
  have hDpos : 0 < D u := D_pos (q_gt_nine hq).le hu2 huq hnz
  have hD9 : D u = 9 * C q u := D_eq_nine_C_of_P_zero hP
  -- Step 1: First variation vanishes for every measurable bounded compactly supported φ
  have hvar : ∀ (φ : X → ℝ) (B R : ℝ), 0 ≤ B → 0 < R → Measurable φ →
      (∀ x, |φ x| ≤ B) → (∀ x, R < ‖x‖ → φ x = 0) →
      ∫ x : X, (u x + (u x) ^ (q - 1)) * φ x =
        ∫ x : X, pot u x * (u x) ^ (5 : ℝ) * φ x := by
    intro φ B R hB hR hmeas hbd hsupp
    have hφ2 := memLp2_of_bounded_compact hB hR hmeas hbd hsupp
    have hφq := memLp_of_bounded_compact hB hR hmeas hbd hsupp (q_pos hq)
    have hd2 := hasDerivAt_mass2 hB hR hu2 hmeas hbd hsupp
    have hdq := hasDerivAt_massQ hq hB hR hu2 huq hu_nn hmeas hbd hsupp
    have hdC : HasDerivAt (fun t : ℝ => C q (fun x => u x + t * φ x))
        ((2 * ∫ x : X, u x * φ x) / 2 + (q * ∫ x : X, (u x) ^ (q - 1) * φ x) / q) 0 := by
      unfold C
      exact (hd2.div_const 2).add (hdq.div_const q)
    have hdC_simp : (2 * ∫ x : X, u x * φ x) / 2 + (q * ∫ x : X, (u x) ^ (q - 1) * φ x) / q =
        (∫ x : X, u x * φ x) + ∫ x : X, (u x) ^ (q - 1) * φ x := by
      have hqne : q ≠ 0 := (q_pos hq).ne'
      field_simp [hqne]
    rw [hdC_simp] at hdC
    have hdD := hasDerivAt_D hq hB hR hu2 huq hu_nn hmeas hbd hsupp
    have hC0 : C q (fun x => u x + 0 * φ x) = C q u := by simp
    have hD0 : D (fun x => u x + 0 * φ x) = D u := by simp
    have hdJ : HasDerivAt (fun t : ℝ => J q (fun x => u x + t * φ x))
        ((((729 / 4 : ℝ) * (4 * (C q u) ^ 3 * ((∫ x : X, u x * φ x) + ∫ x : X, (u x) ^ (q - 1) * φ x))) * (D u) ^ 3 -
          ((729 / 4 : ℝ) * (C q u) ^ 4) * (3 * (D u) ^ 2 * (12 * ∫ x : X, pot u x * (u x) ^ (5 : ℝ) * φ x))) /
          ((D u) ^ 3) ^ 2) 0 := by
      unfold J
      have hnum : HasDerivAt (fun t : ℝ => (729 / 4 : ℝ) * (C q (fun x => u x + t * φ x)) ^ 4)
          ((729 / 4 : ℝ) * (4 * (C q u) ^ 3 * ((∫ x : X, u x * φ x) + ∫ x : X, (u x) ^ (q - 1) * φ x))) 0 :=
        ((hdC.pow 4).const_mul (729 / 4 : ℝ)).congr_deriv (by rw [hC0]; norm_num)
      have hden : HasDerivAt (fun t : ℝ => (D (fun x => u x + t * φ x)) ^ 3)
          (3 * (D u) ^ 2 * (12 * ∫ x : X, pot u x * (u x) ^ (5 : ℝ) * φ x)) 0 :=
        (hdD.pow 3).congr_deriv (by rw [hD0]; norm_num)
      have hres := hnum.div hden (by rw [hD0]; exact (pow_pos hDpos 3).ne')
      exact hres.congr_deriv (by rw [hC0, hD0])
    have hlocMin : IsLocalMin (fun t : ℝ => J q (fun x => u x + t * φ x)) 0 := by
      have hDcont : ContinuousAt (fun t : ℝ => D (fun x => u x + t * φ x)) 0 := hdD.continuousAt
      have hev : ∀ᶠ t in 𝓝 (0 : ℝ), 0 < D (fun x => u x + t * φ x) :=
        hDcont.eventually (lt_mem_nhds (by simpa [hD0] using hDpos))
      filter_upwards [hev] with t htD
      have htnz : ¬ ((fun x => u x + t * φ x) =ᵐ[μ] (fun _ => (0 : ℝ))) := by
        intro hz
        have h0 : D (fun x => u x + t * φ x) = 0 := by
          rw [D_congr_ae hz]; unfold D pot; simp
        linarith
      have ht2 : MemLp (fun x => u x + t * φ x) 2 μ := hu2.add (hφ2.const_mul t)
      have htq : MemLp (fun x => u x + t * φ x) (ENNReal.ofReal q) μ := huq.add (hφq.const_mul t)
      have hle : E q u ≤ J q (fun x => u x + t * φ x) := by
        rw [← E_restore_eq_J hq ht2 htq htnz]
        exact hu_min _ (admissible_restore hq ht2 htq htnz)
      simpa only [hC0, hD0, J, E_eq_J_of_P_zero hCpos hP] using hle
    have hderiv0 : (((729 / 4 : ℝ) * (4 * (C q u) ^ 3 * ((∫ x : X, u x * φ x) + ∫ x : X, (u x) ^ (q - 1) * φ x))) * (D u) ^ 3 -
          ((729 / 4 : ℝ) * (C q u) ^ 4) * (3 * (D u) ^ 2 * (12 * ∫ x : X, pot u x * (u x) ^ (5 : ℝ) * φ x))) /
          ((D u) ^ 3) ^ 2 = 0 := by
      rw [← hdJ.deriv]
      exact hlocMin.deriv_eq_zero
    have hnum0 : ((729 / 4 : ℝ) * (4 * (C q u) ^ 3 * ((∫ x : X, u x * φ x) + ∫ x : X, (u x) ^ (q - 1) * φ x))) * (D u) ^ 3 -
        ((729 / 4 : ℝ) * (C q u) ^ 4) * (3 * (D u) ^ 2 * (12 * ∫ x : X, pot u x * (u x) ^ (5 : ℝ) * φ x)) = 0 :=
      (div_eq_zero_iff.mp hderiv0).resolve_right (by positivity)
    rw [hD9] at hnum0
    have hfact : (729 / 4 : ℝ) * 2916 * (C q u) ^ 6 *
        (((∫ x : X, u x * φ x) + ∫ x : X, (u x) ^ (q - 1) * φ x) -
          ∫ x : X, pot u x * (u x) ^ (5 : ℝ) * φ x) = 0 := by
      linarith
    have hcoeff_ne : (729 / 4 : ℝ) * 2916 * (C q u) ^ 6 ≠ 0 := by positivity
    have hdiff0 : ((∫ x : X, u x * φ x) + ∫ x : X, (u x) ^ (q - 1) * φ x) -
        ∫ x : X, pot u x * (u x) ^ (5 : ℝ) * φ x = 0 :=
      (mul_eq_zero.mp hfact).resolve_left hcoeff_ne
    -- Merge the two integrals on the left
    have hint1 : Integrable (fun x : X => u x * φ x) μ := by
      have h := (hasDerivAt_mass2 hB hR hu2 hmeas hbd hsupp)
      have h1 : Integrable (Set.indicator (Metric.closedBall (0 : X) R) (fun _ => (1 : ℝ))) μ :=
        (integrableOn_const (hs := (isCompact_closedBall (0 : X) R).measure_lt_top.ne)).integrable_indicator
          measurableSet_closedBall
      refine ((integrable_sq_of_memLp hu2).add h1 |>.const_mul B).mono'
        (hu2.aestronglyMeasurable.mul hmeas.aestronglyMeasurable) (Eventually.of_forall fun x => ?_)
      rw [Real.norm_eq_abs, abs_mul]
      by_cases hx : x ∈ Metric.closedBall (0 : X) R
      · rw [Pi.add_apply, Set.indicator_of_mem hx]
        have hu_le : |u x| ≤ |u x| ^ (2 : ℕ) + 1 := by nlinarith [sq_nonneg (|u x| - 1)]
        have := hbd x
        nlinarith [abs_nonneg (u x), abs_nonneg (φ x)]
      · have hgt : R < ‖x‖ := by rw [Metric.mem_closedBall, dist_zero_right] at hx; exact lt_of_not_ge hx
        simp [hsupp x hgt, hx]
        positivity
    have hint2 : Integrable (fun x : X => (u x) ^ (q - 1) * φ x) μ := by
      have h1 : Integrable (Set.indicator (Metric.closedBall (0 : X) R) (fun _ => (1 : ℝ))) μ :=
        (integrableOn_const (hs := (isCompact_closedBall (0 : X) R).measure_lt_top.ne)).integrable_indicator
          measurableSet_closedBall
      refine (((integrable_rpow_of_memLp (q_pos hq) huq).add h1).const_mul B).mono'
        ((hu2.aestronglyMeasurable.aemeasurable.pow_const (q - 1)).aestronglyMeasurable.mul
          hmeas.aestronglyMeasurable) ?_
      filter_upwards [hu_nn] with x hxnn
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (Real.rpow_nonneg hxnn _)]
      by_cases hx : x ∈ Metric.closedBall (0 : X) R
      · rw [Pi.add_apply, Set.indicator_of_mem hx]
        have hle := rpow_sub_one_le_one_add_rpow (q := q) hxnn (by linarith [q_gt_two hq])
        rw [abs_of_nonneg hxnn]
        have := hbd x
        nlinarith [Real.rpow_nonneg hxnn (q - 1), abs_nonneg (φ x)]
      · have hgt : R < ‖x‖ := by rw [Metric.mem_closedBall, dist_zero_right] at hx; exact lt_of_not_ge hx
        simp [hsupp x hgt, hx]
        positivity
    have hmerge : (∫ x : X, u x * φ x) + ∫ x : X, (u x) ^ (q - 1) * φ x =
        ∫ x : X, (u x + (u x) ^ (q - 1)) * φ x := by
      rw [← integral_add hint1 hint2]
      refine integral_congr_ae (Eventually.of_forall fun x => ?_)
      ring
    linarith
  -- Step 2: Deduce a.e. equality by testing sign of residual on closedBall 0 (n + 1)
  let res : X → ℝ := fun x => u x + (u x) ^ (q - 1) - pot u x * (u x) ^ (5 : ℝ)
  have hres_meas : AEStronglyMeasurable res μ := by
    have hpot_meas : AEStronglyMeasurable (pot u) μ := by
      have hint := (hls_spec (memLp_abs_pow_six (q_gt_nine hq).le hu2 huq)
        (memLp_abs_pow_six (q_gt_nine hq).le hu2 huq)).1
      have hK : Measurable K := by
        unfold K
        refine Measurable.ite (measurableSet_eq_fun measurable_id measurable_const) measurable_const ?_
        exact measurable_const.mul (continuous_norm.measurable.pow_const ((1 : ℝ) - ((3 : ℕ) : ℝ)))
      have hprod_m : AEStronglyMeasurable (fun z : X × X => K (z.1 - z.2) * |u z.2| ^ (6 : ℝ)) (μ.prod μ) :=
        (hK.comp (measurable_fst.sub measurable_snd)).aestronglyMeasurable.mul
          ((memLp_abs_pow_six (q_gt_nine hq).le hu2 huq).aestronglyMeasurable.comp_snd (μ := μ))
      exact hprod_m.integral_prod_right'
    exact (hu2.aestronglyMeasurable.add
      (hu2.aestronglyMeasurable.aemeasurable.pow_const (q - 1)).aestronglyMeasurable).sub
      (hpot_meas.mul (hu2.aestronglyMeasurable.aemeasurable.pow_const 5).aestronglyMeasurable)
  obtain ⟨res₀, hres₀_meas, hres_ae⟩ := hres_meas
  have hzero_ball : ∀ n : ℕ, ∀ᵐ x ∂μ, x ∈ Metric.closedBall (0 : X) (n + 1 : ℝ) → res x = 0 := by
    intro n
    let R : ℝ := (n + 1 : ℝ)
    have hR : 0 < R := by positivity
    let φ : X → ℝ := fun x =>
      if x ∈ Metric.closedBall (0 : X) R then (if 0 ≤ res₀ x then (1 : ℝ) else -1) else 0
    have hφ_meas : Measurable φ :=
      Measurable.ite measurableSet_closedBall
        (Measurable.ite (measurableSet_le measurable_const hres₀_meas.measurable) measurable_const measurable_const)
        measurable_const
    have hφ_bd : ∀ x, |φ x| ≤ 1 := by
      intro x; dsimp only [φ]; split_ifs <;> norm_num
    have hφ_supp : ∀ x, R < ‖x‖ → φ x = 0 := by
      intro x hx
      have hnot : x ∉ Metric.closedBall (0 : X) R := by
        rw [Metric.mem_closedBall, dist_zero_right]; linarith
      dsimp only [φ]
      exact ite_eq_right_iff.mpr fun h => absurd h hnot
    have heq := hvar φ 1 R zero_le_one hR hφ_meas hφ_bd hφ_supp
    have hint_lhs : Integrable (fun x : X => (u x + (u x) ^ (q - 1)) * φ x) μ := by
      have h1 : Integrable (Set.indicator (Metric.closedBall (0 : X) R) (fun _ => (1 : ℝ))) μ :=
        (integrableOn_const (hs := (isCompact_closedBall (0 : X) R).measure_lt_top.ne)).integrable_indicator
          measurableSet_closedBall
      refine ((integrable_sq_of_memLp hu2).add ((integrable_rpow_of_memLp (q_pos hq) huq).add (h1.const_mul 2))).mono'
        ((hu2.aestronglyMeasurable.add (hu2.aestronglyMeasurable.aemeasurable.pow_const (q - 1)).aestronglyMeasurable).mul
          hφ_meas.aestronglyMeasurable) ?_
      filter_upwards [hu_nn] with x hxnn
      rw [Real.norm_eq_abs, abs_mul]
      by_cases hx : x ∈ Metric.closedBall (0 : X) R
      · rw [Pi.add_apply, Pi.add_apply, Set.indicator_of_mem hx]
        have h1' : |u x| ≤ |u x| ^ (2 : ℕ) + 1 := by nlinarith [sq_nonneg (|u x| - 1)]
        have h2' := rpow_sub_one_le_one_add_rpow (q := q) hxnn (by linarith [q_gt_two hq])
        have hadd : |u x + (u x) ^ (q - 1)| ≤ |u x| ^ (2 : ℕ) + |u x| ^ q + 2 := by
          rw [abs_of_nonneg (add_nonneg hxnn (Real.rpow_nonneg hxnn _)), abs_of_nonneg hxnn]
          rw [abs_of_nonneg hxnn] at h1'
          linarith
        have hφ1 := hφ_bd x
        nlinarith [abs_nonneg (φ x), abs_nonneg (u x + (u x) ^ (q - 1))]
      · have hgt : R < ‖x‖ := by rw [Metric.mem_closedBall, dist_zero_right] at hx; exact lt_of_not_ge hx
        simp [hφ_supp x hgt, hx]
        positivity
    have hint_rhs : Integrable (fun x : X => pot u x * (u x) ^ (5 : ℝ) * φ x) μ := by
      have hu5φ : MemLp (fun x : X => (u x) ^ (5 : ℝ) * φ x) tHLS μ := by
        rw [tHLS_eq]
        refine memLp_of_integrable_rpow (by norm_num)
          ((hu2.aestronglyMeasurable.aemeasurable.pow_const 5).aestronglyMeasurable.mul hφ_meas.aestronglyMeasurable) ?_
        have hint152 : Integrable (fun x => |u x| ^ (15 / 2 : ℝ)) μ :=
          integrable_rpow_between (by norm_num) (by linarith [q_gt_nine hq]) hu2 huq
        refine hint152.mono'
          ((((hu2.aestronglyMeasurable.aemeasurable.pow_const 5).aestronglyMeasurable.mul
            hφ_meas.aestronglyMeasurable).norm.aemeasurable.pow_const (3 / 2 : ℝ)).aestronglyMeasurable.congr
            (Eventually.of_forall fun x => by simp [Real.norm_eq_abs])) ?_
        filter_upwards [hu_nn] with x hxnn
        rw [Real.norm_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _), abs_mul,
          abs_of_nonneg (Real.rpow_nonneg hxnn _), Real.mul_rpow (Real.rpow_nonneg hxnn _) (abs_nonneg _),
          ← Real.rpow_mul hxnn, show (5 : ℝ) * (3 / 2 : ℝ) = 15 / 2 by norm_num, abs_of_nonneg hxnn]
        have hφp : |φ x| ^ (3 / 2 : ℝ) ≤ 1 := Real.rpow_le_one (abs_nonneg _) (hφ_bd x) (by norm_num)
        nlinarith [Real.rpow_nonneg hxnn (15 / 2 : ℝ)]
      have hprod := (hls_spec hu5φ (memLp_abs_pow_six (q_gt_nine hq).le hu2 huq)).1
      have hiter := hprod.integral_prod_left
      refine hiter.congr (Eventually.of_forall fun x => ?_)
      change (∫ y : X, K (x - y) * (((u x) ^ (5 : ℝ) * φ x) * |u y| ^ (6 : ℝ))) =
          pot u x * (u x) ^ (5 : ℝ) * φ x
      unfold pot
      have hpull : (∫ y : X, K (x - y) * (((u x) ^ (5 : ℝ) * φ x) * |u y| ^ (6 : ℝ))) =
          ((u x) ^ (5 : ℝ) * φ x) * ∫ y : X, K (x - y) * |u y| ^ (6 : ℝ) := by
        rw [← integral_const_mul]
        refine integral_congr_ae (Eventually.of_forall fun y => ?_)
        dsimp only
        ring
      rw [hpull]; ring
    have hint_diff : Integrable (fun x : X => res x * φ x) μ := by
      refine (hint_lhs.sub hint_rhs).congr (Eventually.of_forall fun x => ?_)
      simp only [Pi.sub_apply, res]; ring
    have hzero_int : ∫ x : X, res x * φ x = 0 := by
      have h1 : ∫ x : X, res x * φ x =
          (∫ x : X, (u x + (u x) ^ (q - 1)) * φ x) - ∫ x : X, pot u x * (u x) ^ (5 : ℝ) * φ x := by
        rw [← integral_sub hint_lhs hint_rhs]
        refine integral_congr_ae (Eventually.of_forall fun x => ?_)
        dsimp only [res]; ring
      linarith
    have hnn_ae : ∀ᵐ x ∂μ, 0 ≤ res x * φ x := by
      filter_upwards [hres_ae] with x hx
      rw [hx]
      dsimp only [φ]
      split_ifs with hball hsign
      · linarith
      · linarith
      · simp
    have hae0 : (fun x : X => res x * φ x) =ᵐ[μ] 0 :=
      (integral_eq_zero_iff_of_nonneg_ae hnn_ae hint_diff).1 hzero_int
    filter_upwards [hae0, hres_ae] with x hx0 hxeq hmem
    have hmul : res x * φ x = 0 := hx0
    have hφne : φ x ≠ 0 := by
      dsimp only [φ]
      rw [ite_eq_left_iff.mpr fun h => absurd hmem h]
      split_ifs <;> norm_num
    exact (mul_eq_zero.mp hmul).resolve_right hφne
  filter_upwards [ae_all_iff.mpr hzero_ball] with x hx
  have hmem : x ∈ Metric.closedBall (0 : X) ((Nat.ceil ‖x‖ : ℕ) + 1 : ℝ) := by
    rw [Metric.mem_closedBall, dist_zero_right]
    linarith [Nat.le_ceil ‖x‖]
  have hres0 := hx (Nat.ceil ‖x‖) hmem
  dsimp only [res] at hres0
  have h61 : (6 : ℝ) - 1 = 5 := by norm_num
  rw [h61]
  linarith

end RedRadius
