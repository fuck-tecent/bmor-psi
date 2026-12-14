import Conjectures.Tfc.Tf006.P2FractionalTraceKernelIncrement
import Conjectures.Tfc.Tf006.P2FractionalEnergySpatialTail
import Conjectures.Tfc.Tf000.Covariance
import Mathlib.Tactic

-- Ported from the official TFC Apache-2.0 4.32.1 reference archive
-- (commit 243c7a8980cd5688cb28803d8a461ec88d290945) to the 4.36.0 toolchain.

/-!
# The actual weighted Riesz increment needed by the source Holder bootstrap

F044 / TF006. The complete difference is weighted before it is integrated.
A uniform unit-direction near/far bound precedes genuine positive Haar
scaling. The true Gamma coefficient and every N>=1 are retained. The old
public norm-power tail integrability is reused; no private proof is copied.
This is the alpha+beta<1 producer branch, not original trace C1 regularity.
-/

noncomputable section
open MeasureTheory MeasureTheory.Measure Set Filter
open scoped Topology

namespace TfcTf000.P2Fractional

def weightedRieszKernelIncrement (N : ℕ) (alpha beta : ℝ) (h x : Space N) : ℝ :=
  ‖rieszKernelIncrement N alpha h x‖ * ‖x‖ ^ beta

def traceWeightedIncrementCoefficient (N : ℕ) (alpha beta : ℝ) : ℝ :=
  1 + 2 * (2 : ℝ) ^ beta *
    (∫ x in Metric.ball (0 : Space N) 4, rieszKernel N alpha x ∂lebesgue N) +
      energySpatialTailCoefficient N alpha *
        (∫ x in (Metric.closedBall (0 : Space N) 1)ᶜ,
          ‖x‖ ^ (alpha - (N : ℝ) - 1 + beta) ∂lebesgue N)

private theorem traceWeightedIncrementCoefficient_pos {N : ℕ} {alpha beta : ℝ}
    (ha : 0 < alpha) (haN : alpha < (N : ℝ)) :
    0 < traceWeightedIncrementCoefficient N alpha beta := by
  have hK : 0 ≤ ∫ x in Metric.ball (0 : Space N) 4,
      rieszKernel N alpha x ∂lebesgue N :=
    integral_nonneg (fun x => rieszKernel_nonneg ha haN x)
  have hP : 0 ≤ ∫ x in (Metric.closedBall (0 : Space N) 1)ᶜ,
      ‖x‖ ^ (alpha - (N : ℝ) - 1 + beta) ∂lebesgue N :=
    integral_nonneg (fun x => Real.rpow_nonneg (norm_nonneg x) _)
  have hc : 0 ≤ energySpatialTailCoefficient N alpha := by
    unfold energySpatialTailCoefficient
    exact mul_nonneg (mul_nonneg (rieszConstant_pos ha haN).le (by linarith))
      (Real.rpow_nonneg (by norm_num) _)
  unfold traceWeightedIncrementCoefficient
  have hnear : 0 ≤ 2 * (2 : ℝ) ^ beta *
      (∫ x in Metric.ball (0 : Space N) 4, rieszKernel N alpha x ∂lebesgue N) :=
    mul_nonneg (mul_nonneg (by norm_num) (Real.rpow_nonneg (by norm_num) _)) hK
  have hfar := mul_nonneg hc hP
  linarith

/-- Genuine positive-space scaling of the actual weighted complete difference. -/
theorem weightedRieszKernelIncrement_smul {N : ℕ} (alpha beta : ℝ)
    {t : ℝ} (ht : 0 < t) (h x : Space N) :
    weightedRieszKernelIncrement N alpha beta (t • h) (t • x) =
      t ^ (alpha - (N : ℝ) + beta) * weightedRieszKernelIncrement N alpha beta h x := by
  have hd : rieszKernelIncrement N alpha (t • h) (t • x) =
      t ^ (alpha - (N : ℝ)) * rieszKernelIncrement N alpha h x := by
    unfold rieszKernelIncrement
    rw [← smul_add, rieszKernel_smul alpha ht, rieszKernel_smul alpha ht]
    ring
  calc
    _ = (t ^ (alpha - (N : ℝ)) * ‖rieszKernelIncrement N alpha h x‖) *
        (t ^ beta * ‖x‖ ^ beta) := by
      unfold weightedRieszKernelIncrement
      rw [hd, norm_mul, Real.norm_of_nonneg (Real.rpow_nonneg ht.le _),
        norm_smul, (Real.norm_eq_abs t), abs_of_pos ht,
        Real.mul_rpow ht.le (norm_nonneg x)]
    _ = (t ^ (alpha - (N : ℝ)) * t ^ beta) *
        (‖rieszKernelIncrement N alpha h x‖ * ‖x‖ ^ beta) := by ring
    _ = _ := by
      change (t ^ (alpha - (N : ℝ)) * t ^ beta) *
        (‖rieszKernelIncrement N alpha h x‖ * ‖x‖ ^ beta) = _
      rw [← Real.rpow_add ht]
      rfl

private theorem weightedRieszKernelIncrement_unit_bound {N : ℕ} (hN : 1 ≤ N)
    {alpha beta : ℝ} (ha : 0 < alpha) (haN : alpha < (N : ℝ))
    (hb : 0 ≤ beta) (hab : alpha + beta < 1) (theta : Space N) (htheta : ‖theta‖ = 1) :
    Integrable (weightedRieszKernelIncrement N alpha beta theta) (lebesgue N) ∧
      (∫ x, weightedRieszKernelIncrement N alpha beta theta x ∂lebesgue N) ≤
        traceWeightedIncrementCoefficient N alpha beta := by
  letI : (lebesgue N).IsAddHaarMeasure := by unfold lebesgue; infer_instance
  let Q : Space N → ℝ := (Metric.ball 0 4).indicator (rieszKernel N alpha)
  let P : Space N → ℝ := (Metric.closedBall 0 1)ᶜ |>.indicator
    (fun x : Space N => ‖x‖ ^ (alpha - (N : ℝ) - 1 + beta))
  let b : ℝ := (2 : ℝ) ^ beta
  let C : ℝ := energySpatialTailCoefficient N alpha
  let H : Space N → ℝ := fun x => b * (Q (x + theta) + Q x) + C * P x
  have hQ : Integrable Q (lebesgue N) :=
    (rieszKernel_integrableOn_ball hN ha haN 4).integrable_indicator measurableSet_ball
  have hP : Integrable P (lebesgue N) :=
    (norm_rpow_spatial_tail_integrable hN (by norm_num : (0 : ℝ) < 1)
      (by linarith : (N : ℝ) + (alpha - (N : ℝ) - 1 + beta) < 0)).integrable_indicator
        measurableSet_closedBall.compl
  have hQshift := hQ.comp_add_right theta
  have hB : Integrable (fun x => b * (Q (x + theta) + Q x)) (lebesgue N) := by
    convert (hQshift.add hQ).const_mul b using 1 <;> rfl
  have hCP : Integrable (fun x => C * P x) (lebesgue N) := hP.const_mul C
  have hH : Integrable H (lebesgue N) := by
    convert hB.add hCP using 1 <;> rfl
  have hb0 : 0 ≤ b := Real.rpow_nonneg (by norm_num) _
  have hC0 : 0 ≤ C := by
    dsimp [C, energySpatialTailCoefficient]
    exact mul_nonneg (mul_nonneg (rieszConstant_pos ha haN).le (by linarith))
      (Real.rpow_nonneg (by norm_num) _)
  have hQ0 : ∀ x, 0 ≤ Q x := by
    intro x
    by_cases hx : x ∈ Metric.ball (0 : Space N) 4
    · dsimp only [Q]
      rw [indicator_of_mem hx]
      exact rieszKernel_nonneg ha haN x
    · simp only [Q, indicator_of_notMem hx, le_refl]
  have hP0 : ∀ x, 0 ≤ P x := by
    intro x
    by_cases hx : x ∈ (Metric.closedBall (0 : Space N) 1)ᶜ
    · dsimp only [P]
      rw [indicator_of_mem hx]
      exact Real.rpow_nonneg (norm_nonneg x) _
    · simp only [P, indicator_of_notMem hx, le_refl]
  have hm : AEStronglyMeasurable (weightedRieszKernelIncrement N alpha beta theta)
      (lebesgue N) := by
    unfold weightedRieszKernelIncrement rieszKernelIncrement
    exact (((rieszKernel_measurable N alpha).comp (measurable_id.add measurable_const)).sub
      (rieszKernel_measurable N alpha)).norm.mul
        (measurable_norm.pow measurable_const) |>.aestronglyMeasurable
  have hbound : ∀ x, weightedRieszKernelIncrement N alpha beta theta x ≤ H x := by
    intro x
    by_cases hx : ‖x‖ ≤ 2
    · have hxQ : x ∈ Metric.ball (0 : Space N) 4 := mem_ball_zero_iff.mpr (by linarith)
      have hxQs : x + theta ∈ Metric.ball (0 : Space N) 4 :=
        mem_ball_zero_iff.mpr ((norm_add_le x theta).trans_lt (by rw [htheta]; linarith))
      have hd : ‖rieszKernelIncrement N alpha theta x‖ ≤
          rieszKernel N alpha (x + theta) + rieszKernel N alpha x := by
        simpa only [rieszKernelIncrement,
          Real.norm_of_nonneg (rieszKernel_nonneg ha haN (x + theta)),
          Real.norm_of_nonneg (rieszKernel_nonneg ha haN x)]
          using norm_sub_le (rieszKernel N alpha (x + theta)) (rieszKernel N alpha x)
      have hp : ‖x‖ ^ beta ≤ b := Real.rpow_le_rpow (norm_nonneg x) hx hb
      have hsum : 0 ≤ rieszKernel N alpha (x + theta) + rieszKernel N alpha x :=
        (add_nonneg (rieszKernel_nonneg ha haN _) (rieszKernel_nonneg ha haN _))
      calc
        _ ≤ (rieszKernel N alpha (x + theta) + rieszKernel N alpha x) * ‖x‖ ^ beta :=
          mul_le_mul_of_nonneg_right hd (Real.rpow_nonneg (norm_nonneg x) _)
        _ ≤ (rieszKernel N alpha (x + theta) + rieszKernel N alpha x) * b :=
          mul_le_mul_of_nonneg_left hp hsum
        _ = b * (Q (x + theta) + Q x) := by
          rw [show Q (x + theta) = rieszKernel N alpha (x + theta) from indicator_of_mem hxQs _,
            show Q x = rieszKernel N alpha x from indicator_of_mem hxQ _]
          ring
        _ ≤ H x := le_add_of_nonneg_right (mul_nonneg hC0 (hP0 x))
    · have hx2 : 2 < ‖x‖ := lt_of_not_ge hx
      have hx0 : 0 < ‖x‖ := by linarith
      have hxP : x ∈ (Metric.closedBall (0 : Space N) 1)ᶜ := by
        simp only [mem_compl_iff, Metric.mem_closedBall, dist_zero_right, not_le]
        linarith
      have hd : ‖rieszKernelIncrement N alpha theta x‖ ≤
          C * ‖x‖ ^ (alpha - (N : ℝ) - 1) := by
        simpa only [htheta, mul_one, C, energySpatialTailCoefficient] using
          rieszKernelIncrement_far_norm_bound ha haN hx0
            (by rw [htheta]; linarith : ‖theta‖ ≤ ‖x‖ / 2)
      calc
        _ ≤ (C * ‖x‖ ^ (alpha - (N : ℝ) - 1)) * ‖x‖ ^ beta :=
          mul_le_mul_of_nonneg_right hd (Real.rpow_nonneg (norm_nonneg x) _)
        _ = C * P x := by
          rw [show P x = ‖x‖ ^ (alpha - (N : ℝ) - 1 + beta) from indicator_of_mem hxP _,
            Real.rpow_add hx0]
          ring
        _ ≤ H x := le_add_of_nonneg_left
          (mul_nonneg hb0 (add_nonneg (hQ0 (x + theta)) (hQ0 x)))
  have hW : Integrable (weightedRieszKernelIncrement N alpha beta theta) (lebesgue N) := by
    apply hH.mono' hm
    apply Eventually.of_forall
    intro x
    have hw0 : 0 ≤ weightedRieszKernelIncrement N alpha beta theta x :=
      mul_nonneg (norm_nonneg _) (Real.rpow_nonneg (norm_nonneg x) _)
    rw [Real.norm_of_nonneg hw0]
    exact hbound x
  refine ⟨hW, (integral_mono hW hH hbound).trans ?_⟩
  have hHI : (∫ x, H x ∂lebesgue N) =
      b * (2 * (∫ x, Q x ∂lebesgue N)) + C * (∫ x, P x ∂lebesgue N) := by
    change (∫ x, b * (Q (x + theta) + Q x) + C * P x ∂lebesgue N) = _
    rw [integral_add hB hCP, integral_const_mul, integral_const_mul,
      integral_add hQshift hQ, integral_add_right_eq_self Q theta]
    ring
  rw [hHI]
  dsimp [b, C, Q, P, traceWeightedIncrementCoefficient]
  rw [integral_indicator measurableSet_ball, integral_indicator measurableSet_closedBall.compl]
  linarith

/-- One parameter-only coefficient bounds every genuine finite weighted increment. -/
theorem weightedRieszKernelIncrement_finite_bound {N : ℕ} (hN : 1 ≤ N)
    {alpha beta : ℝ} (ha : 0 < alpha) (haN : alpha < (N : ℝ))
    (hb : 0 ≤ beta) (hab : alpha + beta < 1) :
    0 < traceWeightedIncrementCoefficient N alpha beta ∧
      ∀ h : Space N, Integrable (weightedRieszKernelIncrement N alpha beta h) (lebesgue N) ∧
        (∫ x, weightedRieszKernelIncrement N alpha beta h x ∂lebesgue N) ≤
          traceWeightedIncrementCoefficient N alpha beta * ‖h‖ ^ (alpha + beta) := by
  letI : (lebesgue N).IsAddHaarMeasure := by unfold lebesgue; infer_instance
  have hc := traceWeightedIncrementCoefficient_pos ha haN (beta := beta)
  refine ⟨hc, fun h => ?_⟩
  by_cases hh : h = 0
  · subst h
    have hfun : weightedRieszKernelIncrement N alpha beta (0 : Space N) = fun _ => 0 := by
      funext x
      simp [weightedRieszKernelIncrement, rieszKernelIncrement]
    rw [hfun]
    refine ⟨integrable_zero _ _ _, ?_⟩
    simp [Real.zero_rpow (show alpha + beta ≠ 0 by linarith)]
  · let t : ℝ := ‖h‖
    have ht : 0 < t := norm_pos_iff.mpr hh
    let theta : Space N := t⁻¹ • h
    have htheta : ‖theta‖ = 1 := by
      dsimp [theta]
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr ht)]
      exact inv_mul_cancel₀ ht.ne'
    have hhscale : t • theta = h := by simp [theta, smul_smul, ht.ne']
    obtain ⟨hu, hbound⟩ := weightedRieszKernelIncrement_unit_bound hN ha haN hb hab theta htheta
    have hscale : weightedRieszKernelIncrement N alpha beta h =
        fun x => t ^ (alpha - (N : ℝ) + beta) *
          weightedRieszKernelIncrement N alpha beta theta (t⁻¹ • x) := by
      funext x
      have hs := weightedRieszKernelIncrement_smul alpha beta ht theta (t⁻¹ • x)
      rw [hhscale, smul_smul, mul_inv_cancel₀ ht.ne', one_smul] at hs
      exact hs
    have hI : Integrable (weightedRieszKernelIncrement N alpha beta h) (lebesgue N) := by
      rw [hscale]
      exact (hu.comp_smul (inv_ne_zero ht.ne')).const_mul _
    have hi : (∫ x, weightedRieszKernelIncrement N alpha beta h x ∂lebesgue N) =
        t ^ (alpha + beta) * (∫ x, weightedRieszKernelIncrement N alpha beta theta x ∂lebesgue N) := by
      rw [hscale, integral_const_mul,
        integral_comp_inv_smul_of_nonneg (lebesgue N)
          (weightedRieszKernelIncrement N alpha beta theta) ht.le,
        finrank_euclideanSpace_fin, smul_eq_mul]
      rw [← mul_assoc, ← Real.rpow_natCast t N, ← Real.rpow_add ht,
        show alpha - (N : ℝ) + beta + (N : ℝ) = alpha + beta by ring]
    refine ⟨hI, ?_⟩
    rw [hi]
    exact (mul_le_mul_of_nonneg_left hbound (Real.rpow_nonneg ht.le _)).trans_eq
      (mul_comm _ _)

end TfcTf000.P2Fractional
