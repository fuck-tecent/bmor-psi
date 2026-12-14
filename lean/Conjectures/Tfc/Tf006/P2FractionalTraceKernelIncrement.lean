import Conjectures.Tfc.Tf000.KernelIntegrability
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Constructions.HaarToSphere
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.Tactic

-- Ported from the official TFC Apache-2.0 4.32.1 reference archive
-- (commit 243c7a8980cd5688cb28803d8a461ec88d290945) to the 4.36.0 toolchain.

/-!
# The genuine Riesz kernel increment underlying the source Holder bootstrap

F044 / TF006, CGHMV Proposition 2.12, CHMV regularity proof, and the
near/far cancellation estimate in Silvestre Section 2.1. In the singular
0<alpha<1 range, the complete kernel difference is L1 and its finite
integral is zero by an actual Haar reflection. Neither individual kernel
is declared globally L1. This is a required bootstrap foundation, not
an original trace C1 or a Hamiltonian conclusion.
-/

noncomputable section
open MeasureTheory Set Filter
open scoped Topology

namespace TfcTf000.P2Fractional

def rieszKernelIncrement (N : ℕ) (alpha : ℝ) (h x : Space N) : ℝ :=
  rieszKernel N alpha (x + h) - rieszKernel N alpha x

private theorem rpow_lower_increment {b p r s : ℝ}
    (hb : 0 < b) (hp : p ≤ 0) (hr : b ≤ r) (hs : b ≤ s) :
    ‖s ^ p - r ^ p‖ ≤ (-p * b ^ (p - 1)) * ‖s - r‖ := by
  have hd : ∀ t ∈ Ici b, HasDerivWithinAt (fun z : ℝ => z ^ p)
      (p * t ^ (p - 1)) (Ici b) t := by
    intro t ht
    exact (Real.hasDerivAt_rpow_const (Or.inl (hb.trans_le ht).ne')).hasDerivWithinAt
  have hbound : ∀ t ∈ Ici b, ‖p * t ^ (p - 1)‖ ≤ -p * b ^ (p - 1) := by
    intro t ht
    rw [norm_mul, Real.norm_eq_abs, abs_of_nonpos hp,
      Real.norm_of_nonneg (Real.rpow_nonneg (hb.le.trans ht) _)]
    exact mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_nonpos hb ht (by linarith)) (neg_nonneg.mpr hp)
  exact Convex.norm_image_sub_le_of_norm_hasDerivWithin_le hd hbound
    (convex_Ici b) hr hs

/-- Actual far-region increment, with the original Gamma coefficient unchanged. -/
theorem rieszKernelIncrement_far_norm_bound {N : ℕ} {alpha : ℝ}
    (ha : 0 < alpha) (haN : alpha < (N : ℝ)) {h x : Space N}
    (hx : 0 < ‖x‖) (hh : ‖h‖ ≤ ‖x‖ / 2) :
    ‖rieszKernelIncrement N alpha h x‖ ≤
      (rieszConstant N alpha * ((N : ℝ) - alpha) *
        (1 / 2 : ℝ) ^ (alpha - (N : ℝ) - 1) * ‖h‖) *
          ‖x‖ ^ (alpha - (N : ℝ) - 1) := by
  have habs : ‖‖x + h‖ - ‖x‖‖ ≤ ‖h‖ := by
    simpa only [Real.norm_eq_abs, add_sub_cancel_left] using
      abs_norm_sub_norm_le (x + h) x
  have hs : ‖x‖ / 2 ≤ ‖x + h‖ := by
    have h := (le_abs_self (‖x‖ - ‖x + h‖)).trans
      (by simpa only [Real.norm_eq_abs, abs_sub_comm] using habs)
    linarith
  have hx0 : x ≠ 0 := (norm_pos_iff.mp hx)
  have hxh0 : x + h ≠ 0 := norm_pos_iff.mp (by linarith : 0 < ‖x + h‖)
  have hp : alpha - (N : ℝ) ≤ 0 := by linarith
  have hb : 0 < ‖x‖ / 2 := by positivity
  have hm := rpow_lower_increment hb hp (by linarith : ‖x‖ / 2 ≤ ‖x‖) hs
  have he : (‖x‖ / 2) ^ (alpha - (N : ℝ) - 1) =
      (1 / 2 : ℝ) ^ (alpha - (N : ℝ) - 1) * ‖x‖ ^ (alpha - (N : ℝ) - 1) := by
    rw [show ‖x‖ / 2 = (1 / 2 : ℝ) * ‖x‖ by ring,
      Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 1 / 2) (norm_nonneg x)]
  unfold rieszKernelIncrement
  rw [rieszKernel_eq_of_ne_zero N alpha hxh0, rieszKernel_eq_of_ne_zero N alpha hx0,
    ← mul_sub, norm_mul, Real.norm_of_nonneg (rieszConstant_pos ha haN).le]
  calc
    _ ≤ rieszConstant N alpha *
        ((-(alpha - (N : ℝ)) * (‖x‖ / 2) ^ (alpha - (N : ℝ) - 1)) *
          ‖‖x + h‖ - ‖x‖‖) :=
      mul_le_mul_of_nonneg_left hm (rieszConstant_pos ha haN).le
    _ ≤ rieszConstant N alpha *
        ((-(alpha - (N : ℝ)) * (‖x‖ / 2) ^ (alpha - (N : ℝ) - 1)) * ‖h‖) := by
      exact mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left habs (mul_nonneg (neg_nonneg.mpr hp)
          (Real.rpow_nonneg hb.le _))) (rieszConstant_pos ha haN).le
    _ = _ := by rw [he]; ring

private theorem norm_rpow_integrableOn_far {N : ℕ} (hN : 1 ≤ N)
    {e R : ℝ} (he : e < -(N : ℝ)) (hR : 0 < R) :
    IntegrableOn (fun x : Space N => ‖x‖ ^ e) (Metric.ball 0 R)ᶜ (lebesgue N) := by
  letI : (lebesgue N).IsAddHaarMeasure := by unfold lebesgue; infer_instance
  letI : Nonempty (Fin N) := ⟨⟨0, Nat.lt_of_lt_of_le Nat.zero_lt_one hN⟩⟩
  let F : ℝ → ℝ := (Ici R).indicator (fun r : ℝ => r ^ e)
  have hp : (N : ℝ) - 1 + e < -1 := by linarith
  have hI : IntegrableOn (fun r : ℝ => r ^ ((N : ℝ) - 1 + e)) (Ici R) :=
    (integrableOn_Ici_iff_integrableOn_Ioi).mpr (integrableOn_Ioi_rpow_of_lt hp hR)
  have hJ := hI.integrable_indicator measurableSet_Ici
  have hrad : IntegrableOn (fun r : ℝ => r ^ (Module.finrank ℝ (Space N) - 1) • F r)
      (Ioi 0) := by
    apply hJ.integrableOn.congr_fun _ measurableSet_Ioi
    intro r hr
    have hr0 : 0 < r := mem_Ioi.mp hr
    by_cases hRr : R ≤ r
    · simp only [F, indicator_of_mem (show r ∈ Ici R from hRr), finrank_euclideanSpace_fin, smul_eq_mul]
      rw [← Real.rpow_natCast r (N - 1), ← Real.rpow_add hr0,
        Nat.cast_sub hN, Nat.cast_one]
    · simp only [F, indicator_of_notMem (show r ∉ Ici R from hRr), smul_zero]
  have hwhole : Integrable (fun x : Space N => F ‖x‖) (lebesgue N) :=
    (integrable_fun_norm_addHaar (lebesgue N)).2 hrad
  have hfun : ((Metric.ball 0 R)ᶜ).indicator (fun x : Space N => ‖x‖ ^ e) =
      (fun x : Space N => F ‖x‖) := by
    funext x
    simp [F, indicator, Metric.mem_ball, dist_zero_right]
  have hind : Integrable (((Metric.ball 0 R)ᶜ).indicator (fun x : Space N => ‖x‖ ^ e))
      (lebesgue N) := by
    rw [hfun]
    convert hwhole using 1 <;> rfl
  exact (integrable_indicator_iff measurableSet_ball.compl).mp hind

/-- Actual L1 of the complete difference; the two divergent kernel masses stay separate. -/
theorem rieszKernelIncrement_integrable {N : ℕ} (hN : 1 ≤ N) {alpha : ℝ}
    (ha : 0 < alpha) (haN : alpha < (N : ℝ)) (ha1 : alpha < 1) (h : Space N) :
    Integrable (rieszKernelIncrement N alpha h) (lebesgue N) := by
  letI : (lebesgue N).IsAddHaarMeasure := by unfold lebesgue; infer_instance
  let R : ℝ := 2 * ‖h‖ + 1
  have hR : 0 < R := by dsimp [R]; positivity
  have hm : AEStronglyMeasurable (rieszKernelIncrement N alpha h) (lebesgue N) := by
    unfold rieszKernelIncrement
    exact ((rieszKernel_measurable N alpha).comp (measurable_id.add measurable_const)).sub
      (rieszKernel_measurable N alpha) |>.aestronglyMeasurable
  have hK := (rieszKernel_integrableOn_ball hN ha haN (R + ‖h‖ + 1)).integrable_indicator
    measurableSet_ball
  have hshift : IntegrableOn (fun x : Space N => rieszKernel N alpha (x + h))
      (Metric.ball 0 R) (lebesgue N) := by
    apply (hK.comp_add_right h).integrableOn.congr_fun _ measurableSet_ball
    intro x hx
    have hxR : ‖x‖ < R := mem_ball_zero_iff.mp hx
    have hxL : x + h ∈ Metric.ball 0 (R + ‖h‖ + 1) :=
      mem_ball_zero_iff.mpr ((norm_add_le x h).trans_lt (by linarith))
    exact indicator_of_mem hxL _
  have hnear : IntegrableOn (rieszKernelIncrement N alpha h) (Metric.ball 0 R) (lebesgue N) := by
    convert hshift.sub (rieszKernel_integrableOn_ball hN ha haN R) using 1 <;> rfl
  let C : ℝ := rieszConstant N alpha * ((N : ℝ) - alpha) *
    (1 / 2 : ℝ) ^ (alpha - (N : ℝ) - 1) * ‖h‖
  have hpow := norm_rpow_integrableOn_far hN
    (show alpha - (N : ℝ) - 1 < -(N : ℝ) by linarith) hR
  have hfar : IntegrableOn (rieszKernelIncrement N alpha h) (Metric.ball 0 R)ᶜ (lebesgue N) := by
    apply (hpow.const_mul C).mono' hm.restrict
    filter_upwards [ae_restrict_mem measurableSet_ball.compl] with x hx
    have hxR : R ≤ ‖x‖ := by simpa only [mem_compl_iff, mem_ball_zero_iff, not_lt] using hx
    have hx0 : 0 < ‖x‖ := hR.trans_le hxR
    have hh : ‖h‖ ≤ ‖x‖ / 2 := by dsimp [R] at hxR; linarith
    exact rieszKernelIncrement_far_norm_bound ha haN hx0 hh
  simpa only [union_compl_self, integrableOn_univ] using hnear.union hfar

/-- Finite cancellation, with true L1 explicitly paid before the reflection identity. -/
theorem rieszKernelIncrement_finite_cancellation {N : ℕ} (hN : 1 ≤ N) {alpha : ℝ}
    (ha : 0 < alpha) (haN : alpha < (N : ℝ)) (ha1 : alpha < 1) (h : Space N) :
    Integrable (rieszKernelIncrement N alpha h) (lebesgue N) ∧
      (∫ x, rieszKernelIncrement N alpha h x ∂lebesgue N) = 0 := by
  letI : (lebesgue N).IsAddHaarMeasure := by unfold lebesgue; infer_instance
  refine ⟨rieszKernelIncrement_integrable hN ha haN ha1 h, ?_⟩
  have heven : ∀ x : Space N, rieszKernel N alpha (-x) = rieszKernel N alpha x := by
    intro x
    rw [rieszKernel_eq_norm_rpow haN]
    simp only [norm_neg]
  have hreflect : ∀ x : Space N,
      rieszKernelIncrement N alpha h (-h - x) = -rieszKernelIncrement N alpha h x := by
    intro x
    unfold rieszKernelIncrement
    rw [show -h - x + h = -x by abel, show -h - x = -(x + h) by abel,
      heven, heven]
    ring
  have hi : (∫ x, rieszKernelIncrement N alpha h x ∂lebesgue N) =
      -(∫ x, rieszKernelIncrement N alpha h x ∂lebesgue N) := by
    calc
      _ = ∫ x, rieszKernelIncrement N alpha h (-h - x) ∂lebesgue N :=
        (integral_sub_left_eq_self (rieszKernelIncrement N alpha h) (lebesgue N) (-h)).symm
      _ = ∫ x, -rieszKernelIncrement N alpha h x ∂lebesgue N :=
        integral_congr_ae (Eventually.of_forall hreflect)
      _ = _ := integral_neg _
  linarith

end TfcTf000.P2Fractional
