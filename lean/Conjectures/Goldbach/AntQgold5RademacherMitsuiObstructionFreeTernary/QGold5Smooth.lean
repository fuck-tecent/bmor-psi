import Mathlib
import Conjectures.Goldbach.AntQgold5RademacherMitsuiObstructionFreeTernary.QGold5Arithmetic
import Conjectures.Goldbach.AntQgold5RademacherMitsuiObstructionFreeTernary.QGold5Lattice

namespace QGold5Mitsui

open scoped BigOperators Classical ComplexConjugate
open Finset Complex Real Filter Topology Set MeasureTheory

noncomputable section

/-!
### Section 1: Smooth `C^2` Quintic Step `qStep` and Angular Partition of Unity `qEta`
-/

/-- Quintic `C^2` step function rising from `0` on `(-∞, 0]` to `1` on `[1, ∞)`. -/
def qStep (t : ℝ) : ℝ :=
  if t ≤ 0 then 0 else if t < 1 then 10 * t ^ 3 - 15 * t ^ 4 + 6 * t ^ 5 else 1

/-- First derivative of `qStep`. -/
def qStepD1 (t : ℝ) : ℝ :=
  if 0 < t ∧ t < 1 then 30 * t ^ 2 * (1 - t) ^ 2 else 0

/-- Second derivative of `qStep`. -/
def qStepD2 (t : ℝ) : ℝ :=
  if 0 < t ∧ t < 1 then 60 * t * (1 - t) * (1 - 2 * t) else 0

lemma qStep_of_le_zero {t : ℝ} (ht : t ≤ 0) : qStep t = 0 := by
  simp [qStep, ht]

lemma qStep_of_one_le {t : ℝ} (ht : 1 ≤ t) : qStep t = 1 := by
  have h1 : ¬ t ≤ 0 := by linarith only [ht]
  have h2 : ¬ t < 1 := by linarith only [ht]
  simp [qStep, h1, h2]

lemma qStep_of_mem_Ioo {t : ℝ} (h0 : 0 < t) (h1 : t < 1) :
    qStep t = 10 * t ^ 3 - 15 * t ^ 4 + 6 * t ^ 5 := by
  have h0' : ¬ t ≤ 0 := by linarith only [h0]
  simp [qStep, h0', h1]

lemma qStep_nonneg (t : ℝ) : 0 ≤ qStep t := by
  unfold qStep
  split_ifs with h0 h1
  · exact le_rfl
  · have ht0 : 0 < t := lt_of_not_ge h0
    have hfac : 10 * t ^ 3 - 15 * t ^ 4 + 6 * t ^ 5 =
        t ^ 3 * (6 * (1 - t) ^ 2 + 3 * (1 - t) + 1) := by ring
    rw [hfac]
    have h1t : 0 < 1 - t := by linarith only [h1]
    positivity
  · norm_num

lemma qStep_le_one (t : ℝ) : qStep t ≤ 1 := by
  unfold qStep
  split_ifs with h0 h1
  · norm_num
  · have ht0 : 0 < t := lt_of_not_ge h0
    have h1t : 0 < 1 - t := by linarith only [h1]
    have hdiff : 1 - (10 * t ^ 3 - 15 * t ^ 4 + 6 * t ^ 5) =
        (1 - t) ^ 3 * (6 * t ^ 2 + 3 * t + 1) := by ring
    have hnn : 0 ≤ (1 - t) ^ 3 * (6 * t ^ 2 + 3 * t + 1) := by positivity
    linarith only [hdiff, hnn]
  · exact le_rfl

lemma qStep_one_sub (t : ℝ) : qStep (1 - t) = 1 - qStep t := by
  by_cases h0 : t ≤ 0
  · rw [qStep_of_le_zero h0, qStep_of_one_le (by linarith only [h0])]; ring
  · by_cases h1 : t < 1
    · have ht0 : 0 < t := lt_of_not_ge h0
      rw [qStep_of_mem_Ioo ht0 h1, qStep_of_mem_Ioo (by linarith only [h1]) (by linarith only [ht0])]
      ring
    · have ht1 : 1 ≤ t := le_of_not_gt h1
      rw [qStep_of_one_le ht1, qStep_of_le_zero (by linarith only [ht1])]; ring

lemma qStepD1_one_sub (t : ℝ) : qStepD1 (1 - t) = qStepD1 t := by
  unfold qStepD1
  by_cases h : 0 < t ∧ t < 1
  · have h' : 0 < 1 - t ∧ 1 - t < 1 := ⟨by linarith only [h.2], by linarith only [h.1]⟩
    rw [ite_eq_left h, ite_eq_left h']; ring
  · have h' : ¬ (0 < 1 - t ∧ 1 - t < 1) := fun ⟨a, b⟩ => h ⟨by linarith only [b], by linarith only [a]⟩
    rw [ite_eq_right h, ite_eq_right h']

lemma abs_qStepD1_le (t : ℝ) : |qStepD1 t| ≤ 30 := by
  unfold qStepD1
  split_ifs with h
  · have h1 : 0 ≤ t ^ 2 := sq_nonneg t
    have h2 : t ^ 2 ≤ 1 := by nlinarith only [h.1, h.2]
    have h3 : 0 ≤ (1 - t) ^ 2 := sq_nonneg (1 - t)
    have h4 : (1 - t) ^ 2 ≤ 1 := by nlinarith only [h.1, h.2]
    rw [abs_of_nonneg (by positivity)]
    nlinarith only [h1, h2, h3, h4]
  · norm_num

lemma abs_qStepD2_le (t : ℝ) : |qStepD2 t| ≤ 60 := by
  unfold qStepD2
  split_ifs with h
  · have h1 : 0 ≤ t * (1 - t) := by nlinarith only [h.1, h.2]
    have h2 : t * (1 - t) ≤ 1 := by nlinarith only [h.1, h.2]
    have h3 : |1 - 2 * t| ≤ 1 := by rw [abs_le]; constructor <;> linarith only [h.1, h.2]
    calc |60 * t * (1 - t) * (1 - 2 * t)|
        = (60 * (t * (1 - t))) * |1 - 2 * t| := by
          rw [show 60 * t * (1 - t) * (1 - 2 * t) = (60 * (t * (1 - t))) * (1 - 2 * t) by ring,
            abs_mul, abs_of_nonneg (by positivity)]
      _ ≤ (60 * 1) * 1 := mul_le_mul (by linarith only [h2]) h3 (abs_nonneg _) (by norm_num)
      _ = 60 := by ring
  · norm_num

private lemma hasDerivAt_zero_of_quad_bound {f : ℝ → ℝ} {C : ℝ} (hC : 0 < C)
    (hf0 : f 0 = 0) (hb : ∀ x : ℝ, |x| < 1 → |f x| ≤ C * |x| ^ 2) :
    HasDerivAt f 0 0 := by
  rw [hasDerivAt_iff_tendsto_slope_zero, Metric.tendsto_nhds]
  intro ε hε
  filter_upwards [nhdsWithin_le_nhds (Metric.ball_mem_nhds (0 : ℝ) (lt_min zero_lt_one (div_pos hε hC))),
    self_mem_nhdsWithin] with x hx hxne
  have hx0 : x ≠ 0 := Set.mem_compl_singleton_iff.mp hxne
  have hxabs : |x| < min 1 (ε / C) := by simpa [Metric.mem_ball, Real.dist_eq] using hx
  have hx1 : |x| < 1 := lt_of_lt_of_le hxabs (min_le_left _ _)
  have hx2 : |x| < ε / C := lt_of_lt_of_le hxabs (min_le_right _ _)
  rw [Real.dist_eq, sub_zero, zero_add, hf0, sub_zero, smul_eq_mul, abs_mul, abs_inv]
  have h1 := hb x hx1
  have habs_pos : 0 < |x| := abs_pos.mpr hx0
  calc |x|⁻¹ * |f x| ≤ |x|⁻¹ * (C * |x| ^ 2) := mul_le_mul_of_nonneg_left h1 (inv_nonneg.mpr habs_pos.le)
    _ = C * |x| := by field_simp [habs_pos.ne']
    _ < C * (ε / C) := mul_lt_mul_of_pos_left hx2 hC
    _ = ε := mul_div_cancel₀ ε hC.ne'

lemma hasDerivAt_qStep (t : ℝ) : HasDerivAt qStep (qStepD1 t) t := by
  have hpoly : ∀ x : ℝ, HasDerivAt (fun u : ℝ => 10 * u ^ 3 - 15 * u ^ 4 + 6 * u ^ 5)
      (30 * x ^ 2 * (1 - x) ^ 2) x := fun x => by
    have h := (((hasDerivAt_pow 3 x).const_mul 10).fun_sub
      ((hasDerivAt_pow 4 x).const_mul 15)).fun_add ((hasDerivAt_pow 5 x).const_mul 6)
    convert h using 1; ring
  have hd_zero : HasDerivAt qStep 0 0 := by
    refine hasDerivAt_zero_of_quad_bound (C := 31) (by norm_num) (by simp [qStep]) fun x hx => ?_
    by_cases hle : x ≤ 0
    · rw [qStep_of_le_zero hle, abs_zero]; positivity
    · have hx0 : 0 < x := lt_of_not_ge hle
      have hx1 : x < 1 := (abs_lt.mp hx).2
      rw [qStep_of_mem_Ioo hx0 hx1, abs_of_nonneg (by
        have := qStep_nonneg x; rwa [qStep_of_mem_Ioo hx0 hx1] at this), abs_of_pos hx0]
      have hx3 : x ^ 3 ≤ x ^ 2 := by nlinarith only [hx0, hx1]
      have hx5 : x ^ 5 ≤ x ^ 2 := by
        have : x ^ 4 ≤ x ^ 2 := by nlinarith only [hx0, hx1, hx3]
        nlinarith only [hx0, hx1, this]
      have hx4 : 0 ≤ x ^ 4 := by positivity
      nlinarith only [hx3, hx5, hx4]
  by_cases hneg : t < 0
  · have hev : qStep =ᶠ[𝓝 t] fun _ => (0 : ℝ) := by
      filter_upwards [Iio_mem_nhds hneg] with u hu
      exact qStep_of_le_zero (Set.mem_Iio.mp hu).le
    have hd0 : qStepD1 t = 0 := by unfold qStepD1; rw [ite_eq_right]; intro h; linarith only [h.1, hneg]
    rw [hd0]
    exact (hasDerivAt_const t (0 : ℝ)).congr_of_eventuallyEq hev
  · by_cases hpos : 1 < t
    · have hev : qStep =ᶠ[𝓝 t] fun _ => (1 : ℝ) := by
        filter_upwards [Ioi_mem_nhds hpos] with u hu
        exact qStep_of_one_le (Set.mem_Ioi.mp hu).le
      have hd0 : qStepD1 t = 0 := by unfold qStepD1; rw [ite_eq_right]; intro h; linarith only [h.2, hpos]
      rw [hd0]
      exact (hasDerivAt_const t (1 : ℝ)).congr_of_eventuallyEq hev
    · by_cases ht0 : t = 0
      · subst ht0; simpa [qStepD1] using hd_zero
      · by_cases ht1 : t = 1
        · subst ht1
          have hsub : HasDerivAt (fun u : ℝ => 1 - u) (-1) 1 := by
            simpa using (hasDerivAt_const (1 : ℝ) (1 : ℝ)).fun_sub (hasDerivAt_id (1 : ℝ))
          have hcomp : HasDerivAt (fun u : ℝ => 1 - qStep (1 - u)) 0 1 := by
            have hd0' : HasDerivAt qStep 0 (1 - 1) := by simpa using hd_zero
            have h1 : HasDerivAt (fun u : ℝ => qStep (1 - u)) (0 * (-1)) 1 := hd0'.comp (1 : ℝ) hsub
            simpa using (hasDerivAt_const (1 : ℝ) (1 : ℝ)).fun_sub h1
          have heq : (fun u : ℝ => 1 - qStep (1 - u)) = qStep := by
            ext u; rw [qStep_one_sub]; ring
          rw [heq] at hcomp
          simpa [qStepD1] using hcomp
        · have h0' : 0 < t := lt_of_le_of_ne (le_of_not_gt hneg) (Ne.symm ht0)
          have h1' : t < 1 := lt_of_le_of_ne (le_of_not_gt hpos) ht1
          have hev : qStep =ᶠ[𝓝 t] fun u => 10 * u ^ 3 - 15 * u ^ 4 + 6 * u ^ 5 := by
            filter_upwards [Ioo_mem_nhds h0' h1'] with u hu
            exact qStep_of_mem_Ioo hu.1 hu.2
          have hd1 : qStepD1 t = 30 * t ^ 2 * (1 - t) ^ 2 := by simp [qStepD1, h0', h1']
          rw [hd1]
          exact (hpoly t).congr_of_eventuallyEq hev

lemma hasDerivAt_qStepD1 (t : ℝ) : HasDerivAt qStepD1 (qStepD2 t) t := by
  have hpoly : ∀ x : ℝ, HasDerivAt (fun u : ℝ => 30 * u ^ 2 * (1 - u) ^ 2)
      (60 * x * (1 - x) * (1 - 2 * x)) x := fun x => by
    have h1 : HasDerivAt (fun u : ℝ => 30 * u ^ 2) (60 * x) x := by
      convert (hasDerivAt_pow 2 x).const_mul 30 using 1; ring
    have ha : HasDerivAt (fun u : ℝ => 1 - u) (-1) x := by
      simpa using (hasDerivAt_const x (1 : ℝ)).fun_sub (hasDerivAt_id x)
    have h2 : HasDerivAt (fun u : ℝ => (1 - u) ^ 2) (-2 * (1 - x)) x := by
      convert ha.pow 2 using 1; norm_num
    convert h1.fun_mul h2 using 1; ring
  have hd_zero : HasDerivAt qStepD1 0 0 := by
    refine hasDerivAt_zero_of_quad_bound (C := 30) (by norm_num) (by simp [qStepD1]) fun x _ => ?_
    unfold qStepD1
    split_ifs with h
    · rw [abs_of_nonneg (by positivity), sq_abs]
      have h1 : (1 - x) ^ 2 ≤ 1 := by nlinarith only [h.1, h.2]
      nlinarith only [h1, sq_nonneg x]
    · rw [abs_zero]; positivity
  by_cases hneg : t < 0
  · have hev : qStepD1 =ᶠ[𝓝 t] fun _ => (0 : ℝ) := by
      filter_upwards [Iio_mem_nhds hneg] with u hu
      have hu' : u < 0 := Set.mem_Iio.mp hu
      unfold qStepD1; rw [ite_eq_right]; intro h; linarith only [h.1, hu']
    have hd0 : qStepD2 t = 0 := by unfold qStepD2; rw [ite_eq_right]; intro h; linarith only [h.1, hneg]
    rw [hd0]
    exact (hasDerivAt_const t (0 : ℝ)).congr_of_eventuallyEq hev
  · by_cases hpos : 1 < t
    · have hev : qStepD1 =ᶠ[𝓝 t] fun _ => (0 : ℝ) := by
        filter_upwards [Ioi_mem_nhds hpos] with u hu
        have hu' : 1 < u := Set.mem_Ioi.mp hu
        unfold qStepD1; rw [ite_eq_right]; intro h; linarith only [h.2, hu']
      have hd0 : qStepD2 t = 0 := by unfold qStepD2; rw [ite_eq_right]; intro h; linarith only [h.2, hpos]
      rw [hd0]
      exact (hasDerivAt_const t (0 : ℝ)).congr_of_eventuallyEq hev
    · by_cases ht0 : t = 0
      · subst ht0; simpa [qStepD2] using hd_zero
      · by_cases ht1 : t = 1
        · subst ht1
          have hsub : HasDerivAt (fun u : ℝ => 1 - u) (-1) 1 := by
            simpa using (hasDerivAt_const (1 : ℝ) (1 : ℝ)).fun_sub (hasDerivAt_id (1 : ℝ))
          have hcomp : HasDerivAt (fun u : ℝ => qStepD1 (1 - u)) 0 1 := by
            have hd0' : HasDerivAt qStepD1 0 (1 - 1) := by simpa using hd_zero
            simpa [Function.comp_def] using hd0'.comp (1 : ℝ) hsub
          have heq : (fun u : ℝ => qStepD1 (1 - u)) = qStepD1 := by ext u; exact qStepD1_one_sub u
          rw [heq] at hcomp
          simpa [qStepD2] using hcomp
        · have h0' : 0 < t := lt_of_le_of_ne (le_of_not_gt hneg) (Ne.symm ht0)
          have h1' : t < 1 := lt_of_le_of_ne (le_of_not_gt hpos) ht1
          have hev : qStepD1 =ᶠ[𝓝 t] fun u => 30 * u ^ 2 * (1 - u) ^ 2 := by
            filter_upwards [Ioo_mem_nhds h0' h1'] with u hu
            simp [qStepD1, hu.1, hu.2]
          have hd2 : qStepD2 t = 60 * t * (1 - t) * (1 - 2 * t) := by simp [qStepD2, h0', h1']
          rw [hd2]
          exact (hpoly t).congr_of_eventuallyEq hev

lemma continuous_qStep : Continuous qStep :=
  continuous_iff_continuousAt.mpr fun t => (hasDerivAt_qStep t).continuousAt

lemma continuous_qStepD1 : Continuous qStepD1 :=
  continuous_iff_continuousAt.mpr fun t => (hasDerivAt_qStepD1 t).continuousAt

lemma continuous_qStepD2 : Continuous qStepD2 := by
  have heq : qStepD2 = fun t =>
      let u := max 0 (min 1 t)
      60 * u * (1 - u) * (1 - 2 * u) := by
    ext t
    unfold qStepD2
    by_cases h0 : t ≤ 0
    · have hn : ¬ (0 < t ∧ t < 1) := fun h => by linarith only [h.1, h0]
      rw [ite_eq_right hn]
      have hm : min 1 t = t := min_eq_right (by linarith only [h0])
      have hM : max 0 (min 1 t) = 0 := by rw [hm]; exact max_eq_left h0
      simp [hM]
    · by_cases h1 : t < 1
      · have ht0 : 0 < t := lt_of_not_ge h0
        rw [ite_eq_left ⟨ht0, h1⟩]
        have hm : min 1 t = t := min_eq_right h1.le
        have hM : max 0 (min 1 t) = t := by rw [hm]; exact max_eq_right ht0.le
        simp [hM]
      · have hn : ¬ (0 < t ∧ t < 1) := fun h => h1 h.2
        rw [ite_eq_right hn]
        have ht1 : 1 ≤ t := le_of_not_gt h1
        have hm : min 1 t = 1 := min_eq_left ht1
        have hM : max 0 (min 1 t) = 1 := by rw [hm]; exact max_eq_right zero_le_one
        simp [hM]
  rw [heq]
  have hu : Continuous (fun t : ℝ => max (0 : ℝ) (min 1 t)) :=
    continuous_const.max (continuous_const.min continuous_id)
  fun_prop

/-- Smooth `C^2` angular partition of unity supported on `[-1/4, 5/4]` with `∑_k qEta (t + k) = 1`. -/
def qEta (t : ℝ) : ℝ :=
  qStep (2 * t + 1 / 2) * (1 - qStep (2 * t - 3 / 2))

def qEtaD1 (t : ℝ) : ℝ :=
  2 * qStepD1 (2 * t + 1 / 2) * (1 - qStep (2 * t - 3 / 2)) -
    2 * qStep (2 * t + 1 / 2) * qStepD1 (2 * t - 3 / 2)

def qEtaD2 (t : ℝ) : ℝ :=
  4 * qStepD2 (2 * t + 1 / 2) * (1 - qStep (2 * t - 3 / 2)) -
    8 * qStepD1 (2 * t + 1 / 2) * qStepD1 (2 * t - 3 / 2) -
    4 * qStep (2 * t + 1 / 2) * qStepD2 (2 * t - 3 / 2)

lemma qEta_nonneg (t : ℝ) : 0 ≤ qEta t :=
  mul_nonneg (qStep_nonneg _) (sub_nonneg.mpr (qStep_le_one _))

lemma qEta_le_one (t : ℝ) : qEta t ≤ 1 := by
  have h1 := qStep_le_one (2 * t + 1 / 2)
  have h2 : 1 - qStep (2 * t - 3 / 2) ≤ 1 := by linarith only [qStep_nonneg (2 * t - 3 / 2)]
  have h3 := qStep_nonneg (2 * t + 1 / 2)
  have h4 : 0 ≤ 1 - qStep (2 * t - 3 / 2) := sub_nonneg.mpr (qStep_le_one _)
  unfold qEta; nlinarith only [h1, h2, h3, h4]

lemma qEta_eq_zero_of_le {t : ℝ} (ht : t ≤ -(1 / 4 : ℝ)) : qEta t = 0 := by
  unfold qEta; rw [qStep_of_le_zero (t := 2 * t + 1 / 2) (by linarith only [ht]), zero_mul]

lemma qEta_eq_zero_of_ge {t : ℝ} (ht : (5 / 4 : ℝ) ≤ t) : qEta t = 0 := by
  unfold qEta; rw [qStep_of_one_le (t := 2 * t - 3 / 2) (by linarith only [ht]), sub_self, mul_zero]

lemma qEta_sum_three {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t < 1) :
    qEta (t - 1) + qEta t + qEta (t + 1) = 1 := by
  by_cases h1 : t < 1 / 4
  · rw [qEta_eq_zero_of_le (t := t - 1) (by linarith only [h1]), zero_add]
    unfold qEta
    rw [qStep_of_le_zero (t := 2 * t - 3 / 2) (by linarith only [h1]), sub_zero, mul_one,
      qStep_of_one_le (t := 2 * (t + 1) + 1 / 2) (by linarith only [ht0]), one_mul,
      show 2 * (t + 1) - 3 / 2 = 2 * t + 1 / 2 by ring]
    ring
  · by_cases h2 : t ≤ 3 / 4
    · rw [qEta_eq_zero_of_le (t := t - 1) (by linarith only [h2]),
        qEta_eq_zero_of_ge (t := t + 1) (by linarith only [h1]),
        zero_add, add_zero]
      unfold qEta
      rw [qStep_of_one_le (t := 2 * t + 1 / 2) (by linarith only [h1]),
        qStep_of_le_zero (t := 2 * t - 3 / 2) (by linarith only [h2])]
      ring
    · rw [qEta_eq_zero_of_ge (t := t + 1) (by linarith only [h2]), add_zero]
      unfold qEta
      rw [qStep_of_le_zero (t := 2 * (t - 1) - 3 / 2) (by linarith only [ht1]), sub_zero, mul_one,
        qStep_of_one_le (t := 2 * t + 1 / 2) (by linarith only [h2]), one_mul,
        show 2 * (t - 1) + 1 / 2 = 2 * t - 3 / 2 by ring]
      ring

lemma hasDerivAt_qEta (t : ℝ) : HasDerivAt qEta (qEtaD1 t) t := by
  have ha : HasDerivAt (fun u : ℝ => 2 * u + 1 / 2) 2 t := by
    simpa using ((hasDerivAt_id t).const_mul 2).add_const (1 / 2 : ℝ)
  have hb : HasDerivAt (fun u : ℝ => 2 * u - 3 / 2) 2 t := by
    simpa using ((hasDerivAt_id t).const_mul 2).sub_const (3 / 2 : ℝ)
  have h1 : HasDerivAt (fun u : ℝ => qStep (2 * u + 1 / 2)) (qStepD1 (2 * t + 1 / 2) * 2) t :=
    (hasDerivAt_qStep _).comp t ha
  have h2 : HasDerivAt (fun u : ℝ => 1 - qStep (2 * u - 3 / 2)) (-(qStepD1 (2 * t - 3 / 2) * 2)) t := by
    simpa using (hasDerivAt_const t (1 : ℝ)).fun_sub ((hasDerivAt_qStep _).comp t hb)
  have hm := h1.fun_mul h2
  change HasDerivAt qEta _ t at hm
  convert hm using 1
  unfold qEtaD1; ring

lemma hasDerivAt_qEtaD1 (t : ℝ) : HasDerivAt qEtaD1 (qEtaD2 t) t := by
  have ha : HasDerivAt (fun u : ℝ => 2 * u + 1 / 2) 2 t := by
    simpa using ((hasDerivAt_id t).const_mul 2).add_const (1 / 2 : ℝ)
  have hb : HasDerivAt (fun u : ℝ => 2 * u - 3 / 2) 2 t := by
    simpa using ((hasDerivAt_id t).const_mul 2).sub_const (3 / 2 : ℝ)
  have h1a : HasDerivAt (fun u : ℝ => 2 * qStepD1 (2 * u + 1 / 2)) (2 * (qStepD2 (2 * t + 1 / 2) * 2)) t :=
    ((hasDerivAt_qStepD1 _).comp t ha).const_mul 2
  have h1b : HasDerivAt (fun u : ℝ => 1 - qStep (2 * u - 3 / 2)) (-(qStepD1 (2 * t - 3 / 2) * 2)) t := by
    simpa using (hasDerivAt_const t (1 : ℝ)).fun_sub ((hasDerivAt_qStep _).comp t hb)
  have h2a : HasDerivAt (fun u : ℝ => 2 * qStep (2 * u + 1 / 2)) (2 * (qStepD1 (2 * t + 1 / 2) * 2)) t :=
    ((hasDerivAt_qStep _).comp t ha).const_mul 2
  have h2b : HasDerivAt (fun u : ℝ => qStepD1 (2 * u - 3 / 2)) (qStepD2 (2 * t - 3 / 2) * 2) t :=
    (hasDerivAt_qStepD1 _).comp t hb
  have hm := (h1a.fun_mul h1b).fun_sub (h2a.fun_mul h2b)
  change HasDerivAt qEtaD1 _ t at hm
  convert hm using 1
  unfold qEtaD2; ring

lemma continuous_qEta : Continuous qEta :=
  continuous_iff_continuousAt.mpr fun t => (hasDerivAt_qEta t).continuousAt

lemma continuous_qEtaD1 : Continuous qEtaD1 :=
  continuous_iff_continuousAt.mpr fun t => (hasDerivAt_qEtaD1 t).continuousAt

lemma continuous_qEtaD2 : Continuous qEtaD2 := by
  unfold qEtaD2
  have h1 : Continuous (fun t : ℝ => qStepD2 (2 * t + 1 / 2)) :=
    continuous_qStepD2.comp (by fun_prop)
  have h2 : Continuous (fun t : ℝ => 1 - qStep (2 * t - 3 / 2)) :=
    continuous_const.sub (continuous_qStep.comp (by fun_prop))
  have h3 : Continuous (fun t : ℝ => qStepD1 (2 * t + 1 / 2)) :=
    continuous_qStepD1.comp (by fun_prop)
  have h4 : Continuous (fun t : ℝ => qStepD1 (2 * t - 3 / 2)) :=
    continuous_qStepD1.comp (by fun_prop)
  have h5 : Continuous (fun t : ℝ => qStep (2 * t + 1 / 2)) :=
    continuous_qStep.comp (by fun_prop)
  have h6 : Continuous (fun t : ℝ => qStepD2 (2 * t - 3 / 2)) :=
    continuous_qStepD2.comp (by fun_prop)
  fun_prop

lemma abs_qEtaD1_le (t : ℝ) : |qEtaD1 t| ≤ 120 := by
  unfold qEtaD1
  have h1 := abs_qStepD1_le (2 * t + 1 / 2)
  have h2 := abs_qStepD1_le (2 * t - 3 / 2)
  have h3 : |1 - qStep (2 * t - 3 / 2)| ≤ 1 := by
    rw [abs_of_nonneg (sub_nonneg.mpr (qStep_le_one _))]
    linarith only [qStep_nonneg (2 * t - 3 / 2)]
  have h4 : |qStep (2 * t + 1 / 2)| ≤ 1 := by
    rw [abs_of_nonneg (qStep_nonneg _)]; exact qStep_le_one _
  calc |2 * qStepD1 (2 * t + 1 / 2) * (1 - qStep (2 * t - 3 / 2)) -
          2 * qStep (2 * t + 1 / 2) * qStepD1 (2 * t - 3 / 2)|
      ≤ |2 * qStepD1 (2 * t + 1 / 2) * (1 - qStep (2 * t - 3 / 2))| +
          |2 * qStep (2 * t + 1 / 2) * qStepD1 (2 * t - 3 / 2)| := abs_sub _ _
    _ = 2 * |qStepD1 (2 * t + 1 / 2)| * |1 - qStep (2 * t - 3 / 2)| +
          2 * |qStep (2 * t + 1 / 2)| * |qStepD1 (2 * t - 3 / 2)| := by
          simp only [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    _ ≤ 2 * 30 * 1 + 2 * 1 * 30 := by
          have ha : 2 * |qStepD1 (2 * t + 1 / 2)| * |1 - qStep (2 * t - 3 / 2)| ≤ 2 * 30 * 1 :=
            mul_le_mul (by linarith only [h1]) h3 (abs_nonneg _) (by norm_num)
          have hb : 2 * |qStep (2 * t + 1 / 2)| * |qStepD1 (2 * t - 3 / 2)| ≤ 2 * 1 * 30 :=
            mul_le_mul (by linarith only [h4]) h2 (abs_nonneg _) (by norm_num)
          linarith only [ha, hb]
    _ = 120 := by norm_num

lemma abs_qEtaD2_le (t : ℝ) : |qEtaD2 t| ≤ 8000 := by
  unfold qEtaD2
  have h1 := abs_qStepD2_le (2 * t + 1 / 2)
  have h2 := abs_qStepD2_le (2 * t - 3 / 2)
  have h3 := abs_qStepD1_le (2 * t + 1 / 2)
  have h4 := abs_qStepD1_le (2 * t - 3 / 2)
  have h5 : |1 - qStep (2 * t - 3 / 2)| ≤ 1 := by
    rw [abs_of_nonneg (sub_nonneg.mpr (qStep_le_one _))]
    linarith only [qStep_nonneg (2 * t - 3 / 2)]
  have h6 : |qStep (2 * t + 1 / 2)| ≤ 1 := by
    rw [abs_of_nonneg (qStep_nonneg _)]; exact qStep_le_one _
  have ha : |4 * qStepD2 (2 * t + 1 / 2) * (1 - qStep (2 * t - 3 / 2))| ≤ 240 := by
    rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 4)]
    have h1' : 4 * |qStepD2 (2 * t + 1 / 2)| ≤ 240 := by linarith only [h1]
    exact (mul_le_mul h1' h5 (abs_nonneg _) (by norm_num)).trans (by norm_num)
  have hb : |8 * qStepD1 (2 * t + 1 / 2) * qStepD1 (2 * t - 3 / 2)| ≤ 7200 := by
    rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 8)]
    have h3' : 8 * |qStepD1 (2 * t + 1 / 2)| ≤ 240 := by linarith only [h3]
    exact (mul_le_mul h3' h4 (abs_nonneg _) (by norm_num)).trans (by norm_num)
  have hc : |4 * qStep (2 * t + 1 / 2) * qStepD2 (2 * t - 3 / 2)| ≤ 240 := by
    rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 4)]
    have h6' : 4 * |qStep (2 * t + 1 / 2)| ≤ 4 := by linarith only [h6]
    exact (mul_le_mul h6' h2 (abs_nonneg _) (by norm_num)).trans (by norm_num)
  have htri1 := abs_sub (4 * qStepD2 (2 * t + 1 / 2) * (1 - qStep (2 * t - 3 / 2)) -
      8 * qStepD1 (2 * t + 1 / 2) * qStepD1 (2 * t - 3 / 2))
    (4 * qStep (2 * t + 1 / 2) * qStepD2 (2 * t - 3 / 2))
  have htri2 := abs_sub (4 * qStepD2 (2 * t + 1 / 2) * (1 - qStep (2 * t - 3 / 2)))
    (8 * qStepD1 (2 * t + 1 / 2) * qStepD1 (2 * t - 3 / 2))
  linarith only [htri1, htri2, ha, hb, hc]

/-!
### Section 2: 1D Complex `C^2` Finite-Difference Estimate and 2D Lattice Summability
-/

/-- For any `C^2` complex function `g` on `ℝ`, the 2nd-order finite difference
`g α - g 0 - α (g 1 - g 0)` is bounded by `|α| (|α| + 1) sup ‖g''‖`. -/
lemma norm_second_diff_le {g g' g'' : ℝ → ℂ} {α M : ℝ} (hM : 0 ≤ M)
    (hd1 : ∀ t, HasDerivAt g (g' t) t) (hd2 : ∀ t, HasDerivAt g' (g'' t) t)
    (hc1 : Continuous g')
    (hb : ∀ t, min 0 (min 1 α) ≤ t → t ≤ max 0 (max 1 α) → ‖g'' t‖ ≤ M) :
    ‖g α - g 0 - (α : ℂ) * (g 1 - g 0)‖ ≤ |α| * (|α| + 1) * M := by
  have hint1 : ∫ u in (0 : ℝ)..1, g' u = g 1 - g 0 :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hd1 t)
      (hc1.intervalIntegrable 0 1)
  have hint_a : (α : ℂ) * ∫ u in (0 : ℝ)..1, g' (α * u) = g α - g 0 := by
    have hd : ∀ u ∈ Set.uIcc (0 : ℝ) 1,
        HasDerivAt (fun x : ℝ => g (α * x)) ((α : ℂ) * g' (α * u)) u := fun u _ => by
      have hm : HasDerivAt (fun x : ℝ => α * x) α u := by
        simpa using (hasDerivAt_id u).const_mul α
      have hcomp := (hd1 (α * u)).scomp u hm
      simpa [Function.comp_def, Complex.real_smul] using hcomp
    have hc : Continuous (fun u : ℝ => (α : ℂ) * g' (α * u)) :=
      continuous_const.mul (hc1.comp (continuous_const.mul continuous_id))
    have hftc : ∫ u in (0 : ℝ)..1, (α : ℂ) * g' (α * u) = g α - g 0 := by
      simpa [mul_one, mul_zero] using
        intervalIntegral.integral_eq_sub_of_hasDerivAt hd (hc.intervalIntegrable 0 1)
    rwa [intervalIntegral.integral_const_mul] at hftc
  have hdiff : g α - g 0 - (α : ℂ) * (g 1 - g 0) =
      (α : ℂ) * ∫ u in (0 : ℝ)..1, (g' (α * u) - g' u) := by
    have hc_a : Continuous (fun u : ℝ => g' (α * u)) :=
      hc1.comp (continuous_const.mul continuous_id)
    have hsub := intervalIntegral.integral_sub
      (hc_a.intervalIntegrable (μ := volume) 0 1) (hc1.intervalIntegrable (μ := volume) 0 1)
    change ∫ u in (0 : ℝ)..1, (g' (α * u) - g' u) =
        (∫ u in (0 : ℝ)..1, g' (α * u)) - (∫ u in (0 : ℝ)..1, g' u) at hsub
    rw [hsub, mul_sub (α : ℂ) (∫ u in (0 : ℝ)..1, g' (α * u)), hint_a, hint1]
  rw [hdiff, norm_mul, Complex.norm_real, Real.norm_eq_abs]
  set lo : ℝ := min 0 (min 1 α)
  set hi : ℝ := max 0 (max 1 α)
  have hS : Convex ℝ (Set.Icc lo hi) := convex_Icc lo hi
  have hmem_Icc : ∀ u ∈ Set.Icc (0 : ℝ) 1, u ∈ Set.Icc lo hi ∧ α * u ∈ Set.Icc lo hi := by
    intro u ⟨hu0, hu1⟩
    constructor
    · refine ⟨(min_le_left _ _).trans hu0, hu1.trans ((le_max_left 1 α).trans (le_max_right 0 _))⟩
    · constructor
      · by_cases hα : 0 ≤ α
        · exact (min_le_left _ _).trans (mul_nonneg hα hu0)
        · have hα' : α ≤ 0 := le_of_not_ge hα
          have h1 : α ≤ α * u := by nlinarith only [hα', hu1]
          exact ((min_le_right 0 _).trans (min_le_right 1 α)).trans h1
      · by_cases hα : 0 ≤ α
        · have h1 : α * u ≤ α := by nlinarith only [hα, hu1]
          exact h1.trans ((le_max_right 1 α).trans (le_max_right 0 _))
        · have hα' : α ≤ 0 := le_of_not_ge hα
          exact (mul_nonpos_of_nonpos_of_nonneg hα' hu0).trans (le_max_left _ _)
  have hint_bnd : ‖∫ u in (0 : ℝ)..1, (g' (α * u) - g' u)‖ ≤ (|α| + 1) * M := by
    have hnorm := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ)) (b := 1)
      (C := (|α| + 1) * M) (f := fun u => g' (α * u) - g' u) fun u hu => by
        rw [Set.uIoc_of_le zero_le_one] at hu
        have huIcc : u ∈ Set.Icc (0 : ℝ) 1 := ⟨hu.1.le, hu.2⟩
        obtain ⟨huS, hauS⟩ := hmem_Icc u huIcc
        have hlip := Convex.norm_image_sub_le_of_norm_deriv_le (f := g') (s := Set.Icc lo hi)
          (fun t _ => (hd2 t).differentiableAt)
          (fun t ht => by rw [(hd2 t).deriv]; exact hb t ht.1 ht.2)
          hS huS hauS
        have habs : ‖α * u - u‖ ≤ |α| + 1 := by
          rw [Real.norm_eq_abs, show α * u - u = (α - 1) * u by ring, abs_mul,
            abs_of_nonneg huIcc.1]
          calc |α - 1| * u ≤ |α - 1| * 1 := mul_le_mul_of_nonneg_left huIcc.2 (abs_nonneg _)
            _ = |α - 1| := mul_one _
            _ ≤ |α| + |1| := abs_sub α 1
            _ = |α| + 1 := by simp
        calc ‖g' (α * u) - g' u‖ ≤ M * ‖α * u - u‖ := hlip
          _ ≤ M * (|α| + 1) := mul_le_mul_of_nonneg_left habs hM
          _ = (|α| + 1) * M := by ring
    simpa only [sub_zero, abs_one, mul_one] using hnorm
  calc |α| * ‖∫ u in (0 : ℝ)..1, (g' (α * u) - g' u)‖
      ≤ |α| * ((|α| + 1) * M) := mul_le_mul_of_nonneg_left hint_bnd (abs_nonneg α)
    _ = |α| * (|α| + 1) * M := by ring

lemma summable_int_sq_rpow {p : ℝ} (hp : 1 < p) :
    Summable (fun a : ℤ => ((1 : ℝ) + (a : ℝ) ^ 2) ^ (-(p / 2))) := by
  have hnat : Summable (fun n : ℕ => ((1 : ℝ) + (n : ℝ) ^ 2) ^ (-(p / 2))) := by
    have hp_sum : Summable (fun n : ℕ => (n : ℝ) ^ (-p)) := by
      simpa [Real.rpow_neg (Nat.cast_nonneg _)] using Real.summable_nat_rpow_inv.mpr hp
    refine Summable.of_nonneg_of_le (fun _ => Real.rpow_nonneg (by positivity) _) ?_
      (hp_sum.add (summable_of_ne_finset_zero (s := {0}) (f := fun n : ℕ => if n = 0 then (1 : ℝ) else 0)
        (fun n hn => by simp [Finset.mem_singleton.not.mp hn])))
    intro n
    by_cases hn : n = 0
    · subst hn; simp; exact Real.rpow_nonneg le_rfl _
    · simp only [ite_eq_right hn, add_zero]
      have hn1 : (0 : ℝ) < (n : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hn
      have hle : ((n : ℝ) ^ 2) ≤ 1 + (n : ℝ) ^ 2 := by linarith only
      have hpow : ((1 : ℝ) + (n : ℝ) ^ 2) ^ (-(p / 2)) ≤ ((n : ℝ) ^ 2) ^ (-(p / 2)) :=
        Real.rpow_le_rpow_of_nonpos (by positivity) hle (by linarith only [hp])
      have heq : ((n : ℝ) ^ 2) ^ (-(p / 2)) = (n : ℝ) ^ (-p) := by
        rw [← Real.rpow_natCast (n : ℝ) 2, ← Real.rpow_mul hn1.le]
        congr 1; push_cast; ring
      exact hpow.trans_eq heq
  refine (summable_int_iff_summable_nat_and_neg (f := fun a : ℤ =>
    ((1 : ℝ) + (a : ℝ) ^ 2) ^ (-(p / 2)))).mpr ⟨?_, ?_⟩
  · simpa using hnat
  · simpa using hnat

set_option maxHeartbeats 400000 in
lemma summable_int_pair_sq_rpow {σ : ℝ} (hσ : 0 < σ) :
    Summable (fun p : ℤ × ℤ => ((1 : ℝ) + (p.1 : ℝ) ^ 2 + (p.2 : ℝ) ^ 2) ^ (-(σ + 1))) := by
  have h1 := summable_int_sq_rpow (p := σ + 1) (by linarith only [hσ])
  have hprod : Summable (fun p : ℤ × ℤ =>
      ((1 : ℝ) + (p.1 : ℝ) ^ 2) ^ (-((σ + 1) / 2)) *
        ((1 : ℝ) + (p.2 : ℝ) ^ 2) ^ (-((σ + 1) / 2))) :=
    h1.mul_of_nonneg h1 (fun a => Real.rpow_nonneg (by linarith only [sq_nonneg (a : ℝ)]) _)
      (fun a => Real.rpow_nonneg (by linarith only [sq_nonneg (a : ℝ)]) _)
  refine Summable.of_nonneg_of_le (fun p => Real.rpow_nonneg (by linarith only [sq_nonneg (p.1 : ℝ), sq_nonneg (p.2 : ℝ)]) _) (fun p => ?_) hprod
  have hpos1 : (0 : ℝ) < 1 + (p.1 : ℝ) ^ 2 := by linarith only [sq_nonneg (p.1 : ℝ)]
  have hpos2 : (0 : ℝ) < 1 + (p.2 : ℝ) ^ 2 := by linarith only [sq_nonneg (p.2 : ℝ)]
  have hpos12 : (0 : ℝ) < 1 + (p.1 : ℝ) ^ 2 + (p.2 : ℝ) ^ 2 := by
    linarith only [sq_nonneg (p.1 : ℝ), sq_nonneg (p.2 : ℝ)]
  have hsq : (1 + (p.1 : ℝ) ^ 2) * (1 + (p.2 : ℝ) ^ 2) ≤ (1 + (p.1 : ℝ) ^ 2 + (p.2 : ℝ) ^ 2) ^ 2 := by
    have ha : 0 ≤ (p.1 : ℝ) ^ 2 := sq_nonneg _
    have hb : 0 ≤ (p.2 : ℝ) ^ 2 := sq_nonneg _
    nlinarith only [ha, hb]
  have hpow : ((1 + (p.1 : ℝ) ^ 2 + (p.2 : ℝ) ^ 2) ^ 2) ^ (-((σ + 1) / 2)) ≤
      ((1 + (p.1 : ℝ) ^ 2) * (1 + (p.2 : ℝ) ^ 2)) ^ (-((σ + 1) / 2)) :=
    Real.rpow_le_rpow_of_nonpos (mul_pos hpos1 hpos2) hsq (by linarith only [hσ])
  have hlhs : ((1 + (p.1 : ℝ) ^ 2 + (p.2 : ℝ) ^ 2) ^ 2) ^ (-((σ + 1) / 2)) =
      (1 + (p.1 : ℝ) ^ 2 + (p.2 : ℝ) ^ 2) ^ (-(σ + 1)) := by
    rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul hpos12.le]; congr 1; push_cast; ring
  rw [hlhs, Real.mul_rpow hpos1.le hpos2.le] at hpow
  exact hpow

/-!
### Section 3: Smooth Kernel `qKernel` and Directional Second-Difference Bound
-/

/-- Smooth kernel `ρ(uv) η(log(u/v) / (4 log φ)) (uv)^{-s}` supported strictly inside the first quadrant. -/
def qKernel (s : ℂ) (u v : ℝ) : ℂ :=
  if 0 < u ∧ 0 < v then
    ((qStep (u * v - 1) * qEta (Real.log (u / v) / (4 * Real.log phi)) : ℝ) : ℂ) *
      ((u * v : ℝ) : ℂ) ^ (-s)
  else 0

private lemma qKernel_small_dichotomy {u v : ℝ} (hu : 0 < u) (hv : 0 < v)
    (hsmall : u < 1 / 4 ∨ v < 1 / 4) :
    (u * v - 1 ≤ 0) ∨
      (Real.log (u / v) / (4 * Real.log phi) ≤ -(1 / 4 : ℝ)) ∨
      ((5 / 4 : ℝ) ≤ Real.log (u / v) / (4 * Real.log phi)) := by
  by_cases huv : u * v ≤ 1
  · left; linarith only [huv]
  · right
    push Not at huv
    have hlogphi : 0 < Real.log phi := Real.log_pos one_lt_phi
    have hphi_le : phi ≤ 2 := by
      unfold phi
      have hsq : Real.sqrt 5 ≤ 3 := by
        have : Real.sqrt 5 ^ 2 ≤ 3 ^ 2 := by rw [sqrt5_sq]; norm_num
        nlinarith only [this, sqrt5_pos]
      linarith only [hsq]
    rcases hsmall with hu4 | hv4
    · left
      have hv4' : 4 < v := by nlinarith only [hu, hv, huv, hu4]
      have hdiv : u / v < phi ^ (-1 : ℝ) := by
        rw [Real.rpow_neg phi_pos.le, Real.rpow_one]
        calc u / v < (1 / 4 : ℝ) / 4 := by
              have h1 : u / v < (1 / 4 : ℝ) / v := div_lt_div_of_pos_right hu4 hv
              have h2 : (1 / 4 : ℝ) / v < (1 / 4 : ℝ) / 4 :=
                div_lt_div_of_pos_left (by norm_num) (by norm_num) hv4'
              exact h1.trans h2
          _ = 1 / 16 := by norm_num
          _ ≤ phi⁻¹ := by rw [one_div]; exact inv_anti₀ phi_pos (by linarith only [hphi_le])
      rw [div_le_iff₀ (by positivity)]
      have hl := Real.log_lt_log (div_pos hu hv) hdiv
      rw [Real.log_rpow phi_pos] at hl
      linarith only [hl]
    · right
      have hu4' : 4 < u := by nlinarith only [hu, hv, huv, hv4]
      have hphi5 : phi ^ (5 : ℝ) < 16 := by
        rw [show (5 : ℝ) = ((5 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
        have hp17 : phi < 17 / 10 := by
          unfold phi
          have : Real.sqrt 5 < 24 / 10 := by
            have h1 : Real.sqrt 5 ^ 2 < (24 / 10 : ℝ) ^ 2 := by rw [sqrt5_sq]; norm_num
            nlinarith only [h1, sqrt5_pos]
          linarith only [this]
        have h1 : phi ^ 5 < (17 / 10 : ℝ) ^ 5 := pow_lt_pow_left₀ hp17 phi_pos.le (by norm_num)
        norm_num at h1; linarith only [h1]
      have hdiv : phi ^ (5 : ℝ) < u / v := by
        calc phi ^ (5 : ℝ) < 16 := hphi5
          _ = (4 : ℝ) / (1 / 4) := by norm_num
          _ < u / v := by
              have h1 : (4 : ℝ) / (1 / 4) < (4 : ℝ) / v :=
                div_lt_div_of_pos_left (by norm_num) hv hv4
              have h2 : (4 : ℝ) / v < u / v := div_lt_div_of_pos_right hu4' hv
              exact h1.trans h2
      rw [le_div_iff₀ (by positivity)]
      have hl := Real.log_lt_log (Real.rpow_pos_of_pos phi_pos 5) hdiv
      rw [Real.log_rpow phi_pos] at hl
      linarith only [hl]

lemma qKernel_eq_zero_of_small {s : ℂ} {u v : ℝ} (h : u < 1 / 4 ∨ v < 1 / 4) :
    qKernel s u v = 0 := by
  unfold qKernel
  split_ifs with hp
  · rcases qKernel_small_dichotomy hp.1 hp.2 h with h1 | h2 | h3
    · rw [qStep_of_le_zero h1, zero_mul, Complex.ofReal_zero, zero_mul]
    · rw [qEta_eq_zero_of_le h2, mul_zero, Complex.ofReal_zero, zero_mul]
    · rw [qEta_eq_zero_of_ge h3, mul_zero, Complex.ofReal_zero, zero_mul]
  · rfl

lemma qKernel_support_bounds {s : ℂ} {u v : ℝ} (hne : qKernel s u v ≠ 0) :
    0 < u ∧ 0 < v ∧ 1 ≤ u * v ∧ 1 / 4 ≤ u ∧ 1 / 4 ≤ v ∧
      phi ^ (-1 : ℝ) ≤ u / v ∧ u / v ≤ phi ^ (5 : ℝ) ∧
      1 + u ^ 2 + v ^ 2 ≤ 20 * (u * v) := by
  have hu4 : 1 / 4 ≤ u := by
    by_contra h; exact hne (qKernel_eq_zero_of_small (Or.inl (lt_of_not_ge h)))
  have hv4 : 1 / 4 ≤ v := by
    by_contra h; exact hne (qKernel_eq_zero_of_small (Or.inr (lt_of_not_ge h)))
  have hu : 0 < u := by linarith only [hu4]
  have hv : 0 < v := by linarith only [hv4]
  have huv : 1 ≤ u * v := by
    by_contra h; apply hne; unfold qKernel
    rw [ite_eq_left ⟨hu, hv⟩, qStep_of_le_zero (by linarith only [h]), zero_mul,
      Complex.ofReal_zero, zero_mul]
  have hlogphi : 0 < Real.log phi := Real.log_pos one_lt_phi
  have hth_lo : -(1 / 4 : ℝ) ≤ Real.log (u / v) / (4 * Real.log phi) := by
    by_contra h; apply hne; unfold qKernel
    rw [ite_eq_left ⟨hu, hv⟩, qEta_eq_zero_of_le (le_of_not_ge h), mul_zero,
      Complex.ofReal_zero, zero_mul]
  have hth_hi : Real.log (u / v) / (4 * Real.log phi) ≤ 5 / 4 := by
    by_contra h; apply hne; unfold qKernel
    rw [ite_eq_left ⟨hu, hv⟩, qEta_eq_zero_of_ge (le_of_not_ge h), mul_zero,
      Complex.ofReal_zero, zero_mul]
  have hdiv_lo : phi ^ (-1 : ℝ) ≤ u / v := by
    have h1 : (-1 : ℝ) * Real.log phi ≤ Real.log (u / v) := by
      have := (le_div_iff₀ (by positivity : 0 < 4 * Real.log phi)).mp hth_lo
      linarith only [this]
    rw [← Real.log_rpow phi_pos] at h1
    exact (Real.log_le_log_iff (Real.rpow_pos_of_pos phi_pos _) (div_pos hu hv)).mp h1
  have hdiv_hi : u / v ≤ phi ^ (5 : ℝ) := by
    have h1 : Real.log (u / v) ≤ (5 : ℝ) * Real.log phi := by
      have := (div_le_iff₀ (by positivity : 0 < 4 * Real.log phi)).mp hth_hi
      linarith only [this]
    rw [← Real.log_rpow phi_pos] at h1
    exact (Real.log_le_log_iff (div_pos hu hv) (Real.rpow_pos_of_pos phi_pos _)).mp h1
  have hphi_lt : phi < 17 / 10 := by
    unfold phi
    have : Real.sqrt 5 < 24 / 10 := by
      have h1 : Real.sqrt 5 ^ 2 < (24 / 10 : ℝ) ^ 2 := by rw [sqrt5_sq]; norm_num
      nlinarith only [h1, sqrt5_pos]
    linarith only [this]
  have hphi5_le : phi ^ (5 : ℝ) ≤ 15 := by
    rw [show (5 : ℝ) = ((5 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    have h1 : phi ^ 5 < (17 / 10 : ℝ) ^ 5 := pow_lt_pow_left₀ hphi_lt phi_pos.le (by norm_num)
    norm_num at h1; linarith only [h1]
  have hu2_le : u ^ 2 ≤ 15 * (u * v) := by
    have h1 : u ≤ 15 * v := (div_le_iff₀ hv).mp (hdiv_hi.trans hphi5_le)
    nlinarith only [h1, hu]
  have hv2_le : v ^ 2 ≤ 2 * (u * v) := by
    have h1 : v ≤ phi * u := by
      rw [Real.rpow_neg phi_pos.le, Real.rpow_one] at hdiv_lo
      have h2 := (le_div_iff₀ hv).mp hdiv_lo
      calc v = phi * (phi⁻¹ * v) := by field_simp [phi_pos.ne']
        _ ≤ phi * u := mul_le_mul_of_nonneg_left h2 phi_pos.le
    have h2 : v ^ 2 ≤ phi * (u * v) := by nlinarith only [h1, hv]
    have huv_pos : 0 < u * v := mul_pos hu hv
    nlinarith only [h2, hphi_lt, huv_pos]
  exact ⟨hu, hv, huv, hu4, hv4, hdiv_lo, hdiv_hi, by linarith only [huv, hu2_le, hv2_le]⟩

set_option maxHeartbeats 800000 in
/-- Second-order directional difference bound for `qKernel` along any line `(u₀ + t u₁, v₀ + t v₁)`. -/
lemma qKernel_line_second_diff {s : ℂ} (hs : 0 < s.re) (u₀ v₀ u₁ v₁ α : ℝ) :
    let g : ℝ → ℂ := fun t => qKernel s (u₀ + t * u₁) (v₀ + t * v₁)
    ∃ C : ℝ, 0 ≤ C ∧ C = 10 ^ 7 * (1 + ‖s‖ + ‖s‖ ^ 2) * (20 : ℝ) ^ (s.re + 1) * (u₁ ^ 2 + v₁ ^ 2) ∧
      ∀ M : ℝ, (∀ t, min 0 (min 1 α) ≤ t → t ≤ max 0 (max 1 α) →
        (1 + (u₀ + t * u₁) ^ 2 + (v₀ + t * v₁) ^ 2) ^ (-s.re - 1) ≤ M) →
      ‖g α - g 0 - (α : ℂ) * (g 1 - g 0)‖ ≤ |α| * (|α| + 1) * C * M := by
  intro g
  set C : ℝ := 10 ^ 7 * (1 + ‖s‖ + ‖s‖ ^ 2) * (20 : ℝ) ^ (s.re + 1) * (u₁ ^ 2 + v₁ ^ 2)
  refine ⟨C, by dsimp [C]; positivity, rfl, fun M hM => ?_⟩
  have hlogphi : 0 < Real.log phi := Real.log_pos one_lt_phi
  have hlogphi_ge : 1 / 3 ≤ Real.log phi := by
    have hphi_ge : (3 / 2 : ℝ) ≤ phi := by
      unfold phi
      have : (2 : ℝ) ≤ Real.sqrt 5 := by
        have h1 : (2 : ℝ) ^ 2 ≤ Real.sqrt 5 ^ 2 := by rw [sqrt5_sq]; norm_num
        nlinarith only [h1, sqrt5_pos]
      linarith only [this]
    have hexp : Real.exp (1 / 3 : ℝ) ≤ 3 / 2 := by
      have h := Real.exp_one_lt_d9
      have h3 : Real.exp (1 / 3 : ℝ) ^ 3 = Real.exp 1 := by
        rw [← Real.exp_nat_mul]; norm_num
      have hpos := Real.exp_pos (1 / 3 : ℝ)
      by_contra hgt; push Not at hgt
      have : (3 / 2 : ℝ) ^ 3 < Real.exp (1 / 3 : ℝ) ^ 3 := pow_lt_pow_left₀ hgt (by norm_num) (by norm_num)
      rw [h3] at this; norm_num at this; linarith only [this, h]
    have hlog := Real.log_le_log (Real.exp_pos _) (hexp.trans hphi_ge)
    rwa [Real.log_exp] at hlog
  let u : ℝ → ℝ := fun t => u₀ + t * u₁
  let v : ℝ → ℝ := fun t => v₀ + t * v₁
  have hcu : Continuous u := continuous_const.add (continuous_id.mul continuous_const)
  have hcv : Continuous v := continuous_const.add (continuous_id.mul continuous_const)
  let P : ℝ → ℝ := fun t => u t * v t
  let P1 : ℝ → ℝ := fun t => u₁ * v t + u t * v₁
  let P2 : ℝ := 2 * u₁ * v₁
  let L : ℝ → ℝ := fun t => Real.log (u t / v t) / (4 * Real.log phi)
  let L1 : ℝ → ℝ := fun t => (u₁ / u t - v₁ / v t) / (4 * Real.log phi)
  let L2 : ℝ → ℝ := fun t => (-(u₁ ^ 2 / u t ^ 2) + v₁ ^ 2 / v t ^ 2) / (4 * Real.log phi)
  let R : ℝ → ℂ := fun t => ((qStep (P t - 1) : ℝ) : ℂ)
  let R1 : ℝ → ℂ := fun t => ((qStepD1 (P t - 1) * P1 t : ℝ) : ℂ)
  let R2 : ℝ → ℂ := fun t => ((qStepD2 (P t - 1) * P1 t ^ 2 + qStepD1 (P t - 1) * P2 : ℝ) : ℂ)
  let E : ℝ → ℂ := fun t => ((qEta (L t) : ℝ) : ℂ)
  let E1 : ℝ → ℂ := fun t => ((qEtaD1 (L t) * L1 t : ℝ) : ℂ)
  let E2 : ℝ → ℂ := fun t => ((qEtaD2 (L t) * L1 t ^ 2 + qEtaD1 (L t) * L2 t : ℝ) : ℂ)
  let W : ℝ → ℂ := fun t => ((P t : ℝ) : ℂ) ^ (-s)
  let W1 : ℝ → ℂ := fun t => (-s) * ((P1 t / P t : ℝ) : ℂ) * W t
  let W2 : ℝ → ℂ := fun t =>
    ((-s) * ((P2 / P t - P1 t ^ 2 / P t ^ 2 : ℝ) : ℂ) +
      (-s) ^ 2 * ((P1 t ^ 2 / P t ^ 2 : ℝ) : ℂ)) * W t
  let g' : ℝ → ℂ := fun t =>
    if 0 < u t ∧ 0 < v t then R1 t * E t * W t + R t * E1 t * W t + R t * E t * W1 t else 0
  let g'' : ℝ → ℂ := fun t =>
    if 0 < u t ∧ 0 < v t then
      R2 t * E t * W t + R t * E2 t * W t + R t * E t * W2 t +
      2 * (R1 t * E1 t * W t + R1 t * E t * W1 t + R t * E1 t * W1 t)
    else 0
  -- Helper: vanishing of R/R1/R2 or E/E1/E2 outside support
  have hR_zero : ∀ t, P t - 1 ≤ 0 → R t = 0 ∧ R1 t = 0 ∧ R2 t = 0 := fun t hP0 => by
    have h1 : qStep (P t - 1) = 0 := qStep_of_le_zero hP0
    have h2 : qStepD1 (P t - 1) = 0 := by unfold qStepD1; rw [ite_eq_right]; intro h; linarith only [h.1, hP0]
    have h3 : qStepD2 (P t - 1) = 0 := by unfold qStepD2; rw [ite_eq_right]; intro h; linarith only [h.1, hP0]
    exact ⟨by dsimp [R]; rw [h1]; simp, by dsimp [R1]; rw [h2]; simp, by dsimp [R2]; rw [h2, h3]; simp⟩
  have hE_zero_lo : ∀ t, L t ≤ -(1 / 4 : ℝ) → E t = 0 ∧ E1 t = 0 ∧ E2 t = 0 := fun t hL1 => by
    have h0 : qStep (2 * L t + 1 / 2) = 0 := qStep_of_le_zero (by linarith only [hL1])
    have h1 : qStepD1 (2 * L t + 1 / 2) = 0 := by
      unfold qStepD1; rw [ite_eq_right]; intro h; linarith only [h.1, hL1]
    have h2 : qStepD2 (2 * L t + 1 / 2) = 0 := by
      unfold qStepD2; rw [ite_eq_right]; intro h; linarith only [h.1, hL1]
    exact ⟨by dsimp [E, qEta]; rw [h0]; simp,
      by dsimp [E1, qEtaD1]; rw [h0, h1]; simp,
      by dsimp [E2, qEtaD1, qEtaD2]; rw [h0, h1, h2]; simp⟩
  have hE_zero_hi : ∀ t, (5 / 4 : ℝ) ≤ L t → E t = 0 ∧ E1 t = 0 ∧ E2 t = 0 := fun t hL2 => by
    have h0 : qStep (2 * L t - 3 / 2) = 1 := qStep_of_one_le (by linarith only [hL2])
    have h1 : qStepD1 (2 * L t - 3 / 2) = 0 := by
      unfold qStepD1; rw [ite_eq_right]; intro h; linarith only [h.2, hL2]
    have h2 : qStepD2 (2 * L t - 3 / 2) = 0 := by
      unfold qStepD2; rw [ite_eq_right]; intro h; linarith only [h.2, hL2]
    exact ⟨by dsimp [E, qEta]; rw [h0]; simp,
      by dsimp [E1, qEtaD1]; rw [h0, h1]; simp,
      by dsimp [E2, qEtaD1, qEtaD2]; rw [h0, h1, h2]; simp⟩
  have hvanish : ∀ t : ℝ, u t < 1 / 4 ∨ v t < 1 / 4 → g t = 0 ∧ g' t = 0 ∧ g'' t = 0 := by
    intro t hsmall
    refine ⟨qKernel_eq_zero_of_small hsmall, ?_, ?_⟩
    · dsimp only [g']; split_ifs with hp
      · rcases qKernel_small_dichotomy hp.1 hp.2 hsmall with h1 | h2 | h3
        · obtain ⟨r0, r1, _⟩ := hR_zero t h1; simp [r0, r1]
        · obtain ⟨e0, e1, _⟩ := hE_zero_lo t h2; simp [e0, e1]
        · obtain ⟨e0, e1, _⟩ := hE_zero_hi t h3; simp [e0, e1]
      · rfl
    · dsimp only [g'']; split_ifs with hp
      · rcases qKernel_small_dichotomy hp.1 hp.2 hsmall with h1 | h2 | h3
        · obtain ⟨r0, r1, r2⟩ := hR_zero t h1; simp [r0, r1, r2]
        · obtain ⟨e0, e1, e2⟩ := hE_zero_lo t h2; simp [e0, e1, e2]
        · obtain ⟨e0, e1, e2⟩ := hE_zero_hi t h3; simp [e0, e1, e2]
      · rfl
  -- Derivatives on the open set {0 < u t ∧ 0 < v t}
  have hderiv_pos : ∀ t : ℝ, 0 < u t ∧ 0 < v t →
      HasDerivAt (fun x => R x * E x * W x) (R1 t * E t * W t + R t * E1 t * W t + R t * E t * W1 t) t ∧
      HasDerivAt (fun x => R1 x * E x * W x + R x * E1 x * W x + R x * E x * W1 x)
        (R2 t * E t * W t + R t * E2 t * W t + R t * E t * W2 t +
          2 * (R1 t * E1 t * W t + R1 t * E t * W1 t + R t * E1 t * W1 t)) t := by
    intro t ⟨hu, hv⟩
    have hdu : HasDerivAt u u₁ t := by
      have h := (hasDerivAt_const t u₀).fun_add ((hasDerivAt_id t).mul_const u₁)
      simpa [u] using h
    have hdv : HasDerivAt v v₁ t := by
      have h := (hasDerivAt_const t v₀).fun_add ((hasDerivAt_id t).mul_const v₁)
      simpa [v] using h
    have hdP : HasDerivAt P (P1 t) t := by
      have h := hdu.fun_mul hdv
      change HasDerivAt P _ t at h
      exact h
    have hdP1 : HasDerivAt P1 P2 t := by
      have h := (hdv.const_mul u₁).fun_add (hdu.mul_const v₁)
      change HasDerivAt P1 _ t at h
      convert h using 1; dsimp [P2]; ring
    have hPpos : 0 < P t := mul_pos hu hv
    have hdR : HasDerivAt R (R1 t) t := by
      have h := ((hasDerivAt_qStep (P t - 1)).comp t (hdP.sub_const 1)).ofReal_comp
      simpa [R, R1] using h
    have hdR1 : HasDerivAt R1 (R2 t) t := by
      have h1 : HasDerivAt (fun x => qStepD1 (P x - 1)) (qStepD2 (P t - 1) * P1 t) t := by
        simpa only [Function.comp_def] using (hasDerivAt_qStepD1 (P t - 1)).comp t (hdP.sub_const 1)
      have h := (h1.fun_mul hdP1).ofReal_comp
      convert h using 1; dsimp only [R2]; push_cast; ring
    have hdL : HasDerivAt L (L1 t) t := by
      have hlu : HasDerivAt (fun x => Real.log (u x)) (u₁ / u t) t := hdu.log hu.ne'
      have hlv : HasDerivAt (fun x => Real.log (v x)) (v₁ / v t) t := hdv.log hv.ne'
      have hev : (fun x => Real.log (u x / v x)) =ᶠ[𝓝 t] fun x => Real.log (u x) - Real.log (v x) := by
        have hopen : IsOpen {x : ℝ | 0 < u x ∧ 0 < v x} :=
          (isOpen_lt (continuous_const : Continuous fun _ : ℝ => (0 : ℝ)) hcu).inter
            (isOpen_lt (continuous_const : Continuous fun _ : ℝ => (0 : ℝ)) hcv)
        filter_upwards [hopen.mem_nhds ⟨hu, hv⟩] with x ⟨hux, hvx⟩
        exact Real.log_div hux.ne' hvx.ne'
      exact ((hlu.fun_sub hlv).congr_of_eventuallyEq hev).div_const (4 * Real.log phi)
    have hdL1 : HasDerivAt L1 (L2 t) t := by
      have h1 : HasDerivAt (fun x => u₁ / u x) (-(u₁ ^ 2 / u t ^ 2)) t := by
        convert (hasDerivAt_const t u₁).fun_div hdu hu.ne' using 1; ring
      have h2 : HasDerivAt (fun x => v₁ / v x) (-(v₁ ^ 2 / v t ^ 2)) t := by
        convert (hasDerivAt_const t v₁).fun_div hdv hv.ne' using 1; ring
      convert (h1.fun_sub h2).div_const (4 * Real.log phi) using 1
      dsimp [L2]; ring
    have hdE : HasDerivAt E (E1 t) t := by
      have h := ((hasDerivAt_qEta (L t)).comp t hdL).ofReal_comp
      simpa [E, E1] using h
    have hdE1 : HasDerivAt E1 (E2 t) t := by
      have h1 : HasDerivAt (fun x => qEtaD1 (L x)) (qEtaD2 (L t) * L1 t) t := by
        simpa only [Function.comp_def] using (hasDerivAt_qEtaD1 (L t)).comp t hdL
      have h := (h1.fun_mul hdL1).ofReal_comp
      convert h using 1; dsimp only [E2]; push_cast; ring
    have hdW : HasDerivAt W (W1 t) t := by
      have hlogP : HasDerivAt (fun x => Real.log (P x)) (P1 t / P t) t := hdP.log hPpos.ne'
      have hexp : HasDerivAt (fun x : ℝ => Complex.exp (((Real.log (P x) : ℝ) : ℂ) * (-s)))
          (Complex.exp (((Real.log (P t) : ℝ) : ℂ) * (-s)) * (((P1 t / P t : ℝ) : ℂ) * (-s))) t :=
        (hlogP.ofReal_comp.mul_const (-s)).cexp
      have hev : W =ᶠ[𝓝 t] fun x : ℝ => Complex.exp (((Real.log (P x) : ℝ) : ℂ) * (-s)) := by
        have hopen : IsOpen {x : ℝ | 0 < P x} :=
          isOpen_lt (continuous_const : Continuous fun _ : ℝ => (0 : ℝ)) (hcu.mul hcv)
        filter_upwards [hopen.mem_nhds hPpos] with x hx
        dsimp only [W]
        rw [Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr hx.ne'), Complex.ofReal_log hx.le]
      have hW_eq : Complex.exp (((Real.log (P t) : ℝ) : ℂ) * (-s)) = W t := by
        dsimp only [W]
        rw [Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr hPpos.ne'), Complex.ofReal_log hPpos.le]
      have h2 := hexp.congr_of_eventuallyEq hev
      convert h2 using 1
      rw [hW_eq]; dsimp only [W1]; ring
    have hdW1 : HasDerivAt W1 (W2 t) t := by
      have hquot : HasDerivAt (fun x : ℝ => ((P1 x / P x : ℝ) : ℂ))
          (((P2 / P t - P1 t ^ 2 / P t ^ 2 : ℝ) : ℂ)) t := by
        have hq := hdP1.fun_div hdP hPpos.ne'
        convert hq.ofReal_comp using 1
        congr 1; field_simp [hPpos.ne']
      have hmul := (hquot.const_mul (-s)).fun_mul hdW
      convert hmul using 1
      dsimp [W2, W1]
      push_cast; ring
    constructor
    · convert (hdR.fun_mul hdE).fun_mul hdW using 1; ring
    · have h1 := (hdR1.fun_mul hdE).fun_mul hdW
      have h2 := (hdR.fun_mul hdE1).fun_mul hdW
      have h3 := (hdR.fun_mul hdE).fun_mul hdW1
      convert (h1.fun_add h2).fun_add h3 using 1; ring
  have hd1 : ∀ t, HasDerivAt g (g' t) t := by
    intro t
    by_cases hpos : 0 < u t ∧ 0 < v t
    · have hopen : IsOpen {x : ℝ | 0 < u x ∧ 0 < v x} :=
        (isOpen_lt (continuous_const : Continuous fun _ : ℝ => (0 : ℝ)) hcu).inter
          (isOpen_lt (continuous_const : Continuous fun _ : ℝ => (0 : ℝ)) hcv)
      have hev : g =ᶠ[𝓝 t] fun x => R x * E x * W x := by
        filter_upwards [hopen.mem_nhds hpos] with x hx
        dsimp only [g, qKernel, R, E, W]
        rw [ite_eq_left hx, Complex.ofReal_mul]
      have hg' : g' t = R1 t * E t * W t + R t * E1 t * W t + R t * E t * W1 t := by
        dsimp only [g']; rw [ite_eq_left hpos]
      rw [hg']
      exact (hderiv_pos t hpos).1.congr_of_eventuallyEq hev
    · have hsmall : u t < 1 / 4 ∨ v t < 1 / 4 := by
        rcases not_and_or.mp hpos with h1 | h2
        · left; linarith only [le_of_not_gt h1]
        · right; linarith only [le_of_not_gt h2]
      have hopen : IsOpen {x : ℝ | u x < 1 / 4 ∨ v x < 1 / 4} :=
        (isOpen_lt hcu continuous_const).union (isOpen_lt hcv continuous_const)
      have hev : g =ᶠ[𝓝 t] fun _ => 0 := by
        filter_upwards [hopen.mem_nhds hsmall] with x hx
        exact (hvanish x hx).1
      rw [(hvanish t hsmall).2.1]
      exact (hasDerivAt_const t (0 : ℂ)).congr_of_eventuallyEq hev
  have hd2 : ∀ t, HasDerivAt g' (g'' t) t := by
    intro t
    by_cases hpos : 0 < u t ∧ 0 < v t
    · have hopen : IsOpen {x : ℝ | 0 < u x ∧ 0 < v x} :=
        (isOpen_lt (continuous_const : Continuous fun _ : ℝ => (0 : ℝ)) hcu).inter
          (isOpen_lt (continuous_const : Continuous fun _ : ℝ => (0 : ℝ)) hcv)
      have hev : g' =ᶠ[𝓝 t] fun x => R1 x * E x * W x + R x * E1 x * W x + R x * E x * W1 x := by
        filter_upwards [hopen.mem_nhds hpos] with x hx
        dsimp only [g']; rw [ite_eq_left hx]
      have hg'' : g'' t = R2 t * E t * W t + R t * E2 t * W t + R t * E t * W2 t +
          2 * (R1 t * E1 t * W t + R1 t * E t * W1 t + R t * E1 t * W1 t) := by
        dsimp only [g'']; rw [ite_eq_left hpos]
      rw [hg'']
      exact (hderiv_pos t hpos).2.congr_of_eventuallyEq hev
    · have hsmall : u t < 1 / 4 ∨ v t < 1 / 4 := by
        rcases not_and_or.mp hpos with h1 | h2
        · left; linarith only [le_of_not_gt h1]
        · right; linarith only [le_of_not_gt h2]
      have hopen : IsOpen {x : ℝ | u x < 1 / 4 ∨ v x < 1 / 4} :=
        (isOpen_lt hcu continuous_const).union (isOpen_lt hcv continuous_const)
      have hev : g' =ᶠ[𝓝 t] fun _ => 0 := by
        filter_upwards [hopen.mem_nhds hsmall] with x hx
        exact (hvanish x hx).2.1
      rw [(hvanish t hsmall).2.2]
      exact (hasDerivAt_const t (0 : ℂ)).congr_of_eventuallyEq hev
  have hc1 : Continuous g' := continuous_iff_continuousAt.mpr fun t => (hd2 t).continuousAt
  have hg''_bnd : ∀ t : ℝ, ‖g'' t‖ ≤ C * (1 + u t ^ 2 + v t ^ 2) ^ (-s.re - 1) := by
    intro t
    by_cases hgt : g'' t = 0
    · rw [hgt, norm_zero]; exact mul_nonneg (by dsimp [C]; positivity) (Real.rpow_nonneg (by positivity) _)
    have hpos : 0 < u t ∧ 0 < v t := by
      by_contra h; apply hgt; dsimp only [g'']; rw [ite_eq_right h]
    have hP1_ge : 1 ≤ P t := by
      by_contra h; apply hgt; dsimp only [g'']; rw [ite_eq_left hpos]
      obtain ⟨r0, r1, r2⟩ := hR_zero t (by linarith only [h]); simp [r0, r1, r2]
    have hL_lo : -(1 / 4 : ℝ) ≤ L t := by
      by_contra h; apply hgt; dsimp only [g'']; rw [ite_eq_left hpos]
      obtain ⟨e0, e1, e2⟩ := hE_zero_lo t (le_of_not_ge h); simp [e0, e1, e2]
    have hL_hi : L t ≤ 5 / 4 := by
      by_contra h; apply hgt; dsimp only [g'']; rw [ite_eq_left hpos]
      obtain ⟨e0, e1, e2⟩ := hE_zero_hi t (le_of_not_ge h); simp [e0, e1, e2]
    set Q : ℝ := 1 + u t ^ 2 + v t ^ 2
    have hQpos : 0 < Q := by dsimp [Q]; positivity
    have hPpos : 0 < P t := mul_pos hpos.1 hpos.2
    have hphi_lt : phi < 17 / 10 := by
      unfold phi
      have : Real.sqrt 5 < 24 / 10 := by
        have h1 : Real.sqrt 5 ^ 2 < (24 / 10 : ℝ) ^ 2 := by rw [sqrt5_sq]; norm_num
        nlinarith only [h1, sqrt5_pos]
      linarith only [this]
    have hdiv_lo : phi ^ (-1 : ℝ) ≤ u t / v t := by
      have h1 : (-1 : ℝ) * Real.log phi ≤ Real.log (u t / v t) := by
        have := (le_div_iff₀ (by positivity : 0 < 4 * Real.log phi)).mp hL_lo; linarith only [this]
      rw [← Real.log_rpow phi_pos] at h1
      exact (Real.log_le_log_iff (Real.rpow_pos_of_pos phi_pos _) (div_pos hpos.1 hpos.2)).mp h1
    have hdiv_hi : u t / v t ≤ 15 := by
      have h1 : Real.log (u t / v t) ≤ (5 : ℝ) * Real.log phi := by
        have := (div_le_iff₀ (by positivity : 0 < 4 * Real.log phi)).mp hL_hi; linarith only [this]
      rw [← Real.log_rpow phi_pos] at h1
      have h2 := (Real.log_le_log_iff (div_pos hpos.1 hpos.2) (Real.rpow_pos_of_pos phi_pos _)).mp h1
      have hphi5 : phi ^ (5 : ℝ) ≤ 15 := by
        rw [show (5 : ℝ) = ((5 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
        have := pow_lt_pow_left₀ hphi_lt phi_pos.le (by norm_num : 5 ≠ 0)
        norm_num at this; linarith only [this]
      exact h2.trans hphi5
    have hQ_le_20P : Q ≤ 20 * P t := by
      have hu2 : u t ^ 2 ≤ 15 * P t := by
        have h1 := (div_le_iff₀ hpos.2).mp hdiv_hi; dsimp [P]; nlinarith only [h1, hpos.1]
      have hv2 : v t ^ 2 ≤ 2 * P t := by
        rw [Real.rpow_neg phi_pos.le, Real.rpow_one] at hdiv_lo
        have h1 := (le_div_iff₀ hpos.2).mp hdiv_lo
        have h2 : v t ≤ phi * u t := by
          calc v t = phi * (phi⁻¹ * v t) := by field_simp [phi_pos.ne']
            _ ≤ phi * u t := mul_le_mul_of_nonneg_left h1 phi_pos.le
        have h3 : v t ^ 2 ≤ phi * P t := by dsimp [P]; nlinarith only [h2, hpos.2]
        nlinarith only [h3, hphi_lt, hPpos]
      dsimp [Q]; linarith only [hP1_ge, hu2, hv2]
    have hu_sq_ge : P t / 2 ≤ u t ^ 2 := by
      rw [Real.rpow_neg phi_pos.le, Real.rpow_one] at hdiv_lo
      have h1 := (le_div_iff₀ hpos.2).mp hdiv_lo
      have h2 : v t ≤ 2 * u t := by
        calc v t = phi * (phi⁻¹ * v t) := by field_simp [phi_pos.ne']
          _ ≤ phi * u t := mul_le_mul_of_nonneg_left h1 phi_pos.le
          _ ≤ 2 * u t := by nlinarith only [hphi_lt, hpos.1]
      dsimp [P]; nlinarith only [h2, hpos.1]
    have hv_sq_ge : P t / 15 ≤ v t ^ 2 := by
      have h1 := (div_le_iff₀ hpos.2).mp hdiv_hi
      dsimp [P]; nlinarith only [h1, hpos.2]
    set V : ℝ := Real.sqrt (u₁ ^ 2 + v₁ ^ 2)
    have hV_nn : 0 ≤ V := Real.sqrt_nonneg _
    have hV2 : V ^ 2 = u₁ ^ 2 + v₁ ^ 2 := Real.sq_sqrt (by positivity)
    have hu1_le : |u₁| ≤ V := by
      rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt (by linarith only [sq_nonneg v₁])
    have hv1_le : |v₁| ≤ V := by
      rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt (by linarith only [sq_nonneg u₁])
    have hW_norm : ‖W t‖ ≤ (20 : ℝ) ^ s.re * Q ^ (-s.re) := by
      dsimp [W]
      rw [Complex.norm_cpow_eq_rpow_re_of_pos hPpos, Complex.neg_re]
      have h1 : Q / 20 ≤ P t := by linarith only [hQ_le_20P]
      calc P t ^ (-s.re) ≤ (Q / 20) ^ (-s.re) :=
            Real.rpow_le_rpow_of_nonpos (by positivity) h1 (by linarith only [hs])
        _ = (20 : ℝ) ^ s.re * Q ^ (-s.re) := by
            rw [div_eq_mul_inv, Real.mul_rpow hQpos.le (by positivity),
              Real.inv_rpow (by norm_num : (0 : ℝ) ≤ 20), Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 20),
              inv_inv, mul_comm]
    have hR_norm : ‖R t‖ ≤ 1 := by
      dsimp [R]; rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (qStep_nonneg _)]
      exact qStep_le_one _
    have hE_norm : ‖E t‖ ≤ 1 := by
      dsimp [E]; rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (qEta_nonneg _)]
      exact qEta_le_one _
    have hu_inv : 1 / u t ≤ 4 / Real.sqrt (P t) := by
      rw [div_le_div_iff₀ hpos.1 (Real.sqrt_pos.mpr hPpos), one_mul]
      have hsq : Real.sqrt (P t) ^ 2 ≤ (4 * u t) ^ 2 := by
        rw [Real.sq_sqrt hPpos.le]; nlinarith only [hu_sq_ge]
      nlinarith only [hsq, Real.sqrt_nonneg (P t), hpos.1]
    have hv_inv : 1 / v t ≤ 4 / Real.sqrt (P t) := by
      rw [div_le_div_iff₀ hpos.2 (Real.sqrt_pos.mpr hPpos), one_mul]
      have hsq : Real.sqrt (P t) ^ 2 ≤ (4 * v t) ^ 2 := by
        rw [Real.sq_sqrt hPpos.le]; nlinarith only [hv_sq_ge]
      nlinarith only [hsq, Real.sqrt_nonneg (P t), hpos.2]
    have hu_pos : 0 < u t := hpos.1
    have hv_pos : 0 < v t := hpos.2
    have hP1_div_P : |P1 t / P t| ≤ 10 * V / Real.sqrt (P t) := by
      have h1 : P1 t / P t = u₁ / u t + v₁ / v t := by dsimp [P1, P]; field_simp [hu_pos.ne', hv_pos.ne']
      rw [h1]
      calc |u₁ / u t + v₁ / v t|
          ≤ |u₁ / u t| + |v₁ / v t| := abs_add_le _ _
        _ = |u₁| * (1 / u t) + |v₁| * (1 / v t) := by
            rw [abs_div, abs_div, abs_of_pos hu_pos, abs_of_pos hv_pos]; ring
        _ ≤ V * (4 / Real.sqrt (P t)) + V * (4 / Real.sqrt (P t)) :=
            (add_le_add (mul_le_mul hu1_le hu_inv (by positivity) hV_nn)
              (mul_le_mul hv1_le hv_inv (by positivity) hV_nn))
        _ ≤ 10 * V / Real.sqrt (P t) := by
            have : 0 ≤ V / Real.sqrt (P t) := by positivity
            linarith only [this, show V * (4 / Real.sqrt (P t)) + V * (4 / Real.sqrt (P t)) =
              8 * (V / Real.sqrt (P t)) by ring, show 10 * V / Real.sqrt (P t) = 10 * (V / Real.sqrt (P t)) by ring]
    have hP2_div_P : |P2 / P t| ≤ V ^ 2 / P t := by
      dsimp [P2]; rw [abs_div, abs_of_pos hPpos]
      refine div_le_div_of_nonneg_right ?_ hPpos.le
      rw [hV2]
      have h1 : |2 * u₁ * v₁| = 2 * |u₁| * |v₁| := by rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
      rw [h1]; nlinarith only [sq_nonneg (|u₁| - |v₁|), sq_abs u₁, sq_abs v₁]
    have hR1_norm : ‖R1 t‖ ≤ 600 * V / Real.sqrt (P t) := by
      dsimp [R1]; rw [Complex.norm_real, Real.norm_eq_abs, abs_mul]
      by_cases hP2 : P t < 2
      · have hP1_le : |P1 t| ≤ 20 * V / Real.sqrt (P t) := by
          have : |P1 t| = P t * |P1 t / P t| := by rw [abs_div, abs_of_pos hPpos]; field_simp [hPpos.ne']
          rw [this]
          calc P t * |P1 t / P t| ≤ 2 * (10 * V / Real.sqrt (P t)) :=
                mul_le_mul hP2.le hP1_div_P (abs_nonneg _) (by norm_num)
            _ = 20 * V / Real.sqrt (P t) := by ring
        calc |qStepD1 (P t - 1)| * |P1 t| ≤ 30 * (20 * V / Real.sqrt (P t)) :=
              mul_le_mul (abs_qStepD1_le _) hP1_le (abs_nonneg _) (by norm_num)
          _ = 600 * V / Real.sqrt (P t) := by ring
      · have h0 : qStepD1 (P t - 1) = 0 := by
          unfold qStepD1; rw [ite_eq_right]; intro h; linarith only [h.2, hP2]
        rw [h0, abs_zero, zero_mul]; positivity
    have hR2_norm : ‖R2 t‖ ≤ 30000 * V ^ 2 / P t := by
      dsimp [R2]; rw [Complex.norm_real, Real.norm_eq_abs]
      by_cases hP2 : P t < 2
      · have hP1_le : |P1 t| ≤ 20 * V / Real.sqrt (P t) := by
          have : |P1 t| = P t * |P1 t / P t| := by rw [abs_div, abs_of_pos hPpos]; field_simp [hPpos.ne']
          rw [this]
          calc P t * |P1 t / P t| ≤ 2 * (10 * V / Real.sqrt (P t)) :=
                mul_le_mul hP2.le hP1_div_P (abs_nonneg _) (by norm_num)
            _ = 20 * V / Real.sqrt (P t) := by ring
        have hP1sq : P1 t ^ 2 ≤ 400 * V ^ 2 / P t := by
          have h1 := pow_le_pow_left₀ (abs_nonneg _) hP1_le 2
          rw [sq_abs, div_pow, mul_pow, Real.sq_sqrt hPpos.le] at h1
          linarith only [h1, show (20 : ℝ) ^ 2 * V ^ 2 / P t = 400 * V ^ 2 / P t by ring]
        have hP2_le : |P2| ≤ 2 * V ^ 2 / P t := by
          have : |P2| = P t * |P2 / P t| := by rw [abs_div, abs_of_pos hPpos]; field_simp [hPpos.ne']
          rw [this]
          calc P t * |P2 / P t| ≤ 2 * (V ^ 2 / P t) :=
                mul_le_mul hP2.le hP2_div_P (abs_nonneg _) (by norm_num)
            _ = 2 * V ^ 2 / P t := by ring
        calc |qStepD2 (P t - 1) * P1 t ^ 2 + qStepD1 (P t - 1) * P2|
            ≤ |qStepD2 (P t - 1) * P1 t ^ 2| + |qStepD1 (P t - 1) * P2| := abs_add_le _ _
          _ = |qStepD2 (P t - 1)| * P1 t ^ 2 + |qStepD1 (P t - 1)| * |P2| := by
              rw [abs_mul, abs_mul, abs_of_nonneg (sq_nonneg (P1 t))]
          _ ≤ 60 * (400 * V ^ 2 / P t) + 30 * (2 * V ^ 2 / P t) :=
              (add_le_add (mul_le_mul (abs_qStepD2_le _) hP1sq (sq_nonneg _) (by norm_num))
                (mul_le_mul (abs_qStepD1_le _) hP2_le (abs_nonneg _) (by norm_num)))
          _ ≤ 30000 * V ^ 2 / P t := by
              have : 0 ≤ V ^ 2 / P t := by positivity
              linarith only [this, show 60 * (400 * V ^ 2 / P t) + 30 * (2 * V ^ 2 / P t) =
                24060 * (V ^ 2 / P t) by ring, show 30000 * V ^ 2 / P t = 30000 * (V ^ 2 / P t) by ring]
      · have h1 : qStepD1 (P t - 1) = 0 := by unfold qStepD1; rw [ite_eq_right]; intro h; linarith only [h.2, hP2]
        have h2 : qStepD2 (P t - 1) = 0 := by unfold qStepD2; rw [ite_eq_right]; intro h; linarith only [h.2, hP2]
        rw [h1, h2]; simp; positivity
    have hL1_le : |L1 t| ≤ 10 * V / Real.sqrt (P t) := by
      dsimp [L1]; rw [abs_div, abs_of_pos (by positivity : 0 < 4 * Real.log phi)]
      have hden : 1 ≤ 4 * Real.log phi := by linarith only [hlogphi_ge]
      refine (div_le_self (abs_nonneg _) hden).trans ?_
      calc |u₁ / u t - v₁ / v t|
          ≤ |u₁ / u t| + |v₁ / v t| := abs_sub _ _
        _ = |u₁| * (1 / u t) + |v₁| * (1 / v t) := by
            rw [abs_div, abs_div, abs_of_pos hpos.1, abs_of_pos hpos.2]; ring
        _ ≤ V * (4 / Real.sqrt (P t)) + V * (4 / Real.sqrt (P t)) :=
            (add_le_add (mul_le_mul hu1_le hu_inv (by positivity) hV_nn)
              (mul_le_mul hv1_le hv_inv (by positivity) hV_nn))
        _ ≤ 10 * V / Real.sqrt (P t) := by
            have : 0 ≤ V / Real.sqrt (P t) := by positivity
            linarith only [this, show V * (4 / Real.sqrt (P t)) + V * (4 / Real.sqrt (P t)) =
              8 * (V / Real.sqrt (P t)) by ring, show 10 * V / Real.sqrt (P t) = 10 * (V / Real.sqrt (P t)) by ring]
    have hL2_le : |L2 t| ≤ 20 * V ^ 2 / P t := by
      dsimp [L2]; rw [abs_div, abs_of_pos (by positivity : 0 < 4 * Real.log phi)]
      have hden : 1 ≤ 4 * Real.log phi := by linarith only [hlogphi_ge]
      refine (div_le_self (abs_nonneg _) hden).trans ?_
      have h1 : u₁ ^ 2 / u t ^ 2 ≤ 2 * V ^ 2 / P t := by
        rw [div_le_div_iff₀ (sq_pos_of_pos hpos.1) hPpos]
        have h1a : u₁ ^ 2 ≤ V ^ 2 := by rw [hV2]; linarith only [sq_nonneg v₁]
        nlinarith only [h1a, hu_sq_ge, hPpos]
      have h2 : v₁ ^ 2 / v t ^ 2 ≤ 15 * V ^ 2 / P t := by
        rw [div_le_div_iff₀ (sq_pos_of_pos hpos.2) hPpos]
        have h2a : v₁ ^ 2 ≤ V ^ 2 := by rw [hV2]; linarith only [sq_nonneg u₁]
        nlinarith only [h2a, hv_sq_ge, hPpos]
      calc |-(u₁ ^ 2 / u t ^ 2) + v₁ ^ 2 / v t ^ 2|
          ≤ |-(u₁ ^ 2 / u t ^ 2)| + |v₁ ^ 2 / v t ^ 2| := abs_add_le _ _
        _ = u₁ ^ 2 / u t ^ 2 + v₁ ^ 2 / v t ^ 2 := by
            rw [abs_neg, abs_of_nonneg (by positivity), abs_of_nonneg (by positivity)]
        _ ≤ 2 * V ^ 2 / P t + 15 * V ^ 2 / P t := add_le_add h1 h2
        _ ≤ 20 * V ^ 2 / P t := by
            have : 0 ≤ V ^ 2 / P t := by positivity
            linarith only [this, show 2 * V ^ 2 / P t + 15 * V ^ 2 / P t = 17 * (V ^ 2 / P t) by ring,
              show 20 * V ^ 2 / P t = 20 * (V ^ 2 / P t) by ring]
    have hE1_norm : ‖E1 t‖ ≤ 1200 * V / Real.sqrt (P t) := by
      dsimp [E1]; rw [Complex.norm_real, Real.norm_eq_abs, abs_mul]
      calc |qEtaD1 (L t)| * |L1 t| ≤ 120 * (10 * V / Real.sqrt (P t)) :=
            mul_le_mul (abs_qEtaD1_le _) hL1_le (abs_nonneg _) (by norm_num)
        _ = 1200 * V / Real.sqrt (P t) := by ring
    have hE2_norm : ‖E2 t‖ ≤ 10 ^ 6 * V ^ 2 / P t := by
      dsimp [E2]; rw [Complex.norm_real, Real.norm_eq_abs]
      have hL1sq : L1 t ^ 2 ≤ 100 * V ^ 2 / P t := by
        calc L1 t ^ 2 = |L1 t| ^ 2 := (sq_abs _).symm
          _ ≤ (10 * V / Real.sqrt (P t)) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) hL1_le 2
          _ = 100 * V ^ 2 / P t := by rw [div_pow, mul_pow, Real.sq_sqrt hPpos.le]; ring
      calc |qEtaD2 (L t) * L1 t ^ 2 + qEtaD1 (L t) * L2 t|
          ≤ |qEtaD2 (L t) * L1 t ^ 2| + |qEtaD1 (L t) * L2 t| := abs_add_le _ _
        _ = |qEtaD2 (L t)| * L1 t ^ 2 + |qEtaD1 (L t)| * |L2 t| := by
            rw [abs_mul, abs_mul, abs_of_nonneg (sq_nonneg (L1 t))]
        _ ≤ 8000 * (100 * V ^ 2 / P t) + 120 * (20 * V ^ 2 / P t) :=
            (add_le_add (mul_le_mul (abs_qEtaD2_le _) hL1sq (sq_nonneg _) (by norm_num))
              (mul_le_mul (abs_qEtaD1_le _) hL2_le (abs_nonneg _) (by norm_num)))
        _ ≤ 10 ^ 6 * V ^ 2 / P t := by
            have : 0 ≤ V ^ 2 / P t := by positivity
            linarith only [this, show 8000 * (100 * V ^ 2 / P t) + 120 * (20 * V ^ 2 / P t) =
              802400 * (V ^ 2 / P t) by ring, show (10 : ℝ) ^ 6 * V ^ 2 / P t = 10 ^ 6 * (V ^ 2 / P t) by ring]
    have hW1_norm : ‖W1 t‖ ≤ 10 * ‖s‖ * (V / Real.sqrt (P t)) * ‖W t‖ := by
      dsimp [W1]; rw [norm_mul, norm_mul, norm_neg, Complex.norm_real, Real.norm_eq_abs]
      have h1 : ‖s‖ * |P1 t / P t| ≤ ‖s‖ * (10 * V / Real.sqrt (P t)) :=
        mul_le_mul_of_nonneg_left hP1_div_P (norm_nonneg s)
      calc ‖s‖ * |P1 t / P t| * ‖W t‖ ≤ ‖s‖ * (10 * V / Real.sqrt (P t)) * ‖W t‖ :=
            mul_le_mul_of_nonneg_right h1 (norm_nonneg _)
        _ = 10 * ‖s‖ * (V / Real.sqrt (P t)) * ‖W t‖ := by ring
    have hW2_norm : ‖W2 t‖ ≤ (101 * ‖s‖ + 100 * ‖s‖ ^ 2) * (V ^ 2 / P t) * ‖W t‖ := by
      dsimp [W2]; rw [norm_mul]
      have hP1sq : P1 t ^ 2 / P t ^ 2 ≤ 100 * V ^ 2 / P t := by
        calc P1 t ^ 2 / P t ^ 2 = |P1 t / P t| ^ 2 := by rw [sq_abs, div_pow]
          _ ≤ (10 * V / Real.sqrt (P t)) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) hP1_div_P 2
          _ = 100 * V ^ 2 / P t := by rw [div_pow, mul_pow, Real.sq_sqrt hPpos.le]; ring
      have h1 : ‖(-s) * ((P2 / P t - P1 t ^ 2 / P t ^ 2 : ℝ) : ℂ) +
          (-s) ^ 2 * ((P1 t ^ 2 / P t ^ 2 : ℝ) : ℂ)‖ ≤ (101 * ‖s‖ + 100 * ‖s‖ ^ 2) * (V ^ 2 / P t) := by
        calc ‖(-s) * ((P2 / P t - P1 t ^ 2 / P t ^ 2 : ℝ) : ℂ) +
                (-s) ^ 2 * ((P1 t ^ 2 / P t ^ 2 : ℝ) : ℂ)‖
            ≤ ‖(-s) * ((P2 / P t - P1 t ^ 2 / P t ^ 2 : ℝ) : ℂ)‖ +
                ‖(-s) ^ 2 * ((P1 t ^ 2 / P t ^ 2 : ℝ) : ℂ)‖ := norm_add_le _ _
          _ = ‖s‖ * |P2 / P t - P1 t ^ 2 / P t ^ 2| + ‖s‖ ^ 2 * |P1 t ^ 2 / P t ^ 2| := by
              rw [norm_mul, norm_mul, norm_neg, norm_pow, norm_neg, Complex.norm_real, Complex.norm_real,
                Real.norm_eq_abs, Real.norm_eq_abs]
          _ ≤ ‖s‖ * (|P2 / P t| + P1 t ^ 2 / P t ^ 2) + ‖s‖ ^ 2 * (P1 t ^ 2 / P t ^ 2) := by
              have ha := abs_sub (P2 / P t) (P1 t ^ 2 / P t ^ 2)
              rw [abs_of_nonneg (by positivity : 0 ≤ P1 t ^ 2 / P t ^ 2)] at ha ⊢
              exact add_le_add (mul_le_mul_of_nonneg_left ha (norm_nonneg s)) le_rfl
          _ ≤ ‖s‖ * (V ^ 2 / P t + 100 * V ^ 2 / P t) + ‖s‖ ^ 2 * (100 * V ^ 2 / P t) :=
              (add_le_add (mul_le_mul_of_nonneg_left (add_le_add hP2_div_P hP1sq) (norm_nonneg s))
                (mul_le_mul_of_nonneg_left hP1sq (sq_nonneg _)))
          _ = (101 * ‖s‖ + 100 * ‖s‖ ^ 2) * (V ^ 2 / P t) := by ring
      exact mul_le_mul_of_nonneg_right h1 (norm_nonneg _)
    have hVsq_P : (V / Real.sqrt (P t)) * (V / Real.sqrt (P t)) = V ^ 2 / P t := by
      rw [div_mul_div_comm, ← sq, Real.mul_self_sqrt hPpos.le]
    have hS : ‖g'' t‖ ≤ 5 * 10 ^ 6 * (1 + ‖s‖ + ‖s‖ ^ 2) * (V ^ 2 / P t) * ‖W t‖ := by
      dsimp only [g'']; rw [ite_eq_left hpos]
      have ht1 : ‖R2 t * E t * W t‖ ≤ 30000 * (V ^ 2 / P t) * ‖W t‖ := by
        rw [norm_mul, norm_mul]
        calc ‖R2 t‖ * ‖E t‖ * ‖W t‖ ≤ (30000 * V ^ 2 / P t) * 1 * ‖W t‖ :=
              mul_le_mul_of_nonneg_right (mul_le_mul hR2_norm hE_norm (norm_nonneg _) (by positivity)) (norm_nonneg _)
          _ = 30000 * (V ^ 2 / P t) * ‖W t‖ := by ring
      have ht2 : ‖R t * E2 t * W t‖ ≤ 10 ^ 6 * (V ^ 2 / P t) * ‖W t‖ := by
        rw [norm_mul, norm_mul]
        calc ‖R t‖ * ‖E2 t‖ * ‖W t‖ ≤ 1 * (10 ^ 6 * V ^ 2 / P t) * ‖W t‖ :=
              mul_le_mul_of_nonneg_right (mul_le_mul hR_norm hE2_norm (norm_nonneg _) zero_le_one) (norm_nonneg _)
          _ = 10 ^ 6 * (V ^ 2 / P t) * ‖W t‖ := by ring
      have ht3 : ‖R t * E t * W2 t‖ ≤ (101 * ‖s‖ + 100 * ‖s‖ ^ 2) * (V ^ 2 / P t) * ‖W t‖ := by
        rw [norm_mul, norm_mul]
        have h1 : ‖R t‖ * ‖E t‖ ≤ 1 := by
          calc ‖R t‖ * ‖E t‖ ≤ 1 * 1 := mul_le_mul hR_norm hE_norm (norm_nonneg _) zero_le_one
            _ = 1 := one_mul 1
        calc ‖R t‖ * ‖E t‖ * ‖W2 t‖ ≤ 1 * ((101 * ‖s‖ + 100 * ‖s‖ ^ 2) * (V ^ 2 / P t) * ‖W t‖) :=
              mul_le_mul h1 hW2_norm (norm_nonneg _) zero_le_one
          _ = (101 * ‖s‖ + 100 * ‖s‖ ^ 2) * (V ^ 2 / P t) * ‖W t‖ := one_mul _
      have ht4 : ‖R1 t * E1 t * W t‖ ≤ 720000 * (V ^ 2 / P t) * ‖W t‖ := by
        rw [norm_mul, norm_mul]
        calc ‖R1 t‖ * ‖E1 t‖ * ‖W t‖
            ≤ (600 * V / Real.sqrt (P t)) * (1200 * V / Real.sqrt (P t)) * ‖W t‖ :=
              mul_le_mul_of_nonneg_right (mul_le_mul hR1_norm hE1_norm (norm_nonneg _) (by positivity)) (norm_nonneg _)
          _ = 720000 * ((V / Real.sqrt (P t)) * (V / Real.sqrt (P t))) * ‖W t‖ := by ring
          _ = 720000 * (V ^ 2 / P t) * ‖W t‖ := by rw [hVsq_P]
      have ht5 : ‖R1 t * E t * W1 t‖ ≤ 6000 * ‖s‖ * (V ^ 2 / P t) * ‖W t‖ := by
        rw [norm_mul, norm_mul]
        calc ‖R1 t‖ * ‖E t‖ * ‖W1 t‖
            ≤ ((600 * V / Real.sqrt (P t)) * 1) * (10 * ‖s‖ * (V / Real.sqrt (P t)) * ‖W t‖) :=
              mul_le_mul (mul_le_mul hR1_norm hE_norm (norm_nonneg _) (by positivity)) hW1_norm
                (norm_nonneg _) (by positivity)
          _ = 6000 * ‖s‖ * ((V / Real.sqrt (P t)) * (V / Real.sqrt (P t))) * ‖W t‖ := by ring
          _ = 6000 * ‖s‖ * (V ^ 2 / P t) * ‖W t‖ := by rw [hVsq_P]
      have ht6 : ‖R t * E1 t * W1 t‖ ≤ 12000 * ‖s‖ * (V ^ 2 / P t) * ‖W t‖ := by
        rw [norm_mul, norm_mul]
        calc ‖R t‖ * ‖E1 t‖ * ‖W1 t‖
            ≤ (1 * (1200 * V / Real.sqrt (P t))) * (10 * ‖s‖ * (V / Real.sqrt (P t)) * ‖W t‖) :=
              mul_le_mul (mul_le_mul hR_norm hE1_norm (norm_nonneg _) zero_le_one) hW1_norm
                (norm_nonneg _) (by positivity)
          _ = 12000 * ‖s‖ * ((V / Real.sqrt (P t)) * (V / Real.sqrt (P t))) * ‖W t‖ := by ring
          _ = 12000 * ‖s‖ * (V ^ 2 / P t) * ‖W t‖ := by rw [hVsq_P]
      have htri := norm_add_le (R2 t * E t * W t + R t * E2 t * W t + R t * E t * W2 t)
        (2 * (R1 t * E1 t * W t + R1 t * E t * W1 t + R t * E1 t * W1 t))
      have htriA := norm_add_le (R2 t * E t * W t + R t * E2 t * W t) (R t * E t * W2 t)
      have htriA1 := norm_add_le (R2 t * E t * W t) (R t * E2 t * W t)
      have htriB : ‖2 * (R1 t * E1 t * W t + R1 t * E t * W1 t + R t * E1 t * W1 t)‖ ≤
          2 * (‖R1 t * E1 t * W t‖ + ‖R1 t * E t * W1 t‖ + ‖R t * E1 t * W1 t‖) := by
        rw [norm_mul, show ‖(2 : ℂ)‖ = 2 by norm_num]
        have h1 := norm_add_le (R1 t * E1 t * W t + R1 t * E t * W1 t) (R t * E1 t * W1 t)
        have h2 := norm_add_le (R1 t * E1 t * W t) (R1 t * E t * W1 t)
        linarith only [h1, h2]
      have hfac_nn : 0 ≤ (V ^ 2 / P t) * ‖W t‖ := by positivity
      have hsn : 0 ≤ ‖s‖ := norm_nonneg s
      have hsn2 : 0 ≤ ‖s‖ ^ 2 := sq_nonneg _
      nlinarith only [htri, htriA, htriA1, htriB, ht1, ht2, ht3, ht4, ht5, ht6, hfac_nn, hsn, hsn2]
    have hPinv : 1 / P t ≤ 20 * Q ^ (-1 : ℝ) := by
      rw [Real.rpow_neg hQpos.le, Real.rpow_one, one_div]
      have : Q / 20 ≤ P t := by linarith only [hQ_le_20P]
      calc (P t)⁻¹ ≤ (Q / 20)⁻¹ := inv_anti₀ (by positivity) this
        _ = 20 * Q⁻¹ := by field_simp [hQpos.ne']
    have hcomb : (V ^ 2 / P t) * ‖W t‖ ≤ (20 : ℝ) ^ (s.re + 1) * V ^ 2 * Q ^ (-s.re - 1) := by
      calc (V ^ 2 / P t) * ‖W t‖
          = V ^ 2 * (1 / P t) * ‖W t‖ := by ring
        _ ≤ V ^ 2 * (20 * Q ^ (-1 : ℝ)) * ((20 : ℝ) ^ s.re * Q ^ (-s.re)) :=
            mul_le_mul (mul_le_mul_of_nonneg_left hPinv (sq_nonneg _)) hW_norm (norm_nonneg _) (by positivity)
        _ = ((20 : ℝ) ^ s.re * (20 : ℝ) ^ (1 : ℝ)) * V ^ 2 * (Q ^ (-s.re) * Q ^ (-1 : ℝ)) := by
            rw [Real.rpow_one]; ring
        _ = (20 : ℝ) ^ (s.re + 1) * V ^ 2 * Q ^ (-s.re - 1) := by
            rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 20), ← Real.rpow_add hQpos]; ring_nf
    calc ‖g'' t‖ ≤ 5 * 10 ^ 6 * (1 + ‖s‖ + ‖s‖ ^ 2) * ((V ^ 2 / P t) * ‖W t‖) := by linarith only [hS]
      _ ≤ 5 * 10 ^ 6 * (1 + ‖s‖ + ‖s‖ ^ 2) * ((20 : ℝ) ^ (s.re + 1) * V ^ 2 * Q ^ (-s.re - 1)) :=
          mul_le_mul_of_nonneg_left hcomb (by positivity)
      _ ≤ C * Q ^ (-s.re - 1) := by
          dsimp [C]; rw [hV2]
          have hnn : 0 ≤ (1 + ‖s‖ + ‖s‖ ^ 2) * (20 : ℝ) ^ (s.re + 1) * (u₁ ^ 2 + v₁ ^ 2) * Q ^ (-s.re - 1) := by
            positivity
          nlinarith only [hnn]
  have hM_nn : 0 ≤ M := by
    have h0 := hM 0 (min_le_left _ _) (le_max_left _ _)
    exact (Real.rpow_nonneg (by positivity) _).trans h0
  have hdiff := norm_second_diff_le (α := α) (M := C * M) (mul_nonneg (by dsimp [C]; positivity) hM_nn)
    hd1 hd2 hc1 (fun t ht1 ht2 => (hg''_bnd t).trans (mul_le_mul_of_nonneg_left (hM t ht1 ht2) (by dsimp [C]; positivity)))
  simpa only [mul_assoc] using hdiff

end

end QGold5Mitsui
