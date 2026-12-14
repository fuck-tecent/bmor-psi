import Conjectures.Tfc.Tf078.OperatorLog

open MeasureTheory Real Set Filter Topology
open scoped ENNReal

namespace Tf078Helpers

/-! ### Section 3: Odd Legendre Basis P_1..P_9, Operator T_op, and Residual Kernel Bound -/

noncomputable def T_op (F : ℝ → ℝ) (r : ℝ) : ℝ :=
  (1 / Real.pi) * ∫ s in Ioo (0 : ℝ) 1, Real.log (|(r + s) / (r - s)|) * F s

def PcoeffQ : Fin 5 → Fin 5 → ℚ
  | 0 => ![1, 0, 0, 0, 0]
  | 1 => ![-3 / 2, 5 / 2, 0, 0, 0]
  | 2 => ![15 / 8, -70 / 8, 63 / 8, 0, 0]
  | 3 => ![-35 / 16, 315 / 16, -693 / 16, 429 / 16, 0]
  | 4 => ![315 / 128, -4620 / 128, 18018 / 128, -25740 / 128, 12155 / 128]

def wQ : Fin 5 → ℚ := ![3, 7, 11, 15, 19]

def P_odd (i : Fin 5) (r : ℝ) : ℝ :=
  ∑ a : Fin 5, (PcoeffQ i a : ℝ) * r ^ (2 * a.val + 1)

noncomputable def TP_odd (i : Fin 5) (r : ℝ) : ℝ :=
  (1 / Real.pi) * ∑ b : Fin 5, (PcoeffQ i b : ℝ) * Jodd b.val r

def A_P_lit : Fin 5 → Fin 5 → ℚ
  | 0 => ![1 / 2, -1 / 18, -1 / 180, -1 / 700, -1 / 1890]
  | 1 => ![-1 / 18, 1 / 12, -1 / 60, -1 / 450, -1 / 1470]
  | 2 => ![-1 / 180, -1 / 60, 1 / 30, -1 / 126, -1 / 840]
  | 3 => ![-1 / 700, -1 / 450, -1 / 126, 1 / 56, -1 / 216]
  | 4 => ![-1 / 1890, -1 / 1470, -1 / 840, -1 / 216, 1 / 90]

def K_P_pi2_lit : Fin 5 → Fin 5 → ℚ
  | 0 => ![2 / 45, -1 / 315, 0, 0, 0]
  | 1 => ![-1 / 315, 2 / 945, -1 / 2079, 0, 0]
  | 2 => ![0, -1 / 2079, 2 / 3861, -1 / 6435, 0]
  | 3 => ![0, 0, -1 / 6435, 2 / 9945, -1 / 14535]
  | 4 => ![0, 0, 0, -1 / 14535, 2 / 20349]

def K_P_rat_lit : Fin 5 → Fin 5 → ℚ
  | 0 => ![1 / 3, -1 / 12, -1 / 270, -17 / 15120, -17 / 37800]
  | 1 => ![-1 / 12, 13 / 324, -4 / 405, -1 / 7560, -13 / 226800]
  | 2 => ![-1 / 270, -4 / 405, 41 / 4050, -587 / 189000, -1 / 56700]
  | 3 => ![-17 / 15120, -1 / 7560, -587 / 189000, 10463 / 2646000, -3613 / 2646000]
  | 4 => ![-17 / 37800, -13 / 226800, -1 / 56700, -3613 / 2646000, 32279 / 16669800]

private def IoddValLit : Fin 5 → Fin 5 → ℚ
  | 0 => ![1 / 2, 5 / 18, 17 / 90, 149 / 1050, 1069 / 9450]
  | 1 => ![5 / 18, 1 / 6, 53 / 450, 19 / 210, 1613 / 22050]
  | 2 => ![17 / 90, 53 / 450, 23 / 270, 293 / 4410, 19 / 350]
  | 3 => ![149 / 1050, 19 / 210, 293 / 4410, 11 / 210, 1223 / 28350]
  | 4 => ![1069 / 9450, 1613 / 22050, 19 / 350, 1223 / 28350, 563 / 15750]

private def KoddPi2Lit : Fin 5 → Fin 5 → ℚ
  | 0 => ![2 / 45, 8 / 315, 10 / 567, 4 / 297, 14 / 1287]
  | 1 => ![8 / 315, 2 / 135, 4 / 385, 14 / 1755, 16 / 2475]
  | 2 => ![10 / 567, 4 / 385, 2 / 273, 16 / 2835, 6 / 1309]
  | 3 => ![4 / 297, 14 / 1755, 16 / 2835, 2 / 459, 20 / 5643]
  | 4 => ![14 / 1287, 16 / 2475, 6 / 1309, 20 / 5643, 2 / 693]

private def KoddRatLit : Fin 5 → Fin 5 → ℚ
  | 0 => ![1 / 3, 1 / 6, 128 / 1215, 85 / 1134, 451 / 7875]
  | 1 => ![1 / 6, 7 / 81, 1 / 18, 113 / 2835, 21673 / 708750]
  | 2 => ![128 / 1215, 1 / 18, 73 / 2025, 11057 / 425250, 1418 / 70875]
  | 3 => ![85 / 1134, 113 / 2835, 11057 / 425250, 1867 / 99225, 2879 / 198450]
  | 4 => ![451 / 7875, 21673 / 708750, 1418 / 70875, 2879 / 198450, 583459 / 52093125]

private lemma oddLogValQ_0 : oddLogValQ 0 = 1 := by simp [oddLogValQ]
private lemma oddLogValQ_1 : oddLogValQ 1 = 2 / 3 := by simp [oddLogValQ, Finset.sum_range_succ]; norm_num
private lemma oddLogValQ_2 : oddLogValQ 2 = 23 / 45 := by simp [oddLogValQ, Finset.sum_range_succ]; norm_num
private lemma oddLogValQ_3 : oddLogValQ 3 = 44 / 105 := by simp [oddLogValQ, Finset.sum_range_succ]; norm_num
private lemma oddLogValQ_4 : oddLogValQ 4 = 563 / 1575 := by simp [oddLogValQ, Finset.sum_range_succ]; norm_num
private lemma oddLogValQ_5 : oddLogValQ 5 = 3254 / 10395 := by simp [oddLogValQ, Finset.sum_range_succ]; norm_num
private lemma oddLogValQ_6 : oddLogValQ 6 = 88069 / 315315 := by simp [oddLogValQ, Finset.sum_range_succ]; norm_num
private lemma oddLogValQ_7 : oddLogValQ 7 = 11384 / 45045 := by simp [oddLogValQ, Finset.sum_range_succ]; norm_num
private lemma oddLogValQ_8 : oddLogValQ 8 = 1593269 / 6891885 := by simp [oddLogValQ, Finset.sum_range_succ]; norm_num
private lemma oddLogValQ_9 : oddLogValQ 9 = 15518938 / 72747675 := by simp [oddLogValQ, Finset.sum_range_succ]; norm_num
private lemma oddLogValQ_10 : oddLogValQ 10 = 31730711 / 160044885 := by simp [oddLogValQ, Finset.sum_range_succ]; norm_num

private lemma evenLog2RatQ_0 : evenLog2RatQ 0 = 0 := by simp [evenLog2RatQ]
private lemma evenLog2RatQ_1 : evenLog2RatQ 1 = 4 / 3 := by
  simp [evenLog2RatQ, Finset.sum_range_succ, oddLogValQ_0]; norm_num
private lemma evenLog2RatQ_2 : evenLog2RatQ 2 = 4 / 3 := by
  simp [evenLog2RatQ, Finset.sum_range_succ, oddLogValQ_0, oddLogValQ_1]; norm_num
private lemma evenLog2RatQ_3 : evenLog2RatQ 3 = 56 / 45 := by
  simp [evenLog2RatQ, Finset.sum_range_succ, oddLogValQ_0, oddLogValQ_1, oddLogValQ_2]; norm_num
private lemma evenLog2RatQ_4 : evenLog2RatQ 4 = 3272 / 2835 := by
  simp [evenLog2RatQ, Finset.sum_range_succ, oddLogValQ_0, oddLogValQ_1, oddLogValQ_2, oddLogValQ_3]; norm_num
private lemma evenLog2RatQ_5 : evenLog2RatQ 5 = 188 / 175 := by
  simp [evenLog2RatQ, Finset.sum_range_succ, oddLogValQ_0, oddLogValQ_1, oddLogValQ_2, oddLogValQ_3,
    oddLogValQ_4]; norm_num
private lemma evenLog2RatQ_6 : evenLog2RatQ 6 = 52252 / 51975 := by
  simp [evenLog2RatQ, Finset.sum_range_succ, oddLogValQ_0, oddLogValQ_1, oddLogValQ_2, oddLogValQ_3,
    oddLogValQ_4, oddLogValQ_5]; norm_num
private lemma evenLog2RatQ_7 : evenLog2RatQ 7 = 67098256 / 70945875 := by
  simp [evenLog2RatQ, Finset.sum_range_succ, oddLogValQ_0, oddLogValQ_1, oddLogValQ_2, oddLogValQ_3,
    oddLogValQ_4, oddLogValQ_5, oddLogValQ_6]; norm_num
private lemma evenLog2RatQ_8 : evenLog2RatQ 8 = 4228208 / 4729725 := by
  simp [evenLog2RatQ, Finset.sum_range_succ, oddLogValQ_0, oddLogValQ_1, oddLogValQ_2, oddLogValQ_3,
    oddLogValQ_4, oddLogValQ_5, oddLogValQ_6, oddLogValQ_7]; norm_num
private lemma evenLog2RatQ_9 : evenLog2RatQ 9 = 18607244 / 21928725 := by
  simp [evenLog2RatQ, Finset.sum_range_succ, oddLogValQ_0, oddLogValQ_1, oddLogValQ_2, oddLogValQ_3,
    oddLogValQ_4, oddLogValQ_5, oddLogValQ_6, oddLogValQ_7, oddLogValQ_8]; norm_num
private lemma evenLog2RatQ_10 : evenLog2RatQ 10 = 3112005532 / 3849806961 := by
  simp [evenLog2RatQ, Finset.sum_range_succ, oddLogValQ_0, oddLogValQ_1, oddLogValQ_2, oddLogValQ_3,
    oddLogValQ_4, oddLogValQ_5, oddLogValQ_6, oddLogValQ_7, oddLogValQ_8, oddLogValQ_9]; norm_num

private lemma IoddValQ_eq_lit (a b : Fin 5) : IoddValQ a.val b.val = IoddValLit a b := by
  fin_cases a <;> fin_cases b <;>
    simp [IoddValQ, IoddValLit, Finset.sum_range_succ, oddLogValQ_0, oddLogValQ_1, oddLogValQ_2,
      oddLogValQ_3, oddLogValQ_4, oddLogValQ_5, oddLogValQ_6, oddLogValQ_7, oddLogValQ_8,
      oddLogValQ_9] <;>
    norm_num

private lemma KoddPi2Q_eq_lit (a b : Fin 5) : KoddPi2Q a.val b.val = KoddPi2Lit a b := by
  fin_cases a <;> fin_cases b <;> simp [KoddPi2Q, KoddPi2Lit, evenLog2Pi2Q] <;> norm_num

set_option maxHeartbeats 800000 in
private lemma KoddRatQ_eq_lit (a b : Fin 5) : KoddRatQ a.val b.val = KoddRatLit a b := by
  fin_cases a <;> fin_cases b <;>
    simp [KoddRatQ, KoddRatLit, Finset.sum_range_succ,
      evenLog2RatQ_0, evenLog2RatQ_1, evenLog2RatQ_2, evenLog2RatQ_3, evenLog2RatQ_4,
      evenLog2RatQ_5, evenLog2RatQ_6, evenLog2RatQ_7, evenLog2RatQ_8, evenLog2RatQ_9,
      evenLog2RatQ_10,
      oddLogValQ_0, oddLogValQ_1, oddLogValQ_2, oddLogValQ_3, oddLogValQ_4,
      oddLogValQ_5, oddLogValQ_6, oddLogValQ_7, oddLogValQ_8, oddLogValQ_9] <;>
    norm_num

private lemma P_orth_Q (i j : Fin 5) :
    (∑ a : Fin 5, ∑ b : Fin 5, PcoeffQ i a * PcoeffQ j b * (1 / ((2 * a.val + 2 * b.val + 3 : ℕ) : ℚ))) =
      if i = j then 1 / wQ i else 0 := by
  fin_cases i <;> fin_cases j <;> simp [Fin.sum_univ_five, PcoeffQ, wQ] <;> norm_num

private lemma A_P_eq_Q (i j : Fin 5) :
    (∑ a : Fin 5, ∑ b : Fin 5, PcoeffQ i a * PcoeffQ j b * IoddValQ a.val b.val) = A_P_lit i j := by
  simp_rw [IoddValQ_eq_lit]
  fin_cases i <;> fin_cases j <;> simp [Fin.sum_univ_five, PcoeffQ, IoddValLit, A_P_lit] <;> norm_num

private lemma K_P_pi2_eq_Q (i j : Fin 5) :
    (∑ a : Fin 5, ∑ b : Fin 5, PcoeffQ i a * PcoeffQ j b * KoddPi2Q a.val b.val) = K_P_pi2_lit i j := by
  simp_rw [KoddPi2Q_eq_lit]
  fin_cases i <;> fin_cases j <;> simp [Fin.sum_univ_five, PcoeffQ, KoddPi2Lit, K_P_pi2_lit] <;> norm_num

set_option maxHeartbeats 600000 in
private lemma K_P_rat_eq_Q (i j : Fin 5) :
    (∑ a : Fin 5, ∑ b : Fin 5, PcoeffQ i a * PcoeffQ j b * KoddRatQ a.val b.val) = K_P_rat_lit i j := by
  simp_rw [KoddRatQ_eq_lit]
  fin_cases i <;> fin_cases j <;> simp [Fin.sum_univ_five, PcoeffQ, KoddRatLit, K_P_rat_lit] <;> norm_num

lemma int_add_pt {α : Type*} [MeasurableSpace α] {μ : Measure α} {f g : α → ℝ}
    (hf : Integrable f μ) (hg : Integrable g μ) : Integrable (fun x => f x + g x) μ := hf.add hg

lemma int_sub_pt {α : Type*} [MeasurableSpace α] {μ : Measure α} {f g : α → ℝ}
    (hf : Integrable f μ) (hg : Integrable g μ) : Integrable (fun x => f x - g x) μ := hf.sub hg

lemma continuous_P_odd (i : Fin 5) : Continuous (P_odd i) := by
  change Continuous (fun r : ℝ => ∑ a : Fin 5, (PcoeffQ i a : ℝ) * r ^ (2 * a.val + 1))
  exact continuous_finset_sum_aux (f := fun (a : Fin 5) (r : ℝ) => (PcoeffQ i a : ℝ) * r ^ (2 * a.val + 1))
    Finset.univ (fun a _ => continuous_const.mul (continuous_pow (2 * a.val + 1)))

lemma measurable_TP_odd (i : Fin 5) : Measurable (TP_odd i) := by
  change Measurable (fun r : ℝ => (1 / Real.pi) * ∑ b : Fin 5, (PcoeffQ i b : ℝ) * Jodd b.val r)
  exact measurable_const.mul (Finset.measurable_sum (f := fun (b : Fin 5) (r : ℝ) => (PcoeffQ i b : ℝ) * Jodd b.val r)
    Finset.univ (fun b _ => measurable_const.mul (measurable_Jodd b.val)))

lemma integrableOn_Jodd (b : ℕ) : IntegrableOn (fun r : ℝ => Jodd b r) (Ioo (0 : ℝ) 1) := by
  have h2 := integrableOn_Jodd_mul_Jodd b b
  have hdom : IntegrableOn (fun r : ℝ => (Jodd b r * Jodd b r + 1) / 2) (Ioo (0 : ℝ) 1) :=
    (h2.add (integrableOn_const (C := (1 : ℝ)) (by rw [Real.volume_Ioo]; exact ENNReal.ofReal_ne_top))).div_const 2
  refine hdom.mono' (measurable_Jodd b).aestronglyMeasurable ?_
  rw [ae_restrict_iff' measurableSet_Ioo]
  exact Filter.Eventually.of_forall (fun r _ => by
    rw [Real.norm_eq_abs]
    rcases le_or_gt 0 (Jodd b r) with h | h
    · rw [abs_of_nonneg h]; nlinarith [sq_nonneg (Jodd b r - 1)]
    · rw [abs_of_neg h]; nlinarith [sq_nonneg (Jodd b r + 1)])

lemma T_op_P_odd (i : Fin 5) {r : ℝ} (hr : r ∈ Ioo (0 : ℝ) 1) :
    T_op (P_odd i) r = TP_odd i r := by
  dsimp only [T_op, TP_odd, P_odd]
  congr 1
  have hrew : ∀ s : ℝ, Real.log (|(r + s) / (r - s)|) * (∑ b : Fin 5, (PcoeffQ i b : ℝ) * s ^ (2 * b.val + 1)) =
      ∑ b : Fin 5, (PcoeffQ i b : ℝ) * (s ^ (2 * b.val + 1) * Real.log (|(r + s) / (r - s)|)) := by
    intro s; rw [Finset.mul_sum]; refine Finset.sum_congr rfl (fun b _ => by ring)
  simp_rw [hrew]
  have hint_b : ∀ b : Fin 5, IntegrableOn (fun s : ℝ => (PcoeffQ i b : ℝ) *
      (s ^ (2 * b.val + 1) * Real.log (|(r + s) / (r - s)|))) (Ioo (0 : ℝ) 1) := by
    intro b
    refine (((integrableOn_log_abs_ratio hr.1 (by norm_num)).bdd_mul (c := (1 : ℝ))
      (continuous_pow (2 * b.val)).aestronglyMeasurable ?_).const_mul (PcoeffQ i b : ℝ)).congr
      (Filter.Eventually.of_forall (fun s => by dsimp only; rw [pow_succ]; ring))
    rw [ae_restrict_iff' measurableSet_Ioo]
    exact Filter.Eventually.of_forall (fun s hs => by
      change ‖s ^ (2 * b.val)‖ ≤ 1
      rw [Real.norm_eq_abs, abs_of_nonneg (pow_nonneg hs.1.le _)]
      exact pow_le_one₀ hs.1.le hs.2.le)
  rw [integral_finset_sum_aux Finset.univ (fun b _ => hint_b b)]
  refine Finset.sum_congr rfl (fun b _ => ?_)
  rw [integral_const_mul, J_odd_integral b.val hr.1 hr.2]

lemma inner_P_odd (i j : Fin 5) :
    ∫ r in Ioo (0 : ℝ) 1, P_odd i r * P_odd j r = if i = j then 1 / (wQ i : ℝ) else 0 := by
  have hrew : ∀ r : ℝ, P_odd i r * P_odd j r =
      ∑ a : Fin 5, ∑ b : Fin 5, ((PcoeffQ i a : ℝ) * (PcoeffQ j b : ℝ)) * r ^ (2 * a.val + 2 * b.val + 2) := by
    intro r
    dsimp only [P_odd]
    rw [Finset.sum_mul_sum]
    refine Finset.sum_congr rfl (fun a _ => Finset.sum_congr rfl (fun b _ => ?_))
    have hexp : (2 * a.val + 1) + (2 * b.val + 1) = 2 * a.val + 2 * b.val + 2 := by omega
    rw [← hexp, pow_add]; ring
  simp_rw [hrew]
  have hint : ∀ a b : Fin 5, IntegrableOn (fun r : ℝ => ((PcoeffQ i a : ℝ) * (PcoeffQ j b : ℝ)) *
      r ^ (2 * a.val + 2 * b.val + 2)) (Ioo (0 : ℝ) 1) :=
    fun a b => (show Continuous (fun r : ℝ => ((PcoeffQ i a : ℝ) * (PcoeffQ j b : ℝ)) *
      r ^ (2 * a.val + 2 * b.val + 2)) by fun_prop).integrableOn_Icc.mono_set Ioo_subset_Icc_self
  rw [integral_finset_sum_aux Finset.univ (fun a _ => integrable_finset_sum_aux Finset.univ (fun b _ => hint a b))]
  have hterm : ∀ a : Fin 5,
      ∫ r in Ioo (0 : ℝ) 1, ∑ b : Fin 5, ((PcoeffQ i a : ℝ) * (PcoeffQ j b : ℝ)) * r ^ (2 * a.val + 2 * b.val + 2) =
        ∑ b : Fin 5, ((PcoeffQ i a : ℝ) * (PcoeffQ j b : ℝ)) * (1 / ((2 * a.val + 2 * b.val + 3 : ℕ) : ℝ)) := by
    intro a
    rw [integral_finset_sum_aux Finset.univ (fun b _ => hint a b)]
    refine Finset.sum_congr rfl (fun b _ => ?_)
    rw [integral_const_mul, ← MeasureTheory.integral_Ioc_eq_integral_Ioo,
      ← intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1), integral_pow,
      one_pow, zero_pow (by omega), sub_zero]
    have hc : ((2 * a.val + 2 * b.val + 2 : ℕ) : ℝ) + 1 = ((2 * a.val + 2 * b.val + 3 : ℕ) : ℝ) := by
      push_cast; ring
    rw [hc]
  simp_rw [hterm]
  have hQ := congrArg (fun q : ℚ => (q : ℝ)) (P_orth_Q i j)
  by_cases hij : i = j
  · simp only [hij, ite_true] at hQ ⊢; push_cast at hQ ⊢; exact hQ
  · simp only [hij, ite_false] at hQ ⊢; push_cast at hQ ⊢; exact hQ

lemma integrableOn_P_odd_mul_TP_odd (i j : Fin 5) :
    IntegrableOn (fun r : ℝ => P_odd i r * TP_odd j r) (Ioo (0 : ℝ) 1) := by
  have hrew : ∀ r : ℝ, P_odd i r * TP_odd j r = (1 / Real.pi) *
      ∑ a : Fin 5, ∑ b : Fin 5, ((PcoeffQ i a : ℝ) * (PcoeffQ j b : ℝ)) * (r ^ (2 * a.val + 1) * Jodd b.val r) := by
    intro r; dsimp only [P_odd, TP_odd]
    rw [show (∑ a : Fin 5, (PcoeffQ i a : ℝ) * r ^ (2 * a.val + 1)) *
        ((1 / Real.pi) * ∑ b : Fin 5, (PcoeffQ j b : ℝ) * Jodd b.val r) =
        (1 / Real.pi) * ((∑ a : Fin 5, (PcoeffQ i a : ℝ) * r ^ (2 * a.val + 1)) *
        (∑ b : Fin 5, (PcoeffQ j b : ℝ) * Jodd b.val r)) by ring, Finset.sum_mul_sum]
    congr 1; refine Finset.sum_congr rfl (fun a _ => Finset.sum_congr rfl (fun b _ => by ring))
  simp_rw [hrew]
  refine (integrable_finset_sum_aux Finset.univ (fun a _ =>
    integrable_finset_sum_aux Finset.univ (fun b _ => ?_))).const_mul _
  refine (((integrableOn_Jodd b.val).bdd_mul (c := (1 : ℝ))
    (continuous_pow (2 * a.val + 1)).aestronglyMeasurable ?_).const_mul ((PcoeffQ i a : ℝ) * (PcoeffQ j b : ℝ)))
  rw [ae_restrict_iff' measurableSet_Ioo]
  exact Filter.Eventually.of_forall (fun r hr => by
    change ‖r ^ (2 * a.val + 1)‖ ≤ 1
    rw [Real.norm_eq_abs, abs_of_nonneg (pow_nonneg hr.1.le _)]
    exact pow_le_one₀ hr.1.le hr.2.le)

lemma inner_P_odd_TP_odd (i j : Fin 5) :
    ∫ r in Ioo (0 : ℝ) 1, P_odd i r * TP_odd j r = (A_P_lit i j : ℝ) / Real.pi := by
  have hrew : ∀ r : ℝ, P_odd i r * TP_odd j r = (1 / Real.pi) *
      ∑ a : Fin 5, ∑ b : Fin 5, ((PcoeffQ i a : ℝ) * (PcoeffQ j b : ℝ)) * (r ^ (2 * a.val + 1) * Jodd b.val r) := by
    intro r; dsimp only [P_odd, TP_odd]
    rw [show (∑ a : Fin 5, (PcoeffQ i a : ℝ) * r ^ (2 * a.val + 1)) *
        ((1 / Real.pi) * ∑ b : Fin 5, (PcoeffQ j b : ℝ) * Jodd b.val r) =
        (1 / Real.pi) * ((∑ a : Fin 5, (PcoeffQ i a : ℝ) * r ^ (2 * a.val + 1)) *
        (∑ b : Fin 5, (PcoeffQ j b : ℝ) * Jodd b.val r)) by ring, Finset.sum_mul_sum]
    congr 1; refine Finset.sum_congr rfl (fun a _ => Finset.sum_congr rfl (fun b _ => by ring))
  simp_rw [hrew]
  have hint_ab : ∀ a b : Fin 5, IntegrableOn (fun r : ℝ =>
      ((PcoeffQ i a : ℝ) * (PcoeffQ j b : ℝ)) * (r ^ (2 * a.val + 1) * Jodd b.val r)) (Ioo (0 : ℝ) 1) := by
    intro a b
    refine (((integrableOn_Jodd b.val).bdd_mul (c := (1 : ℝ))
      (continuous_pow (2 * a.val + 1)).aestronglyMeasurable ?_).const_mul ((PcoeffQ i a : ℝ) * (PcoeffQ j b : ℝ)))
    rw [ae_restrict_iff' measurableSet_Ioo]
    exact Filter.Eventually.of_forall (fun r hr => by
      change ‖r ^ (2 * a.val + 1)‖ ≤ 1
      rw [Real.norm_eq_abs, abs_of_nonneg (pow_nonneg hr.1.le _)]
      exact pow_le_one₀ hr.1.le hr.2.le)
  rw [integral_const_mul, integral_finset_sum_aux Finset.univ (fun a _ =>
    integrable_finset_sum_aux Finset.univ (fun b _ => hint_ab a b))]
  have hterm : ∀ a : Fin 5,
      ∫ r in Ioo (0 : ℝ) 1, ∑ b : Fin 5, ((PcoeffQ i a : ℝ) * (PcoeffQ j b : ℝ)) * (r ^ (2 * a.val + 1) * Jodd b.val r) =
        ∑ b : Fin 5, ((PcoeffQ i a : ℝ) * (PcoeffQ j b : ℝ)) * (IoddValQ a.val b.val : ℝ) := by
    intro a
    rw [integral_finset_sum_aux Finset.univ (fun b _ => hint_ab a b)]
    refine Finset.sum_congr rfl (fun b _ => ?_)
    rw [integral_const_mul, I_odd_integral, IoddValQ_cast]
  simp_rw [hterm]
  have hQ := congrArg (fun q : ℚ => (q : ℝ)) (A_P_eq_Q i j)
  push_cast at hQ
  rw [hQ]; ring

lemma integrableOn_TP_odd_mul_TP_odd (i j : Fin 5) :
    IntegrableOn (fun r : ℝ => TP_odd i r * TP_odd j r) (Ioo (0 : ℝ) 1) := by
  have hrew : ∀ r : ℝ, TP_odd i r * TP_odd j r = (1 / Real.pi ^ 2) *
      ∑ a : Fin 5, ∑ b : Fin 5, ((PcoeffQ i a : ℝ) * (PcoeffQ j b : ℝ)) * (Jodd a.val r * Jodd b.val r) := by
    intro r; dsimp only [TP_odd]
    rw [show ((1 / Real.pi) * ∑ a : Fin 5, (PcoeffQ i a : ℝ) * Jodd a.val r) *
        ((1 / Real.pi) * ∑ b : Fin 5, (PcoeffQ j b : ℝ) * Jodd b.val r) =
        (1 / Real.pi ^ 2) * ((∑ a : Fin 5, (PcoeffQ i a : ℝ) * Jodd a.val r) *
        (∑ b : Fin 5, (PcoeffQ j b : ℝ) * Jodd b.val r)) by ring, Finset.sum_mul_sum]
    congr 1; refine Finset.sum_congr rfl (fun a _ => Finset.sum_congr rfl (fun b _ => by ring))
  simp_rw [hrew]
  exact (integrable_finset_sum_aux Finset.univ (fun a _ =>
    integrable_finset_sum_aux Finset.univ (fun b _ => (integrableOn_Jodd_mul_Jodd a.val b.val).const_mul _))).const_mul _

lemma inner_TP_odd_TP_odd (i j : Fin 5) :
    ∫ r in Ioo (0 : ℝ) 1, TP_odd i r * TP_odd j r =
      (K_P_pi2_lit i j : ℝ) + (K_P_rat_lit i j : ℝ) / Real.pi ^ 2 := by
  have hrew : ∀ r : ℝ, TP_odd i r * TP_odd j r = (1 / Real.pi ^ 2) *
      ∑ a : Fin 5, ∑ b : Fin 5, ((PcoeffQ i a : ℝ) * (PcoeffQ j b : ℝ)) * (Jodd a.val r * Jodd b.val r) := by
    intro r; dsimp only [TP_odd]
    rw [show ((1 / Real.pi) * ∑ a : Fin 5, (PcoeffQ i a : ℝ) * Jodd a.val r) *
        ((1 / Real.pi) * ∑ b : Fin 5, (PcoeffQ j b : ℝ) * Jodd b.val r) =
        (1 / Real.pi ^ 2) * ((∑ a : Fin 5, (PcoeffQ i a : ℝ) * Jodd a.val r) *
        (∑ b : Fin 5, (PcoeffQ j b : ℝ) * Jodd b.val r)) by ring, Finset.sum_mul_sum]
    congr 1; refine Finset.sum_congr rfl (fun a _ => Finset.sum_congr rfl (fun b _ => by ring))
  simp_rw [hrew]
  rw [integral_const_mul, integral_finset_sum_aux Finset.univ (fun a _ =>
    integrable_finset_sum_aux Finset.univ (fun b _ => (integrableOn_Jodd_mul_Jodd a.val b.val).const_mul _))]
  have hterm : ∀ a : Fin 5,
      ∫ r in Ioo (0 : ℝ) 1, ∑ b : Fin 5, ((PcoeffQ i a : ℝ) * (PcoeffQ j b : ℝ)) * (Jodd a.val r * Jodd b.val r) =
        (∑ b : Fin 5, ((PcoeffQ i a : ℝ) * (PcoeffQ j b : ℝ)) * (KoddPi2Q a.val b.val : ℝ)) * Real.pi ^ 2 +
        (∑ b : Fin 5, ((PcoeffQ i a : ℝ) * (PcoeffQ j b : ℝ)) * (KoddRatQ a.val b.val : ℝ)) := by
    intro a
    rw [integral_finset_sum_aux Finset.univ (fun b _ => (integrableOn_Jodd_mul_Jodd a.val b.val).const_mul _)]
    have hstep : ∀ b : Fin 5,
        ∫ r in Ioo (0 : ℝ) 1, ((PcoeffQ i a : ℝ) * (PcoeffQ j b : ℝ)) * (Jodd a.val r * Jodd b.val r) =
          ((PcoeffQ i a : ℝ) * (PcoeffQ j b : ℝ)) * (KoddPi2Q a.val b.val : ℝ) * Real.pi ^ 2 +
          ((PcoeffQ i a : ℝ) * (PcoeffQ j b : ℝ)) * (KoddRatQ a.val b.val : ℝ) := by
      intro b; rw [integral_const_mul, K_odd_integral]; ring
    simp_rw [hstep, Finset.sum_add_distrib, ← Finset.sum_mul]
  simp_rw [hterm, Finset.sum_add_distrib, ← Finset.sum_mul]
  have hQ1 := congrArg (fun q : ℚ => (q : ℝ)) (K_P_pi2_eq_Q i j)
  have hQ2 := congrArg (fun q : ℚ => (q : ℝ)) (K_P_rat_eq_Q i j)
  push_cast at hQ1 hQ2
  rw [hQ1, hQ2]
  field_simp [Real.pi_pos.ne']

-- Residual kernel K_res(r, s) = K_ker(r, s) - sum_i w_i P_i(r) TP_i(s) - sum_i w_i TP_i(r) P_i(s) + sum_{i,j} w_i w_j (A_ij/pi) P_i(r) P_j(s)
noncomputable def K_res (r s : ℝ) : ℝ :=
  K_ker r s
    - ∑ i : Fin 5, (wQ i : ℝ) * P_odd i r * TP_odd i s
    - ∑ i : Fin 5, (wQ i : ℝ) * TP_odd i r * P_odd i s
    + ∑ i : Fin 5, ∑ j : Fin 5, (wQ i : ℝ) * (wQ j : ℝ) * ((A_P_lit i j : ℝ) / Real.pi) * P_odd i r * P_odd j s

private lemma hs_rem_c0_Q :
    (1 / 3 : ℚ) - 2 * ∑ i : Fin 5, wQ i * K_P_pi2_lit i i = 1 / 63 := by
  simp [Fin.sum_univ_five, wQ, K_P_pi2_lit]; norm_num

private lemma hs_rem_cinv_Q :
    -2 * (∑ i : Fin 5, wQ i * K_P_rat_lit i i) +
      ∑ i : Fin 5, ∑ j : Fin 5, wQ i * wQ j * (A_P_lit i j) ^ 2 = 1968329 / 26671680 := by
  simp [Fin.sum_univ_five, wQ, K_P_rat_lit, A_P_lit]; norm_num

lemma A_P_symm_Q (i j : Fin 5) : A_P_lit i j = A_P_lit j i := by
  fin_cases i <;> fin_cases j <;> simp [A_P_lit]

lemma integrableOn_K_ker_mul_bounded {F : ℝ → ℝ} (hF_meas : Measurable F)
    {C : ℝ} (hF_bdd : ∀ r ∈ Ioo (0 : ℝ) 1, |F r| ≤ C) :
    Integrable (fun p : ℝ × ℝ => K_ker p.1 p.2 * F p.1 * F p.2)
      ((volume.restrict (Ioo (0 : ℝ) 1)).prod (volume.restrict (Ioo (0 : ℝ) 1))) := by
  have hC : 0 ≤ C := le_trans (abs_nonneg _) (hF_bdd (1 / 2) ⟨by norm_num, by norm_num⟩)
  have hK2 := hs_norm_sq_and_integrable.1
  have hdom : Integrable (fun p : ℝ × ℝ => ((K_ker p.1 p.2) ^ 2 + (C ^ 2) ^ 2) / 2)
      ((volume.restrict (Ioo (0 : ℝ) 1)).prod (volume.restrict (Ioo (0 : ℝ) 1))) := by
    have hconst : Integrable (fun _ : ℝ × ℝ => (C ^ 2) ^ 2)
        ((volume.restrict (Ioo (0 : ℝ) 1)).prod (volume.restrict (Ioo (0 : ℝ) 1))) :=
      integrable_const _
    exact (hK2.add hconst).div_const 2
  have hm : Measurable (fun p : ℝ × ℝ => K_ker p.1 p.2 * F p.1 * F p.2) :=
    (measurable_K_ker_prod.mul (hF_meas.comp measurable_fst)).mul (hF_meas.comp measurable_snd)
  refine hdom.mono' hm.aestronglyMeasurable ?_
  have hae : ∀ᵐ p : ℝ × ℝ ∂((volume.restrict (Ioo (0 : ℝ) 1)).prod (volume.restrict (Ioo (0 : ℝ) 1))),
      p.1 ∈ Ioo (0 : ℝ) 1 ∧ p.2 ∈ Ioo (0 : ℝ) 1 := by
    rw [Measure.prod_restrict, ae_restrict_iff' (measurableSet_Ioo.prod measurableSet_Ioo)]
    exact Filter.Eventually.of_forall (fun _ h => h)
  filter_upwards [hae] with p hp
  rw [Real.norm_eq_abs, abs_mul, abs_mul]
  have hFF : |F p.1| * |F p.2| ≤ C ^ 2 := by
    have h1 := hF_bdd p.1 hp.1
    have h2 := hF_bdd p.2 hp.2
    nlinarith [abs_nonneg (F p.1), abs_nonneg (F p.2)]
  have hprod : |K_ker p.1 p.2| * |F p.1| * |F p.2| ≤ |K_ker p.1 p.2| * C ^ 2 := by
    rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hFF (abs_nonneg _)
  have ham : |K_ker p.1 p.2| * C ^ 2 ≤ ((K_ker p.1 p.2) ^ 2 + (C ^ 2) ^ 2) / 2 := by
    nlinarith [sq_nonneg (|K_ker p.1 p.2| - C ^ 2), sq_abs (K_ker p.1 p.2)]
  linarith

set_option maxHeartbeats 800000 in
lemma K_res_norm_sq_le :
    Integrable (fun p : ℝ × ℝ => (K_res p.1 p.2) ^ 2)
      ((volume.restrict (Ioo (0 : ℝ) 1)).prod (volume.restrict (Ioo (0 : ℝ) 1))) ∧
    ∫ r in Ioo (0 : ℝ) 1, ∫ s in Ioo (0 : ℝ) 1, (K_res r s) ^ 2 ≤ (1529 / 10000 : ℝ) ^ 2 := by
  let μ := (volume.restrict (Ioo (0 : ℝ) 1)).prod (volume.restrict (Ioo (0 : ℝ) 1))
  let U : ℝ → ℝ → ℝ := fun r s => ∑ i : Fin 5, (wQ i : ℝ) * P_odd i r * TP_odd i s
  let V : ℝ → ℝ → ℝ := fun r s => ∑ i : Fin 5, (wQ i : ℝ) * TP_odd i r * P_odd i s
  let W : ℝ → ℝ → ℝ := fun r s => ∑ i : Fin 5, ∑ j : Fin 5,
    (wQ i : ℝ) * (wQ j : ℝ) * ((A_P_lit i j : ℝ) / Real.pi) * P_odd i r * P_odd j s
  have hP_mul_int : ∀ i j : Fin 5, IntegrableOn (fun r : ℝ => P_odd i r * P_odd j r) (Ioo (0 : ℝ) 1) :=
    fun i j => ((continuous_P_odd i).mul (continuous_P_odd j)).integrableOn_Icc.mono_set Ioo_subset_Icc_self
  have hTP_L2 : ∀ i : Fin 5, IntegrableOn (fun r : ℝ => (TP_odd i r) ^ 2) (Ioo (0 : ℝ) 1) :=
    fun i => (integrableOn_TP_odd_mul_TP_odd i i).congr (Filter.Eventually.of_forall (fun r => by ring))
  have hK2 : Integrable (fun p : ℝ × ℝ => (K_ker p.1 p.2) ^ 2) μ := hs_norm_sq_and_integrable.1
  have hprod_int : ∀ {f g : ℝ → ℝ}, IntegrableOn f (Ioo (0 : ℝ) 1) → IntegrableOn g (Ioo (0 : ℝ) 1) →
      Integrable (fun p : ℝ × ℝ => f p.1 * g p.2) μ := fun hf hg => hf.mul_prod hg
  have hU2_int : Integrable (fun p : ℝ × ℝ => (U p.1 p.2) ^ 2) μ := by
    have hrew : (fun p : ℝ × ℝ => (U p.1 p.2) ^ 2) = fun p =>
        ∑ i : Fin 5, ∑ j : Fin 5, ((wQ i : ℝ) * (wQ j : ℝ)) *
          ((P_odd i p.1 * P_odd j p.1) * (TP_odd i p.2 * TP_odd j p.2)) := by
      ext p; dsimp only [U]; rw [sq, Finset.sum_mul_sum]
      refine Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun j _ => by ring))
    rw [hrew]
    exact integrable_finset_sum_aux Finset.univ (fun i _ => integrable_finset_sum_aux Finset.univ (fun j _ =>
      (hprod_int (hP_mul_int i j) (integrableOn_TP_odd_mul_TP_odd i j)).const_mul _))
  have hV2_int : Integrable (fun p : ℝ × ℝ => (V p.1 p.2) ^ 2) μ := by
    have hrew : (fun p : ℝ × ℝ => (V p.1 p.2) ^ 2) = fun p =>
        ∑ i : Fin 5, ∑ j : Fin 5, ((wQ i : ℝ) * (wQ j : ℝ)) *
          ((TP_odd i p.1 * TP_odd j p.1) * (P_odd i p.2 * P_odd j p.2)) := by
      ext p; dsimp only [V]; rw [sq, Finset.sum_mul_sum]
      refine Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun j _ => by ring))
    rw [hrew]
    exact integrable_finset_sum_aux Finset.univ (fun i _ => integrable_finset_sum_aux Finset.univ (fun j _ =>
      (hprod_int (integrableOn_TP_odd_mul_TP_odd i j) (hP_mul_int i j)).const_mul _))
  have hW2_int : Integrable (fun p : ℝ × ℝ => (W p.1 p.2) ^ 2) μ := by
    have hWc : Continuous (fun p : ℝ × ℝ => (W p.1 p.2) ^ 2) := by
      refine Continuous.pow ?_ 2
      exact continuous_finset_sum_aux Finset.univ (fun i _ => continuous_finset_sum_aux Finset.univ (fun j _ =>
        ((continuous_const.mul ((continuous_P_odd i).comp continuous_fst)).mul ((continuous_P_odd j).comp continuous_snd))))
    have hbdd : ∃ C : ℝ, ∀ p ∈ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1, ‖(W p.1 p.2) ^ 2‖ ≤ C :=
      (isCompact_Icc.prod isCompact_Icc).exists_bound_of_continuousOn hWc.continuousOn
    obtain ⟨C, hC⟩ := hbdd
    refine (integrable_const C : Integrable (fun _ : ℝ × ℝ => C) μ).mono' hWc.aestronglyMeasurable ?_
    dsimp only [μ]
    rw [Measure.prod_restrict, ae_restrict_iff' (measurableSet_Ioo.prod measurableSet_Ioo)]
    exact Filter.Eventually.of_forall (fun p hp => hC p ⟨Ioo_subset_Icc_self hp.1, Ioo_subset_Icc_self hp.2⟩)
  have hpair_int : ∀ {f g : ℝ × ℝ → ℝ}, Measurable f → Measurable g →
      Integrable (fun p => (f p) ^ 2) μ → Integrable (fun p => (g p) ^ 2) μ →
      Integrable (fun p => f p * g p) μ := by
    intro f g hmf hmg hf2 hg2
    refine ((int_add_pt hf2 hg2).div_const 2).mono' (hmf.mul hmg).aestronglyMeasurable ?_
    exact Filter.Eventually.of_forall (fun p => by
      rw [Real.norm_eq_abs]
      rcases le_or_gt 0 (f p * g p) with h | h
      · rw [abs_of_nonneg h]; nlinarith [sq_nonneg (f p - g p)]
      · rw [abs_of_neg h]; nlinarith [sq_nonneg (f p + g p)])
  have hmK : Measurable (fun p : ℝ × ℝ => K_ker p.1 p.2) := measurable_K_ker_prod
  have hmU : Measurable (fun p : ℝ × ℝ => U p.1 p.2) :=
    Finset.measurable_sum Finset.univ (fun i _ =>
      (measurable_const.mul ((continuous_P_odd i).measurable.comp measurable_fst)).mul
        ((measurable_TP_odd i).comp measurable_snd))
  have hmV : Measurable (fun p : ℝ × ℝ => V p.1 p.2) :=
    Finset.measurable_sum Finset.univ (fun i _ =>
      (measurable_const.mul ((measurable_TP_odd i).comp measurable_fst)).mul
        ((continuous_P_odd i).measurable.comp measurable_snd))
  have hmW : Measurable (fun p : ℝ × ℝ => W p.1 p.2) :=
    Finset.measurable_sum Finset.univ (fun i _ => Finset.measurable_sum Finset.univ (fun j _ =>
      (measurable_const.mul ((continuous_P_odd i).measurable.comp measurable_fst)).mul
        ((continuous_P_odd j).measurable.comp measurable_snd)))
  have hKres2_int : Integrable (fun p : ℝ × ℝ => (K_res p.1 p.2) ^ 2) μ := by
    have hdom : Integrable (fun p : ℝ × ℝ => 4 * ((K_ker p.1 p.2) ^ 2 + (U p.1 p.2) ^ 2 + (V p.1 p.2) ^ 2 + (W p.1 p.2) ^ 2)) μ :=
      (((hK2.add hU2_int).add hV2_int).add hW2_int).const_mul 4
    have hmR : Measurable (fun p : ℝ × ℝ => K_res p.1 p.2) := ((hmK.sub hmU).sub hmV).add hmW
    refine hdom.mono' (hmR.pow_const 2).aestronglyMeasurable ?_
    exact Filter.Eventually.of_forall (fun p => by
      have h : K_res p.1 p.2 = K_ker p.1 p.2 - U p.1 p.2 - V p.1 p.2 + W p.1 p.2 := rfl
      rw [h, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
      nlinarith [sq_nonneg (K_ker p.1 p.2 + U p.1 p.2), sq_nonneg (V p.1 p.2 + W p.1 p.2),
        sq_nonneg (K_ker p.1 p.2 + V p.1 p.2), sq_nonneg (U p.1 p.2 + W p.1 p.2),
        sq_nonneg (K_ker p.1 p.2 - W p.1 p.2), sq_nonneg (U p.1 p.2 - V p.1 p.2)])
  refine ⟨hKres2_int, ?_⟩
  have hKU := hpair_int hmK hmU hK2 hU2_int
  have hKV := hpair_int hmK hmV hK2 hV2_int
  have hKW := hpair_int hmK hmW hK2 hW2_int
  have hUV := hpair_int hmU hmV hU2_int hV2_int
  have hUW := hpair_int hmU hmW hU2_int hW2_int
  have hVW := hpair_int hmV hmW hV2_int hW2_int
  have hI_K2 : ∫ p, (K_ker p.1 p.2) ^ 2 ∂μ = 1 / 3 := by
    dsimp only [μ]; rw [integral_prod _ hK2]; exact hs_norm_sq_and_integrable.2
  have hI_U2 : ∫ p, (U p.1 p.2) ^ 2 ∂μ =
      ∑ i : Fin 5, (wQ i : ℝ) * ((K_P_pi2_lit i i : ℝ) + (K_P_rat_lit i i : ℝ) / Real.pi ^ 2) := by
    have hrew : (fun p : ℝ × ℝ => (U p.1 p.2) ^ 2) = fun p =>
        ∑ i : Fin 5, ∑ j : Fin 5, ((wQ i : ℝ) * (wQ j : ℝ)) *
          ((P_odd i p.1 * P_odd j p.1) * (TP_odd i p.2 * TP_odd j p.2)) := by
      ext p; dsimp only [U]; rw [sq, Finset.sum_mul_sum]
      refine Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun j _ => by ring))
    rw [hrew, integral_finset_sum_aux Finset.univ (fun i _ => integrable_finset_sum_aux Finset.univ (fun j _ =>
      (hprod_int (hP_mul_int i j) (integrableOn_TP_odd_mul_TP_odd i j)).const_mul _))]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    rw [integral_finset_sum_aux Finset.univ (fun j _ =>
      (hprod_int (hP_mul_int i j) (integrableOn_TP_odd_mul_TP_odd i j)).const_mul _)]
    have hterm : ∀ j : Fin 5,
        ∫ p, ((wQ i : ℝ) * (wQ j : ℝ)) * ((P_odd i p.1 * P_odd j p.1) * (TP_odd i p.2 * TP_odd j p.2)) ∂μ =
          if i = j then (wQ i : ℝ) * ((K_P_pi2_lit i i : ℝ) + (K_P_rat_lit i i : ℝ) / Real.pi ^ 2) else 0 := by
      intro j
      dsimp only [μ]
      rw [integral_const_mul,
        integral_prod_mul (f := fun r => P_odd i r * P_odd j r) (g := fun s => TP_odd i s * TP_odd j s),
        inner_P_odd, inner_TP_odd_TP_odd]
      by_cases hij : i = j
      · subst hij; rw [if_pos rfl, if_pos rfl]
        have hw : (wQ i : ℝ) ≠ 0 := by fin_cases i <;> simp [wQ]
        field_simp [hw]
      · rw [if_neg hij, if_neg hij]; ring
    simp_rw [hterm, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  have hI_V2 : ∫ p, (V p.1 p.2) ^ 2 ∂μ =
      ∑ i : Fin 5, (wQ i : ℝ) * ((K_P_pi2_lit i i : ℝ) + (K_P_rat_lit i i : ℝ) / Real.pi ^ 2) := by
    have hrew : (fun p : ℝ × ℝ => (V p.1 p.2) ^ 2) = fun p =>
        ∑ i : Fin 5, ∑ j : Fin 5, ((wQ i : ℝ) * (wQ j : ℝ)) *
          ((TP_odd i p.1 * TP_odd j p.1) * (P_odd i p.2 * P_odd j p.2)) := by
      ext p; dsimp only [V]; rw [sq, Finset.sum_mul_sum]
      refine Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun j _ => by ring))
    rw [hrew, integral_finset_sum_aux Finset.univ (fun i _ => integrable_finset_sum_aux Finset.univ (fun j _ =>
      (hprod_int (integrableOn_TP_odd_mul_TP_odd i j) (hP_mul_int i j)).const_mul _))]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    rw [integral_finset_sum_aux Finset.univ (fun j _ =>
      (hprod_int (integrableOn_TP_odd_mul_TP_odd i j) (hP_mul_int i j)).const_mul _)]
    have hterm : ∀ j : Fin 5,
        ∫ p, ((wQ i : ℝ) * (wQ j : ℝ)) * ((TP_odd i p.1 * TP_odd j p.1) * (P_odd i p.2 * P_odd j p.2)) ∂μ =
          if i = j then (wQ i : ℝ) * ((K_P_pi2_lit i i : ℝ) + (K_P_rat_lit i i : ℝ) / Real.pi ^ 2) else 0 := by
      intro j
      dsimp only [μ]
      rw [integral_const_mul,
        integral_prod_mul (f := fun r => TP_odd i r * TP_odd j r) (g := fun s => P_odd i s * P_odd j s),
        inner_P_odd, inner_TP_odd_TP_odd]
      by_cases hij : i = j
      · subst hij; rw [if_pos rfl, if_pos rfl]
        have hw : (wQ i : ℝ) ≠ 0 := by fin_cases i <;> simp [wQ]
        field_simp [hw]
      · rw [if_neg hij, if_neg hij]; ring
    simp_rw [hterm, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  have hI_W2 : ∫ p, (W p.1 p.2) ^ 2 ∂μ =
      ∑ i : Fin 5, ∑ j : Fin 5, (wQ i : ℝ) * (wQ j : ℝ) * ((A_P_lit i j : ℝ) / Real.pi) ^ 2 := by
    have hrew : (fun p : ℝ × ℝ => (W p.1 p.2) ^ 2) = fun p =>
        ∑ i : Fin 5, ∑ j : Fin 5, ∑ k : Fin 5, ∑ l : Fin 5,
          ((wQ i : ℝ) * (wQ j : ℝ) * ((A_P_lit i j : ℝ) / Real.pi) *
           ((wQ k : ℝ) * (wQ l : ℝ) * ((A_P_lit k l : ℝ) / Real.pi))) *
          ((P_odd i p.1 * P_odd k p.1) * (P_odd j p.2 * P_odd l p.2)) := by
      ext p; dsimp only [W]; rw [sq, Finset.sum_mul_sum]
      refine Finset.sum_congr rfl (fun i _ => ?_)
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl (fun j _ => ?_)
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl (fun k _ => ?_)
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl (fun l _ => by ring)
    have hint4 : ∀ i j k l : Fin 5, Integrable (fun p : ℝ × ℝ =>
        ((wQ i : ℝ) * (wQ j : ℝ) * ((A_P_lit i j : ℝ) / Real.pi) *
         ((wQ k : ℝ) * (wQ l : ℝ) * ((A_P_lit k l : ℝ) / Real.pi))) *
        ((P_odd i p.1 * P_odd k p.1) * (P_odd j p.2 * P_odd l p.2))) μ := fun i j k l =>
      (hprod_int (hP_mul_int i k) (hP_mul_int j l)).const_mul _
    rw [hrew, integral_finset_sum_aux Finset.univ (fun i _ =>
      integrable_finset_sum_aux Finset.univ (fun j _ =>
        integrable_finset_sum_aux Finset.univ (fun k _ =>
          integrable_finset_sum_aux Finset.univ (fun l _ => hint4 i j k l))))]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    rw [integral_finset_sum_aux Finset.univ (fun j _ =>
      integrable_finset_sum_aux Finset.univ (fun k _ =>
        integrable_finset_sum_aux Finset.univ (fun l _ => hint4 i j k l)))]
    refine Finset.sum_congr rfl (fun j _ => ?_)
    rw [integral_finset_sum_aux Finset.univ (fun k _ =>
      integrable_finset_sum_aux Finset.univ (fun l _ => hint4 i j k l))]
    have hinner : ∀ k : Fin 5,
        ∫ p, ∑ l : Fin 5, ((wQ i : ℝ) * (wQ j : ℝ) * ((A_P_lit i j : ℝ) / Real.pi) *
          ((wQ k : ℝ) * (wQ l : ℝ) * ((A_P_lit k l : ℝ) / Real.pi))) *
          ((P_odd i p.1 * P_odd k p.1) * (P_odd j p.2 * P_odd l p.2)) ∂μ =
          if i = k then (wQ i : ℝ) * (wQ j : ℝ) * ((A_P_lit i j : ℝ) / Real.pi) ^ 2 else 0 := by
      intro k
      rw [integral_finset_sum_aux Finset.univ (fun l _ => hint4 i j k l)]
      have hl : ∀ l : Fin 5,
          ∫ p, ((wQ i : ℝ) * (wQ j : ℝ) * ((A_P_lit i j : ℝ) / Real.pi) *
            ((wQ k : ℝ) * (wQ l : ℝ) * ((A_P_lit k l : ℝ) / Real.pi))) *
            ((P_odd i p.1 * P_odd k p.1) * (P_odd j p.2 * P_odd l p.2)) ∂μ =
            if j = l then (if i = k then (wQ i : ℝ) * (wQ j : ℝ) * ((A_P_lit i j : ℝ) / Real.pi) ^ 2 else 0) else 0 := by
        intro l
        dsimp only [μ]
        rw [integral_const_mul,
          integral_prod_mul (f := fun r => P_odd i r * P_odd k r) (g := fun s => P_odd j s * P_odd l s),
          inner_P_odd i k, inner_P_odd j l]
        by_cases hjl : j = l
        · subst hjl; rw [if_pos rfl, if_pos rfl]
          by_cases hik : i = k
          · subst hik; rw [if_pos rfl, if_pos rfl]
            have hwi : (wQ i : ℝ) ≠ 0 := by fin_cases i <;> simp [wQ]
            have hwj : (wQ j : ℝ) ≠ 0 := by fin_cases j <;> simp [wQ]
            field_simp [hwi, hwj]
          · rw [if_neg hik, if_neg hik]; ring
        · rw [if_neg hjl, if_neg hjl]; ring
      simp_rw [hl, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
    simp_rw [hinner, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  have hI_KU : ∫ p, K_ker p.1 p.2 * U p.1 p.2 ∂μ = ∫ p, (U p.1 p.2) ^ 2 ∂μ := by
    rw [hI_U2]
    dsimp only [μ]
    rw [integral_prod_symm _ hKU]
    have hinner : ∀ s ∈ Ioo (0 : ℝ) 1,
        ∫ r in Ioo (0 : ℝ) 1, K_ker r s * U r s = ∑ i : Fin 5, (wQ i : ℝ) * (TP_odd i s) ^ 2 := by
      intro s hs
      have hrew : ∀ r : ℝ, K_ker r s * U r s =
          ∑ i : Fin 5, ((wQ i : ℝ) * TP_odd i s) * (K_ker s r * P_odd i r) := by
        intro r; dsimp only [U, K_ker]
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl (fun i _ => ?_)
        have hsym : |(r + s) / (r - s)| = |(s + r) / (s - r)| := by rw [add_comm r s, abs_div, abs_div, abs_sub_comm r s]
        rw [hsym]; ring
      simp_rw [hrew]
      have hint_i : ∀ i : Fin 5, IntegrableOn (fun r : ℝ => ((wQ i : ℝ) * TP_odd i s) * (K_ker s r * P_odd i r)) (Ioo (0 : ℝ) 1) := by
        intro i
        have hKP : IntegrableOn (fun r : ℝ => K_ker s r * P_odd i r) (Ioo (0 : ℝ) 1) := by
          dsimp only [K_ker, P_odd]
          have h1 : IntegrableOn (fun r : ℝ => ∑ a : Fin 5, ((PcoeffQ i a : ℝ) / Real.pi) *
              (r ^ (2 * a.val + 1) * Real.log (|(s + r) / (s - r)|))) (Ioo (0 : ℝ) 1) := by
            refine integrable_finset_sum_aux Finset.univ (fun a _ => ?_)
            refine (((integrableOn_log_abs_ratio hs.1 (by norm_num)).bdd_mul (c := (1 : ℝ))
              (continuous_pow (2 * a.val)).aestronglyMeasurable ?_).const_mul ((PcoeffQ i a : ℝ) / Real.pi)).congr
              (Filter.Eventually.of_forall (fun r => by dsimp only; rw [pow_succ]; ring))
            rw [ae_restrict_iff' measurableSet_Ioo]
            exact Filter.Eventually.of_forall (fun r hr => by
              change ‖r ^ (2 * a.val)‖ ≤ 1
              rw [Real.norm_eq_abs, abs_of_nonneg (pow_nonneg hr.1.le _)]
              exact pow_le_one₀ hr.1.le hr.2.le)
          refine h1.congr (Filter.Eventually.of_forall (fun r => ?_))
          dsimp only; rw [Finset.mul_sum]; refine Finset.sum_congr rfl (fun a _ => by ring)
        exact hKP.const_mul _
      rw [integral_finset_sum_aux Finset.univ (fun i _ => hint_i i)]
      refine Finset.sum_congr rfl (fun i _ => ?_)
      rw [integral_const_mul]
      have hT : ∫ r in Ioo (0 : ℝ) 1, K_ker s r * P_odd i r = TP_odd i s := by
        rw [← T_op_P_odd i hs]; dsimp only [T_op, K_ker]
        rw [← integral_const_mul]; refine setIntegral_congr_fun measurableSet_Ioo (fun r _ => by ring)
      rw [hT]; ring
    rw [setIntegral_congr_fun measurableSet_Ioo hinner,
      integral_finset_sum_aux Finset.univ (fun i _ => (hTP_L2 i).const_mul _)]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    rw [integral_const_mul, show (fun s : ℝ => (TP_odd i s) ^ 2) = fun s => TP_odd i s * TP_odd i s by ext s; ring,
      inner_TP_odd_TP_odd]
  have hI_KV : ∫ p, K_ker p.1 p.2 * V p.1 p.2 ∂μ = ∫ p, (U p.1 p.2) ^ 2 ∂μ := by
    rw [hI_U2]
    dsimp only [μ]
    rw [integral_prod _ hKV]
    have hinner : ∀ r ∈ Ioo (0 : ℝ) 1,
        ∫ s in Ioo (0 : ℝ) 1, K_ker r s * V r s = ∑ i : Fin 5, (wQ i : ℝ) * (TP_odd i r) ^ 2 := by
      intro r hr
      have hrew : ∀ s : ℝ, K_ker r s * V r s =
          ∑ i : Fin 5, ((wQ i : ℝ) * TP_odd i r) * (K_ker r s * P_odd i s) := by
        intro s; dsimp only [V]; rw [Finset.mul_sum]; refine Finset.sum_congr rfl (fun i _ => by ring)
      simp_rw [hrew]
      have hint_i : ∀ i : Fin 5, IntegrableOn (fun s : ℝ => ((wQ i : ℝ) * TP_odd i r) * (K_ker r s * P_odd i s)) (Ioo (0 : ℝ) 1) := by
        intro i
        have hKP : IntegrableOn (fun s : ℝ => K_ker r s * P_odd i s) (Ioo (0 : ℝ) 1) := by
          dsimp only [K_ker, P_odd]
          have h1 : IntegrableOn (fun s : ℝ => ∑ a : Fin 5, ((PcoeffQ i a : ℝ) / Real.pi) *
              (s ^ (2 * a.val + 1) * Real.log (|(r + s) / (r - s)|))) (Ioo (0 : ℝ) 1) := by
            refine integrable_finset_sum_aux Finset.univ (fun a _ => ?_)
            refine (((integrableOn_log_abs_ratio hr.1 (by norm_num)).bdd_mul (c := (1 : ℝ))
              (continuous_pow (2 * a.val)).aestronglyMeasurable ?_).const_mul ((PcoeffQ i a : ℝ) / Real.pi)).congr
              (Filter.Eventually.of_forall (fun s => by dsimp only; rw [pow_succ]; ring))
            rw [ae_restrict_iff' measurableSet_Ioo]
            exact Filter.Eventually.of_forall (fun s hs => by
              change ‖s ^ (2 * a.val)‖ ≤ 1
              rw [Real.norm_eq_abs, abs_of_nonneg (pow_nonneg hs.1.le _)]
              exact pow_le_one₀ hs.1.le hs.2.le)
          refine h1.congr (Filter.Eventually.of_forall (fun s => ?_))
          dsimp only; rw [Finset.mul_sum]; refine Finset.sum_congr rfl (fun a _ => by ring)
        exact hKP.const_mul _
      rw [integral_finset_sum_aux Finset.univ (fun i _ => hint_i i)]
      refine Finset.sum_congr rfl (fun i _ => ?_)
      rw [integral_const_mul]
      have hT : ∫ s in Ioo (0 : ℝ) 1, K_ker r s * P_odd i s = TP_odd i r := by
        rw [← T_op_P_odd i hr]; dsimp only [T_op, K_ker]
        rw [← integral_const_mul]; refine setIntegral_congr_fun measurableSet_Ioo (fun s _ => by ring)
      rw [hT]; ring
    rw [setIntegral_congr_fun measurableSet_Ioo hinner,
      integral_finset_sum_aux Finset.univ (fun i _ => (hTP_L2 i).const_mul _)]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    rw [integral_const_mul, show (fun r : ℝ => (TP_odd i r) ^ 2) = fun r => TP_odd i r * TP_odd i r by ext r; ring,
      inner_TP_odd_TP_odd]
  have hI_KW : ∫ p, K_ker p.1 p.2 * W p.1 p.2 ∂μ = ∫ p, (W p.1 p.2) ^ 2 ∂μ := by
    rw [hI_W2]
    dsimp only [μ]
    rw [integral_prod _ hKW]
    have hinner : ∀ r ∈ Ioo (0 : ℝ) 1,
        ∫ s in Ioo (0 : ℝ) 1, K_ker r s * W r s =
          ∑ i : Fin 5, ∑ j : Fin 5, ((wQ i : ℝ) * (wQ j : ℝ) * ((A_P_lit i j : ℝ) / Real.pi)) *
            (P_odd i r * TP_odd j r) := by
      intro r hr
      have hrew : ∀ s : ℝ, K_ker r s * W r s =
          ∑ i : Fin 5, ∑ j : Fin 5, ((wQ i : ℝ) * (wQ j : ℝ) * ((A_P_lit i j : ℝ) / Real.pi) * P_odd i r) *
            (K_ker r s * P_odd j s) := by
        intro s; dsimp only [W]; rw [Finset.mul_sum]
        refine Finset.sum_congr rfl (fun i _ => by rw [Finset.mul_sum]; refine Finset.sum_congr rfl (fun j _ => by ring))
      simp_rw [hrew]
      have hint_j : ∀ j : Fin 5, IntegrableOn (fun s : ℝ => K_ker r s * P_odd j s) (Ioo (0 : ℝ) 1) := by
        intro j; dsimp only [K_ker, P_odd]
        have h1 : IntegrableOn (fun s : ℝ => ∑ a : Fin 5, ((PcoeffQ j a : ℝ) / Real.pi) *
            (s ^ (2 * a.val + 1) * Real.log (|(r + s) / (r - s)|))) (Ioo (0 : ℝ) 1) := by
          refine integrable_finset_sum_aux Finset.univ (fun a _ => ?_)
          refine (((integrableOn_log_abs_ratio hr.1 (by norm_num)).bdd_mul (c := (1 : ℝ))
            (continuous_pow (2 * a.val)).aestronglyMeasurable ?_).const_mul ((PcoeffQ j a : ℝ) / Real.pi)).congr
            (Filter.Eventually.of_forall (fun s => by dsimp only; rw [pow_succ]; ring))
          rw [ae_restrict_iff' measurableSet_Ioo]
          exact Filter.Eventually.of_forall (fun s hs => by
            change ‖s ^ (2 * a.val)‖ ≤ 1
            rw [Real.norm_eq_abs, abs_of_nonneg (pow_nonneg hs.1.le _)]
            exact pow_le_one₀ hs.1.le hs.2.le)
        refine h1.congr (Filter.Eventually.of_forall (fun s => ?_))
        dsimp only; rw [Finset.mul_sum]; refine Finset.sum_congr rfl (fun a _ => by ring)
      rw [integral_finset_sum_aux Finset.univ (fun i _ => integrable_finset_sum_aux Finset.univ (fun j _ => (hint_j j).const_mul _))]
      refine Finset.sum_congr rfl (fun i _ => ?_)
      rw [integral_finset_sum_aux Finset.univ (fun j _ => (hint_j j).const_mul _)]
      refine Finset.sum_congr rfl (fun j _ => ?_)
      rw [integral_const_mul]
      have hT : ∫ s in Ioo (0 : ℝ) 1, K_ker r s * P_odd j s = TP_odd j r := by
        rw [← T_op_P_odd j hr]; dsimp only [T_op, K_ker]
        rw [← integral_const_mul]; refine setIntegral_congr_fun measurableSet_Ioo (fun s _ => by ring)
      rw [hT]; ring
    rw [setIntegral_congr_fun measurableSet_Ioo hinner,
      integral_finset_sum_aux Finset.univ (fun i _ => integrable_finset_sum_aux Finset.univ (fun j _ =>
        (integrableOn_P_odd_mul_TP_odd i j).const_mul _))]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    rw [integral_finset_sum_aux Finset.univ (fun j _ => (integrableOn_P_odd_mul_TP_odd i j).const_mul _)]
    refine Finset.sum_congr rfl (fun j _ => ?_)
    rw [integral_const_mul, inner_P_odd_TP_odd]; ring
  have hI_UV : ∫ p, U p.1 p.2 * V p.1 p.2 ∂μ = ∫ p, (W p.1 p.2) ^ 2 ∂μ := by
    rw [hI_W2]
    have hrew : (fun p : ℝ × ℝ => U p.1 p.2 * V p.1 p.2) = fun p =>
        ∑ i : Fin 5, ∑ j : Fin 5, ((wQ i : ℝ) * (wQ j : ℝ)) *
          ((P_odd i p.1 * TP_odd j p.1) * (P_odd j p.2 * TP_odd i p.2)) := by
      ext p; dsimp only [U, V]; rw [Finset.sum_mul_sum]
      refine Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun j _ => by ring))
    rw [hrew, integral_finset_sum_aux Finset.univ (fun i _ => integrable_finset_sum_aux Finset.univ (fun j _ =>
      (hprod_int (integrableOn_P_odd_mul_TP_odd i j) (integrableOn_P_odd_mul_TP_odd j i)).const_mul _))]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    rw [integral_finset_sum_aux Finset.univ (fun j _ =>
      (hprod_int (integrableOn_P_odd_mul_TP_odd i j) (integrableOn_P_odd_mul_TP_odd j i)).const_mul _)]
    refine Finset.sum_congr rfl (fun j _ => ?_)
    dsimp only [μ]
    rw [integral_const_mul,
      integral_prod_mul (f := fun r => P_odd i r * TP_odd j r) (g := fun s => P_odd j s * TP_odd i s),
      inner_P_odd_TP_odd i j, inner_P_odd_TP_odd j i, A_P_symm_Q j i]
    ring
  have hI_UW : ∫ p, U p.1 p.2 * W p.1 p.2 ∂μ = ∫ p, (W p.1 p.2) ^ 2 ∂μ := by
    rw [hI_W2]
    have hrew : (fun p : ℝ × ℝ => U p.1 p.2 * W p.1 p.2) = fun p =>
        ∑ i : Fin 5, ∑ j : Fin 5, ∑ k : Fin 5,
          ((wQ k : ℝ) * (wQ i : ℝ) * (wQ j : ℝ) * ((A_P_lit i j : ℝ) / Real.pi)) *
          ((P_odd k p.1 * P_odd i p.1) * (P_odd j p.2 * TP_odd k p.2)) := by
      ext p; dsimp only [U, W]
      rw [Finset.sum_mul]
      conv_lhs => arg 2; ext k; rw [Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl (fun i _ => ?_)
      conv_lhs => arg 2; ext k; rw [Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl (fun j _ => Finset.sum_congr rfl (fun k _ => by ring))
    have hint3 : ∀ i j k : Fin 5, Integrable (fun p : ℝ × ℝ =>
        ((wQ k : ℝ) * (wQ i : ℝ) * (wQ j : ℝ) * ((A_P_lit i j : ℝ) / Real.pi)) *
        ((P_odd k p.1 * P_odd i p.1) * (P_odd j p.2 * TP_odd k p.2))) μ := fun i j k =>
      (hprod_int (hP_mul_int k i) (integrableOn_P_odd_mul_TP_odd j k)).const_mul _
    rw [hrew, integral_finset_sum_aux Finset.univ (fun i _ =>
      integrable_finset_sum_aux Finset.univ (fun j _ => integrable_finset_sum_aux Finset.univ (fun k _ => hint3 i j k)))]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    rw [integral_finset_sum_aux Finset.univ (fun j _ => integrable_finset_sum_aux Finset.univ (fun k _ => hint3 i j k))]
    refine Finset.sum_congr rfl (fun j _ => ?_)
    rw [integral_finset_sum_aux Finset.univ (fun k _ => hint3 i j k)]
    have hk : ∀ k : Fin 5,
        ∫ p, ((wQ k : ℝ) * (wQ i : ℝ) * (wQ j : ℝ) * ((A_P_lit i j : ℝ) / Real.pi)) *
          ((P_odd k p.1 * P_odd i p.1) * (P_odd j p.2 * TP_odd k p.2)) ∂μ =
          if k = i then (wQ i : ℝ) * (wQ j : ℝ) * ((A_P_lit i j : ℝ) / Real.pi) ^ 2 else 0 := by
      intro k
      dsimp only [μ]
      rw [integral_const_mul,
        integral_prod_mul (f := fun r => P_odd k r * P_odd i r) (g := fun s => P_odd j s * TP_odd k s),
        inner_P_odd k i, inner_P_odd_TP_odd j k]
      by_cases hki : k = i
      · subst hki; rw [if_pos rfl, if_pos rfl, A_P_symm_Q j k]
        have hwk : (wQ k : ℝ) ≠ 0 := by fin_cases k <;> simp [wQ]
        field_simp [hwk]
      · rw [if_neg hki, if_neg hki]; ring
    simp_rw [hk, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  have hI_VW : ∫ p, V p.1 p.2 * W p.1 p.2 ∂μ = ∫ p, (W p.1 p.2) ^ 2 ∂μ := by
    rw [hI_W2]
    have hrew : (fun p : ℝ × ℝ => V p.1 p.2 * W p.1 p.2) = fun p =>
        ∑ i : Fin 5, ∑ j : Fin 5, ∑ k : Fin 5,
          ((wQ k : ℝ) * (wQ i : ℝ) * (wQ j : ℝ) * ((A_P_lit i j : ℝ) / Real.pi)) *
          ((P_odd i p.1 * TP_odd k p.1) * (P_odd k p.2 * P_odd j p.2)) := by
      ext p; dsimp only [V, W]
      rw [Finset.sum_mul]
      conv_lhs => arg 2; ext k; rw [Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl (fun i _ => ?_)
      conv_lhs => arg 2; ext k; rw [Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl (fun j _ => Finset.sum_congr rfl (fun k _ => by ring))
    have hint3 : ∀ i j k : Fin 5, Integrable (fun p : ℝ × ℝ =>
        ((wQ k : ℝ) * (wQ i : ℝ) * (wQ j : ℝ) * ((A_P_lit i j : ℝ) / Real.pi)) *
        ((P_odd i p.1 * TP_odd k p.1) * (P_odd k p.2 * P_odd j p.2))) μ := fun i j k =>
      (hprod_int (integrableOn_P_odd_mul_TP_odd i k) (hP_mul_int k j)).const_mul _
    rw [hrew, integral_finset_sum_aux Finset.univ (fun i _ =>
      integrable_finset_sum_aux Finset.univ (fun j _ => integrable_finset_sum_aux Finset.univ (fun k _ => hint3 i j k)))]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    rw [integral_finset_sum_aux Finset.univ (fun j _ => integrable_finset_sum_aux Finset.univ (fun k _ => hint3 i j k))]
    refine Finset.sum_congr rfl (fun j _ => ?_)
    rw [integral_finset_sum_aux Finset.univ (fun k _ => hint3 i j k)]
    have hk : ∀ k : Fin 5,
        ∫ p, ((wQ k : ℝ) * (wQ i : ℝ) * (wQ j : ℝ) * ((A_P_lit i j : ℝ) / Real.pi)) *
          ((P_odd i p.1 * TP_odd k p.1) * (P_odd k p.2 * P_odd j p.2)) ∂μ =
          if k = j then (wQ i : ℝ) * (wQ j : ℝ) * ((A_P_lit i j : ℝ) / Real.pi) ^ 2 else 0 := by
      intro k
      dsimp only [μ]
      rw [integral_const_mul,
        integral_prod_mul (f := fun r => P_odd i r * TP_odd k r) (g := fun s => P_odd k s * P_odd j s),
        inner_P_odd k j, inner_P_odd_TP_odd i k]
      by_cases hkj : k = j
      · subst hkj; rw [if_pos rfl, if_pos rfl]
        have hwk : (wQ k : ℝ) ≠ 0 := by fin_cases k <;> simp [wQ]
        field_simp [hwk]
      · rw [if_neg hkj, if_neg hkj]; ring
    simp_rw [hk, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  have hexp : ∫ p, (K_res p.1 p.2) ^ 2 ∂μ =
      (∫ p, (K_ker p.1 p.2) ^ 2 ∂μ) - 2 * (∫ p, (U p.1 p.2) ^ 2 ∂μ) + (∫ p, (W p.1 p.2) ^ 2 ∂μ) := by
    have hpt : (fun p : ℝ × ℝ => (K_res p.1 p.2) ^ 2) = fun p =>
        (((((K_ker p.1 p.2) ^ 2 + (U p.1 p.2) ^ 2) + ((V p.1 p.2) ^ 2 + (W p.1 p.2) ^ 2)) -
          (2 * (K_ker p.1 p.2 * U p.1 p.2) + 2 * (K_ker p.1 p.2 * V p.1 p.2))) +
          (2 * (K_ker p.1 p.2 * W p.1 p.2) + 2 * (U p.1 p.2 * V p.1 p.2))) -
          (2 * (U p.1 p.2 * W p.1 p.2) + 2 * (V p.1 p.2 * W p.1 p.2)) := by
      ext p; have : K_res p.1 p.2 = K_ker p.1 p.2 - U p.1 p.2 - V p.1 p.2 + W p.1 p.2 := rfl; rw [this]; ring
    rw [hpt,
      integral_sub (int_add_pt (int_sub_pt (int_add_pt (int_add_pt hK2 hU2_int) (int_add_pt hV2_int hW2_int))
        (int_add_pt (hKU.const_mul 2) (hKV.const_mul 2))) (int_add_pt (hKW.const_mul 2) (hUV.const_mul 2)))
        (int_add_pt (hUW.const_mul 2) (hVW.const_mul 2)),
      integral_add (int_sub_pt (int_add_pt (int_add_pt hK2 hU2_int) (int_add_pt hV2_int hW2_int))
        (int_add_pt (hKU.const_mul 2) (hKV.const_mul 2))) (int_add_pt (hKW.const_mul 2) (hUV.const_mul 2)),
      integral_sub (int_add_pt (int_add_pt hK2 hU2_int) (int_add_pt hV2_int hW2_int))
        (int_add_pt (hKU.const_mul 2) (hKV.const_mul 2)),
      integral_add (int_add_pt hK2 hU2_int) (int_add_pt hV2_int hW2_int),
      integral_add hK2 hU2_int, integral_add hV2_int hW2_int,
      integral_add (hKU.const_mul 2) (hKV.const_mul 2), integral_add (hKW.const_mul 2) (hUV.const_mul 2),
      integral_add (hUW.const_mul 2) (hVW.const_mul 2),
      integral_const_mul, integral_const_mul, integral_const_mul,
      integral_const_mul, integral_const_mul, integral_const_mul,
      hI_V2, ← hI_U2, hI_KU, hI_KV, hI_KW, hI_UV, hI_UW, hI_VW]
    ring
  have hprod_eq : ∫ r in Ioo (0 : ℝ) 1, ∫ s in Ioo (0 : ℝ) 1, (K_res r s) ^ 2 = ∫ p, (K_res p.1 p.2) ^ 2 ∂μ := by
    dsimp only [μ]; rw [integral_prod _ hKres2_int]
  rw [hprod_eq, hexp, hI_K2, hI_U2, hI_W2]
  have hQ0 := congrArg (fun q : ℚ => (q : ℝ)) hs_rem_c0_Q
  have hQ1 := congrArg (fun q : ℚ => (q : ℝ)) hs_rem_cinv_Q
  push_cast at hQ0 hQ1
  have hval : 1 / 3 - 2 * ∑ i : Fin 5, (wQ i : ℝ) * ((K_P_pi2_lit i i : ℝ) + (K_P_rat_lit i i : ℝ) / Real.pi ^ 2) +
      ∑ i : Fin 5, ∑ j : Fin 5, (wQ i : ℝ) * (wQ j : ℝ) * ((A_P_lit i j : ℝ) / Real.pi) ^ 2 =
      (1 / 63 : ℝ) + (1968329 / 26671680 : ℝ) / Real.pi ^ 2 := by
    have hsplit_U : ∑ i : Fin 5, (wQ i : ℝ) * ((K_P_pi2_lit i i : ℝ) + (K_P_rat_lit i i : ℝ) / Real.pi ^ 2) =
        (∑ i : Fin 5, (wQ i : ℝ) * (K_P_pi2_lit i i : ℝ)) +
        (∑ i : Fin 5, (wQ i : ℝ) * (K_P_rat_lit i i : ℝ)) / Real.pi ^ 2 := by
      simp_rw [mul_add, Finset.sum_add_distrib, ← mul_div_assoc, ← Finset.sum_div]
    have hsplit_W : ∑ i : Fin 5, ∑ j : Fin 5, (wQ i : ℝ) * (wQ j : ℝ) * ((A_P_lit i j : ℝ) / Real.pi) ^ 2 =
        (∑ i : Fin 5, ∑ j : Fin 5, (wQ i : ℝ) * (wQ j : ℝ) * (A_P_lit i j : ℝ) ^ 2) / Real.pi ^ 2 := by
      simp_rw [div_pow, ← mul_div_assoc, ← Finset.sum_div]
    rw [hsplit_U, hsplit_W]
    have hrew : 1 / 3 - 2 * ((∑ i : Fin 5, (wQ i : ℝ) * (K_P_pi2_lit i i : ℝ)) +
        (∑ i : Fin 5, (wQ i : ℝ) * (K_P_rat_lit i i : ℝ)) / Real.pi ^ 2) +
        (∑ i : Fin 5, ∑ j : Fin 5, (wQ i : ℝ) * (wQ j : ℝ) * (A_P_lit i j : ℝ) ^ 2) / Real.pi ^ 2 =
        ((1 / 3 : ℝ) - 2 * ∑ i : Fin 5, (wQ i : ℝ) * (K_P_pi2_lit i i : ℝ)) +
        (-2 * ∑ i : Fin 5, (wQ i : ℝ) * (K_P_rat_lit i i : ℝ) +
          ∑ i : Fin 5, ∑ j : Fin 5, (wQ i : ℝ) * (wQ j : ℝ) * (A_P_lit i j : ℝ) ^ 2) / Real.pi ^ 2 := by
      ring
    rw [hrew, hQ0, hQ1]
  rw [hval]
  have hpi2 : (3.141592 : ℝ) ^ 2 ≤ Real.pi ^ 2 := pow_le_pow_left₀ (by norm_num) Real.pi_gt_d6.le 2
  have hdiv : (1968329 / 26671680 : ℝ) / Real.pi ^ 2 ≤ (1968329 / 26671680 : ℝ) / (3.141592 : ℝ) ^ 2 :=
    div_le_div_of_nonneg_left (by norm_num) (by norm_num) hpi2
  linarith [show (1 / 63 : ℝ) + (1968329 / 26671680 : ℝ) / (3.141592 : ℝ) ^ 2 ≤ (1529 / 10000 : ℝ) ^ 2 by norm_num]

lemma orth_perp_T_bound {F : ℝ → ℝ} (hF_meas : Measurable F)
    {C : ℝ} (hF_bdd : ∀ r ∈ Ioo (0 : ℝ) 1, |F r| ≤ C)
    (horth : ∀ i : Fin 5, ∫ r in Ioo (0 : ℝ) 1, P_odd i r * F r = 0) :
    ∫ r in Ioo (0 : ℝ) 1, F r * T_op F r ≤ (1529 / 10000 : ℝ) * ∫ r in Ioo (0 : ℝ) 1, (F r) ^ 2 := by
  let μ := (volume.restrict (Ioo (0 : ℝ) 1)).prod (volume.restrict (Ioo (0 : ℝ) 1))
  have hC : 0 ≤ C := le_trans (abs_nonneg _) (hF_bdd (1 / 2) ⟨by norm_num, by norm_num⟩)
  have hF_int : IntegrableOn F (Ioo (0 : ℝ) 1) :=
    MeasureTheory.IntegrableOn.of_bound (by rw [Real.volume_Ioo]; exact ENNReal.ofReal_lt_top)
      hF_meas.aestronglyMeasurable C ((ae_restrict_iff' measurableSet_Ioo).mpr
        (Filter.Eventually.of_forall (fun r hr => by rw [Real.norm_eq_abs]; exact hF_bdd r hr)))
  have hF2_int : IntegrableOn (fun r : ℝ => (F r) ^ 2) (Ioo (0 : ℝ) 1) :=
    MeasureTheory.IntegrableOn.of_bound (by rw [Real.volume_Ioo]; exact ENNReal.ofReal_lt_top)
      (hF_meas.pow_const 2).aestronglyMeasurable (C ^ 2) ((ae_restrict_iff' measurableSet_Ioo).mpr
        (Filter.Eventually.of_forall (fun r hr => by
          rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
          exact sq_le_sq' (by linarith [neg_abs_le (F r), hF_bdd r hr]) (le_trans (le_abs_self _) (hF_bdd r hr)))))
  have hKFF : Integrable (fun p : ℝ × ℝ => K_ker p.1 p.2 * F p.1 * F p.2) μ :=
    integrableOn_K_ker_mul_bounded hF_meas hF_bdd
  have hLHS : ∫ r in Ioo (0 : ℝ) 1, F r * T_op F r = ∫ p, K_res p.1 p.2 * (F p.1 * F p.2) ∂μ := by
    have h1 : ∫ r in Ioo (0 : ℝ) 1, F r * T_op F r = ∫ p, K_ker p.1 p.2 * (F p.1 * F p.2) ∂μ := by
      dsimp only [μ]
      rw [integral_prod _ (hKFF.congr (Filter.Eventually.of_forall (fun p => by ring)))]
      refine setIntegral_congr_fun measurableSet_Ioo (fun r _ => ?_)
      dsimp only [T_op, K_ker]
      rw [← mul_assoc, ← integral_const_mul]
      refine setIntegral_congr_fun measurableSet_Ioo (fun s _ => by ring)
    rw [h1]
    have hPF_int : ∀ i : Fin 5, IntegrableOn (fun r : ℝ => P_odd i r * F r) (Ioo (0 : ℝ) 1) := by
      intro i
      refine (hF_int.bdd_mul (c := ∑ a : Fin 5, |(PcoeffQ i a : ℝ)|) (continuous_P_odd i).aestronglyMeasurable ?_).congr
        (Filter.Eventually.of_forall (fun r => by ring))
      rw [ae_restrict_iff' measurableSet_Ioo]
      exact Filter.Eventually.of_forall (fun r hr => by
        change ‖P_odd i r‖ ≤ ∑ a : Fin 5, |(PcoeffQ i a : ℝ)|
        rw [Real.norm_eq_abs]; dsimp only [P_odd]
        calc |∑ a : Fin 5, (PcoeffQ i a : ℝ) * r ^ (2 * a.val + 1)|
            ≤ ∑ a : Fin 5, |(PcoeffQ i a : ℝ) * r ^ (2 * a.val + 1)| := Finset.abs_sum_le_sum_abs _ _
          _ ≤ ∑ a : Fin 5, |(PcoeffQ i a : ℝ)| := Finset.sum_le_sum (fun a _ => by
              rw [abs_mul, abs_of_nonneg (pow_nonneg hr.1.le _)]
              exact mul_le_of_le_one_right (abs_nonneg _) (pow_le_one₀ hr.1.le hr.2.le)))
    have hTPF_int : ∀ i : Fin 5, IntegrableOn (fun r : ℝ => TP_odd i r * F r) (Ioo (0 : ℝ) 1) := by
      intro i
      have hTP1 : IntegrableOn (fun r : ℝ => TP_odd i r) (Ioo (0 : ℝ) 1) := by
        have h2 : IntegrableOn (fun r : ℝ => (TP_odd i r) ^ 2) (Ioo (0 : ℝ) 1) :=
          (integrableOn_TP_odd_mul_TP_odd i i).congr (Filter.Eventually.of_forall (fun r => by ring))
        refine ((int_add_pt h2 (integrableOn_const (C := (1 : ℝ)) (by rw [Real.volume_Ioo]; exact ENNReal.ofReal_ne_top))).div_const 2).mono'
          (measurable_TP_odd i).aestronglyMeasurable ?_
        exact Filter.Eventually.of_forall (fun r => by
          rw [Real.norm_eq_abs]
          rcases le_or_gt 0 (TP_odd i r) with h | h
          · rw [abs_of_nonneg h]; nlinarith [sq_nonneg (TP_odd i r - 1)]
          · rw [abs_of_neg h]; nlinarith [sq_nonneg (TP_odd i r + 1)])
      refine (hTP1.bdd_mul (c := C) hF_meas.aestronglyMeasurable ?_).congr (Filter.Eventually.of_forall (fun r => by ring))
      rw [ae_restrict_iff' measurableSet_Ioo]
      exact Filter.Eventually.of_forall (fun r hr => by rw [Real.norm_eq_abs]; exact hF_bdd r hr)
    have hU0 : ∫ p, (∑ i : Fin 5, (wQ i : ℝ) * P_odd i p.1 * TP_odd i p.2) * (F p.1 * F p.2) ∂μ = 0 := by
      have hrew : (fun p : ℝ × ℝ => (∑ i : Fin 5, (wQ i : ℝ) * P_odd i p.1 * TP_odd i p.2) * (F p.1 * F p.2)) =
          fun p => ∑ i : Fin 5, (wQ i : ℝ) * ((P_odd i p.1 * F p.1) * (TP_odd i p.2 * F p.2)) := by
        ext p; rw [Finset.sum_mul]; refine Finset.sum_congr rfl (fun i _ => by ring)
      rw [hrew, integral_finset_sum_aux Finset.univ (fun i _ => ((hPF_int i).mul_prod (hTPF_int i)).const_mul _)]
      refine Finset.sum_eq_zero (fun i _ => by
        rw [integral_const_mul,
          integral_prod_mul (f := fun r => P_odd i r * F r) (g := fun s => TP_odd i s * F s), horth i]; ring)
    have hV0 : ∫ p, (∑ i : Fin 5, (wQ i : ℝ) * TP_odd i p.1 * P_odd i p.2) * (F p.1 * F p.2) ∂μ = 0 := by
      have hrew : (fun p : ℝ × ℝ => (∑ i : Fin 5, (wQ i : ℝ) * TP_odd i p.1 * P_odd i p.2) * (F p.1 * F p.2)) =
          fun p => ∑ i : Fin 5, (wQ i : ℝ) * ((TP_odd i p.1 * F p.1) * (P_odd i p.2 * F p.2)) := by
        ext p; rw [Finset.sum_mul]; refine Finset.sum_congr rfl (fun i _ => by ring)
      rw [hrew, integral_finset_sum_aux Finset.univ (fun i _ => ((hTPF_int i).mul_prod (hPF_int i)).const_mul _)]
      refine Finset.sum_eq_zero (fun i _ => by
        rw [integral_const_mul,
          integral_prod_mul (f := fun r => TP_odd i r * F r) (g := fun s => P_odd i s * F s), horth i]; ring)
    have hW0 : ∫ p, (∑ i : Fin 5, ∑ j : Fin 5, (wQ i : ℝ) * (wQ j : ℝ) * ((A_P_lit i j : ℝ) / Real.pi) *
        P_odd i p.1 * P_odd j p.2) * (F p.1 * F p.2) ∂μ = 0 := by
      have hrew : (fun p : ℝ × ℝ => (∑ i : Fin 5, ∑ j : Fin 5, (wQ i : ℝ) * (wQ j : ℝ) * ((A_P_lit i j : ℝ) / Real.pi) *
          P_odd i p.1 * P_odd j p.2) * (F p.1 * F p.2)) =
          fun p => ∑ i : Fin 5, ∑ j : Fin 5, ((wQ i : ℝ) * (wQ j : ℝ) * ((A_P_lit i j : ℝ) / Real.pi)) *
            ((P_odd i p.1 * F p.1) * (P_odd j p.2 * F p.2)) := by
        ext p; rw [Finset.sum_mul]
        refine Finset.sum_congr rfl (fun i _ => by rw [Finset.sum_mul]; refine Finset.sum_congr rfl (fun j _ => by ring))
      rw [hrew, integral_finset_sum_aux Finset.univ (fun i _ =>
        integrable_finset_sum_aux Finset.univ (fun j _ => ((hPF_int i).mul_prod (hPF_int j)).const_mul _))]
      refine Finset.sum_eq_zero (fun i _ => ?_)
      rw [integral_finset_sum_aux Finset.univ (fun j _ => ((hPF_int i).mul_prod (hPF_int j)).const_mul _)]
      refine Finset.sum_eq_zero (fun j _ => by
        rw [integral_const_mul,
          integral_prod_mul (f := fun r => P_odd i r * F r) (g := fun s => P_odd j s * F s), horth i]; ring)
    have hU_int : Integrable (fun p : ℝ × ℝ => (∑ i : Fin 5, (wQ i : ℝ) * P_odd i p.1 * TP_odd i p.2) * (F p.1 * F p.2)) μ := by
      refine (integrable_finset_sum_aux Finset.univ (fun i _ => ((hPF_int i).mul_prod (hTPF_int i)).const_mul (wQ i : ℝ))).congr
        (Filter.Eventually.of_forall (fun p => by dsimp only; rw [Finset.sum_mul]; refine Finset.sum_congr rfl (fun i _ => by ring)))
    have hV_int : Integrable (fun p : ℝ × ℝ => (∑ i : Fin 5, (wQ i : ℝ) * TP_odd i p.1 * P_odd i p.2) * (F p.1 * F p.2)) μ := by
      refine (integrable_finset_sum_aux Finset.univ (fun i _ => ((hTPF_int i).mul_prod (hPF_int i)).const_mul (wQ i : ℝ))).congr
        (Filter.Eventually.of_forall (fun p => by dsimp only; rw [Finset.sum_mul]; refine Finset.sum_congr rfl (fun i _ => by ring)))
    have hW_int : Integrable (fun p : ℝ × ℝ => (∑ i : Fin 5, ∑ j : Fin 5, (wQ i : ℝ) * (wQ j : ℝ) * ((A_P_lit i j : ℝ) / Real.pi) *
        P_odd i p.1 * P_odd j p.2) * (F p.1 * F p.2)) μ := by
      refine (integrable_finset_sum_aux Finset.univ (fun i _ => integrable_finset_sum_aux Finset.univ (fun j _ =>
        ((hPF_int i).mul_prod (hPF_int j)).const_mul ((wQ i : ℝ) * (wQ j : ℝ) * ((A_P_lit i j : ℝ) / Real.pi))))).congr
        (Filter.Eventually.of_forall (fun p => by
          dsimp only
          rw [Finset.sum_mul]; refine Finset.sum_congr rfl (fun i _ => by
            rw [Finset.sum_mul]; refine Finset.sum_congr rfl (fun j _ => by ring))))
    have hK_int' : Integrable (fun p : ℝ × ℝ => K_ker p.1 p.2 * (F p.1 * F p.2)) μ :=
      hKFF.congr (Filter.Eventually.of_forall (fun p => by ring))
    have hsplit : (fun p : ℝ × ℝ => K_res p.1 p.2 * (F p.1 * F p.2)) = fun p =>
        ((K_ker p.1 p.2 * (F p.1 * F p.2) - (∑ i : Fin 5, (wQ i : ℝ) * P_odd i p.1 * TP_odd i p.2) * (F p.1 * F p.2)) -
          (∑ i : Fin 5, (wQ i : ℝ) * TP_odd i p.1 * P_odd i p.2) * (F p.1 * F p.2)) +
          (∑ i : Fin 5, ∑ j : Fin 5, (wQ i : ℝ) * (wQ j : ℝ) * ((A_P_lit i j : ℝ) / Real.pi) *
            P_odd i p.1 * P_odd j p.2) * (F p.1 * F p.2) := by
      ext p; dsimp only [K_res]; ring
    rw [hsplit, integral_add (int_sub_pt (int_sub_pt hK_int' hU_int) hV_int) hW_int,
      integral_sub (int_sub_pt hK_int' hU_int) hV_int, integral_sub hK_int' hU_int, hU0, hV0, hW0]
    ring
  rw [hLHS]
  set N : ℝ := ∫ r in Ioo (0 : ℝ) 1, (F r) ^ 2
  have hN_nn : 0 ≤ N := setIntegral_nonneg measurableSet_Ioo (fun _ _ => sq_nonneg _)
  have hKres2 := K_res_norm_sq_le
  have hFF2_int : Integrable (fun p : ℝ × ℝ => (F p.1 * F p.2) ^ 2) μ :=
    (hF2_int.mul_prod hF2_int).congr (Filter.Eventually.of_forall (fun p => by ring))
  have hFF2_eq : ∫ p, (F p.1 * F p.2) ^ 2 ∂μ = N ^ 2 := by
    have hrew : (fun p : ℝ × ℝ => (F p.1 * F p.2) ^ 2) = fun p => (F p.1) ^ 2 * (F p.2) ^ 2 := by ext p; ring
    dsimp only [μ]
    rw [hrew, integral_prod_mul (f := fun r => (F r) ^ 2) (g := fun s => (F s) ^ 2)]; ring
  have hKresFF_int : Integrable (fun p : ℝ × ℝ => K_res p.1 p.2 * (F p.1 * F p.2)) μ := by
    refine ((int_add_pt hKres2.1 hFF2_int).div_const 2).mono' ?_ ?_
    · have hmKres : Measurable (fun p : ℝ × ℝ => K_res p.1 p.2) := by
        dsimp only [K_res]
        exact (((measurable_K_ker_prod.sub
          (Finset.measurable_sum Finset.univ (fun i _ =>
            (measurable_const.mul ((continuous_P_odd i).measurable.comp measurable_fst)).mul
              ((measurable_TP_odd i).comp measurable_snd)))).sub
          (Finset.measurable_sum Finset.univ (fun i _ =>
            (measurable_const.mul ((measurable_TP_odd i).comp measurable_fst)).mul
              ((continuous_P_odd i).measurable.comp measurable_snd)))).add
          (Finset.measurable_sum Finset.univ (fun i _ => Finset.measurable_sum Finset.univ (fun j _ =>
            (measurable_const.mul ((continuous_P_odd i).measurable.comp measurable_fst)).mul
              ((continuous_P_odd j).measurable.comp measurable_snd)))))
      exact (hmKres.mul ((hF_meas.comp measurable_fst).mul (hF_meas.comp measurable_snd))).aestronglyMeasurable
    · exact Filter.Eventually.of_forall (fun p => by
        rw [Real.norm_eq_abs]
        rcases le_or_gt 0 (K_res p.1 p.2 * (F p.1 * F p.2)) with h | h
        · rw [abs_of_nonneg h]; nlinarith [sq_nonneg (K_res p.1 p.2 - F p.1 * F p.2)]
        · rw [abs_of_neg h]; nlinarith [sq_nonneg (K_res p.1 p.2 + F p.1 * F p.2)])
  rcases eq_or_lt_of_le hN_nn with hN0 | hNpos
  · have hae0 : (fun r : ℝ => (F r) ^ 2) =ᵐ[volume.restrict (Ioo (0 : ℝ) 1)] 0 :=
      (integral_eq_zero_iff_of_nonneg_ae (Filter.Eventually.of_forall (fun _ => sq_nonneg _)) hF2_int).mp hN0.symm
    have hprod0 : ∫ p, K_res p.1 p.2 * (F p.1 * F p.2) ∂μ = 0 := by
      dsimp only [μ]
      rw [integral_prod _ hKresFF_int]
      refine integral_eq_zero_of_ae ?_
      filter_upwards [hae0] with r hr
      simp only [Pi.zero_apply] at hr
      have hFr : F r = 0 := sq_eq_zero_iff.mp hr
      simp [hFr]
    rw [hprod0, ← hN0, mul_zero]
  · set η : ℝ := 1529 / 10000
    have hη : 0 < η := by dsimp only [η]; norm_num
    set t : ℝ := N / η
    have ht : 0 < t := div_pos hNpos hη
    have hpt : ∀ p : ℝ × ℝ, K_res p.1 p.2 * (F p.1 * F p.2) ≤
        (t / 2) * (K_res p.1 p.2) ^ 2 + (1 / (2 * t)) * (F p.1 * F p.2) ^ 2 := by
      intro p
      have hsq : 0 ≤ (t * K_res p.1 p.2 - F p.1 * F p.2) ^ 2 / (2 * t) := div_nonneg (sq_nonneg _) (by positivity)
      have hrew : (t / 2) * (K_res p.1 p.2) ^ 2 + (1 / (2 * t)) * (F p.1 * F p.2) ^ 2 - K_res p.1 p.2 * (F p.1 * F p.2) =
          (t * K_res p.1 p.2 - F p.1 * F p.2) ^ 2 / (2 * t) := by
        field_simp [ht.ne']; ring
      linarith
    have hrhs_int : Integrable (fun p : ℝ × ℝ =>
        (t / 2) * (K_res p.1 p.2) ^ 2 + (1 / (2 * t)) * (F p.1 * F p.2) ^ 2) μ :=
      int_add_pt (hKres2.1.const_mul (t / 2)) (hFF2_int.const_mul (1 / (2 * t)))
    have hm := integral_mono hKresFF_int hrhs_int hpt
    rw [integral_add (hKres2.1.const_mul _) (hFF2_int.const_mul _),
      integral_const_mul, integral_const_mul, hFF2_eq] at hm
    have hK_prod : ∫ p, (K_res p.1 p.2) ^ 2 ∂μ = ∫ r in Ioo (0 : ℝ) 1, ∫ s in Ioo (0 : ℝ) 1, (K_res r s) ^ 2 := by
      dsimp only [μ]; exact integral_prod _ hKres2.1
    rw [hK_prod] at hm
    have hK_le : ∫ r in Ioo (0 : ℝ) 1, ∫ s in Ioo (0 : ℝ) 1, (K_res r s) ^ 2 ≤ η ^ 2 := hKres2.2
    have hmul_K : (t / 2) * (∫ r in Ioo (0 : ℝ) 1, ∫ s in Ioo (0 : ℝ) 1, (K_res r s) ^ 2) ≤ (t / 2) * η ^ 2 :=
      mul_le_mul_of_nonneg_left hK_le (by positivity)
    have hRHS : (t / 2) * η ^ 2 + (1 / (2 * t)) * N ^ 2 = η * N := by
      dsimp only [t]; field_simp [hη.ne', hNpos.ne']; ring
    exact le_trans hm (by linarith [hmul_K, hRHS])

end Tf078Helpers
