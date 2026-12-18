import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

open MeasureTheory Real

set_option maxHeartbeats 800000 in
theorem Conjectures.TriangleLogSaving.R07b : (∀ (j : ℕ) (a b : ℝ),
  2 ≤ j → a ≤ -1 → 1 ≤ b →
  (∫ s : ℝ, Real.exp (-2 * |s| - s / (j : ℝ))) =
    4 / (4 - 1 / ((j : ℝ) ^ 2)) ∧
  (86 / 100 : ℝ) ≤ ∫ s in a..b, Real.exp (-2 * |s| - s / (j : ℝ)) ∧
  (∀ (K wstar Θp Cerr : ℝ) (W : ℝ → ℝ),
    10 ≤ K → 0 ≤ Cerr → 0 ≤ wstar → 0 ≤ Θp →
    0 ≤ 2 * Θp ^ 2 * wstar / (Real.pi * (j : ℝ)) - Cerr * Real.sqrt K * (Real.log K) ^ 2 →
    IntervalIntegrable
      (fun s : ℝ => Real.exp (-2 * |s| - s / (j : ℝ)) * W s)
      MeasureTheory.volume (-1 / 2) (1 / 2) →
    (∀ s ∈ Set.Icc (-1 / 2 : ℝ) (1 / 2 : ℝ),
      2 * Θp ^ 2 * wstar / (Real.pi * (j : ℝ)) -
        Cerr * Real.sqrt K * (Real.log K) ^ 2 ≤ W s) →
    (1 / 2 : ℝ) *
      (2 * Θp ^ 2 * wstar / (Real.pi * (j : ℝ)) -
        Cerr * Real.sqrt K * (Real.log K) ^ 2)
      ≤ ∫ s in (-1 / 2 : ℝ)..(1 / 2 : ℝ),
          Real.exp (-2 * |s| - s / (j : ℝ)) * W s)) := by
  intro j a b hj ha hb
  have j2 : (2 : ℝ) ≤ j := by exact_mod_cast hj
  have jp : 0 < (j : ℝ) := by linarith
  let f := fun s : ℝ => exp (-2 * |s| - s / (j : ℝ))
  have fc : Continuous f := by unfold f; fun_prop
  have fp (s : ℝ) : 0 ≤ f s := (exp_pos _).le
  have symm (r : ℝ) (hr : 0 ≤ r) : 1 - exp (-(2 * r)) ≤ ∫ s in -r..r, f s := by
    have c : Continuous (fun s : ℝ => 2 * exp (-2 * s)) := by fun_prop
    have deriv (s : ℝ) : HasDerivAt (fun t : ℝ => -exp (-2 * t)) (2 * exp (-2 * s)) s := by
      convert (((hasDerivAt_id' s).const_mul (-2 : ℝ)).exp.neg) using 1
      ring
    have eq : (∫ s in (0 : ℝ)..r, 2 * exp (-2 * s)) = 1 - exp (-(2 * r)) := by
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ => deriv s)
        (c.intervalIntegrable _ _), mul_zero, exp_zero, neg_mul]
      ring
    have fn : Continuous (fun s : ℝ => f (-s)) := fc.comp continuous_neg
    have sum : (∫ s in (0 : ℝ)..r, f (-s) + f s) = ∫ s in -r..r, f s := by
      rw [intervalIntegral.integral_add (fn.intervalIntegrable _ _) (fc.intervalIntegrable _ _),
        intervalIntegral.integral_comp_neg, neg_zero,
        intervalIntegral.integral_add_adjacent_intervals (fc.intervalIntegrable _ _)
          (fc.intervalIntegrable _ _)]
    rw [← eq, ← sum]
    apply intervalIntegral.integral_mono_on hr (c.intervalIntegrable _ _)
      ((fn.add fc).intervalIntegrable _ _)
    intro s h
    dsimp only [Pi.add_apply, f]
    rw [abs_neg, abs_of_nonneg h.1, neg_div, sub_neg_eq_add, exp_add,
      sub_eq_add_neg, exp_add, ← mul_add, mul_comm 2]
    apply mul_le_mul_of_nonneg_left _ (exp_pos _).le
    linarith only [Real.add_one_le_exp (s / j), Real.add_one_le_exp (-(s / j))]
  refine ⟨?_, ?_, ?_⟩
  · have c1 : 0 < 2 - 1 / (j : ℝ) := by field_simp; linarith
    have c2 : -2 - 1 / (j : ℝ) < 0 := by field_simp; linarith
    have left : Set.EqOn f (fun x => exp ((2 - 1 / (j : ℝ)) * x)) (Set.Iic 0) := by
      intro x hx
      dsimp only [f]
      rw [abs_of_nonpos (Set.mem_Iic.mp hx)]
      congr 1
      ring
    have right : Set.EqOn f (fun x => exp ((-2 - 1 / (j : ℝ)) * x)) (Set.Ioi 0) := by
      intro x hx
      dsimp only [f]
      rw [abs_of_pos (Set.mem_Ioi.mp hx)]
      congr 1
      ring
    have i1 : IntegrableOn f (Set.Iic 0) :=
      (integrableOn_congr_fun left measurableSet_Iic).mpr (integrableOn_exp_mul_Iic c1 0)
    have i2 : IntegrableOn f (Set.Ioi 0) :=
      (integrableOn_congr_fun right measurableSet_Ioi).mpr (integrableOn_exp_mul_Ioi c2 0)
    have fi : Integrable f := by simpa only [Set.Iic_union_Ioi, integrableOn_univ] using i1.union i2
    change (∫ s, f s) = _
    rw [← integral_add_compl (measurableSet_Iic (a := (0 : ℝ))) fi, Set.compl_Iic,
      setIntegral_congr_fun measurableSet_Iic left, setIntegral_congr_fun measurableSet_Ioi right,
      integral_exp_mul_Iic c1, integral_exp_mul_Ioi c2, mul_zero, exp_zero, mul_zero, exp_zero]
    have c3 : 0 < 4 - 1 / (j : ℝ) ^ 2 := by field_simp; nlinarith
    rw [div_add_div _ _ c1.ne' c2.ne, div_eq_div_iff (mul_ne_zero c1.ne' c2.ne) c3.ne']
    ring
  · have e : exp (-(2 * 1)) ≤ 14 / 100 := by
      rw [mul_one, exp_neg, show (2 : ℝ) = 1 + 1 by norm_num, exp_add,
        inv_eq_one_div, div_le_iff₀ (by positivity)]
      nlinarith [Real.exp_one_gt_d9]
    refine le_trans (b := 1 - exp (-(2 * 1))) (by linarith) ((symm 1 zero_le_one).trans ?_)
    exact intervalIntegral.integral_mono_interval ha (by norm_num) hb
      (ae_of_all _ fp) (fc.intervalIntegrable _ _)
  · intro K wstar Θp Cerr W _ _ _ _ h0 hi hw
    let D := 2 * Θp ^ 2 * wstar / (Real.pi * (j : ℝ)) - Cerr * √K * (log K) ^ 2
    have e : exp (-(2 * (1 / 2))) ≤ 1 / 2 := by
      rw [show (2 : ℝ) * (1 / 2) = 1 by norm_num, exp_neg, inv_eq_one_div]
      exact one_div_le_one_div_of_le (by norm_num) Real.exp_one_gt_two.le
    have bnd : (1 / 2 : ℝ) ≤ ∫ s in (-1 / 2 : ℝ)..(1 / 2 : ℝ), f s := by
      rw [neg_div]
      exact le_trans (by linarith) (symm (1 / 2) (by norm_num))
    refine (mul_le_mul_of_nonneg_right bnd h0).trans ?_
    rw [← intervalIntegral.integral_mul_const]
    exact intervalIntegral.integral_mono_on (by norm_num)
      ((fc.mul (continuous_const (y := D))).intervalIntegrable _ _) hi
      (fun x hx => mul_le_mul_of_nonneg_left (hw x hx) (fp x))
