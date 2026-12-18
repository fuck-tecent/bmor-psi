import Conjectures.TriangleLogSaving.SI10V3.Model

/- Adapted for IR6 from SI10V3 by yxydw98, goldbach-proofs
9959581cb24288677a08c394bed8693e57f2c22e.
Allow the lower frequency X/2, double the upper curvature constant,
and remove the restriction T ≤ X. -/

open MeasureTheory Filter TriangleLogSavingSI10V3
namespace FullWindow

lemma scan_deriv_bounds {u T X : ℝ} {B : ℝ → ℝ}
    (hB : ∀ n : ℕ, ContDiff ℝ n B) (hXp : 0 < X) (_hTp : 0 < T)
    (hs : ∀ y ∈ Set.Icc u (u + T),
      5 / 7 ≤ 2 * Real.pi * deriv (fun t => Real.exp (-deriv B t)) y ∧
      2 * Real.pi * deriv (fun t => Real.exp (-deriv B t)) y ≤ 5 / 3)
    (hYu : X / 2 ≤ Real.exp (-deriv B u)) (hYuT : Real.exp (-deriv B (u + T)) ≤ 2 * X) :
    let J := Set.Icc u (u + T)
    let Y : ℝ → ℝ := fun y => Real.exp (-deriv B y)
    StrictMonoOn Y J ∧
    (∀ y ∈ J, X / 2 ≤ Y y ∧ Y y ≤ 2 * X) ∧
    (∀ y ∈ J, 5 / (28 * Real.pi * X) ≤ -iteratedDeriv 2 B y ∧
      -iteratedDeriv 2 B y ≤ 5 / (3 * Real.pi * X)) ∧
    (∀ y ∈ J, ∀ z ∈ J, y ≤ z →
      (5 / (28 * Real.pi * X)) * (z - y) ≤ deriv B y - deriv B z ∧
      deriv B y - deriv B z ≤ (5 / (3 * Real.pi * X)) * (z - y)) := by
  intro J Y
  have hdY : ∀ y : ℝ, HasDerivAt Y (-iteratedDeriv 2 B y * Y y) y := fun y => by
    have h1 : HasDerivAt (fun t => -deriv B t) (-iteratedDeriv 2 B y) y := by
      have h0 : HasDerivAt (iteratedDeriv 1 B) (iteratedDeriv 2 B y) y :=
        iteratedDeriv_succ_hasDerivAt (f := B) (n := 1) (hB 2) y
      have h0' : HasDerivAt (fun t => -iteratedDeriv 1 B t) (-iteratedDeriv 2 B y) y := h0.neg
      simpa only [iteratedDeriv_one] using h0'
    exact (h1.exp).congr_deriv (by dsimp only [Y]; ring)
  have hY_pos : ∀ y : ℝ, 0 < Y y := fun y => Real.exp_pos _
  have hY_deriv_pos : ∀ y ∈ interior J, 0 < deriv Y y := fun y hy => by
    have hyJ := interior_subset hy
    have hsy : 5 / 7 ≤ 2 * Real.pi * deriv Y y := (hs y hyJ).1
    have hpi : 0 < 2 * Real.pi := by positivity
    nlinarith [hsy, hpi]
  have hY_cont : ContinuousOn Y J :=
    (Real.continuous_exp.comp ((hB 2).continuous_deriv (by norm_num)).neg).continuousOn
  have hY_mono : StrictMonoOn Y J :=
    strictMonoOn_of_deriv_pos (convex_Icc u (u + T)) hY_cont hY_deriv_pos
  have hY_bd : ∀ y ∈ J, X / 2 ≤ Y y ∧ Y y ≤ 2 * X := fun y hy => by
    refine ⟨?_, ?_⟩
    · rcases eq_or_lt_of_le hy.1 with rfl | hlt
      · exact hYu
      · exact hYu.trans (hY_mono ⟨le_rfl, by linarith⟩ hy hlt).le
    · rcases eq_or_lt_of_le hy.2 with rfl | hlt
      · exact hYuT
      · exact (hY_mono hy ⟨by linarith, le_rfl⟩ hlt).le.trans hYuT
  have hB2_bd : ∀ y ∈ J, 5 / (28 * Real.pi * X) ≤ -iteratedDeriv 2 B y ∧
      -iteratedDeriv 2 B y ≤ 5 / (3 * Real.pi * X) := fun y hy => by
    have heq : deriv Y y = -iteratedDeriv 2 B y * Y y := (hdY y).deriv
    have hsy := hs y hy
    rw [heq] at hsy
    have hYp : 0 < Y y := hY_pos y
    have hY_lo : X / 2 ≤ Y y := (hY_bd y hy).1
    have hY_hi : Y y ≤ 2 * X := (hY_bd y hy).2
    have hpi0 : 0 < Real.pi := Real.pi_pos
    have h1 : 5 / 7 ≤ 2 * Real.pi * (-iteratedDeriv 2 B y * (2 * X)) := by
      have hn : 0 ≤ -iteratedDeriv 2 B y := by
        by_contra! hneg
        have : 2 * Real.pi * (-iteratedDeriv 2 B y * Y y) < 0 :=
          mul_neg_of_pos_of_neg (by positivity) (mul_neg_of_neg_of_pos hneg hYp)
        linarith [hsy.1]
      calc 5 / 7 ≤ 2 * Real.pi * (-iteratedDeriv 2 B y * Y y) := hsy.1
        _ ≤ 2 * Real.pi * (-iteratedDeriv 2 B y * (2 * X)) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hY_hi hn) (by positivity)
    have h2 : 2 * Real.pi * (-iteratedDeriv 2 B y * (X / 2)) ≤ 5 / 3 := by
      have hn : 0 ≤ -iteratedDeriv 2 B y := by
        by_contra! hneg
        have : 2 * Real.pi * (-iteratedDeriv 2 B y * Y y) < 0 :=
          mul_neg_of_pos_of_neg (by positivity) (mul_neg_of_neg_of_pos hneg hYp)
        linarith [hsy.1]
      calc 2 * Real.pi * (-iteratedDeriv 2 B y * (X / 2)) ≤ 2 * Real.pi * (-iteratedDeriv 2 B y * Y y) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hY_lo hn) (by positivity)
        _ ≤ 5 / 3 := hsy.2
    constructor
    · rw [div_le_iff₀ (by positivity)]
      linarith
    · rw [le_div_iff₀ (by positivity)]
      linarith
  have hB1_diff : ∀ y ∈ J, ∀ z ∈ J, y ≤ z →
      (5 / (28 * Real.pi * X)) * (z - y) ≤ deriv B y - deriv B z ∧
      deriv B y - deriv B z ≤ (5 / (3 * Real.pi * X)) * (z - y) := fun y hy z hz hyz => by
    have hint : IntervalIntegrable (fun t => -iteratedDeriv 2 B t) volume y z :=
      ((hB 2).continuous_iteratedDeriv' 2).neg.continuousOn.intervalIntegrable
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (f := fun t => -deriv B t) (f' := fun t => -iteratedDeriv 2 B t)
      (fun t _ => ((iteratedDeriv_succ_hasDerivAt (f := B) (n := 1) (hB 2) t).neg).congr_of_eventuallyEq
        (Eventually.of_forall fun s => by simp only [Pi.neg_apply, iteratedDeriv_one]))
      hint
    have heq : deriv B y - deriv B z = ∫ t in y..z, -iteratedDeriv 2 B t := by linarith [hftc]
    rw [heq]
    have hlo := intervalIntegral.integral_mono_on hyz (intervalIntegrable_const (μ := volume)) hint
      fun t ht => (hB2_bd t ⟨hy.1.trans ht.1, ht.2.trans hz.2⟩).1
    have hhi := intervalIntegral.integral_mono_on hyz hint (intervalIntegrable_const (μ := volume))
      fun t ht => (hB2_bd t ⟨hy.1.trans ht.1, ht.2.trans hz.2⟩).2
    rw [intervalIntegral.integral_const, smul_eq_mul, mul_comm (z - y)] at hlo hhi
    exact ⟨hlo, hhi⟩
  exact ⟨hY_mono, hY_bd, hB2_bd, hB1_diff⟩

end FullWindow
