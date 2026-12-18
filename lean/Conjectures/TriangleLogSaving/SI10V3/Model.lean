import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.Deriv.Inverse
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

open Finset Filter MeasureTheory
open scoped Topology

noncomputable section

namespace TriangleLogSavingSI10V3

/-! Section 0: Window w, phase B, and basic estimates -/

lemma w_iteratedDeriv_eq_zero_of_not_mem {w : ℝ → ℝ}
    (hw : ∀ n : ℕ, ContDiff ℝ n w)
    (hout : ∀ x : ℝ, x ∉ Set.Ioo (0 : ℝ) 1 → w x = 0) :
    ∀ (n : ℕ) (x : ℝ), x ∉ Set.Ioo (0 : ℝ) 1 → iteratedDeriv n w x = 0 := by
  intro n
  induction n with
  | zero =>
    intro x hx
    rw [iteratedDeriv_zero]
    exact hout x hx
  | succ n ih =>
    intro x hx
    rw [iteratedDeriv_succ]
    have hd : Differentiable ℝ (iteratedDeriv n w) :=
      (hw (n + 1)).differentiable_iteratedDeriv' n
    have hx_le_or_ge : x ≤ 0 ∨ 1 ≤ x := by
      by_contra! h
      exact hx ⟨h.1, h.2⟩
    rcases hx_le_or_ge with hx0 | hx1
    · have hIic : ∀ t ∈ Set.Iic (0 : ℝ), iteratedDeriv n w t = 0 := fun t ht =>
        ih t fun h => (not_lt_of_ge ht) h.1
      have hderiv_Iic : HasDerivWithinAt (iteratedDeriv n w) 0 (Set.Iic (0 : ℝ)) x := by
        have hconst : HasDerivWithinAt (fun _ : ℝ => (0 : ℝ)) 0 (Set.Iic (0 : ℝ)) x :=
          hasDerivWithinAt_const x _ 0
        exact hconst.congr (fun t ht => hIic t ht) (hIic x hx0)
      have hderiv_x := (hd x).hasDerivAt.hasDerivWithinAt (s := Set.Iic (0 : ℝ))
      simpa using congrArg (fun φ : ℝ →L[ℝ] ℝ => φ 1)
        ((uniqueDiffOn_Iic (0 : ℝ) x hx0).eq hderiv_x hderiv_Iic)
    · have hIci : ∀ t ∈ Set.Ici (1 : ℝ), iteratedDeriv n w t = 0 := fun t ht =>
        ih t fun h => (not_lt_of_ge ht) h.2
      have hderiv_Ici : HasDerivWithinAt (iteratedDeriv n w) 0 (Set.Ici (1 : ℝ)) x := by
        have hconst : HasDerivWithinAt (fun _ : ℝ => (0 : ℝ)) 0 (Set.Ici (1 : ℝ)) x :=
          hasDerivWithinAt_const x _ 0
        exact hconst.congr (fun t ht => hIci t ht) (hIci x hx1)
      have hderiv_x := (hd x).hasDerivAt.hasDerivWithinAt (s := Set.Ici (1 : ℝ))
      simpa using congrArg (fun φ : ℝ →L[ℝ] ℝ => φ 1)
        ((uniqueDiffOn_Ici (1 : ℝ) x hx1).eq hderiv_x hderiv_Ici)

lemma w_deriv_bound {w : ℝ → ℝ}
    (hw : ∀ n : ℕ, ContDiff ℝ n w)
    (hout : ∀ x : ℝ, x ∉ Set.Ioo (0 : ℝ) 1 → w x = 0) :
    ∀ n : ℕ, ∃ M : ℝ, 0 < M ∧ ∀ x : ℝ, |iteratedDeriv n w x| ≤ M := by
  intro n
  have hc : Continuous (iteratedDeriv n w) :=
    (hw n).continuous_iteratedDeriv' n
  obtain ⟨M₀, hM₀⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (hc.continuousOn (s := Set.Icc (0 : ℝ) 1))
  refine ⟨max M₀ 1, by positivity, fun x => ?_⟩
  by_cases hx : x ∈ Set.Icc (0 : ℝ) 1
  · exact (hM₀ x hx).trans (le_max_left _ _)
  · have hx_oo : x ∉ Set.Ioo (0 : ℝ) 1 := fun h => hx (Set.Ioo_subset_Icc_self h)
    rw [w_iteratedDeriv_eq_zero_of_not_mem hw hout n x hx_oo, abs_zero]
    exact le_max_of_le_right zero_le_one

lemma iteratedDeriv_succ_hasDerivAt {f : ℝ → ℝ} {n : ℕ}
    (hf : ContDiff ℝ (n + 1 : ℕ) f) (x : ℝ) :
    HasDerivAt (iteratedDeriv n f) (iteratedDeriv (n + 1) f x) x := by
  rw [iteratedDeriv_succ]
  exact (hf.differentiable_iteratedDeriv' n x).hasDerivAt

lemma w_taylor_zero_aux {w : ℝ → ℝ}
    (hw : ∀ n : ℕ, ContDiff ℝ n w)
    (hout : ∀ x : ℝ, x ∉ Set.Ioo (0 : ℝ) 1 → w x = 0) :
    ∀ (k j : ℕ), ∃ C : ℝ, 0 < C ∧ ∀ x ∈ Set.Icc (0 : ℝ) 1,
      |iteratedDeriv j w x| ≤ C * x ^ k := by
  intro k
  induction k with
  | zero =>
    intro j
    obtain ⟨M, hM, hbd⟩ := w_deriv_bound hw hout j
    refine ⟨M, hM, fun x _ => ?_⟩
    simpa only [pow_zero, mul_one] using hbd x
  | succ k ih =>
    intro j
    obtain ⟨C', hC', hbd'⟩ := ih (j + 1)
    refine ⟨C', hC', fun x hx => ?_⟩
    have hint : IntervalIntegrable (iteratedDeriv (j + 1) w) volume 0 x :=
      ((hw (j + 1)).continuous_iteratedDeriv' (j + 1)).continuousOn.intervalIntegrable
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun t _ => iteratedDeriv_succ_hasDerivAt (hw (j + 1)) t) hint
    have h0 : iteratedDeriv j w 0 = 0 :=
      w_iteratedDeriv_eq_zero_of_not_mem hw hout j 0 fun h => h.1.false
    rw [h0, sub_zero] at hftc
    rw [← hftc]
    have hnorm : |∫ t in (0 : ℝ)..x, iteratedDeriv (j + 1) w t| ≤
        ∫ t in (0 : ℝ)..x, |iteratedDeriv (j + 1) w t| := by
      have h := intervalIntegral.norm_integral_le_integral_norm (μ := volume)
        (f := iteratedDeriv (j + 1) w) hx.1
      simpa only [Real.norm_eq_abs] using h
    have hi_abs : IntervalIntegrable (fun t => |iteratedDeriv (j + 1) w t|) volume 0 x :=
      ((hw (j + 1)).continuous_iteratedDeriv' (j + 1)).abs.continuousOn.intervalIntegrable
    have hmono : ∫ t in (0 : ℝ)..x, |iteratedDeriv (j + 1) w t| ≤ ∫ _ in (0 : ℝ)..x, (C' * x ^ k) :=
      intervalIntegral.integral_mono_on hx.1 hi_abs (intervalIntegrable_const (μ := volume)) fun t ht => by
        have ht_in : t ∈ Set.Icc (0 : ℝ) 1 := ⟨ht.1, ht.2.trans hx.2⟩
        calc |iteratedDeriv (j + 1) w t| ≤ C' * t ^ k := hbd' t ht_in
          _ ≤ C' * x ^ k := mul_le_mul_of_nonneg_left
              (pow_le_pow_left₀ ht.1 ht.2 k) hC'.le
    calc |∫ t in (0 : ℝ)..x, iteratedDeriv (j + 1) w t|
        ≤ ∫ _ in (0 : ℝ)..x, (C' * x ^ k) := hnorm.trans hmono
      _ = x * (C' * x ^ k) := by rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul]
      _ = C' * x ^ (k + 1) := by ring

lemma w_taylor_one_aux {w : ℝ → ℝ}
    (hw : ∀ n : ℕ, ContDiff ℝ n w)
    (hout : ∀ x : ℝ, x ∉ Set.Ioo (0 : ℝ) 1 → w x = 0) :
    ∀ (k j : ℕ), ∃ C : ℝ, 0 < C ∧ ∀ x ∈ Set.Icc (0 : ℝ) 1,
      |iteratedDeriv j w x| ≤ C * (1 - x) ^ k := by
  intro k
  induction k with
  | zero =>
    intro j
    obtain ⟨M, hM, hbd⟩ := w_deriv_bound hw hout j
    refine ⟨M, hM, fun x _ => ?_⟩
    simpa only [pow_zero, mul_one] using hbd x
  | succ k ih =>
    intro j
    obtain ⟨C', hC', hbd'⟩ := ih (j + 1)
    refine ⟨C', hC', fun x hx => ?_⟩
    have hint : IntervalIntegrable (iteratedDeriv (j + 1) w) volume x 1 :=
      ((hw (j + 1)).continuous_iteratedDeriv' (j + 1)).continuousOn.intervalIntegrable
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun t _ => iteratedDeriv_succ_hasDerivAt (hw (j + 1)) t) hint
    have h1 : iteratedDeriv j w 1 = 0 :=
      w_iteratedDeriv_eq_zero_of_not_mem hw hout j 1 fun h => h.2.ne rfl
    rw [h1, zero_sub] at hftc
    have hneg : iteratedDeriv j w x = -(∫ t in x..1, iteratedDeriv (j + 1) w t) := by
      linarith [hftc]
    rw [hneg, abs_neg]
    have hnorm : |∫ t in x..1, iteratedDeriv (j + 1) w t| ≤
        ∫ t in x..1, |iteratedDeriv (j + 1) w t| := by
      have h := intervalIntegral.norm_integral_le_integral_norm (μ := volume)
        (f := iteratedDeriv (j + 1) w) hx.2
      simpa only [Real.norm_eq_abs] using h
    have hi_abs : IntervalIntegrable (fun t => |iteratedDeriv (j + 1) w t|) volume x 1 :=
      ((hw (j + 1)).continuous_iteratedDeriv' (j + 1)).abs.continuousOn.intervalIntegrable
    have hmono : ∫ t in x..1, |iteratedDeriv (j + 1) w t| ≤ ∫ _ in x..1, (C' * (1 - x) ^ k) :=
      intervalIntegral.integral_mono_on hx.2 hi_abs (intervalIntegrable_const (μ := volume)) fun t ht => by
        have ht_in : t ∈ Set.Icc (0 : ℝ) 1 := ⟨hx.1.trans ht.1, ht.2⟩
        calc |iteratedDeriv (j + 1) w t| ≤ C' * (1 - t) ^ k := hbd' t ht_in
          _ ≤ C' * (1 - x) ^ k := mul_le_mul_of_nonneg_left
              (pow_le_pow_left₀ (sub_nonneg.mpr ht.2) (by linarith [ht.1]) k) hC'.le
    calc |∫ t in x..1, iteratedDeriv (j + 1) w t|
        ≤ ∫ _ in x..1, (C' * (1 - x) ^ k) := hnorm.trans hmono
      _ = (1 - x) * (C' * (1 - x) ^ k) := by rw [intervalIntegral.integral_const, smul_eq_mul]
      _ = C' * (1 - x) ^ (k + 1) := by ring

lemma w_taylor_zero {w : ℝ → ℝ}
    (hw : ∀ n : ℕ, ContDiff ℝ n w)
    (hout : ∀ x : ℝ, x ∉ Set.Ioo (0 : ℝ) 1 → w x = 0)
    (m j : ℕ) (_hjm : j ≤ m) :
    ∃ C : ℝ, 0 < C ∧ ∀ x ∈ Set.Icc (0 : ℝ) 1, |iteratedDeriv j w x| ≤ C * x ^ (m - j) :=
  w_taylor_zero_aux hw hout (m - j) j

lemma w_taylor_one {w : ℝ → ℝ}
    (hw : ∀ n : ℕ, ContDiff ℝ n w)
    (hout : ∀ x : ℝ, x ∉ Set.Ioo (0 : ℝ) 1 → w x = 0)
    (m j : ℕ) (_hjm : j ≤ m) :
    ∃ C : ℝ, 0 < C ∧ ∀ x ∈ Set.Icc (0 : ℝ) 1, |iteratedDeriv j w x| ≤ C * (1 - x) ^ (m - j) :=
  w_taylor_one_aux hw hout (m - j) j

lemma w_integral_pos {w : ℝ → ℝ}
    (hw : ∀ n : ℕ, ContDiff ℝ n w)
    (hpos : ∀ x ∈ Set.Ioo (0 : ℝ) 1, 0 < w x)
    (hout : ∀ x : ℝ, x ∉ Set.Ioo (0 : ℝ) 1 → w x = 0) :
    0 < ∫ x : ℝ, w x ∧ Integrable w := by
  have hc : Continuous w := (hw 0).continuous
  have hsup : Function.support w ⊆ Set.Icc (0 : ℝ) 1 := by
    intro x hx
    by_contra h
    exact hx (hout x fun hoo => h (Set.Ioo_subset_Icc_self hoo))
  have hi : Integrable w :=
    hc.integrable_of_hasCompactSupport (HasCompactSupport.of_support_subset_isCompact isCompact_Icc hsup)
  refine ⟨?_, hi⟩
  have hset : ∫ x : ℝ, w x = ∫ x in Set.Ioc (0 : ℝ) 1, w x := by
    rw [← MeasureTheory.setIntegral_eq_integral_of_forall_compl_eq_zero]
    intro x hx
    exact hout x fun hoo => hx ⟨hoo.1, hoo.2.le⟩
  rw [hset, ← intervalIntegral.integral_of_le (zero_le_one : (0 : ℝ) ≤ 1)]
  have hi0_14 : IntervalIntegrable w volume 0 (1 / 4) := hc.continuousOn.intervalIntegrable
  have hi14_12 : IntervalIntegrable w volume (1 / 4) (1 / 2) := hc.continuousOn.intervalIntegrable
  have hi0_12 : IntervalIntegrable w volume 0 (1 / 2) := hc.continuousOn.intervalIntegrable
  have hi12_1 : IntervalIntegrable w volume (1 / 2) 1 := hc.continuousOn.intervalIntegrable
  have hw_nn (x : ℝ) : 0 ≤ w x := by
    by_cases hx : x ∈ Set.Ioo (0 : ℝ) 1
    · exact (hpos x hx).le
    · rw [hout x hx]
  have hp1 : 0 ≤ ∫ x in (0 : ℝ)..(1 / 4), w x :=
    intervalIntegral.integral_nonneg (by norm_num) fun x _ => hw_nn x
  have hp3 : 0 ≤ ∫ x in (1 / 2 : ℝ)..1, w x :=
    intervalIntegral.integral_nonneg (by norm_num) fun x _ => hw_nn x
  have hp2 : 0 < ∫ x in (1 / 4 : ℝ)..(1 / 2), w x := by
    obtain ⟨m, hm⟩ : ∃ m : ℝ, 0 < m ∧ ∀ x ∈ Set.Icc (1 / 4 : ℝ) (1 / 2), m ≤ w x := by
      obtain ⟨x₀, hx₀, hmin⟩ := isCompact_Icc.exists_isMinOn
        (Set.nonempty_Icc.mpr (by norm_num : (1 / 4 : ℝ) ≤ 1 / 2)) hc.continuousOn
      refine ⟨w x₀, hpos x₀ ⟨by linarith [hx₀.1], by linarith [hx₀.2]⟩, fun x hx => hmin hx⟩
    have hm_le : ∫ _ in (1 / 4 : ℝ)..(1 / 2), m ≤ ∫ x in (1 / 4 : ℝ)..(1 / 2), w x :=
      intervalIntegral.integral_mono_on (by norm_num) (intervalIntegrable_const (μ := volume)) hi14_12
        fun x hx => hm.2 x hx
    rw [intervalIntegral.integral_const, smul_eq_mul] at hm_le
    linarith [hm.1, hm_le]
  have h12 : ∫ x in (0 : ℝ)..(1 / 2), w x =
      (∫ x in (0 : ℝ)..(1 / 4), w x) + ∫ x in (1 / 4 : ℝ)..(1 / 2), w x :=
    (intervalIntegral.integral_add_adjacent_intervals hi0_14 hi14_12).symm
  have hfull : ∫ x in (0 : ℝ)..1, w x =
      (∫ x in (0 : ℝ)..(1 / 2), w x) + ∫ x in (1 / 2 : ℝ)..1, w x :=
    (intervalIntegral.integral_add_adjacent_intervals hi0_12 hi12_1).symm
  linarith [hfull, h12, hp1, hp2, hp3]

lemma scaled_w_integral {w : ℝ → ℝ} {u T : ℝ} (hT : 0 < T) :
    (∫ y : ℝ, w ((y - u) / T)) = T * ∫ x : ℝ, w x := by
  calc ∫ y : ℝ, w ((y - u) / T)
      = ∫ y : ℝ, w (y / T) :=
          MeasureTheory.integral_sub_right_eq_self (fun y => w (y / T)) u
    _ = T * ∫ x : ℝ, w x := by
          rw [MeasureTheory.Measure.integral_comp_div w T, smul_eq_mul, abs_of_pos hT]

lemma B_deriv_bounds {u T X : ℝ} {B : ℝ → ℝ}
    (hB : ∀ n : ℕ, ContDiff ℝ n B) (hXp : 0 < X) (_hTp : 0 < T)
    (hs : ∀ y ∈ Set.Icc u (u + T),
      5 / 7 ≤ 2 * Real.pi * deriv (fun t => Real.exp (-deriv B t)) y ∧
      2 * Real.pi * deriv (fun t => Real.exp (-deriv B t)) y ≤ 5 / 3)
    (hYu : X ≤ Real.exp (-deriv B u)) (hYuT : Real.exp (-deriv B (u + T)) ≤ 2 * X) :
    let J := Set.Icc u (u + T)
    let Y : ℝ → ℝ := fun y => Real.exp (-deriv B y)
    StrictMonoOn Y J ∧
    (∀ y ∈ J, X ≤ Y y ∧ Y y ≤ 2 * X) ∧
    (∀ y ∈ J, 5 / (28 * Real.pi * X) ≤ -iteratedDeriv 2 B y ∧
      -iteratedDeriv 2 B y ≤ 5 / (6 * Real.pi * X)) ∧
    (∀ y ∈ J, ∀ z ∈ J, y ≤ z →
      (5 / (28 * Real.pi * X)) * (z - y) ≤ deriv B y - deriv B z ∧
      deriv B y - deriv B z ≤ (5 / (6 * Real.pi * X)) * (z - y)) := by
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
  have hY_bd : ∀ y ∈ J, X ≤ Y y ∧ Y y ≤ 2 * X := fun y hy => by
    refine ⟨?_, ?_⟩
    · rcases eq_or_lt_of_le hy.1 with rfl | hlt
      · exact hYu
      · exact hYu.trans (hY_mono ⟨le_rfl, by linarith⟩ hy hlt).le
    · rcases eq_or_lt_of_le hy.2 with rfl | hlt
      · exact hYuT
      · exact (hY_mono hy ⟨by linarith, le_rfl⟩ hlt).le.trans hYuT
  have hB2_bd : ∀ y ∈ J, 5 / (28 * Real.pi * X) ≤ -iteratedDeriv 2 B y ∧
      -iteratedDeriv 2 B y ≤ 5 / (6 * Real.pi * X) := fun y hy => by
    have heq : deriv Y y = -iteratedDeriv 2 B y * Y y := (hdY y).deriv
    have hsy := hs y hy
    rw [heq] at hsy
    have hYp : 0 < Y y := hY_pos y
    have hY_lo : X ≤ Y y := (hY_bd y hy).1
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
    have h2 : 2 * Real.pi * (-iteratedDeriv 2 B y * X) ≤ 5 / 3 := by
      have hn : 0 ≤ -iteratedDeriv 2 B y := by
        by_contra! hneg
        have : 2 * Real.pi * (-iteratedDeriv 2 B y * Y y) < 0 :=
          mul_neg_of_pos_of_neg (by positivity) (mul_neg_of_neg_of_pos hneg hYp)
        linarith [hsy.1]
      calc 2 * Real.pi * (-iteratedDeriv 2 B y * X) ≤ 2 * Real.pi * (-iteratedDeriv 2 B y * Y y) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hY_lo hn) (by positivity)
        _ ≤ 5 / 3 := hsy.2
    constructor
    · rw [div_le_iff₀ (by positivity)]
      linarith
    · rw [le_div_iff₀ (by positivity)]
      linarith
  have hB1_diff : ∀ y ∈ J, ∀ z ∈ J, y ≤ z →
      (5 / (28 * Real.pi * X)) * (z - y) ≤ deriv B y - deriv B z ∧
      deriv B y - deriv B z ≤ (5 / (6 * Real.pi * X)) * (z - y) := fun y hy z hz hyz => by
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

/-! Section 1: Model stationary phase integral -/

private lemma gaussian_complex_approx {α : ℝ} (hα : 0 < α) :
    ‖(∫ t : ℝ, Complex.exp (-((α : ℂ) + Complex.I / 2) * (t : ℂ) ^ 2)) -
      (Real.sqrt (2 * Real.pi) : ℂ) * Complex.exp (-Complex.I * (Real.pi / 4 : ℂ))‖ ≤
      4 * Real.pi * α := by
  let b : ℂ := (α : ℂ) + Complex.I / 2
  have hbre : 0 < b.re := by simp [b, hα]
  have hb_ne : b ≠ 0 := fun h => by rw [h, Complex.zero_re] at hbre; exact hbre.false
  have hgauss := integral_gaussian_complex hbre
  let z : ℂ := ((Real.pi : ℂ) / b) ^ (1 / 2 : ℂ)
  let z₀ : ℂ := (Real.sqrt (2 * Real.pi) : ℂ) * Complex.exp (-Complex.I * (Real.pi / 4 : ℂ))
  have hpi_ne : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  have hw_ne : (Real.pi : ℂ) / b ≠ 0 := div_ne_zero hpi_ne hb_ne
  have hz_sq : z ^ 2 = (Real.pi : ℂ) / b := by
    dsimp only [z]
    rw [Complex.cpow_def_of_ne_zero hw_ne, ← Complex.exp_nat_mul]
    push_cast
    rw [show (2 : ℂ) * (Complex.log ((Real.pi : ℂ) / b) * (1 / 2)) =
        Complex.log ((Real.pi : ℂ) / b) by ring,
      Complex.exp_log hw_ne]
  have hz₀_sq : z₀ ^ 2 = (Real.pi : ℂ) / (Complex.I / 2) := by
    dsimp only [z₀]
    rw [mul_pow, ← Complex.ofReal_pow, Real.sq_sqrt (by positivity), ← Complex.exp_nat_mul]
    have hexp : Complex.exp ((2 : ℕ) * (-Complex.I * (Real.pi / 4 : ℂ))) = -Complex.I := by
      have harg : (2 : ℕ) * (-Complex.I * (Real.pi / 4 : ℂ)) = ((-(Real.pi / 2) : ℝ) : ℂ) * Complex.I := by
        push_cast; ring
      rw [harg, Complex.exp_mul_I]
      simp [Complex.cos_neg, Complex.sin_neg]
    rw [hexp]
    push_cast
    field_simp [Complex.I_ne_zero]
    rw [Complex.I_sq]; ring
  have hz_re : 0 ≤ z.re := by
    dsimp only [z]
    rw [Complex.cpow_def_of_ne_zero hw_ne, Complex.exp_re]
    have him : (Complex.log ((Real.pi : ℂ) / b) * (1 / 2 : ℂ)).im = ((Real.pi : ℂ) / b).arg / 2 := by
      simp [Complex.log_im]; ring
    rw [him]
    refine mul_nonneg (Real.exp_pos _).le (Real.cos_nonneg_of_mem_Icc ⟨?_, ?_⟩)
    · linarith [Complex.neg_pi_lt_arg ((Real.pi : ℂ) / b)]
    · linarith [Complex.arg_le_pi ((Real.pi : ℂ) / b)]
  have hz₀_re : 1 < z₀.re := by
    dsimp only [z₀]
    have hexp : Complex.exp (-Complex.I * (Real.pi / 4 : ℂ)) =
        Complex.cos ((Real.pi / 4 : ℝ) : ℂ) - Complex.sin ((Real.pi / 4 : ℝ) : ℂ) * Complex.I := by
      rw [show -Complex.I * (Real.pi / 4 : ℂ) = ((-(Real.pi / 4) : ℝ) : ℂ) * Complex.I by push_cast; ring,
        Complex.exp_mul_I]
      push_cast; simp [Complex.cos_neg, Complex.sin_neg]; ring
    rw [hexp]
    have hre : ((Real.sqrt (2 * Real.pi) : ℂ) *
        (Complex.cos ((Real.pi / 4 : ℝ) : ℂ) - Complex.sin ((Real.pi / 4 : ℝ) : ℂ) * Complex.I)).re =
        Real.sqrt (2 * Real.pi) * Real.cos (Real.pi / 4) := by
      rw [← Complex.ofReal_cos, ← Complex.ofReal_sin]
      simp [Complex.mul_re]
    rw [hre, Real.cos_pi_div_four]
    have hsq : Real.sqrt (2 * Real.pi) * (Real.sqrt 2 / 2) = Real.sqrt Real.pi := by
      rw [Real.sqrt_mul zero_le_two]
      calc Real.sqrt 2 * Real.sqrt Real.pi * (Real.sqrt 2 / 2)
          = (Real.sqrt 2 * Real.sqrt 2 / 2) * Real.sqrt Real.pi := by ring
        _ = (2 / 2) * Real.sqrt Real.pi := by rw [Real.mul_self_sqrt zero_le_two]
        _ = Real.sqrt Real.pi := by ring
    rw [hsq]
    exact Real.lt_sqrt_of_sq_lt (by linarith [Real.pi_gt_three])
  have hsum_norm : 1 ≤ ‖z + z₀‖ := by
    have h1 : 1 ≤ (z + z₀).re := by rw [Complex.add_re]; linarith [hz_re, hz₀_re]
    exact h1.trans (Complex.re_le_norm _)
  have hdiff_sq : ‖z ^ 2 - z₀ ^ 2‖ ≤ 4 * Real.pi * α := by
    rw [hz_sq, hz₀_sq]
    have heq : (Real.pi : ℂ) / b - (Real.pi : ℂ) / (Complex.I / 2) =
        -((Real.pi : ℂ) * (α : ℂ)) / (b * (Complex.I / 2)) := by
      have hb_eq : b = (α : ℂ) + Complex.I / 2 := rfl
      field_simp [hb_ne, Complex.I_ne_zero]
      rw [hb_eq]; ring
    rw [heq, norm_div, norm_neg, norm_mul, Complex.norm_real, Complex.norm_real,
      Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos Real.pi_pos, abs_of_pos hα, norm_mul]
    have hb_norm : 1 / 2 ≤ ‖b‖ := by
      have him : |b.im| = 1 / 2 := by simp [b]
      rw [← him]
      exact Complex.abs_im_le_norm b
    have hI2_norm : ‖Complex.I / 2‖ = 1 / 2 := by rw [norm_div, Complex.norm_I]; norm_num
    rw [hI2_norm]
    have hden : 1 / 4 ≤ ‖b‖ * (1 / 2) := by linarith [hb_norm]
    calc Real.pi * α / (‖b‖ * (1 / 2)) ≤ Real.pi * α / (1 / 4) :=
          div_le_div_of_nonneg_left (by positivity) (by positivity) hden
      _ = 4 * Real.pi * α := by ring
  have hmul : ‖z - z₀‖ * ‖z + z₀‖ = ‖z ^ 2 - z₀ ^ 2‖ := by
    rw [← norm_mul, show (z - z₀) * (z + z₀) = z ^ 2 - z₀ ^ 2 by ring]
  rw [hgauss]
  change ‖z - z₀‖ ≤ 4 * Real.pi * α
  calc ‖z - z₀‖ ≤ ‖z - z₀‖ * ‖z + z₀‖ :=
        le_mul_of_one_le_right (norm_nonneg _) hsum_norm
    _ = ‖z ^ 2 - z₀ ^ 2‖ := hmul
    _ ≤ 4 * Real.pi * α := hdiff_sq

private lemma integral_t_mul_gaussian_eq_zero {α : ℝ} :
    ∫ t : ℝ, (t : ℂ) * Complex.exp (-((α : ℂ) + Complex.I / 2) * (t : ℂ) ^ 2) = 0 := by
  let f : ℝ → ℂ := fun t => (t : ℂ) * Complex.exp (-((α : ℂ) + Complex.I / 2) * (t : ℂ) ^ 2)
  have hneg : ∫ t : ℝ, f (-t) = ∫ t : ℝ, f t := MeasureTheory.integral_neg_eq_self f volume
  have hodd : ∀ t : ℝ, f (-t) = -f t := fun t => by
    dsimp only [f]; push_cast; simp
  have heq : -∫ t : ℝ, f t = ∫ t : ℝ, f t := by
    calc -∫ t : ℝ, f t = ∫ t : ℝ, -f t := (MeasureTheory.integral_neg f).symm
      _ = ∫ t : ℝ, f (-t) := MeasureTheory.integral_congr_ae (Eventually.of_forall fun t => (hodd t).symm)
      _ = ∫ t : ℝ, f t := hneg
  have h2 : (2 : ℂ) * ∫ t : ℝ, f t = 0 := by linear_combination -heq
  exact (mul_eq_zero.mp h2).resolve_left two_ne_zero

private lemma exp_neg_sq_bounds (u : ℝ) :
    |u| * Real.exp (-u ^ 2) ≤ 1 ∧ u ^ 2 * Real.exp (-u ^ 2) ≤ 1 ∧ |u| ^ 3 * Real.exp (-u ^ 2) ≤ 4 := by
  have h1 : ∀ y : ℝ, 0 ≤ y → y * Real.exp (-y) ≤ 1 := fun y hy => by
    have hle := Real.add_one_le_exp y
    have hep : 0 < Real.exp y := Real.exp_pos y
    rw [Real.exp_neg, mul_inv_le_iff₀ hep]
    linarith
  have hsq : u ^ 2 * Real.exp (-u ^ 2) ≤ 1 := h1 (u ^ 2) (sq_nonneg u)
  have habs : |u| * Real.exp (-u ^ 2) ≤ 1 := by
    by_cases hu : |u| ≤ 1
    · calc |u| * Real.exp (-u ^ 2) ≤ 1 * 1 :=
            mul_le_mul hu (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (sq_nonneg u)))
              (Real.exp_pos _).le zero_le_one
        _ = 1 := one_mul 1
    · push Not at hu
      have hu2 : |u| ≤ u ^ 2 := by rw [← sq_abs u]; nlinarith [hu]
      calc |u| * Real.exp (-u ^ 2) ≤ u ^ 2 * Real.exp (-u ^ 2) :=
            mul_le_mul_of_nonneg_right hu2 (Real.exp_pos _).le
        _ ≤ 1 := hsq
  have hcub : |u| ^ 3 * Real.exp (-u ^ 2) ≤ 4 := by
    have hhalf1 : |u| * Real.exp (-(u ^ 2 / 2)) ≤ 2 := by
      have hsub : (|u| / Real.sqrt 2) * Real.exp (-(|u| / Real.sqrt 2) ^ 2) ≤ 1 := by
        have h1' := h1 ((|u| / Real.sqrt 2) ^ 2) (sq_nonneg _)
        by_cases hh : |u| / Real.sqrt 2 ≤ 1
        · calc (|u| / Real.sqrt 2) * Real.exp (-(|u| / Real.sqrt 2) ^ 2) ≤ 1 * 1 :=
              mul_le_mul hh (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (sq_nonneg _)))
                (Real.exp_pos _).le zero_le_one
            _ = 1 := one_mul 1
        · push Not at hh
          have hh2 : |u| / Real.sqrt 2 ≤ (|u| / Real.sqrt 2) ^ 2 := by nlinarith [hh]
          exact (mul_le_mul_of_nonneg_right hh2 (Real.exp_pos _).le).trans h1'
      have heq_sq : (|u| / Real.sqrt 2) ^ 2 = u ^ 2 / 2 := by
        rw [div_pow, sq_abs, Real.sq_sqrt zero_le_two]
      rw [heq_sq] at hsub
      have hr2 : Real.sqrt 2 ≤ 2 := Real.sqrt_le_iff.mpr ⟨zero_le_two, by norm_num⟩
      calc |u| * Real.exp (-(u ^ 2 / 2))
          = Real.sqrt 2 * ((|u| / Real.sqrt 2) * Real.exp (-(u ^ 2 / 2))) := by
              field_simp [Real.sqrt_ne_zero'.mpr zero_lt_two]
        _ ≤ 2 * 1 := mul_le_mul hr2 hsub (by positivity) zero_le_two
        _ = 2 := mul_one 2
    have hhalf2 : u ^ 2 * Real.exp (-(u ^ 2 / 2)) ≤ 2 := by
      have h1' := h1 (u ^ 2 / 2) (by positivity)
      calc u ^ 2 * Real.exp (-(u ^ 2 / 2)) = 2 * ((u ^ 2 / 2) * Real.exp (-(u ^ 2 / 2))) := by ring
        _ ≤ 2 * 1 := mul_le_mul_of_nonneg_left h1' zero_le_two
        _ = 2 := mul_one 2
    have heq : |u| ^ 3 * Real.exp (-u ^ 2) =
        (|u| * Real.exp (-(u ^ 2 / 2))) * (u ^ 2 * Real.exp (-(u ^ 2 / 2))) := by
      rw [show |u| ^ 3 = |u| * u ^ 2 by rw [← sq_abs u]; ring,
        show (-u ^ 2 : ℝ) = -(u ^ 2 / 2) + -(u ^ 2 / 2) by ring, Real.exp_add]
      ring
    rw [heq]
    exact (mul_le_mul hhalf1 hhalf2 (by positivity) zero_le_two).trans (by norm_num)
  exact ⟨habs, hsq, hcub⟩

private lemma quad_phase_taylor0 {F : ℝ → ℝ} (hF : ContDiff ℝ 2 F)
    (hF0 : F 0 = 0) (hF'0 : deriv F 0 = 0) {M₂ : ℝ} (hF2 : ∀ t : ℝ, |iteratedDeriv 2 F t| ≤ M₂) :
    ∀ t : ℝ, |deriv F t| ≤ M₂ * |t| ∧ |F t| ≤ M₂ * t ^ 2 / 2 := by
  have h1 : ∀ t : ℝ, |deriv F t| ≤ M₂ * |t| := fun t => by
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (f := iteratedDeriv 1 F) (f' := iteratedDeriv 2 F)
      (fun x _ => iteratedDeriv_succ_hasDerivAt (hF.of_le (by norm_cast)) x)
      ((hF.continuous_iteratedDeriv' 2).continuousOn.intervalIntegrable) (a := 0) (b := t)
    simp only [iteratedDeriv_one, hF'0, sub_zero] at hftc
    rw [← hftc]
    rcases le_or_gt 0 t with ht | ht
    · have hn := intervalIntegral.norm_integral_le_integral_norm (μ := volume) (f := iteratedDeriv 2 F) ht
      simp only [Real.norm_eq_abs] at hn
      have hm := intervalIntegral.integral_mono_on ht
        ((hF.continuous_iteratedDeriv' 2).abs.continuousOn.intervalIntegrable)
        (intervalIntegrable_const (μ := volume) (c := M₂)) fun x _ => hF2 x
      rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul] at hm
      rw [abs_of_nonneg ht]
      exact (hn.trans hm).trans_eq (mul_comm _ _)
    · rw [intervalIntegral.integral_symm, abs_neg]
      have hn := intervalIntegral.norm_integral_le_integral_norm (μ := volume) (f := iteratedDeriv 2 F) ht.le
      simp only [Real.norm_eq_abs] at hn
      have hm := intervalIntegral.integral_mono_on ht.le
        ((hF.continuous_iteratedDeriv' 2).abs.continuousOn.intervalIntegrable)
        (intervalIntegrable_const (μ := volume) (c := M₂)) fun x _ => hF2 x
      rw [intervalIntegral.integral_const, zero_sub, smul_eq_mul] at hm
      rw [abs_of_neg ht]
      exact (hn.trans hm).trans_eq (mul_comm _ _)
  have h0 : ∀ t : ℝ, |F t| ≤ M₂ * t ^ 2 / 2 := fun t => by
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (f := F) (f' := deriv F)
      (fun x _ => (hF.differentiable (by norm_cast)).differentiableAt.hasDerivAt)
      (((hF.continuous_deriv (by norm_cast))).continuousOn.intervalIntegrable) (a := 0) (b := t)
    rw [hF0, sub_zero] at hftc
    rw [← hftc]
    rcases le_or_gt 0 t with ht | ht
    · have hn := intervalIntegral.norm_integral_le_integral_norm (μ := volume) (f := deriv F) ht
      simp only [Real.norm_eq_abs] at hn
      have hc_lin : ContinuousOn (fun x => M₂ * x) (Set.uIcc 0 t) :=
        (continuous_const.mul continuous_id).continuousOn
      have hm := intervalIntegral.integral_mono_on (μ := volume) ht
        (((hF.continuous_deriv (by norm_cast))).abs.continuousOn.intervalIntegrable)
        hc_lin.intervalIntegrable fun x hx => by
          simpa only [abs_of_nonneg hx.1] using h1 x
      have hint : ∫ x in (0 : ℝ)..t, M₂ * x = M₂ * t ^ 2 / 2 := by
        have hd : ∀ x ∈ Set.uIcc 0 t, HasDerivAt (fun y => M₂ * y ^ 2 / 2) (M₂ * x) x := fun x _ =>
          ((hasDerivAt_pow 2 x).const_mul M₂).div_const 2 |>.congr_deriv (by ring)
        rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd hc_lin.intervalIntegrable]
        ring
      rw [hint] at hm
      exact hn.trans hm
    · rw [intervalIntegral.integral_symm, abs_neg]
      have hn := intervalIntegral.norm_integral_le_integral_norm (μ := volume) (f := deriv F) ht.le
      simp only [Real.norm_eq_abs] at hn
      have hc_lin : ContinuousOn (fun x => M₂ * (-x)) (Set.uIcc t 0) :=
        (continuous_const.mul continuous_id.neg).continuousOn
      have hm := intervalIntegral.integral_mono_on (μ := volume) ht.le
        (((hF.continuous_deriv (by norm_cast))).abs.continuousOn.intervalIntegrable)
        hc_lin.intervalIntegrable fun x hx => by
          simpa only [abs_of_nonpos hx.2] using h1 x
      have hint : ∫ x in t..0, M₂ * (-x) = M₂ * t ^ 2 / 2 := by
        have hd : ∀ x ∈ Set.uIcc t 0, HasDerivAt (fun y => -M₂ * y ^ 2 / 2) (M₂ * (-x)) x := fun x _ => by
          have h0' := ((hasDerivAt_pow 2 x).const_mul (-M₂)).div_const 2
          refine h0'.congr_deriv ?_; ring
        rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd hc_lin.intervalIntegrable]
        ring
      rw [hint] at hm
      exact hn.trans hm
  exact fun t => ⟨h1 t, h0 t⟩

private lemma quadratic_phase_ibp {F : ℝ → ℝ} (hF : ContDiff ℝ 2 F)
    (hF0 : F 0 = 0) (hF'0 : deriv F 0 = 0) {M₂ : ℝ} (hM₂0 : 0 ≤ M₂)
    (hF2 : ∀ t : ℝ, |iteratedDeriv 2 F t| ≤ M₂) {R : ℝ} (hR : 1 ≤ R) :
    ‖∫ t in (1 : ℝ)..R, (F t : ℂ) * Complex.exp (-Complex.I * ((t ^ 2 / 2 : ℝ) : ℂ))‖ ≤
      |F R| / R + |deriv F R| / R ^ 2 + |F R| / R ^ 3 + 15 * M₂ / 2 := by
  let φ : ℝ → ℂ := fun t => Complex.exp (-Complex.I * ((t ^ 2 / 2 : ℝ) : ℂ))
  have hφ_norm (t : ℝ) : ‖φ t‖ = 1 := by
    dsimp only [φ]
    rw [show -Complex.I * ((t ^ 2 / 2 : ℝ) : ℂ) = ((-(t ^ 2 / 2) : ℝ) : ℂ) * Complex.I by push_cast; ring]
    exact Complex.norm_exp_ofReal_mul_I _
  have hφ_deriv (t : ℝ) : HasDerivAt (fun x => Complex.I * φ x) ((t : ℂ) * φ t) t := by
    have h1 : HasDerivAt (fun x => -Complex.I * ((x ^ 2 / 2 : ℝ) : ℂ)) (-Complex.I * (t : ℂ)) t := by
      have h0 : HasDerivAt (fun x : ℝ => x ^ 2 / 2) t t := by
        simpa using ((hasDerivAt_pow 2 t).div_const 2)
      exact (h0.ofReal_comp.const_mul (-Complex.I)).congr_deriv (by ring)
    have h2 := (h1.cexp.const_mul Complex.I)
    refine h2.congr_deriv ?_
    change Complex.I * (φ t * (-Complex.I * (t : ℂ))) = (t : ℂ) * φ t
    calc Complex.I * (φ t * (-Complex.I * (t : ℂ)))
        = -(Complex.I ^ 2) * (t : ℂ) * φ t := by ring
      _ = (t : ℂ) * φ t := by rw [Complex.I_sq]; ring
  have hF1_bd : ∀ t : ℝ, |deriv F t| ≤ M₂ * |t| := fun t =>
    (quad_phase_taylor0 hF hF0 hF'0 hF2 t).1
  have hF0_bd : ∀ t : ℝ, |F t| ≤ M₂ * t ^ 2 / 2 := fun t =>
    (quad_phase_taylor0 hF hF0 hF'0 hF2 t).2
  have ht_pos : ∀ t ∈ Set.uIcc (1 : ℝ) R, 0 < t := fun t ht => by
    rw [Set.uIcc_of_le hR] at ht; linarith [ht.1]
  have ht_ne : ∀ t ∈ Set.uIcc (1 : ℝ) R, t ≠ 0 := fun t ht => (ht_pos t ht).ne'
  let u₁ (t : ℝ) : ℂ := ((F t / t : ℝ) : ℂ)
  let u₁' (t : ℝ) : ℂ := (((t * deriv F t - F t) / t ^ 2 : ℝ) : ℂ)
  have hu₁ : ∀ t ∈ Set.uIcc (1 : ℝ) R, HasDerivAt u₁ (u₁' t) t := fun t ht => by
    have hne := ht_ne t ht
    have hdF : HasDerivAt F (deriv F t) t :=
      (hF.differentiable (by norm_cast)).differentiableAt.hasDerivAt
    have hd := (hdF.div (hasDerivAt_id t) hne).ofReal_comp
    refine hd.congr_deriv ?_
    dsimp only [u₁']; push_cast; simp only [id_eq]; field_simp [hne]
  have hu₁'c : ContinuousOn u₁' (Set.uIcc (1 : ℝ) R) := by
    rw [Set.uIcc_of_le hR]
    refine Complex.continuous_ofReal.comp_continuousOn ?_
    exact (((continuousOn_id.mul (hF.continuous_deriv (by norm_cast)).continuousOn).sub
      hF.continuous.continuousOn).div (continuousOn_id.pow 2) fun t ht =>
      pow_ne_zero 2 (by linarith [ht.1]))
  have hφ_c : ContinuousOn (fun t : ℝ => (t : ℂ) * φ t) (Set.uIcc (1 : ℝ) R) := by
    refine (Complex.continuous_ofReal.mul ?_).continuousOn
    exact Complex.continuous_exp.comp (continuous_const.mul
      (Complex.continuous_ofReal.comp ((continuous_pow 2).div_const 2)))
  have hibp1 := intervalIntegral.integral_mul_deriv_eq_deriv_mul hu₁ (fun t _ => hφ_deriv t)
    hu₁'c.intervalIntegrable hφ_c.intervalIntegrable
  have hcongr1 : (∫ t in (1 : ℝ)..R, (F t : ℂ) * φ t) =
      ∫ t in (1 : ℝ)..R, u₁ t * ((t : ℂ) * φ t) := by
    refine intervalIntegral.integral_congr fun t ht => ?_
    have hne : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ht_ne t ht)
    dsimp only [u₁]; push_cast; field_simp [hne]
  rw [hcongr1, hibp1]
  let u₂ (t : ℝ) : ℂ := Complex.I * (((t * deriv F t - F t) / t ^ 3 : ℝ) : ℂ)
  let u₂' (t : ℝ) : ℂ := Complex.I *
    (((iteratedDeriv 2 F t / t ^ 2 - 3 * deriv F t / t ^ 3 + 3 * F t / t ^ 4 : ℝ) : ℂ))
  have hu₂ : ∀ t ∈ Set.uIcc (1 : ℝ) R, HasDerivAt u₂ (u₂' t) t := fun t ht => by
    have hne := ht_ne t ht
    have hdF : HasDerivAt F (deriv F t) t :=
      (hF.differentiable (by norm_cast)).differentiableAt.hasDerivAt
    have hdF' : HasDerivAt (deriv F) (iteratedDeriv 2 F t) t := by
      have h0 := iteratedDeriv_succ_hasDerivAt (hF.of_le (by norm_cast)) (n := 1) t
      exact h0.congr_of_eventuallyEq (Eventually.of_forall fun s => by simp only [iteratedDeriv_one])
    have hnum : HasDerivAt (fun x => x * deriv F x - F x) (t * iteratedDeriv 2 F t) t := by
      have h0 := ((hasDerivAt_id t).mul hdF').sub hdF
      refine h0.congr_deriv ?_; simp only [id_eq]; ring
    have hden : HasDerivAt (fun x : ℝ => x ^ 3) (3 * t ^ 2) t := by
      simpa using hasDerivAt_pow 3 t
    have hq := ((hnum.div hden (pow_ne_zero 3 hne)).ofReal_comp.const_mul Complex.I)
    refine hq.congr_deriv ?_
    dsimp only [u₂']; push_cast; field_simp [hne]; ring
  have hu₂'c : ContinuousOn u₂' (Set.uIcc (1 : ℝ) R) := by
    rw [Set.uIcc_of_le hR]
    refine continuousOn_const.mul (Complex.continuous_ofReal.comp_continuousOn ?_)
    have hcF2 : ContinuousOn (iteratedDeriv 2 F) (Set.Icc 1 R) := (hF.continuous_iteratedDeriv' 2).continuousOn
    have hcF1 : ContinuousOn (deriv F) (Set.Icc 1 R) := (hF.continuous_deriv (by norm_cast)).continuousOn
    have hcF0 : ContinuousOn F (Set.Icc 1 R) := hF.continuous.continuousOn
    have hne' : ∀ t ∈ Set.Icc (1 : ℝ) R, t ≠ 0 := fun t ht => by linarith [ht.1]
    exact ((hcF2.div (continuousOn_id.pow 2) fun t ht => pow_ne_zero 2 (hne' t ht)).sub
      ((continuousOn_const.mul hcF1).div (continuousOn_id.pow 3) fun t ht => pow_ne_zero 3 (hne' t ht))).add
      ((continuousOn_const.mul hcF0).div (continuousOn_id.pow 4) fun t ht => pow_ne_zero 4 (hne' t ht))
  have hibp2 := intervalIntegral.integral_mul_deriv_eq_deriv_mul hu₂ (fun t _ => hφ_deriv t)
    hu₂'c.intervalIntegrable hφ_c.intervalIntegrable
  have hcongr2 : (∫ t in (1 : ℝ)..R, u₁' t * (Complex.I * φ t)) =
      ∫ t in (1 : ℝ)..R, u₂ t * ((t : ℂ) * φ t) := by
    refine intervalIntegral.integral_congr fun t ht => ?_
    have hne : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ht_ne t ht)
    dsimp only [u₁', u₂]; push_cast; field_simp [hne]
  rw [hcongr2, hibp2]
  have hbd_u1_R : ‖u₁ R * (Complex.I * φ R)‖ ≤ |F R| / R := by
    simp only [norm_mul, Complex.norm_I, hφ_norm, mul_one]
    dsimp only [u₁]; rw [Complex.norm_real, Real.norm_eq_abs, abs_div, abs_of_pos (show 0 < R by linarith)]
  have hbd_u1_1 : ‖u₁ 1 * (Complex.I * φ 1)‖ ≤ M₂ / 2 := by
    simp only [norm_mul, Complex.norm_I, hφ_norm, mul_one]
    dsimp only [u₁]; rw [Complex.norm_real, Real.norm_eq_abs, div_one]
    simpa only [one_pow, mul_one] using hF0_bd 1
  have hbd_u2_R : ‖u₂ R * (Complex.I * φ R)‖ ≤ |deriv F R| / R ^ 2 + |F R| / R ^ 3 := by
    simp only [norm_mul, Complex.norm_I, hφ_norm, mul_one]
    dsimp only [u₂]; rw [norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs]
    have hR0 : 0 < R := by linarith
    have heq : |(R * deriv F R - F R) / R ^ 3| = |deriv F R / R ^ 2 - F R / R ^ 3| := by
      congr 1; field_simp [hR0.ne']
    rw [heq]
    calc |deriv F R / R ^ 2 - F R / R ^ 3|
        ≤ |deriv F R / R ^ 2| + |F R / R ^ 3| := abs_sub _ _
      _ = |deriv F R| / R ^ 2 + |F R| / R ^ 3 := by
          rw [abs_div, abs_div, abs_of_pos (sq_pos_of_pos hR0), abs_of_pos (pow_pos hR0 3)]
  have hbd_u2_1 : ‖u₂ 1 * (Complex.I * φ 1)‖ ≤ 3 * M₂ / 2 := by
    simp only [norm_mul, Complex.norm_I, hφ_norm, mul_one]
    dsimp only [u₂]; rw [norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs]
    simp only [one_pow, one_mul, div_one]
    have h1 := hF1_bd 1
    have h0 := hF0_bd 1
    rw [abs_one, mul_one] at h1; rw [one_pow, mul_one] at h0
    calc |deriv F 1 - F 1| ≤ |deriv F 1| + |F 1| := abs_sub _ _
      _ ≤ M₂ + M₂ / 2 := add_le_add h1 h0
      _ = 3 * M₂ / 2 := by ring
  have hbd_I2 : ‖∫ t in (1 : ℝ)..R, u₂' t * (Complex.I * φ t)‖ ≤ 11 * M₂ / 2 := by
    have hc_prod : ContinuousOn (fun t : ℝ => u₂' t * (Complex.I * φ t)) (Set.uIcc (1 : ℝ) R) := by
      refine hu₂'c.mul (continuousOn_const.mul ?_)
      rw [Set.uIcc_of_le hR]
      exact (Complex.continuous_exp.comp (continuous_const.mul
        (Complex.continuous_ofReal.comp ((continuous_pow 2).div_const 2)))).continuousOn
    have hcont_inv2 : ContinuousOn (fun t : ℝ => (11 * M₂ / 2) * (t ^ 2)⁻¹) (Set.uIcc (1 : ℝ) R) := by
      rw [Set.uIcc_of_le hR]
      exact continuousOn_const.mul ((continuousOn_id.pow 2).inv₀ fun t ht =>
        pow_ne_zero 2 (by simp only [id_eq]; linarith [ht.1]))
    have hm_mono : ∫ t in (1 : ℝ)..R, ‖u₂' t * (Complex.I * φ t)‖ ≤
        ∫ t in (1 : ℝ)..R, (11 * M₂ / 2) * (t ^ 2)⁻¹ :=
      intervalIntegral.integral_mono_on hR hc_prod.norm.intervalIntegrable hcont_inv2.intervalIntegrable
        fun t ht => by
          have ht1 : 1 ≤ t := ht.1
          have ht0 : 0 < t := by linarith
          simp only [norm_mul, Complex.norm_I, hφ_norm, mul_one]
          dsimp only [u₂']
          rw [norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs]
          have ha1 : |iteratedDeriv 2 F t / t ^ 2| ≤ M₂ / t ^ 2 := by
            rw [abs_div, abs_of_pos (sq_pos_of_pos ht0)]
            exact div_le_div_of_nonneg_right (hF2 t) (sq_nonneg t)
          have ha2 : |3 * deriv F t / t ^ 3| ≤ 3 * M₂ / t ^ 2 := by
            rw [abs_div, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 3), abs_of_pos (pow_pos ht0 3)]
            calc 3 * |deriv F t| / t ^ 3 ≤ 3 * (M₂ * |t|) / t ^ 3 :=
                  div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (hF1_bd t) (by norm_num)) (by positivity)
              _ = 3 * M₂ / t ^ 2 := by rw [abs_of_pos ht0]; field_simp [ht0.ne']
          have ha3 : |3 * F t / t ^ 4| ≤ 3 * M₂ / (2 * t ^ 2) := by
            rw [abs_div, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 3), abs_of_pos (pow_pos ht0 4)]
            calc 3 * |F t| / t ^ 4 ≤ 3 * (M₂ * t ^ 2 / 2) / t ^ 4 :=
                  div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (hF0_bd t) (by norm_num)) (by positivity)
              _ = 3 * M₂ / (2 * t ^ 2) := by field_simp [ht0.ne']
          calc |iteratedDeriv 2 F t / t ^ 2 - 3 * deriv F t / t ^ 3 + 3 * F t / t ^ 4|
              ≤ |iteratedDeriv 2 F t / t ^ 2| + |3 * deriv F t / t ^ 3| + |3 * F t / t ^ 4| :=
                (abs_add_le _ _).trans (add_le_add (abs_sub _ _) le_rfl)
            _ ≤ M₂ / t ^ 2 + 3 * M₂ / t ^ 2 + 3 * M₂ / (2 * t ^ 2) := add_le_add (add_le_add ha1 ha2) ha3
            _ = (11 * M₂ / 2) * (t ^ 2)⁻¹ := by ring
    have hinv2_int : ∫ t in (1 : ℝ)..R, (t ^ 2)⁻¹ = 1 - R⁻¹ := by
      have hder : ∀ t ∈ Set.uIcc (1 : ℝ) R, HasDerivAt (fun x : ℝ => -x⁻¹) ((t ^ 2)⁻¹) t := fun t ht => by
        have hne := ht_ne t ht
        exact ((hasDerivAt_inv hne).neg).congr_deriv (by ring)
      have hint_eq := intervalIntegral.integral_eq_sub_of_hasDerivAt hder
        (((continuousOn_id.pow 2).inv₀ fun t ht =>
          pow_ne_zero 2 (by simp only [id_eq]; exact ht_ne t ht)).intervalIntegrable)
      rw [hint_eq]; simp; ring
    have hn_le := (intervalIntegral.norm_integral_le_integral_norm (μ := volume)
      (f := fun t => u₂' t * (Complex.I * φ t)) hR).trans hm_mono
    rw [intervalIntegral.integral_const_mul, hinv2_int] at hn_le
    have hR_le : 1 - R⁻¹ ≤ 1 := by linarith [inv_nonneg.mpr (by linarith : (0 : ℝ) ≤ R)]
    exact hn_le.trans (mul_le_mul_of_nonneg_left hR_le (by positivity) |>.trans_eq (mul_one _))
  have htri2 : ‖u₁ R * (Complex.I * φ R) - u₁ 1 * (Complex.I * φ 1)‖ ≤ |F R| / R + M₂ / 2 :=
    (norm_sub_le _ _).trans (add_le_add hbd_u1_R hbd_u1_1)
  have htri4 : ‖u₂ R * (Complex.I * φ R) - u₂ 1 * (Complex.I * φ 1)‖ ≤
      |deriv F R| / R ^ 2 + |F R| / R ^ 3 + 3 * M₂ / 2 :=
    (norm_sub_le _ _).trans (add_le_add hbd_u2_R hbd_u2_1)
  have htri3 : ‖u₂ R * (Complex.I * φ R) - u₂ 1 * (Complex.I * φ 1) -
      ∫ t in (1 : ℝ)..R, u₂' t * (Complex.I * φ t)‖ ≤
      |deriv F R| / R ^ 2 + |F R| / R ^ 3 + 7 * M₂ :=
    (norm_sub_le _ _).trans (by linarith [htri4, hbd_I2])
  exact (norm_sub_le _ _).trans (by linarith [htri2, htri3])

private lemma gaussian_bump_deriv2_bound (g₀ g₁ S α : ℝ)
    (hS : 0 < S) (hα : 0 < α) (hg0 : |g₀| ≤ S) (hg1 : |g₁| ≤ S * Real.sqrt α) :
    let E : ℝ → ℝ := fun t => (g₀ + g₁ * t) * Real.exp (-α * t ^ 2)
    ContDiff ℝ 2 E ∧
    (∀ t : ℝ, HasDerivAt E ((g₁ - 2 * α * t * (g₀ + g₁ * t)) * Real.exp (-α * t ^ 2)) t) ∧
    E 0 = g₀ ∧ deriv E 0 = g₁ ∧ Integrable E ∧
    (∀ t : ℝ, |iteratedDeriv 2 E t| ≤ 28 * S * α) := by
  intro E
  have hE_cont : ContDiff ℝ 2 E :=
    (contDiff_const.add (contDiff_const.mul contDiff_id)).mul
      ((contDiff_const.mul (contDiff_id.pow 2)).exp)
  have hd_E : ∀ t : ℝ, HasDerivAt E
      ((g₁ - 2 * α * t * (g₀ + g₁ * t)) * Real.exp (-α * t ^ 2)) t := fun t => by
    have hd1 : HasDerivAt (fun x => g₀ + g₁ * x) g₁ t :=
      ((hasDerivAt_const t g₀).add ((hasDerivAt_id t).const_mul g₁)).congr_deriv (by ring)
    have hd2 : HasDerivAt (fun x => Real.exp (-α * x ^ 2)) (-2 * α * t * Real.exp (-α * t ^ 2)) t := by
      have h0 : HasDerivAt (fun x => -α * x ^ 2) (-2 * α * t) t := by
        simpa using ((hasDerivAt_pow 2 t).const_mul (-α)).congr_deriv (by ring)
      exact (h0.exp).congr_deriv (by ring)
    exact (hd1.mul hd2).congr_deriv (by ring)
  have hd2_E : ∀ t : ℝ, HasDerivAt
      (fun x => (g₁ - 2 * α * x * (g₀ + g₁ * x)) * Real.exp (-α * x ^ 2))
      ((-2 * α * g₀ - 6 * α * t * g₁ + 4 * α ^ 2 * t ^ 2 * g₀ + 4 * α ^ 2 * t ^ 3 * g₁) *
        Real.exp (-α * t ^ 2)) t := fun t => by
    have hd1 : HasDerivAt (fun x => g₁ - 2 * α * x * (g₀ + g₁ * x))
        (-2 * α * g₀ - 4 * α * t * g₁) t := by
      have h1 : HasDerivAt (fun x => -2 * α * g₀ * x) (-2 * α * g₀) t := by
        simpa using (hasDerivAt_id t).const_mul (-2 * α * g₀)
      have h2 : HasDerivAt (fun x => -2 * α * g₁ * x ^ 2) (-4 * α * t * g₁) t := by
        simpa using ((hasDerivAt_pow 2 t).const_mul (-2 * α * g₁)).congr_deriv (by ring)
      have heq : (fun x => g₁ - 2 * α * x * (g₀ + g₁ * x)) =
          (fun x => g₁ + (-2 * α * g₀ * x + -2 * α * g₁ * x ^ 2)) := by
        ext x; ring
      rw [heq]
      exact ((hasDerivAt_const t g₁).add (h1.add h2)).congr_deriv (by ring)
    have hd2 : HasDerivAt (fun x => Real.exp (-α * x ^ 2)) (-2 * α * t * Real.exp (-α * t ^ 2)) t := by
      have h0 : HasDerivAt (fun x => -α * x ^ 2) (-2 * α * t) t := by
        simpa using ((hasDerivAt_pow 2 t).const_mul (-α)).congr_deriv (by ring)
      exact (h0.exp).congr_deriv (by ring)
    exact (hd1.mul hd2).congr_deriv (by ring)
  have hE0 : E 0 = g₀ := by simp [E]
  have hE'0 : deriv E 0 = g₁ := by
    have h0 := (hd_E 0).deriv; simp at h0; exact h0
  have hE_int : Integrable E := by
    have heq : E = fun t => g₀ * Real.exp (-α * t ^ 2) + g₁ * (t * Real.exp (-α * t ^ 2)) := by
      ext t; dsimp only [E]; ring
    rw [heq]
    exact ((integrable_exp_neg_mul_sq hα).const_mul g₀).add
      ((integrable_mul_exp_neg_mul_sq hα).const_mul g₁)
  have hE2_bd : ∀ t : ℝ, |iteratedDeriv 2 E t| ≤ 28 * S * α := fun t => by
    have hderiv_eq : deriv E = fun x => (g₁ - 2 * α * x * (g₀ + g₁ * x)) * Real.exp (-α * x ^ 2) :=
      funext fun x => (hd_E x).deriv
    have heq2 : iteratedDeriv 2 E t =
        (-2 * α * g₀ - 6 * α * t * g₁ + 4 * α ^ 2 * t ^ 2 * g₀ + 4 * α ^ 2 * t ^ 3 * g₁) *
          Real.exp (-α * t ^ 2) := by
      rw [iteratedDeriv_succ, iteratedDeriv_one, hderiv_eq]
      exact (hd2_E t).deriv
    rw [heq2]
    let u := Real.sqrt α * t
    have hu_sq : u ^ 2 = α * t ^ 2 := by
      dsimp only [u]; rw [mul_pow, Real.sq_sqrt hα.le]
    have hexp_eq : Real.exp (-α * t ^ 2) = Real.exp (-u ^ 2) := by
      rw [show -α * t ^ 2 = -(α * t ^ 2) by ring, ← hu_sq]
    obtain ⟨hu1, hu2, hu3⟩ := exp_neg_sq_bounds u
    have ht1 : |-2 * α * g₀ * Real.exp (-α * t ^ 2)| ≤ 2 * S * α := by
      have heq : |-2 * α * g₀ * Real.exp (-α * t ^ 2)| = 2 * α * |g₀| * Real.exp (-α * t ^ 2) := by
        rw [show -2 * α * g₀ * Real.exp (-α * t ^ 2) = -(2 * α * g₀ * Real.exp (-α * t ^ 2)) by ring,
          abs_neg, abs_mul, abs_mul, abs_mul, abs_of_pos zero_lt_two, abs_of_pos hα, abs_of_pos (Real.exp_pos _)]
      rw [heq]
      calc 2 * α * |g₀| * Real.exp (-α * t ^ 2)
          ≤ 2 * α * S * 1 := mul_le_mul (mul_le_mul_of_nonneg_left hg0 (by positivity))
              (Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hα.le) (sq_nonneg t)))
              (Real.exp_pos _).le (by positivity)
        _ = 2 * S * α := by ring
    have ht2 : |-6 * α * t * g₁ * Real.exp (-α * t ^ 2)| ≤ 6 * S * α := by
      have heq : |-6 * α * t * g₁ * Real.exp (-α * t ^ 2)| =
          6 * Real.sqrt α * |g₁| * (|u| * Real.exp (-u ^ 2)) := by
        rw [hexp_eq, show -6 * α * t * g₁ * Real.exp (-u ^ 2) = -(6 * α * t * g₁ * Real.exp (-u ^ 2)) by ring,
          abs_neg, abs_mul, abs_mul, abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 6),
          abs_of_pos hα, abs_of_pos (Real.exp_pos _)]
        have hu_abs : |u| = Real.sqrt α * |t| := by
          dsimp only [u]; rw [abs_mul, abs_of_pos (Real.sqrt_pos.mpr hα)]
        have hα_sq : α = Real.sqrt α * Real.sqrt α := (Real.mul_self_sqrt hα.le).symm
        rw [hu_abs]
        calc 6 * α * |t| * |g₁| * Real.exp (-u ^ 2)
            = 6 * (Real.sqrt α * Real.sqrt α) * |t| * |g₁| * Real.exp (-u ^ 2) := by rw [← hα_sq]
          _ = 6 * Real.sqrt α * |g₁| * (Real.sqrt α * |t| * Real.exp (-u ^ 2)) := by ring
      rw [heq]
      calc 6 * Real.sqrt α * |g₁| * (|u| * Real.exp (-u ^ 2))
          ≤ 6 * Real.sqrt α * (S * Real.sqrt α) * 1 :=
            mul_le_mul (mul_le_mul_of_nonneg_left hg1 (by positivity)) hu1 (by positivity) (by positivity)
        _ = 6 * S * (Real.sqrt α * Real.sqrt α) := by ring
        _ = 6 * S * α := by rw [Real.mul_self_sqrt hα.le]
    have ht3 : |4 * α ^ 2 * t ^ 2 * g₀ * Real.exp (-α * t ^ 2)| ≤ 4 * S * α := by
      have heq : |4 * α ^ 2 * t ^ 2 * g₀ * Real.exp (-α * t ^ 2)| =
          4 * α * |g₀| * (u ^ 2 * Real.exp (-u ^ 2)) := by
        rw [hexp_eq, abs_mul, abs_mul, abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 4),
          abs_of_pos (sq_pos_of_pos hα), abs_of_nonneg (sq_nonneg t), abs_of_pos (Real.exp_pos _), hu_sq]
        ring
      rw [heq]
      calc 4 * α * |g₀| * (u ^ 2 * Real.exp (-u ^ 2))
          ≤ 4 * α * S * 1 := mul_le_mul (mul_le_mul_of_nonneg_left hg0 (by positivity)) hu2 (by positivity) (by positivity)
        _ = 4 * S * α := by ring
    have ht4 : |4 * α ^ 2 * t ^ 3 * g₁ * Real.exp (-α * t ^ 2)| ≤ 16 * S * α := by
      have heq : |4 * α ^ 2 * t ^ 3 * g₁ * Real.exp (-α * t ^ 2)| =
          4 * Real.sqrt α * |g₁| * (|u| ^ 3 * Real.exp (-u ^ 2)) := by
        rw [hexp_eq, abs_mul, abs_mul, abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 4),
          abs_of_pos (sq_pos_of_pos hα), abs_pow, abs_of_pos (Real.exp_pos _)]
        have hu_abs3 : |u| ^ 3 = (Real.sqrt α) ^ 3 * |t| ^ 3 := by
          have hu_abs : |u| = Real.sqrt α * |t| := by
            dsimp only [u]; rw [abs_mul, abs_of_pos (Real.sqrt_pos.mpr hα)]
          rw [hu_abs, mul_pow]
        rw [hu_abs3]
        have ha_sq : α = Real.sqrt α * Real.sqrt α := (Real.mul_self_sqrt hα.le).symm
        calc 4 * α ^ 2 * |t| ^ 3 * |g₁| * Real.exp (-u ^ 2)
            = 4 * (Real.sqrt α * Real.sqrt α) ^ 2 * |t| ^ 3 * |g₁| * Real.exp (-u ^ 2) := by rw [← ha_sq]
          _ = 4 * Real.sqrt α * |g₁| * (Real.sqrt α ^ 3 * |t| ^ 3 * Real.exp (-u ^ 2)) := by ring
      rw [heq]
      calc 4 * Real.sqrt α * |g₁| * (|u| ^ 3 * Real.exp (-u ^ 2))
          ≤ 4 * Real.sqrt α * (S * Real.sqrt α) * 4 :=
            mul_le_mul (mul_le_mul_of_nonneg_left hg1 (by positivity)) hu3 (by positivity) (by positivity)
        _ = 16 * S * (Real.sqrt α * Real.sqrt α) := by ring
        _ = 16 * S * α := by rw [Real.mul_self_sqrt hα.le]
    have heq_sum : (-2 * α * g₀ - 6 * α * t * g₁ + 4 * α ^ 2 * t ^ 2 * g₀ + 4 * α ^ 2 * t ^ 3 * g₁) *
          Real.exp (-α * t ^ 2) =
        (-2 * α * g₀ * Real.exp (-α * t ^ 2) + -6 * α * t * g₁ * Real.exp (-α * t ^ 2)) +
        (4 * α ^ 2 * t ^ 2 * g₀ * Real.exp (-α * t ^ 2) + 4 * α ^ 2 * t ^ 3 * g₁ * Real.exp (-α * t ^ 2)) := by ring
    rw [heq_sum]
    calc |(-2 * α * g₀ * Real.exp (-α * t ^ 2) + -6 * α * t * g₁ * Real.exp (-α * t ^ 2)) +
          (4 * α ^ 2 * t ^ 2 * g₀ * Real.exp (-α * t ^ 2) + 4 * α ^ 2 * t ^ 3 * g₁ * Real.exp (-α * t ^ 2))|
        ≤ |-2 * α * g₀ * Real.exp (-α * t ^ 2) + -6 * α * t * g₁ * Real.exp (-α * t ^ 2)| +
          |4 * α ^ 2 * t ^ 2 * g₀ * Real.exp (-α * t ^ 2) + 4 * α ^ 2 * t ^ 3 * g₁ * Real.exp (-α * t ^ 2)| :=
          abs_add_le _ _
      _ ≤ (|-2 * α * g₀ * Real.exp (-α * t ^ 2)| + |-6 * α * t * g₁ * Real.exp (-α * t ^ 2)|) +
          (|4 * α ^ 2 * t ^ 2 * g₀ * Real.exp (-α * t ^ 2)| + |4 * α ^ 2 * t ^ 3 * g₁ * Real.exp (-α * t ^ 2)|) := add_le_add (abs_add_le _ _) (abs_add_le _ _)
      _ ≤ (2 * S * α + 6 * S * α) + (4 * S * α + 16 * S * α) := add_le_add (add_le_add ht1 ht2) (add_le_add ht3 ht4)
      _ = 28 * S * α := by ring
  exact ⟨hE_cont, hd_E, hE0, hE'0, hE_int, hE2_bd⟩

private lemma stationary_phase_center_bound {F : ℝ → ℝ} {M₂ : ℝ}
    (hF : ContDiff ℝ 2 F) (hF0 : F 0 = 0) (hF'0 : deriv F 0 = 0)
    (hM₂ : 0 ≤ M₂) (hF2 : ∀ t : ℝ, |iteratedDeriv 2 F t| ≤ M₂) :
    ‖∫ t in (-1 : ℝ)..1, (F t : ℂ) * Complex.exp (-Complex.I * ((t ^ 2 / 2 : ℝ) : ℂ))‖ ≤ M₂ := by
  let φ : ℝ → ℂ := fun t => Complex.exp (-Complex.I * ((t ^ 2 / 2 : ℝ) : ℂ))
  have hφ_norm (t : ℝ) : ‖φ t‖ = 1 := by
    dsimp only [φ]
    rw [show -Complex.I * ((t ^ 2 / 2 : ℝ) : ℂ) = ((-(t ^ 2 / 2) : ℝ) : ℂ) * Complex.I by push_cast; ring]
    exact Complex.norm_exp_ofReal_mul_I _
  have hc : ContinuousOn (fun t => (F t : ℂ) * φ t) (Set.Icc (-1 : ℝ) 1) :=
    ((Complex.continuous_ofReal.comp hF.continuous).mul
      (Complex.continuous_exp.comp (continuous_const.mul
        (Complex.continuous_ofReal.comp ((continuous_pow 2).div_const 2))))).continuousOn
  rw [← Set.uIcc_of_le (by norm_num : (-1 : ℝ) ≤ 1)] at hc
  have hm := (intervalIntegral.norm_integral_le_integral_norm (μ := volume)
    (f := fun t => (F t : ℂ) * φ t) (by norm_num : (-1 : ℝ) ≤ 1)).trans
    (intervalIntegral.integral_mono_on (by norm_num : (-1 : ℝ) ≤ 1) hc.norm.intervalIntegrable
      (intervalIntegrable_const (μ := volume) (c := M₂ / 2)) fun t ht => by
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, hφ_norm, mul_one]
        have h0 := (quad_phase_taylor0 hF hF0 hF'0 hF2 t).2
        have habs : |t| ≤ 1 := abs_le.mpr ht
        have ht2 : t ^ 2 ≤ 1 := by rw [← sq_abs t]; nlinarith [abs_nonneg t, habs]
        calc |F t| ≤ M₂ * t ^ 2 / 2 := h0
          _ ≤ M₂ * 1 / 2 := by nlinarith [hM₂, ht2]
          _ = M₂ / 2 := by ring)
  rw [intervalIntegral.integral_const, smul_eq_mul] at hm
  exact hm.trans_eq (by ring)

private lemma stationary_phase_tail_right {F : ℝ → ℝ} {M₂ δ R : ℝ}
    (hF : ContDiff ℝ 2 F) (hF0 : F 0 = 0) (hF'0 : deriv F 0 = 0)
    (hM₂ : 0 ≤ M₂) (hF2 : ∀ t : ℝ, |iteratedDeriv 2 F t| ≤ M₂) (hR : 1 ≤ R)
    (htail : |F R| / R + |deriv F R| / R ^ 2 + |F R| / R ^ 3 ≤ δ) :
    ‖∫ t in (1 : ℝ)..R, (F t : ℂ) * Complex.exp (-Complex.I * ((t ^ 2 / 2 : ℝ) : ℂ))‖ ≤
      δ + 15 * M₂ / 2 := by
  have hq := quadratic_phase_ibp hF hF0 hF'0 hM₂ hF2 hR
  linarith [hq, htail]

private lemma stationary_phase_remainder {F : ℝ → ℝ} {M₂ : ℝ}
    (hF : ContDiff ℝ 2 F) (hF0 : F 0 = 0) (hF'0 : deriv F 0 = 0)
    (hM₂ : 0 ≤ M₂) (hF2 : ∀ t : ℝ, |iteratedDeriv 2 F t| ≤ M₂)
    (hF_int : Integrable F)
    (hF_tail : ∀ δ : ℝ, 0 < δ → ∃ R₀ : ℝ, 1 ≤ R₀ ∧ ∀ R : ℝ, R₀ ≤ R → ∀ x : ℝ, R ≤ |x| →
      |F x| / R + |deriv F x| / R ^ 2 + |F x| / R ^ 3 ≤ δ) :
    ‖∫ t : ℝ, (F t : ℂ) * Complex.exp (-Complex.I * ((t ^ 2 / 2 : ℝ) : ℂ))‖ ≤ 16 * M₂ := by
  let φ : ℝ → ℂ := fun t => Complex.exp (-Complex.I * ((t ^ 2 / 2 : ℝ) : ℂ))
  have hφ_norm (t : ℝ) : ‖φ t‖ = 1 := by
    dsimp only [φ]
    rw [show -Complex.I * ((t ^ 2 / 2 : ℝ) : ℂ) = ((-(t ^ 2 / 2) : ℝ) : ℂ) * Complex.I by push_cast; ring]
    exact Complex.norm_exp_ofReal_mul_I _
  have hF_phi_int : Integrable (fun t => (F t : ℂ) * φ t) := by
    refine Integrable.mono' hF_int.norm ?_ ?_
    · refine ((Complex.continuous_ofReal.comp hF.continuous).mul ?_).aestronglyMeasurable
      exact Complex.continuous_exp.comp (continuous_const.mul
        (Complex.continuous_ofReal.comp ((continuous_pow 2).div_const 2)))
    · exact Eventually.of_forall fun t => by
        rw [norm_mul, Complex.norm_real, hφ_norm, mul_one]
  have hF_neg_cont : ContDiff ℝ 2 (fun t => F (-t)) := hF.comp contDiff_neg
  have hF_neg_0 : (fun t => F (-t)) 0 = 0 := by simp [hF0]
  have hF_neg_'0 : deriv (fun t => F (-t)) 0 = 0 := by
    have h := (hF.differentiable (by norm_cast)).differentiableAt (x := -0).hasDerivAt.comp 0
      (hasDerivAt_neg 0)
    have h0 : HasDerivAt (fun t => F (-t)) (-deriv F (-0)) 0 := by
      simpa [Function.comp_def] using h
    rw [h0.deriv]; simp [hF'0]
  have hF_neg_2 : ∀ t : ℝ, |iteratedDeriv 2 (fun x => F (-x)) t| ≤ M₂ := fun t => by
    have h1 : ∀ x : ℝ, deriv (fun y => F (-y)) x = -deriv F (-x) := fun x => by
      have h := (hF.differentiable (by norm_cast)).differentiableAt (x := -x).hasDerivAt.comp x
        (hasDerivAt_neg x)
      simpa [Function.comp_def] using h.deriv
    have h2 : deriv (deriv (fun y => F (-y))) t = iteratedDeriv 2 F (-t) := by
      rw [show deriv (fun y => F (-y)) = fun x => -deriv F (-x) from funext h1]
      have hdF' : HasDerivAt (deriv F) (iteratedDeriv 2 F (-t)) (-t) := by
        have h0 := iteratedDeriv_succ_hasDerivAt (hF.of_le (by norm_cast)) (n := 1) (-t)
        exact h0.congr_of_eventuallyEq (Eventually.of_forall fun s => by simp only [iteratedDeriv_one])
      have h0 := (hdF'.comp t (hasDerivAt_neg t)).neg
      simpa [Function.comp_def] using h0.deriv
    rw [iteratedDeriv_succ, iteratedDeriv_succ, iteratedDeriv_zero, h2]
    exact hF2 (-t)
  have hCenter : ‖∫ t in (-1 : ℝ)..1, (F t : ℂ) * φ t‖ ≤ M₂ :=
    stationary_phase_center_bound hF hF0 hF'0 hM₂ hF2
  refine le_of_forall_pos_le_add fun δ hδ => ?_
  have h_tend := MeasureTheory.intervalIntegral_tendsto_integral
    (f := fun t => (F t : ℂ) * φ t) hF_phi_int Filter.tendsto_neg_atTop_atBot Filter.tendsto_id
  obtain ⟨R₁, hR₁⟩ := (Metric.tendsto_atTop.mp h_tend) (δ / 2) (by positivity)
  obtain ⟨R₀, hR₀1, hR₀_tail⟩ := hF_tail (δ / 4) (by positivity)
  obtain ⟨R, hR1, hR_tend, hR_R₀⟩ : ∃ R : ℝ, 1 ≤ R ∧ R₁ ≤ R ∧ R₀ ≤ R :=
    ⟨max R₀ (max R₁ 1), le_trans (le_max_right _ _) (le_max_right _ _),
      le_trans (le_max_left _ _) (le_max_right _ _), le_max_left _ _⟩
  have hR_right : ‖∫ t in (1 : ℝ)..R, (F t : ℂ) * φ t‖ ≤ δ / 4 + 15 * M₂ / 2 :=
    stationary_phase_tail_right hF hF0 hF'0 hM₂ hF2 hR1
      (hR₀_tail R hR_R₀ R (by rw [abs_of_pos (show 0 < R by linarith)]))
  have hR_left : ‖∫ t in (-R)..(-1), (F t : ℂ) * φ t‖ ≤ δ / 4 + 15 * M₂ / 2 := by
    have hsub : ∫ t in (-R)..(-1), (F t : ℂ) * φ t =
        ∫ t in (1 : ℝ)..R, ((fun x => F (-x)) t : ℂ) * φ t := by
      rw [← intervalIntegral.integral_comp_neg (a := 1) (b := R) (f := fun t => (F t : ℂ) * φ t)]
      refine intervalIntegral.integral_congr fun t _ => ?_
      dsimp only [φ]; rw [show ((-t) ^ 2 / 2 : ℝ) = t ^ 2 / 2 by ring]
    rw [hsub]
    have hderiv_neg : deriv (fun x => F (-x)) R = -deriv F (-R) := by
      have h := (hF.differentiable (by norm_cast)).differentiableAt (x := -R).hasDerivAt.comp R
        (hasDerivAt_neg R)
      simpa [Function.comp_def] using h.deriv
    have ht := hR₀_tail R hR_R₀ (-R) (by rw [abs_neg, abs_of_pos (show 0 < R by linarith)])
    have ht' : |(fun x => F (-x)) R| / R + |deriv (fun x => F (-x)) R| / R ^ 2 +
        |(fun x => F (-x)) R| / R ^ 3 ≤ δ / 4 := by
      simpa only [hderiv_neg, abs_neg] using ht
    exact stationary_phase_tail_right hF_neg_cont hF_neg_0 hF_neg_'0 hM₂ hF_neg_2 hR1 ht'
  have hc_glob : Continuous (fun t : ℝ => (F t : ℂ) * φ t) :=
    (Complex.continuous_ofReal.comp hF.continuous).mul
      (Complex.continuous_exp.comp (continuous_const.mul
        (Complex.continuous_ofReal.comp ((continuous_pow 2).div_const 2))))
  have hi_LR : IntervalIntegrable (fun t => (F t : ℂ) * φ t) volume (-R) 1 :=
    hc_glob.continuousOn.intervalIntegrable
  have hi_R : IntervalIntegrable (fun t => (F t : ℂ) * φ t) volume 1 R :=
    hc_glob.continuousOn.intervalIntegrable
  have hi_L : IntervalIntegrable (fun t => (F t : ℂ) * φ t) volume (-R) (-1) :=
    hc_glob.continuousOn.intervalIntegrable
  have hi_M : IntervalIntegrable (fun t => (F t : ℂ) * φ t) volume (-1) 1 :=
    hc_glob.continuousOn.intervalIntegrable
  have hsplit : ∫ t in (-R)..R, (F t : ℂ) * φ t =
      ((∫ t in (-R)..(-1), (F t : ℂ) * φ t) + ∫ t in (-1 : ℝ)..1, (F t : ℂ) * φ t) +
      ∫ t in (1 : ℝ)..R, (F t : ℂ) * φ t := by
    rw [intervalIntegral.integral_add_adjacent_intervals hi_L hi_M,
      intervalIntegral.integral_add_adjacent_intervals hi_LR hi_R]
  have hnorm_R : ‖∫ t in (-R)..R, (F t : ℂ) * φ t‖ ≤ 16 * M₂ + δ / 2 := by
    rw [hsplit]
    have h1 := (norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans
      (add_le_add hR_left hCenter)) hR_right)
    linarith [h1]
  have happrox : ‖(∫ t in (-R)..R, (F t : ℂ) * φ t) - ∫ t : ℝ, (F t : ℂ) * φ t‖ < δ / 2 := by
    have h := hR₁ R hR_tend
    rw [dist_eq_norm] at h
    simpa only [id_eq] using h
  have h2 : ‖∫ t : ℝ, (F t : ℂ) * φ t‖ ≤
      ‖(∫ t in (-R)..R, (F t : ℂ) * φ t) - ∫ t : ℝ, (F t : ℂ) * φ t‖ +
      ‖∫ t in (-R)..R, (F t : ℂ) * φ t‖ := by
    have heq : ∫ t : ℝ, (F t : ℂ) * φ t =
        -((∫ t in (-R)..R, (F t : ℂ) * φ t) - ∫ t : ℝ, (F t : ℂ) * φ t) +
          ∫ t in (-R)..R, (F t : ℂ) * φ t := by ring
    calc ‖∫ t : ℝ, (F t : ℂ) * φ t‖
        = ‖-((∫ t in (-R)..R, (F t : ℂ) * φ t) - ∫ t : ℝ, (F t : ℂ) * φ t) +
            ∫ t in (-R)..R, (F t : ℂ) * φ t‖ := by rw [← heq]
      _ ≤ ‖-((∫ t in (-R)..R, (F t : ℂ) * φ t) - ∫ t : ℝ, (F t : ℂ) * φ t)‖ +
            ‖∫ t in (-R)..R, (F t : ℂ) * φ t‖ := norm_add_le _ _
      _ = ‖(∫ t in (-R)..R, (F t : ℂ) * φ t) - ∫ t : ℝ, (F t : ℂ) * φ t‖ +
            ‖∫ t in (-R)..R, (F t : ℂ) * φ t‖ := by rw [norm_neg]
  calc ‖∫ t : ℝ, (F t : ℂ) * φ t‖
      ≤ ‖(∫ t in (-R)..R, (F t : ℂ) * φ t) - ∫ t : ℝ, (F t : ℂ) * φ t‖ +
          ‖∫ t in (-R)..R, (F t : ℂ) * φ t‖ := h2
    _ ≤ δ / 2 + (16 * M₂ + δ / 2) := add_le_add happrox.le hnorm_R
    _ = 16 * M₂ + δ := by ring

lemma stationary_phase_model {G : ℝ → ℝ} {a b S α : ℝ}
    (hG : ContDiff ℝ 2 G) (hsupp : ∀ t : ℝ, t ∉ Set.Icc a b → G t = 0)
    (hS : 0 < S) (hα : 0 < α) (_hα1 : α ≤ 1 / 4)
    (hG0 : |G 0| ≤ S) (hG'0 : |deriv G 0| ≤ S * Real.sqrt α)
    (hG2 : ∀ t : ℝ, |iteratedDeriv 2 G t| ≤ S * α) :
    ‖(∫ t : ℝ, (G t : ℂ) * Complex.exp (-Complex.I * ((t ^ 2 / 2 : ℝ) : ℂ))) -
      (G 0 : ℂ) * (Real.sqrt (2 * Real.pi) : ℂ) * Complex.exp (-Complex.I * (Real.pi / 4 : ℂ))‖ ≤
      600 * S * α := by
  let g₀ := G 0
  let g₁ := deriv G 0
  let E : ℝ → ℝ := fun t => (g₀ + g₁ * t) * Real.exp (-α * t ^ 2)
  let F : ℝ → ℝ := fun t => G t - E t
  obtain ⟨hE_cont, hd_E, hE0, hE'0, hE_int, hE2_bd⟩ :=
    gaussian_bump_deriv2_bound g₀ g₁ S α hS hα hG0 hG'0
  have hF_cont : ContDiff ℝ 2 F := hG.sub hE_cont
  have hF0 : F 0 = 0 := by
    change G 0 - (fun t => (g₀ + g₁ * t) * Real.exp (-α * t ^ 2)) 0 = 0
    rw [hE0]; dsimp only [g₀]; ring
  have hF'0 : deriv F 0 = 0 := by
    have hdF : HasDerivAt F (deriv G 0 - deriv E 0) 0 :=
      (hG.differentiable (by norm_cast)).differentiableAt.hasDerivAt.sub
        (hE_cont.differentiable (by norm_cast)).differentiableAt.hasDerivAt
    rw [hdF.deriv, hE'0]; change deriv G 0 - deriv G 0 = 0; ring
  have hF2_bd : ∀ t : ℝ, |iteratedDeriv 2 F t| ≤ 29 * S * α := fun t => by
    have heq : iteratedDeriv 2 F t = iteratedDeriv 2 G t - iteratedDeriv 2 E t :=
      iteratedDeriv_fun_sub (hG.contDiffAt) (hE_cont.contDiffAt)
    rw [heq]
    linarith [abs_sub (iteratedDeriv 2 G t) (iteratedDeriv 2 E t), hG2 t, hE2_bd t]
  have hG_int : Integrable G := by
    refine hG.continuous.integrable_of_hasCompactSupport ?_
    refine HasCompactSupport.of_support_subset_isCompact (isCompact_Icc (a := a) (b := b)) fun x hx => ?_
    by_contra h
    exact hx (hsupp x h)
  have hF_int : Integrable F := hG_int.sub hE_int
  have hF_tail : ∀ δ : ℝ, 0 < δ → ∃ R₀ : ℝ, 1 ≤ R₀ ∧ ∀ R : ℝ, R₀ ≤ R → ∀ x : ℝ, R ≤ |x| →
      |F x| / R + |deriv F x| / R ^ 2 + |F x| / R ^ 3 ≤ δ := fun δ hδ => by
    let CE := 3 * |g₀| + 4 * |g₁| + 2 * α * (|g₀| + |g₁|) + 1
    have hCE_pos : 0 < CE := by positivity
    let R₀ : ℝ := max 1 (max (|a| + 1) (max (|b| + 1) (Real.sqrt (CE / (α * δ)) + 1)))
    have hR₀1 : 1 ≤ R₀ := le_max_left _ _
    have hRa : |a| + 1 ≤ R₀ := le_trans (le_max_left _ _) (le_max_right _ _)
    have hRb : |b| + 1 ≤ R₀ :=
      le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_right _ _))
    have hRsq : Real.sqrt (CE / (α * δ)) ≤ R₀ :=
      le_trans (by linarith) (le_trans (le_max_right _ _)
        (le_trans (le_max_right _ _) (le_max_right _ _)))
    have hR02_big : CE / (α * δ) ≤ R₀ ^ 2 := by
      have h := sq_le_sq' (by linarith [Real.sqrt_nonneg (CE / (α * δ)), hR₀1] :
        -R₀ ≤ Real.sqrt (CE / (α * δ))) hRsq
      rw [Real.sq_sqrt (by positivity)] at h
      exact h
    refine ⟨R₀, hR₀1, fun R hRR₀ x hx_abs => ?_⟩
    have hR1 : 1 ≤ R := hR₀1.trans hRR₀
    have hR2_big : CE / (α * δ) ≤ R ^ 2 := hR02_big.trans (sq_le_sq' (by linarith) hRR₀)
    have hx_not : ∀ y ∈ Set.Ioo (x - 1 / 2) (x + 1 / 2), y ∉ Set.Icc a b := fun y hy hyab => by
      have hya : |y| ≤ max |a| |b| := by
        have h1 : -max |a| |b| ≤ y := by linarith [neg_abs_le a, le_max_left |a| |b|, hyab.1]
        have h2 : y ≤ max |a| |b| := by linarith [le_abs_self b, le_max_right |a| |b|, hyab.2]
        exact abs_le.mpr ⟨h1, h2⟩
      have hx_le : |x| ≤ |y| + 1 / 2 := by
        have : |x - y| ≤ 1 / 2 := abs_le.mpr ⟨by linarith [hy.2], by linarith [hy.1]⟩
        linarith [abs_sub_abs_le_abs_sub x y]
      have hRmax : R₀ ≤ max |a| |b| + 1 / 2 := hRR₀.trans (hx_abs.trans (hx_le.trans (by linarith)))
      rcases le_total |a| |b| with h | h
      · rw [max_eq_right h] at hRmax; linarith [hRb]
      · rw [max_eq_left h] at hRmax; linarith [hRa]
    have hGx : G x = 0 := hsupp x fun h => hx_not x ⟨by linarith, by linarith⟩ h
    have hG'x : deriv G x = 0 := by
      have hev : G =ᶠ[𝓝 x] fun _ => (0 : ℝ) := by
        filter_upwards [Ioo_mem_nhds (by linarith : x - 1 / 2 < x) (by linarith : x < x + 1 / 2)]
          with y hy
        exact hsupp y fun h => hx_not y hy h
      simpa using hev.deriv_eq
    have hFx : F x = -E x := by simp [F, hGx]
    have hF'x : deriv F x = -deriv E x := by
      have hdF : HasDerivAt F (deriv G x - deriv E x) x :=
        (hG.differentiable (by norm_cast)).differentiableAt.hasDerivAt.sub
          (hE_cont.differentiable (by norm_cast)).differentiableAt.hasDerivAt
      rw [hdF.deriv, hG'x, zero_sub]
    have hx1 : 1 ≤ |x| := hR1.trans hx_abs
    rw [hFx, hF'x, abs_neg, abs_neg]
    have hexp_x : Real.exp (-α * x ^ 2) ≤ (α * x ^ 2)⁻¹ := by
      have hx2_pos : 0 < x ^ 2 := by rw [← sq_abs x]; positivity
      have hpos : 0 < α * x ^ 2 := mul_pos hα hx2_pos
      have hle := Real.add_one_le_exp (α * x ^ 2)
      rw [show -α * x ^ 2 = -(α * x ^ 2) by ring, Real.exp_neg]
      exact inv_anti₀ hpos (by linarith)
    have ha_gx : |g₀ + g₁ * x| ≤ (|g₀| + |g₁|) * |x| := by
      calc |g₀ + g₁ * x| ≤ |g₀| + |g₁| * |x| := (abs_add_le _ _).trans (by rw [abs_mul])
        _ ≤ |g₀| * |x| + |g₁| * |x| := add_le_add (le_mul_of_one_le_right (abs_nonneg g₀) hx1) le_rfl
        _ = (|g₀| + |g₁|) * |x| := by ring
    have hExR : |E x| ≤ (|g₀| + |g₁|) / (α * R) := by
      have hEx_clean : |E x| ≤ (|g₀| + |g₁|) / (α * |x|) := by
        dsimp only [E]; rw [abs_mul, abs_of_pos (Real.exp_pos _)]
        calc |g₀ + g₁ * x| * Real.exp (-α * x ^ 2)
            ≤ ((|g₀| + |g₁|) * |x|) * (α * x ^ 2)⁻¹ :=
              mul_le_mul ha_gx hexp_x (Real.exp_pos _).le (by positivity)
          _ = (|g₀| + |g₁|) / (α * |x|) := by rw [← sq_abs x]; field_simp [hα.ne', (by linarith : 0 < |x|).ne']
      exact hEx_clean.trans (div_le_div_of_nonneg_left (by positivity) (by positivity)
        (mul_le_mul_of_nonneg_left hx_abs hα.le))
    have hE'x_clean : |deriv E x| ≤ (|g₁| + 2 * α * (|g₀| + |g₁|)) / α := by
      rw [(hd_E x).deriv, abs_mul, abs_of_pos (Real.exp_pos _)]
      have hx1_sq : 1 ≤ x ^ 2 := by rw [← sq_abs x]; exact one_le_pow₀ hx1
      have hx0 : x ≠ 0 := fun h => by rw [h, abs_zero] at hx_abs; linarith
      have h1 : |g₁ - 2 * α * x * (g₀ + g₁ * x)| ≤ (|g₁| + 2 * α * (|g₀| + |g₁|)) * x ^ 2 := by
        calc |g₁ - 2 * α * x * (g₀ + g₁ * x)|
            ≤ |g₁| + 2 * α * |x| * |g₀ + g₁ * x| := by
              refine (abs_sub _ _).trans (add_le_add le_rfl ?_)
              rw [abs_mul, abs_mul, abs_mul, abs_of_pos zero_lt_two, abs_of_pos hα]
          _ ≤ |g₁| * x ^ 2 + 2 * α * |x| * ((|g₀| + |g₁|) * |x|) := add_le_add
              (le_mul_of_one_le_right (abs_nonneg g₁) hx1_sq)
              (mul_le_mul_of_nonneg_left ha_gx (by positivity))
          _ = (|g₁| + 2 * α * (|g₀| + |g₁|)) * x ^ 2 := by rw [← sq_abs x]; ring
      calc |g₁ - 2 * α * x * (g₀ + g₁ * x)| * Real.exp (-α * x ^ 2)
          ≤ ((|g₁| + 2 * α * (|g₀| + |g₁|)) * x ^ 2) * (α * x ^ 2)⁻¹ :=
            mul_le_mul h1 hexp_x (Real.exp_pos _).le (by positivity)
        _ = (|g₁| + 2 * α * (|g₀| + |g₁|)) / α := by field_simp [hα.ne', hx0]
    have h1 : |E x| / R ≤ (|g₀| + |g₁|) / (α * R ^ 2) := by
      calc |E x| / R ≤ ((|g₀| + |g₁|) / (α * R)) / R := div_le_div_of_nonneg_right hExR (by linarith)
        _ = (|g₀| + |g₁|) / (α * R ^ 2) := by ring
    have h2 : |deriv E x| / R ^ 2 ≤ (|g₁| + 2 * α * (|g₀| + |g₁|)) / (α * R ^ 2) := by
      calc |deriv E x| / R ^ 2 ≤ ((|g₁| + 2 * α * (|g₀| + |g₁|)) / α) / R ^ 2 :=
            div_le_div_of_nonneg_right hE'x_clean (sq_nonneg R)
        _ = (|g₁| + 2 * α * (|g₀| + |g₁|)) / (α * R ^ 2) := by ring
    have h3 : |E x| / R ^ 3 ≤ (|g₀| + |g₁|) / (α * R ^ 2) :=
      (div_le_div_of_nonneg_left (abs_nonneg _) (by positivity) (le_self_pow₀ hR1 (by norm_num))).trans h1
    have hsum : (|g₀| + |g₁|) / (α * R ^ 2) + (|g₁| + 2 * α * (|g₀| + |g₁|)) / (α * R ^ 2) +
        (|g₀| + |g₁|) / (α * R ^ 2) ≤ CE / (α * R ^ 2) := by
      rw [← add_div, ← add_div]
      refine div_le_div_of_nonneg_right ?_ (by positivity)
      dsimp only [CE]; linarith [abs_nonneg g₀, abs_nonneg g₁]
    have hCE_bd : CE / (α * R ^ 2) ≤ δ := by
      rw [div_le_iff₀ (by positivity)]
      have := mul_le_mul_of_nonneg_left hR2_big (by positivity : 0 ≤ α * δ)
      rw [mul_div_cancel₀ _ (by positivity : α * δ ≠ 0)] at this
      linarith
    linarith [h1, h2, h3, hsum, hCE_bd]
  have hF_full_bd := stationary_phase_remainder hF_cont hF0 hF'0 (by positivity) hF2_bd hF_int hF_tail
  let φ : ℝ → ℂ := fun t => Complex.exp (-Complex.I * ((t ^ 2 / 2 : ℝ) : ℂ))
  have hφ_norm (t : ℝ) : ‖φ t‖ = 1 := by
    dsimp only [φ]
    rw [show -Complex.I * ((t ^ 2 / 2 : ℝ) : ℂ) = ((-(t ^ 2 / 2) : ℝ) : ℂ) * Complex.I by push_cast; ring]
    exact Complex.norm_exp_ofReal_mul_I _
  have hF_phi_int : Integrable (fun t => (F t : ℂ) * φ t) := by
    refine Integrable.mono' hF_int.norm ?_ ?_
    · refine ((Complex.continuous_ofReal.comp hF_cont.continuous).mul ?_).aestronglyMeasurable
      exact Complex.continuous_exp.comp (continuous_const.mul
        (Complex.continuous_ofReal.comp ((continuous_pow 2).div_const 2)))
    · exact Eventually.of_forall fun t => by
        rw [norm_mul, Complex.norm_real, hφ_norm, mul_one]
  have hG_eq : (fun t : ℝ => (G t : ℂ) * φ t) = fun t =>
      (F t : ℂ) * φ t + (g₀ : ℂ) * Complex.exp (-((α : ℂ) + Complex.I / 2) * (t : ℂ) ^ 2) +
      (g₁ : ℂ) * ((t : ℂ) * Complex.exp (-((α : ℂ) + Complex.I / 2) * (t : ℂ) ^ 2)) := by
    ext t
    have hsplit_E : (E t : ℂ) * φ t =
        (g₀ : ℂ) * Complex.exp (-((α : ℂ) + Complex.I / 2) * (t : ℂ) ^ 2) +
        (g₁ : ℂ) * ((t : ℂ) * Complex.exp (-((α : ℂ) + Complex.I / 2) * (t : ℂ) ^ 2)) := by
      dsimp only [E, φ]
      have hexp : ((Real.exp (-α * t ^ 2) : ℝ) : ℂ) * Complex.exp (-Complex.I * ((t ^ 2 / 2 : ℝ) : ℂ)) =
          Complex.exp (-((α : ℂ) + Complex.I / 2) * (t : ℂ) ^ 2) := by
        rw [Complex.ofReal_exp, ← Complex.exp_add]
        congr 1; push_cast; ring
      calc (((g₀ + g₁ * t) * Real.exp (-α * t ^ 2) : ℝ) : ℂ) * Complex.exp (-Complex.I * ((t ^ 2 / 2 : ℝ) : ℂ))
          = ((g₀ : ℂ) + (g₁ : ℂ) * (t : ℂ)) *
              (((Real.exp (-α * t ^ 2) : ℝ) : ℂ) * Complex.exp (-Complex.I * ((t ^ 2 / 2 : ℝ) : ℂ))) := by
              push_cast; ring
        _ = ((g₀ : ℂ) + (g₁ : ℂ) * (t : ℂ)) * Complex.exp (-((α : ℂ) + Complex.I / 2) * (t : ℂ) ^ 2) := by
              rw [hexp]
        _ = _ := by ring
    have hGF : (G t : ℂ) * φ t = (F t : ℂ) * φ t + (E t : ℂ) * φ t := by
      dsimp only [F]; push_cast; ring
    rw [hGF, hsplit_E]; ring
  have hb_re : 0 < ((α : ℂ) + Complex.I / 2).re := by simp [hα]
  have hi_g0 : Integrable (fun t : ℝ => (g₀ : ℂ) * Complex.exp (-((α : ℂ) + Complex.I / 2) * (t : ℂ) ^ 2)) :=
    (integrable_cexp_neg_mul_sq hb_re).const_mul _
  have hi_g1 : Integrable (fun t : ℝ => (g₁ : ℂ) * ((t : ℂ) * Complex.exp (-((α : ℂ) + Complex.I / 2) * (t : ℂ) ^ 2))) :=
    (integrable_mul_cexp_neg_mul_sq hb_re).const_mul _
  have hint_eq : ∫ t : ℝ, (G t : ℂ) * φ t =
      (∫ t : ℝ, (F t : ℂ) * φ t) +
      (g₀ : ℂ) * ∫ t : ℝ, Complex.exp (-((α : ℂ) + Complex.I / 2) * (t : ℂ) ^ 2) := by
    rw [hG_eq]
    have hsplit_int : ∫ t : ℝ,
        ((F t : ℂ) * φ t + (g₀ : ℂ) * Complex.exp (-((α : ℂ) + Complex.I / 2) * (t : ℂ) ^ 2)) +
          (g₁ : ℂ) * ((t : ℂ) * Complex.exp (-((α : ℂ) + Complex.I / 2) * (t : ℂ) ^ 2)) =
        (∫ t : ℝ, (F t : ℂ) * φ t + (g₀ : ℂ) * Complex.exp (-((α : ℂ) + Complex.I / 2) * (t : ℂ) ^ 2)) +
          ∫ t : ℝ, (g₁ : ℂ) * ((t : ℂ) * Complex.exp (-((α : ℂ) + Complex.I / 2) * (t : ℂ) ^ 2)) :=
      MeasureTheory.integral_add (hF_phi_int.add hi_g0) hi_g1
    rw [hsplit_int, MeasureTheory.integral_add hF_phi_int hi_g0, MeasureTheory.integral_const_mul,
      MeasureTheory.integral_const_mul, integral_t_mul_gaussian_eq_zero, mul_zero, add_zero]
  rw [show (∫ t : ℝ, (G t : ℂ) * Complex.exp (-Complex.I * ((t ^ 2 / 2 : ℝ) : ℂ))) =
      ∫ t : ℝ, (G t : ℂ) * φ t from rfl, hint_eq]
  have hgauss := gaussian_complex_approx hα
  have htri : ‖((∫ t : ℝ, (F t : ℂ) * φ t) +
        (g₀ : ℂ) * ∫ t : ℝ, Complex.exp (-((α : ℂ) + Complex.I / 2) * (t : ℂ) ^ 2)) -
        (g₀ : ℂ) * (Real.sqrt (2 * Real.pi) : ℂ) * Complex.exp (-Complex.I * (Real.pi / 4 : ℂ))‖ ≤
      ‖∫ t : ℝ, (F t : ℂ) * φ t‖ + |g₀| * (4 * Real.pi * α) := by
    have heq : ((∫ t : ℝ, (F t : ℂ) * φ t) +
          (g₀ : ℂ) * ∫ t : ℝ, Complex.exp (-((α : ℂ) + Complex.I / 2) * (t : ℂ) ^ 2)) -
          (g₀ : ℂ) * (Real.sqrt (2 * Real.pi) : ℂ) * Complex.exp (-Complex.I * (Real.pi / 4 : ℂ)) =
        (∫ t : ℝ, (F t : ℂ) * φ t) +
        (g₀ : ℂ) * ((∫ t : ℝ, Complex.exp (-((α : ℂ) + Complex.I / 2) * (t : ℂ) ^ 2)) -
          (Real.sqrt (2 * Real.pi) : ℂ) * Complex.exp (-Complex.I * (Real.pi / 4 : ℂ))) := by ring
    rw [heq]
    refine (norm_add_le _ _).trans (add_le_add le_rfl ?_)
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left hgauss (abs_nonneg _)
  have hpi4 : 4 * Real.pi ≤ 16 := by linarith [Real.pi_le_four]
  calc ‖_‖ ≤ ‖∫ t : ℝ, (F t : ℂ) * φ t‖ + |g₀| * (4 * Real.pi * α) := htri
    _ ≤ 16 * (29 * S * α) + S * (16 * α) := by
        refine add_le_add hF_full_bd (mul_le_mul hG0 (mul_le_mul_of_nonneg_right hpi4 hα.le) (by positivity) hS.le)
    _ ≤ 600 * S * α := by nlinarith [hS, hα]

end TriangleLogSavingSI10V3
