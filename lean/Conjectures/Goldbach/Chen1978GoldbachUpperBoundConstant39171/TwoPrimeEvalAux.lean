import Mathlib
import Conjectures.Goldbach.Chen1978GoldbachUpperBoundConstant39171.TwoPrimeEvalBase

/-!
# 2D Prime-Sum-to-Integral Upper Bounds for Wu (2004) Lemma 5.2

Proves uniform 2D prime-sum-to-integral upper bounds on rectangles
(`twoPrime_sum_rect_upper`) and triangles (`twoPrime_sum_tri_upper`) for nonnegative
bounded coordinatewise-antitone kernels `g`, via an `L × L` telescoping mesh and Mertens.
-/

open scoped BigOperators Classical
open Finset Filter Topology MeasureTheory

namespace Chen1978

private lemma sum_prod_inv_sub_two (S₁ S₂ : Finset ℕ) (c : ℝ) :
    ∑ p₁ ∈ S₁, ∑ p₂ ∈ S₂, c * ((1 / ((p₁ : ℝ) - 2)) * (1 / ((p₂ : ℝ) - 2))) =
      c * ((∑ p₁ ∈ S₁, (1 : ℝ) / ((p₁ : ℝ) - 2)) * (∑ p₂ ∈ S₂, (1 : ℝ) / ((p₂ : ℝ) - 2))) := by
  have h1 : ∀ p₁ ∈ S₁,
      ∑ p₂ ∈ S₂, c * ((1 / ((p₁ : ℝ) - 2)) * (1 / ((p₂ : ℝ) - 2))) =
      (c * (1 / ((p₁ : ℝ) - 2))) * ∑ p₂ ∈ S₂, (1 : ℝ) / ((p₂ : ℝ) - 2) := fun p₁ _ => by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun p₂ _ => by ring
  rw [Finset.sum_congr rfl h1, ← Finset.sum_mul, ← Finset.mul_sum, mul_assoc]

private lemma div_mul_mul_eq (a b c d : ℝ) :
    a / (b * c * d) = (a / d) * ((1 / b) * (1 / c)) := by
  simp only [div_eq_mul_inv, mul_inv]; ring

/-- Helper: rectangle Riemann upper-minus-lower difference bound. -/
private lemma rect_UD_gap_le {a₁ b₁ a₂ b₂ M : ℝ} {L : ℕ} {g : ℝ → ℝ → ℝ}
    (ha₁ : 1 / 5 ≤ a₁) (hab₁ : a₁ < b₁) (ha₂ : 1 / 5 ≤ a₂) (hab₂ : a₂ < b₂)
    (hb12 : b₁ + b₂ ≤ 4 / 5) (hM : 0 < M) (hL_pos : 0 < L)
    (hg_bd : ∀ t ∈ Set.Icc a₁ b₁, ∀ u ∈ Set.Icc a₂ b₂, 0 ≤ g t u ∧ g t u ≤ M)
    (hg_t : ∀ u ∈ Set.Icc a₂ b₂, AntitoneOn (fun t => g t u) (Set.Icc a₁ b₁))
    (hg_u : ∀ t ∈ Set.Icc a₁ b₁, AntitoneOn (fun u => g t u) (Set.Icc a₂ b₂)) :
    let h₁ := (b₁ - a₁) / (L : ℝ)
    let h₂ := (b₂ - a₂) / (L : ℝ)
    let x := fun i : ℕ => a₁ + (i : ℝ) * h₁
    let y := fun j : ℕ => a₂ + (j : ℝ) * h₂
    let U := fun i j => g (x i) (y j) / (1 - x (i + 1) - y (j + 1))
    let D := fun i j => g (x (i + 1)) (y (j + 1)) / (1 - x i - y j)
    let w₁ := fun i => Real.log (x (i + 1) / x i)
    let w₂ := fun j => Real.log (y (j + 1) / y j)
    (∑ i ∈ Finset.range L, ∑ j ∈ Finset.range L, U i j * (w₁ i * w₂ j)) -
      (∑ i ∈ Finset.range L, ∑ j ∈ Finset.range L, D i j * (w₁ i * w₂ j)) ≤
      450 * M / (L : ℝ) := by
  intro h₁ h₂ x y U D w₁ w₂
  have hLR : (0 : ℝ) < (L : ℝ) := by exact_mod_cast hL_pos
  have hh₁_pos : 0 < h₁ := div_pos (by linarith) hLR
  have hh₂_pos : 0 < h₂ := div_pos (by linarith) hLR
  have hh₁_le : h₁ ≤ 1 / (L : ℝ) := div_le_div_of_nonneg_right (by linarith) hLR.le
  have hh₂_le : h₂ ≤ 1 / (L : ℝ) := div_le_div_of_nonneg_right (by linarith) hLR.le
  have hx0 : x 0 = a₁ := by simp [x]
  have hxL : x L = b₁ := by dsimp [x, h₁]; field_simp [hLR.ne']; ring
  have hy0 : y 0 = a₂ := by simp [y]
  have hyL : y L = b₂ := by dsimp [y, h₂]; field_simp [hLR.ne']; ring
  have hx_step : ∀ i, x i ≤ x (i + 1) := fun i => by dsimp [x]; push_cast; linarith
  have hy_step : ∀ j, y j ≤ y (j + 1) := fun j => by dsimp [y]; push_cast; linarith
  have hx_mem : ∀ i ≤ L, x i ∈ Set.Icc a₁ b₁ := fun i hi => by
    have hiR : (i : ℝ) ≤ (L : ℝ) := by exact_mod_cast hi
    exact ⟨by dsimp [x]; nlinarith, by rw [← hxL]; dsimp [x]; nlinarith⟩
  have hy_mem : ∀ j ≤ L, y j ∈ Set.Icc a₂ b₂ := fun j hj => by
    have hjR : (j : ℝ) ≤ (L : ℝ) := by exact_mod_cast hj
    exact ⟨by dsimp [y]; nlinarith, by rw [← hyL]; dsimp [y]; nlinarith⟩
  have hx_pos : ∀ i, 0 < x i := fun i => by dsimp [x]; positivity
  have hy_pos : ∀ j, 0 < y j := fun j => by dsimp [y]; positivity
  have hw₁_nn : ∀ i, 0 ≤ w₁ i := fun i =>
    Real.log_nonneg ((one_le_div (hx_pos i)).mpr (hx_step i))
  have hw₂_nn : ∀ j, 0 ≤ w₂ j := fun j =>
    Real.log_nonneg ((one_le_div (hy_pos j)).mpr (hy_step j))
  have hw₁_le : ∀ i < L, w₁ i ≤ 5 / (L : ℝ) := fun i _ => by
    have hstep : x (i + 1) = x i + h₁ := by dsimp [x]; push_cast; ring
    have h1 : w₁ i ≤ h₁ / a₁ := by
      dsimp [w₁]; rw [hstep]
      exact log_div_step_le (by linarith) (by dsimp [x]; nlinarith) hh₁_pos.le
    calc w₁ i ≤ h₁ / a₁ := h1
      _ ≤ (1 / (L : ℝ)) / (1 / 5) := div_le_div₀ (by positivity) hh₁_le (by norm_num) ha₁
      _ = 5 / (L : ℝ) := by ring
  have hw₂_le : ∀ j < L, w₂ j ≤ 5 / (L : ℝ) := fun j _ => by
    have hstep : y (j + 1) = y j + h₂ := by dsimp [y]; push_cast; ring
    have h1 : w₂ j ≤ h₂ / a₂ := by
      dsimp [w₂]; rw [hstep]
      exact log_div_step_le (by linarith) (by dsimp [y]; nlinarith) hh₂_pos.le
    calc w₂ j ≤ h₂ / a₂ := h1
      _ ≤ (1 / (L : ℝ)) / (1 / 5) := div_le_div₀ (by positivity) hh₂_le (by norm_num) ha₂
      _ = 5 / (L : ℝ) := by ring
  simp_rw [← Finset.sum_sub_distrib, ← sub_mul]
  have hpw : ∀ i ∈ Finset.range L, ∀ j ∈ Finset.range L,
      (U i j - D i j) * (w₁ i * w₂ j) ≤
        (125 / (L : ℝ) ^ 2) * (g (x i) (y j) - g (x (i + 1)) (y (j + 1))) +
        (50 * M / (L : ℝ)) * (w₁ i * w₂ j) := fun i hi j hj => by
    have hiL : i < L := Finset.mem_range.mp hi
    have hjL : j < L := Finset.mem_range.mp hj
    have hg_diff_nn : 0 ≤ g (x i) (y j) - g (x (i + 1)) (y (j + 1)) := by
      have h1 := hg_t (y j) (hy_mem j hjL.le) (hx_mem i hiL.le) (hx_mem (i + 1) hiL) (hx_step i)
      have h2 := hg_u (x (i + 1)) (hx_mem (i + 1) hiL) (hy_mem j hjL.le) (hy_mem (j + 1) hjL)
        (hy_step j)
      linarith
    have hd1 : 1 / 5 ≤ 1 - x (i + 1) - y (j + 1) := by
      have := (hx_mem (i + 1) hiL).2; have := (hy_mem (j + 1) hjL).2; linarith
    have hd0 : 1 / 5 ≤ 1 - x i - y j := by
      have := hx_step i; have := hy_step j; linarith
    have hden_diff : 1 / (1 - x (i + 1) - y (j + 1)) - 1 / (1 - x i - y j) ≤ 50 / (L : ℝ) := by
      have hstep_x : x (i + 1) - x i = h₁ := by dsimp [x]; push_cast; ring
      have hstep_y : y (j + 1) - y j = h₂ := by dsimp [y]; push_cast; ring
      have hrew : 1 / (1 - x (i + 1) - y (j + 1)) - 1 / (1 - x i - y j) =
          (h₁ + h₂) / ((1 - x (i + 1) - y (j + 1)) * (1 - x i - y j)) := by
        field_simp [show 1 - x (i + 1) - y (j + 1) ≠ 0 by linarith,
          show 1 - x i - y j ≠ 0 by linarith]
        linarith
      rw [hrew]
      have hsum_le : h₁ + h₂ ≤ 2 / (L : ℝ) := by
        have : 1 / (L : ℝ) + 1 / (L : ℝ) = 2 / (L : ℝ) := by ring
        linarith
      have hprod_ge : 1 / 25 ≤ (1 - x (i + 1) - y (j + 1)) * (1 - x i - y j) := by
        nlinarith only [hd1, hd0]
      calc (h₁ + h₂) / ((1 - x (i + 1) - y (j + 1)) * (1 - x i - y j))
          ≤ (2 / (L : ℝ)) / (1 / 25) := div_le_div₀ (by positivity) hsum_le (by norm_num) hprod_ge
        _ = 50 / (L : ℝ) := by ring
    have hUD_pw : U i j - D i j ≤
        5 * (g (x i) (y j) - g (x (i + 1)) (y (j + 1))) + 50 * M / (L : ℝ) := by
      have hrew : U i j - D i j =
          (g (x i) (y j) - g (x (i + 1)) (y (j + 1))) / (1 - x (i + 1) - y (j + 1)) +
          g (x (i + 1)) (y (j + 1)) *
            (1 / (1 - x (i + 1) - y (j + 1)) - 1 / (1 - x i - y j)) := by
        dsimp [U, D]; ring
      have h1 : (g (x i) (y j) - g (x (i + 1)) (y (j + 1))) / (1 - x (i + 1) - y (j + 1)) ≤
          5 * (g (x i) (y j) - g (x (i + 1)) (y (j + 1))) := by
        calc _ ≤ (g (x i) (y j) - g (x (i + 1)) (y (j + 1))) / (1 / 5) :=
              div_le_div_of_nonneg_left hg_diff_nn (by norm_num) hd1
          _ = _ := by ring
      have h2 : g (x (i + 1)) (y (j + 1)) *
            (1 / (1 - x (i + 1) - y (j + 1)) - 1 / (1 - x i - y j)) ≤ 50 * M / (L : ℝ) := by
        have hg1 := hg_bd _ (hx_mem (i + 1) hiL) _ (hy_mem (j + 1) hjL)
        have hdn_nn : 0 ≤ 1 / (1 - x (i + 1) - y (j + 1)) - 1 / (1 - x i - y j) := by
          have : 1 / (1 - x i - y j) ≤ 1 / (1 - x (i + 1) - y (j + 1)) :=
            one_div_le_one_div_of_le (by linarith) (by linarith [hx_step i, hy_step j])
          linarith
        calc _ ≤ M * (50 / (L : ℝ)) := mul_le_mul hg1.2 hden_diff hdn_nn hM.le
          _ = 50 * M / (L : ℝ) := by ring
      linarith
    have hw_prod_le : w₁ i * w₂ j ≤ 25 / (L : ℝ) ^ 2 := by
      calc w₁ i * w₂ j ≤ (5 / (L : ℝ)) * (5 / (L : ℝ)) :=
            mul_le_mul (hw₁_le i hiL) (hw₂_le j hjL) (hw₂_nn j) (by positivity)
        _ = 25 / (L : ℝ) ^ 2 := by ring
    have hmul := mul_le_mul_of_nonneg_right hUD_pw (mul_nonneg (hw₁_nn i) (hw₂_nn j))
    have hmul1 : 5 * (g (x i) (y j) - g (x (i + 1)) (y (j + 1))) * (w₁ i * w₂ j) ≤
        (125 / (L : ℝ) ^ 2) * (g (x i) (y j) - g (x (i + 1)) (y (j + 1))) := by
      calc _ ≤ 5 * (g (x i) (y j) - g (x (i + 1)) (y (j + 1))) * (25 / (L : ℝ) ^ 2) :=
            mul_le_mul_of_nonneg_left hw_prod_le (by linarith)
        _ = _ := by ring
    linarith
  refine (Finset.sum_le_sum fun i hi => Finset.sum_le_sum fun j hj => hpw i hi j hj).trans ?_
  have hrew_sum :
      ∑ i ∈ Finset.range L, ∑ j ∈ Finset.range L,
        ((125 / (L : ℝ) ^ 2) * (g (x i) (y j) - g (x (i + 1)) (y (j + 1))) +
          (50 * M / (L : ℝ)) * (w₁ i * w₂ j)) =
      (125 / (L : ℝ) ^ 2) * (∑ i ∈ Finset.range L, ∑ j ∈ Finset.range L,
        (g (x i) (y j) - g (x (i + 1)) (y (j + 1)))) +
      (50 * M / (L : ℝ)) * (∑ i ∈ Finset.range L, ∑ j ∈ Finset.range L, w₁ i * w₂ j) := by
    simp_rw [Finset.sum_add_distrib]
    congr 1
    · rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => by rw [Finset.mul_sum]
    · rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => by rw [Finset.mul_sum]
  rw [hrew_sum]
  have htele : ∑ i ∈ Finset.range L, ∑ j ∈ Finset.range L,
      (g (x i) (y j) - g (x (i + 1)) (y (j + 1))) ≤ 2 * (L : ℝ) * M := by
    have hsplit : ∑ i ∈ Finset.range L, ∑ j ∈ Finset.range L,
        (g (x i) (y j) - g (x (i + 1)) (y (j + 1))) =
      (∑ j ∈ Finset.range L, ∑ i ∈ Finset.range L, (g (x i) (y j) - g (x (i + 1)) (y j))) +
      (∑ i ∈ Finset.range L, ∑ j ∈ Finset.range L,
        (g (x (i + 1)) (y j) - g (x (i + 1)) (y (j + 1)))) := by
      rw [Finset.sum_comm (s := Finset.range L) (t := Finset.range L)
        (f := fun j i => g (x i) (y j) - g (x (i + 1)) (y j))]
      simp_rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
    rw [hsplit]
    have h1 : ∑ j ∈ Finset.range L, ∑ i ∈ Finset.range L, (g (x i) (y j) - g (x (i + 1)) (y j)) ≤
        (L : ℝ) * M := by
      calc _ = ∑ j ∈ Finset.range L, (g a₁ (y j) - g b₁ (y j)) := by
            refine Finset.sum_congr rfl fun j _ => ?_
            rw [Finset.sum_range_sub' (fun i => g (x i) (y j)) L, hx0, hxL]
        _ ≤ ∑ _j ∈ Finset.range L, M := Finset.sum_le_sum fun j hj => by
            have hjL : j < L := Finset.mem_range.mp hj
            have ha := hg_bd a₁ ⟨le_rfl, hab₁.le⟩ _ (hy_mem j hjL.le)
            have hb := hg_bd b₁ ⟨hab₁.le, le_rfl⟩ _ (hy_mem j hjL.le)
            linarith
        _ = (L : ℝ) * M := by simp [nsmul_eq_mul]
    have h2 : ∑ i ∈ Finset.range L, ∑ j ∈ Finset.range L,
        (g (x (i + 1)) (y j) - g (x (i + 1)) (y (j + 1))) ≤ (L : ℝ) * M := by
      calc _ = ∑ i ∈ Finset.range L, (g (x (i + 1)) a₂ - g (x (i + 1)) b₂) := by
            refine Finset.sum_congr rfl fun i _ => ?_
            rw [Finset.sum_range_sub' (fun j => g (x (i + 1)) (y j)) L, hy0, hyL]
        _ ≤ ∑ _i ∈ Finset.range L, M := Finset.sum_le_sum fun i hi => by
            have hiL : i < L := Finset.mem_range.mp hi
            have ha := hg_bd _ (hx_mem (i + 1) hiL) a₂ ⟨le_rfl, hab₂.le⟩
            have hb := hg_bd _ (hx_mem (i + 1) hiL) b₂ ⟨hab₂.le, le_rfl⟩
            linarith
        _ = (L : ℝ) * M := by simp [nsmul_eq_mul]
    linarith
  have hlog1 : ∑ i ∈ Finset.range L, w₁ i ≤ 2 := by
    rw [sum_log_telescope hx_pos L, hx0, hxL]
    have hdiv : b₁ / a₁ ≤ 4 := by rw [div_le_iff₀ (by linarith)]; linarith
    exact (Real.log_le_log (div_pos (by linarith) (by linarith)) hdiv).trans log_four_lt_two.le
  have hlog2 : ∑ j ∈ Finset.range L, w₂ j ≤ 2 := by
    rw [sum_log_telescope hy_pos L, hy0, hyL]
    have hdiv : b₂ / a₂ ≤ 4 := by rw [div_le_iff₀ (by linarith)]; linarith
    exact (Real.log_le_log (div_pos (by linarith) (by linarith)) hdiv).trans log_four_lt_two.le
  have hw_sum : ∑ i ∈ Finset.range L, ∑ j ∈ Finset.range L, w₁ i * w₂ j ≤ 4 := by
    have hfac : ∑ i ∈ Finset.range L, ∑ j ∈ Finset.range L, w₁ i * w₂ j =
        (∑ i ∈ Finset.range L, w₁ i) * (∑ j ∈ Finset.range L, w₂ j) := by
      simp_rw [← Finset.mul_sum, ← Finset.sum_mul]
    rw [hfac]
    exact (mul_le_mul hlog1 hlog2 (Finset.sum_nonneg fun j _ => hw₂_nn j) (by norm_num)).trans
      (by norm_num)
  have ht1 : (125 / (L : ℝ) ^ 2) * ∑ i ∈ Finset.range L, ∑ j ∈ Finset.range L,
      (g (x i) (y j) - g (x (i + 1)) (y (j + 1))) ≤ 250 * M / (L : ℝ) := by
    calc _ ≤ (125 / (L : ℝ) ^ 2) * (2 * (L : ℝ) * M) :=
          mul_le_mul_of_nonneg_left htele (by positivity)
      _ = 250 * M / (L : ℝ) := by field_simp [hLR.ne']; ring
  have ht2 : (50 * M / (L : ℝ)) * ∑ i ∈ Finset.range L, ∑ j ∈ Finset.range L, w₁ i * w₂ j ≤
      200 * M / (L : ℝ) := by
    calc _ ≤ (50 * M / (L : ℝ)) * 4 := mul_le_mul_of_nonneg_left hw_sum (by positivity)
      _ = 200 * M / (L : ℝ) := by ring
  have h450 : 250 * M / (L : ℝ) + 200 * M / (L : ℝ) = 450 * M / (L : ℝ) := by ring
  linarith

/-- Helper: rectangle Riemann lower-sum vs iterated integral bound. -/
private lemma rect_lower_sum_le_integral {a₁ b₁ a₂ b₂ M : ℝ} {L : ℕ} {g : ℝ → ℝ → ℝ}
    (ha₁ : 1 / 5 ≤ a₁) (hab₁ : a₁ < b₁) (ha₂ : 1 / 5 ≤ a₂) (hab₂ : a₂ < b₂)
    (hb12 : b₁ + b₂ ≤ 4 / 5) (hL_pos : 0 < L)
    (hg_bd : ∀ t ∈ Set.Icc a₁ b₁, ∀ u ∈ Set.Icc a₂ b₂, 0 ≤ g t u ∧ g t u ≤ M)
    (hg_t : ∀ u ∈ Set.Icc a₂ b₂, AntitoneOn (fun t => g t u) (Set.Icc a₁ b₁))
    (hg_u : ∀ t ∈ Set.Icc a₁ b₁, AntitoneOn (fun u => g t u) (Set.Icc a₂ b₂))
    (hOuter_cont : ContinuousOn (fun t => ∫ u in a₂..b₂, g t u / (u * (1 - t - u))) (Set.Icc a₁ b₁)) :
    let h₁ := (b₁ - a₁) / (L : ℝ)
    let h₂ := (b₂ - a₂) / (L : ℝ)
    let x := fun i : ℕ => a₁ + (i : ℝ) * h₁
    let y := fun j : ℕ => a₂ + (j : ℝ) * h₂
    let D := fun i j => g (x (i + 1)) (y (j + 1)) / (1 - x i - y j)
    let w₁ := fun i => Real.log (x (i + 1) / x i)
    let w₂ := fun j => Real.log (y (j + 1) / y j)
    ∑ i ∈ Finset.range L, ∑ j ∈ Finset.range L, D i j * (w₁ i * w₂ j) ≤
      ∫ t in a₁..b₁, (1 / t) * ∫ u in a₂..b₂, g t u / (u * (1 - t - u)) := by
  intro h₁ h₂ x y D w₁ w₂
  have hLR : (0 : ℝ) < (L : ℝ) := by exact_mod_cast hL_pos
  have hh₁_pos : 0 < h₁ := div_pos (by linarith) hLR
  have hh₂_pos : 0 < h₂ := div_pos (by linarith) hLR
  have hx0 : x 0 = a₁ := by simp [x]
  have hxL : x L = b₁ := by dsimp [x, h₁]; field_simp [hLR.ne']; ring
  have hy0 : y 0 = a₂ := by simp [y]
  have hyL : y L = b₂ := by dsimp [y, h₂]; field_simp [hLR.ne']; ring
  have hx_step : ∀ i, x i ≤ x (i + 1) := fun i => by dsimp [x]; push_cast; linarith
  have hy_step : ∀ j, y j ≤ y (j + 1) := fun j => by dsimp [y]; push_cast; linarith
  have hx_mem : ∀ i ≤ L, x i ∈ Set.Icc a₁ b₁ := fun i hi => by
    have hiR : (i : ℝ) ≤ (L : ℝ) := by exact_mod_cast hi
    exact ⟨by dsimp [x]; nlinarith, by rw [← hxL]; dsimp [x]; nlinarith⟩
  have hy_mem : ∀ j ≤ L, y j ∈ Set.Icc a₂ b₂ := fun j hj => by
    have hjR : (j : ℝ) ≤ (L : ℝ) := by exact_mod_cast hj
    exact ⟨by dsimp [y]; nlinarith, by rw [← hyL]; dsimp [y]; nlinarith⟩
  have hx_pos : ∀ i, 0 < x i := fun i => by dsimp [x]; positivity
  have hy_pos : ∀ j, 0 < y j := fun j => by dsimp [y]; positivity
  have houter_cont' : ContinuousOn
      (fun t => (1 / t) * ∫ u in a₂..b₂, g t u / (u * (1 - t - u))) (Set.Icc a₁ b₁) :=
    (continuousOn_const.div continuousOn_id fun t ht => by
      change t ≠ 0; linarith [ha₁, ht.1]).mul hOuter_cont
  have hpart := intervalIntegral_sum_partition_1978 (t := x)
    (g := fun t => (1 / t) * ∫ u in a₂..b₂, g t u / (u * (1 - t - u))) L (fun i hi => by
      refine (houter_cont'.mono ?_).intervalIntegrable
      rw [Set.uIcc_of_le (hx_step i)]
      exact Set.Icc_subset_Icc (hx_mem i hi.le).1 (hx_mem (i + 1) hi).2)
  rw [hx0, hxL] at hpart
  rw [hpart]
  refine Finset.sum_le_sum fun i hi => ?_
  have hiL : i < L := Finset.mem_range.mp hi
  set c_i : ℝ := ∑ j ∈ Finset.range L, D i j * w₂ j
  have hlhs : ∑ j ∈ Finset.range L, D i j * (w₁ i * w₂ j) =
      ∫ t in (x i)..(x (i + 1)), (1 / t) * c_i := by
    have heq1 : ∑ j ∈ Finset.range L, D i j * (w₁ i * w₂ j) = c_i * w₁ i := by
      dsimp [c_i]; rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun j _ => by ring
    rw [heq1]; dsimp [w₁]
    rw [← integral_one_div_eq_log_div_1978 (hx_pos i) (hx_step i),
      ← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun t _ => by ring
  rw [hlhs]
  have hi_lhs : IntervalIntegrable (fun t => (1 / t) * c_i) volume (x i) (x (i + 1)) := by
    refine ((continuousOn_const.div continuousOn_id fun t ht => ?_).mul
      continuousOn_const).intervalIntegrable
    rw [Set.uIcc_of_le (hx_step i)] at ht; exact (lt_of_lt_of_le (hx_pos i) ht.1).ne'
  have hi_rhs : IntervalIntegrable
      (fun t => (1 / t) * ∫ u in a₂..b₂, g t u / (u * (1 - t - u))) volume (x i) (x (i + 1)) := by
    refine (houter_cont'.mono ?_).intervalIntegrable
    rw [Set.uIcc_of_le (hx_step i)]
    exact Set.Icc_subset_Icc (hx_mem i hiL.le).1 (hx_mem (i + 1) hiL).2
  refine intervalIntegral.integral_mono_on (hx_step i) hi_lhs hi_rhs fun t ht => ?_
  have ht_mem : t ∈ Set.Icc a₁ b₁ :=
    ⟨(hx_mem i hiL.le).1.trans ht.1, ht.2.trans (hx_mem (i + 1) hiL).2⟩
  refine mul_le_mul_of_nonneg_left ?_ (div_nonneg zero_le_one (lt_of_lt_of_le (hx_pos i) ht.1).le)
  have hinner_int : ∀ j < L,
      IntervalIntegrable (fun u => g t u / (u * (1 - t - u))) volume (y j) (y (j + 1)) :=
    fun j hj => by
      have hsub : Set.Icc (y j) (y (j + 1)) ⊆ Set.Icc a₂ b₂ :=
        Set.Icc_subset_Icc (hy_mem j hj.le).1 (hy_mem (j + 1) hj).2
      have hcont : ContinuousOn (fun u => (u * (1 - t - u))⁻¹) (Set.Icc (y j) (y (j + 1))) :=
        (continuousOn_id.mul (continuousOn_const.sub continuousOn_id)).inv₀ fun u hu => by
          change u * (1 - t - u) ≠ 0
          exact mul_ne_zero (by linarith [(hsub hu).1]) (by linarith [ht_mem.2, (hsub hu).2])
      exact (intervalIntegrable_antitone_mul_continuousOn (hy_step j) ((hg_u t ht_mem).mono hsub)
        hcont).congr fun u _ => (div_eq_mul_inv _ _).symm
  have hpart_u := intervalIntegral_sum_partition_1978 (t := y)
    (g := fun u => g t u / (u * (1 - t - u))) L hinner_int
  rw [hy0, hyL] at hpart_u
  rw [hpart_u]
  refine Finset.sum_le_sum fun j hj => ?_
  have hjL : j < L := Finset.mem_range.mp hj
  have hDj_eq : D i j * w₂ j = ∫ u in (y j)..(y (j + 1)), D i j * (1 / u) := by
    rw [intervalIntegral.integral_const_mul, integral_one_div_eq_log_div_1978 (hy_pos j) (hy_step j)]
  rw [hDj_eq]
  have hi_d : IntervalIntegrable (fun u => D i j * (1 / u)) volume (y j) (y (j + 1)) := by
    refine (continuousOn_const.mul (continuousOn_const.div continuousOn_id fun u hu => ?_)).intervalIntegrable
    rw [Set.uIcc_of_le (hy_step j)] at hu; exact (lt_of_lt_of_le (hy_pos j) hu.1).ne'
  refine intervalIntegral.integral_mono_on (hy_step j) hi_d (hinner_int j hjL) fun u hu => ?_
  have hu_mem : u ∈ Set.Icc a₂ b₂ :=
    ⟨(hy_mem j hjL.le).1.trans hu.1, hu.2.trans (hy_mem (j + 1) hjL).2⟩
  have hg_ge : g (x (i + 1)) (y (j + 1)) ≤ g t u :=
    (hg_u (x (i + 1)) (hx_mem (i + 1) hiL) hu_mem (hy_mem (j + 1) hjL) hu.2).trans
      (hg_t u hu_mem ht_mem (hx_mem (i + 1) hiL) ht.2)
  have hden_ge : 1 - t - u ≤ 1 - x i - y j := by linarith [ht.1, hu.1]
  have hden_pos : 0 < 1 - t - u := by linarith [ht_mem.2, hu_mem.2]
  have h1 : D i j ≤ g t u / (1 - t - u) :=
    div_le_div₀ (hg_bd _ ht_mem _ hu_mem).1 hg_ge hden_pos hden_ge
  have hu_pos : 0 < u := lt_of_lt_of_le (hy_pos j) hu.1
  calc D i j * (1 / u) ≤ (g t u / (1 - t - u)) * (1 / u) :=
        mul_le_mul_of_nonneg_right h1 (div_nonneg zero_le_one hu_pos.le)
    _ = g t u / (u * (1 - t - u)) := by simp only [div_eq_mul_inv, mul_inv]; ring

/-- Helper: partition rectangle prime sum into `L × L` upper Riemann bins. -/
private lemma rect_sum_le_U {N d L : ℕ} {Y a₁ b₁ a₂ b₂ M : ℝ} {g : ℝ → ℝ → ℝ}
    (ha₁ : 1 / 5 ≤ a₁) (hab₁ : a₁ < b₁) (ha₂ : 1 / 5 ≤ a₂) (hab₂ : a₂ < b₂)
    (hb12 : b₁ + b₂ ≤ 4 / 5) (hL_pos : 0 < L)
    (hYgt1 : 1 < Y) (hY5_4 : 4 ≤ Y ^ (1 / 5 : ℝ))
    (hg_bd : ∀ t ∈ Set.Icc a₁ b₁, ∀ u ∈ Set.Icc a₂ b₂, 0 ≤ g t u ∧ g t u ≤ M)
    (hg_t : ∀ u ∈ Set.Icc a₂ b₂, AntitoneOn (fun t => g t u) (Set.Icc a₁ b₁))
    (hg_u : ∀ t ∈ Set.Icc a₁ b₁, AntitoneOn (fun u => g t u) (Set.Icc a₂ b₂)) :
    let h₁ := (b₁ - a₁) / (L : ℝ)
    let h₂ := (b₂ - a₂) / (L : ℝ)
    let x := fun i : ℕ => a₁ + (i : ℝ) * h₁
    let y := fun j : ℕ => a₂ + (j : ℝ) * h₂
    let U := fun i j => g (x i) (y j) / (1 - x (i + 1) - y (j + 1))
    let W₁ := fun i => ∑ p ∈ primeBinY Y (x i) (x (i + 1)), (1 : ℝ) / ((p : ℝ) - 2)
    let W₂ := fun j => ∑ p ∈ primeBinY Y (y j) (y (j + 1)), (1 : ℝ) / ((p : ℝ) - 2)
    ∑ p₁ ∈ siftBand N d (Y ^ a₁) (Y ^ b₁),
      ∑ p₂ ∈ siftBand N d (Y ^ a₂) (Y ^ b₂),
        g (Real.log (p₁ : ℝ) / Real.log Y) (Real.log (p₂ : ℝ) / Real.log Y) /
          (((p₁ : ℝ) - 2) * ((p₂ : ℝ) - 2) *
            (1 - Real.log (p₁ : ℝ) / Real.log Y - Real.log (p₂ : ℝ) / Real.log Y)) ≤
    ∑ i ∈ Finset.range L, ∑ j ∈ Finset.range L, U i j * (W₁ i * W₂ j) := by
  intro h₁ h₂ x y U W₁ W₂
  have hLR : (0 : ℝ) < (L : ℝ) := by exact_mod_cast hL_pos
  have hh₁_pos : 0 < h₁ := div_pos (by linarith) hLR
  have hh₂_pos : 0 < h₂ := div_pos (by linarith) hLR
  have hx0 : x 0 = a₁ := by simp [x]
  have hxL : x L = b₁ := by dsimp [x, h₁]; field_simp [hLR.ne']; ring
  have hy0 : y 0 = a₂ := by simp [y]
  have hyL : y L = b₂ := by dsimp [y, h₂]; field_simp [hLR.ne']; ring
  have hx_step : ∀ i, x i ≤ x (i + 1) := fun i => by dsimp [x]; push_cast; linarith
  have hy_step : ∀ j, y j ≤ y (j + 1) := fun j => by dsimp [y]; push_cast; linarith
  have hx_mem : ∀ i ≤ L, x i ∈ Set.Icc a₁ b₁ := fun i hi => by
    have hiR : (i : ℝ) ≤ (L : ℝ) := by exact_mod_cast hi
    exact ⟨by dsimp [x]; nlinarith, by rw [← hxL]; dsimp [x]; nlinarith⟩
  have hy_mem : ∀ j ≤ L, y j ∈ Set.Icc a₂ b₂ := fun j hj => by
    have hjR : (j : ℝ) ≤ (L : ℝ) := by exact_mod_cast hj
    exact ⟨by dsimp [y]; nlinarith, by rw [← hyL]; dsimp [y]; nlinarith⟩
  have hp4_1 : ∀ p ∈ primeBinY Y a₁ b₁, (4 : ℝ) ≤ (p : ℝ) := fun p hp =>
    hY5_4.trans ((Real.rpow_le_rpow_of_exponent_le hYgt1.le ha₁).trans (mem_primeBinY_iff.mp hp).2.1)
  have hp4_2 : ∀ p ∈ primeBinY Y a₂ b₂, (4 : ℝ) ≤ (p : ℝ) := fun p hp =>
    hY5_4.trans ((Real.rpow_le_rpow_of_exponent_le hYgt1.le ha₂).trans (mem_primeBinY_iff.mp hp).2.1)
  have hterm_nn : ∀ p₁ ∈ primeBinY Y a₁ b₁, ∀ p₂ ∈ primeBinY Y a₂ b₂,
      0 ≤ g (Real.log (p₁ : ℝ) / Real.log Y) (Real.log (p₂ : ℝ) / Real.log Y) /
        (((p₁ : ℝ) - 2) * ((p₂ : ℝ) - 2) *
          (1 - Real.log (p₁ : ℝ) / Real.log Y - Real.log (p₂ : ℝ) / Real.log Y)) := fun p₁ hp₁ p₂ hp₂ => by
    have ht := log_div_log_mem_Ico_of_mem_primeBinY hYgt1 hp₁
    have hu := log_div_log_mem_Ico_of_mem_primeBinY hYgt1 hp₂
    have hg0 := (hg_bd _ ⟨ht.1, ht.2.le⟩ _ ⟨hu.1, hu.2.le⟩).1
    have h1 := hp4_1 p₁ hp₁; have h2 := hp4_2 p₂ hp₂
    exact div_nonneg hg0 (mul_nonneg (mul_nonneg (by linarith) (by linarith)) (by linarith))
  have hstep1 :
      ∑ p₁ ∈ siftBand N d (Y ^ a₁) (Y ^ b₁),
        ∑ p₂ ∈ siftBand N d (Y ^ a₂) (Y ^ b₂),
          g (Real.log (p₁ : ℝ) / Real.log Y) (Real.log (p₂ : ℝ) / Real.log Y) /
            (((p₁ : ℝ) - 2) * ((p₂ : ℝ) - 2) *
              (1 - Real.log (p₁ : ℝ) / Real.log Y - Real.log (p₂ : ℝ) / Real.log Y)) ≤
      ∑ p₁ ∈ primeBinY Y a₁ b₁,
        ∑ p₂ ∈ primeBinY Y a₂ b₂,
          g (Real.log (p₁ : ℝ) / Real.log Y) (Real.log (p₂ : ℝ) / Real.log Y) /
            (((p₁ : ℝ) - 2) * ((p₂ : ℝ) - 2) *
              (1 - Real.log (p₁ : ℝ) / Real.log Y - Real.log (p₂ : ℝ) / Real.log Y)) := by
    refine (Finset.sum_le_sum fun p₁ hp₁ =>
      Finset.sum_le_sum_of_subset_of_nonneg siftBand_subset_primeBinY fun p₂ hp₂ _ =>
        hterm_nn p₁ (siftBand_subset_primeBinY hp₁) p₂ hp₂).trans ?_
    exact Finset.sum_le_sum_of_subset_of_nonneg siftBand_subset_primeBinY fun p₁ hp₁ _ =>
      Finset.sum_nonneg fun p₂ hp₂ => hterm_nn p₁ hp₁ p₂ hp₂
  refine hstep1.trans ?_
  have hp1 := primeBinY_sum_partition hYgt1 hx_step (fun p₁ =>
    ∑ p₂ ∈ primeBinY Y a₂ b₂,
      g (Real.log (p₁ : ℝ) / Real.log Y) (Real.log (p₂ : ℝ) / Real.log Y) /
        (((p₁ : ℝ) - 2) * ((p₂ : ℝ) - 2) *
          (1 - Real.log (p₁ : ℝ) / Real.log Y - Real.log (p₂ : ℝ) / Real.log Y))) L
  rw [hx0, hxL] at hp1
  rw [hp1]
  refine Finset.sum_le_sum fun i hi => ?_
  have hiL : i < L := Finset.mem_range.mp hi
  have hinner : ∀ p₁ ∈ primeBinY Y (x i) (x (i + 1)),
      ∑ p₂ ∈ primeBinY Y a₂ b₂,
        g (Real.log (p₁ : ℝ) / Real.log Y) (Real.log (p₂ : ℝ) / Real.log Y) /
          (((p₁ : ℝ) - 2) * ((p₂ : ℝ) - 2) *
            (1 - Real.log (p₁ : ℝ) / Real.log Y - Real.log (p₂ : ℝ) / Real.log Y)) =
      ∑ j ∈ Finset.range L, ∑ p₂ ∈ primeBinY Y (y j) (y (j + 1)),
        g (Real.log (p₁ : ℝ) / Real.log Y) (Real.log (p₂ : ℝ) / Real.log Y) /
          (((p₁ : ℝ) - 2) * ((p₂ : ℝ) - 2) *
            (1 - Real.log (p₁ : ℝ) / Real.log Y - Real.log (p₂ : ℝ) / Real.log Y)) := fun p₁ _ => by
    have hp2 := primeBinY_sum_partition hYgt1 hy_step (fun p₂ =>
      g (Real.log (p₁ : ℝ) / Real.log Y) (Real.log (p₂ : ℝ) / Real.log Y) /
        (((p₁ : ℝ) - 2) * ((p₂ : ℝ) - 2) *
          (1 - Real.log (p₁ : ℝ) / Real.log Y - Real.log (p₂ : ℝ) / Real.log Y))) L
    rwa [hy0, hyL] at hp2
  rw [Finset.sum_congr rfl hinner, Finset.sum_comm]
  refine Finset.sum_le_sum fun j hj => ?_
  have hjL : j < L := Finset.mem_range.mp hj
  have hcell :
      ∑ p₁ ∈ primeBinY Y (x i) (x (i + 1)), ∑ p₂ ∈ primeBinY Y (y j) (y (j + 1)),
        g (Real.log (p₁ : ℝ) / Real.log Y) (Real.log (p₂ : ℝ) / Real.log Y) /
          (((p₁ : ℝ) - 2) * ((p₂ : ℝ) - 2) *
            (1 - Real.log (p₁ : ℝ) / Real.log Y - Real.log (p₂ : ℝ) / Real.log Y)) ≤
      ∑ p₁ ∈ primeBinY Y (x i) (x (i + 1)), ∑ p₂ ∈ primeBinY Y (y j) (y (j + 1)),
        U i j * ((1 / ((p₁ : ℝ) - 2)) * (1 / ((p₂ : ℝ) - 2))) := by
    refine Finset.sum_le_sum fun p₁ hp₁ => Finset.sum_le_sum fun p₂ hp₂ => ?_
    have ht := log_div_log_mem_Ico_of_mem_primeBinY hYgt1 hp₁
    have hu := log_div_log_mem_Ico_of_mem_primeBinY hYgt1 hp₂
    have ht_mem : Real.log (p₁ : ℝ) / Real.log Y ∈ Set.Icc a₁ b₁ :=
      ⟨(hx_mem i hiL.le).1.trans ht.1, ht.2.le.trans (hx_mem (i + 1) hiL).2⟩
    have hu_mem : Real.log (p₂ : ℝ) / Real.log Y ∈ Set.Icc a₂ b₂ :=
      ⟨(hy_mem j hjL.le).1.trans hu.1, hu.2.le.trans (hy_mem (j + 1) hjL).2⟩
    have hg_le : g (Real.log (p₁ : ℝ) / Real.log Y) (Real.log (p₂ : ℝ) / Real.log Y) ≤
        g (x i) (y j) :=
      (hg_t _ hu_mem (hx_mem i hiL.le) ht_mem ht.1).trans
        (hg_u (x i) (hx_mem i hiL.le) (hy_mem j hjL.le) hu_mem hu.1)
    have hden_pos : 0 < 1 - x (i + 1) - y (j + 1) := by
      have := (hx_mem (i + 1) hiL).2; have := (hy_mem (j + 1) hjL).2; linarith
    have hratio : g (Real.log (p₁ : ℝ) / Real.log Y) (Real.log (p₂ : ℝ) / Real.log Y) /
        (1 - Real.log (p₁ : ℝ) / Real.log Y - Real.log (p₂ : ℝ) / Real.log Y) ≤ U i j :=
      div_le_div₀ (hg_bd _ (hx_mem i hiL.le) _ (hy_mem j hjL.le)).1 hg_le hden_pos (by linarith)
    have hp₁4 : (4 : ℝ) ≤ (p₁ : ℝ) :=
      hY5_4.trans ((Real.rpow_le_rpow_of_exponent_le hYgt1.le
        (ha₁.trans (hx_mem i hiL.le).1)).trans (mem_primeBinY_iff.mp hp₁).2.1)
    have hp₂4 : (4 : ℝ) ≤ (p₂ : ℝ) :=
      hY5_4.trans ((Real.rpow_le_rpow_of_exponent_le hYgt1.le
        (ha₂.trans (hy_mem j hjL.le).1)).trans (mem_primeBinY_iff.mp hp₂).2.1)
    rw [div_mul_mul_eq]
    exact mul_le_mul_of_nonneg_right hratio
      (mul_nonneg (div_nonneg zero_le_one (by linarith)) (div_nonneg zero_le_one (by linarith)))
  exact hcell.trans_eq (sum_prod_inv_sub_two _ _ (U i j))

/-- Uniform 2D prime-sum-to-integral upper bound on a rectangle `[a₁, b₁] × [a₂, b₂]`
for any nonnegative bounded coordinatewise-antitone kernel `g`. -/
theorem twoPrime_sum_rect_upper {α a₁ b₁ a₂ b₂ M ε : ℝ}
    (hα : 0 < α) (ha₁ : 1 / 5 ≤ a₁) (hab₁ : a₁ < b₁) (ha₂ : 1 / 5 ≤ a₂) (hab₂ : a₂ < b₂)
    (hb12 : b₁ + b₂ ≤ 4 / 5) (hM : 0 < M) (hε : 0 < ε) :
    ∃ N₀ : ℕ, 4 ≤ N₀ ∧ ∀ N d : ℕ, ∀ Y : ℝ, ∀ g : ℝ → ℝ → ℝ,
      N₀ ≤ N → 1 ≤ d → d ≤ N → (N : ℝ) ^ α ≤ Y → Y ≤ (N : ℝ) →
      (∀ t ∈ Set.Icc a₁ b₁, ∀ u ∈ Set.Icc a₂ b₂, 0 ≤ g t u ∧ g t u ≤ M) →
      (∀ u ∈ Set.Icc a₂ b₂, AntitoneOn (fun t => g t u) (Set.Icc a₁ b₁)) →
      (∀ t ∈ Set.Icc a₁ b₁, AntitoneOn (fun u => g t u) (Set.Icc a₂ b₂)) →
      ContinuousOn (fun t => ∫ u in a₂..b₂, g t u / (u * (1 - t - u))) (Set.Icc a₁ b₁) →
      ∑ p₁ ∈ siftBand N d (Y ^ a₁) (Y ^ b₁),
        ∑ p₂ ∈ siftBand N d (Y ^ a₂) (Y ^ b₂),
          g (Real.log (p₁ : ℝ) / Real.log Y) (Real.log (p₂ : ℝ) / Real.log Y) /
            (((p₁ : ℝ) - 2) * ((p₂ : ℝ) - 2) *
              (1 - Real.log (p₁ : ℝ) / Real.log Y - Real.log (p₂ : ℝ) / Real.log Y)) ≤
        (∫ t in a₁..b₁, (1 / t) * ∫ u in a₂..b₂, g t u / (u * (1 - t - u))) + ε := by
  set L : ℕ := max 1 (Nat.ceil (900 * M / ε) + 1)
  have hL_pos : 0 < L := Nat.lt_of_lt_of_le Nat.one_pos (le_max_left _ _)
  have hLR : (0 : ℝ) < (L : ℝ) := by exact_mod_cast hL_pos
  have hL_ge1 : (1 : ℝ) ≤ (L : ℝ) := by exact_mod_cast hL_pos
  have hL_bd : 450 * M / (L : ℝ) ≤ ε / 2 := by
    have hgt : 900 * M / ε < (L : ℝ) := by
      have h1 : Nat.ceil (900 * M / ε) + 1 ≤ L := le_max_right _ _
      have h2 := Nat.le_ceil (900 * M / ε)
      have h3 : (Nat.ceil (900 * M / ε) : ℝ) + 1 ≤ (L : ℝ) := by exact_mod_cast h1
      linarith
    have hmul : 900 * M < (L : ℝ) * ε := (div_lt_iff₀ hε).mp hgt
    rw [div_le_div_iff₀ hLR (by norm_num : (0 : ℝ) < 2)]
    linarith
  set η : ℝ := min 1 (ε / (150 * (L : ℝ) ^ 2 * M))
  have hη0 : 0 < η := lt_min zero_lt_one (by positivity)
  have hη1 : η ≤ 1 := min_le_left _ _
  have hη_bd : (L : ℝ) ^ 2 * (5 * M) * (11 * η) ≤ ε / 2 := by
    have h1 : η ≤ ε / (150 * (L : ℝ) ^ 2 * M) := min_le_right _ _
    have h2 : (L : ℝ) ^ 2 * (5 * M) * (11 * η) ≤
        (L : ℝ) ^ 2 * (5 * M) * (11 * (ε / (150 * (L : ℝ) ^ 2 * M))) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h1 (by norm_num)) (by positivity)
    have h3 : (L : ℝ) ^ 2 * (5 * M) * (11 * (ε / (150 * (L : ℝ) ^ 2 * M))) = (11 / 30) * ε := by
      field_simp [hLR.ne', hM.ne']; ring
    linarith
  obtain ⟨N₀, hN₀4, hbin_all⟩ := exists_bin_weight_upper hα hη0 hη1
  refine ⟨N₀, hN₀4, fun N d Y g hN _ _ hY _ hg_bd hg_t hg_u hOuter_cont => ?_⟩
  obtain ⟨hY5_4, hbin_wt⟩ := hbin_all N hN Y hY
  have hN4 : 4 ≤ N := hN₀4.trans hN
  have hNgt1 : (1 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 1 < N)
  have hYgt1 : 1 < Y := lt_of_lt_of_le (Real.one_lt_rpow hNgt1 hα) hY
  set h₁ : ℝ := (b₁ - a₁) / (L : ℝ)
  set h₂ : ℝ := (b₂ - a₂) / (L : ℝ)
  have hh₁_pos : 0 < h₁ := div_pos (by linarith) hLR
  have hh₂_pos : 0 < h₂ := div_pos (by linarith) hLR
  have hh₁_le : h₁ ≤ 1 / (L : ℝ) := div_le_div_of_nonneg_right (by linarith) hLR.le
  have hh₂_le : h₂ ≤ 1 / (L : ℝ) := div_le_div_of_nonneg_right (by linarith) hLR.le
  let x : ℕ → ℝ := fun i => a₁ + (i : ℝ) * h₁
  let y : ℕ → ℝ := fun j => a₂ + (j : ℝ) * h₂
  have hx0 : x 0 = a₁ := by simp [x]
  have hxL : x L = b₁ := by dsimp [x, h₁]; field_simp [hLR.ne']; ring
  have hy0 : y 0 = a₂ := by simp [y]
  have hyL : y L = b₂ := by dsimp [y, h₂]; field_simp [hLR.ne']; ring
  have hx_step : ∀ i, x i ≤ x (i + 1) := fun i => by dsimp [x]; push_cast; linarith
  have hy_step : ∀ j, y j ≤ y (j + 1) := fun j => by dsimp [y]; push_cast; linarith
  have hx_mem : ∀ i ≤ L, x i ∈ Set.Icc a₁ b₁ := fun i hi => by
    have hiR : (i : ℝ) ≤ (L : ℝ) := by exact_mod_cast hi
    exact ⟨by dsimp [x]; nlinarith, by rw [← hxL]; dsimp [x]; nlinarith⟩
  have hy_mem : ∀ j ≤ L, y j ∈ Set.Icc a₂ b₂ := fun j hj => by
    have hjR : (j : ℝ) ≤ (L : ℝ) := by exact_mod_cast hj
    exact ⟨by dsimp [y]; nlinarith, by rw [← hyL]; dsimp [y]; nlinarith⟩
  have hx_pos : ∀ i, 0 < x i := fun i => by dsimp [x]; positivity
  have hy_pos : ∀ j, 0 < y j := fun j => by dsimp [y]; positivity
  let U : ℕ → ℕ → ℝ := fun i j => g (x i) (y j) / (1 - x (i + 1) - y (j + 1))
  let D : ℕ → ℕ → ℝ := fun i j => g (x (i + 1)) (y (j + 1)) / (1 - x i - y j)
  let w₁ : ℕ → ℝ := fun i => Real.log (x (i + 1) / x i)
  let w₂ : ℕ → ℝ := fun j => Real.log (y (j + 1) / y j)
  let W₁ : ℕ → ℝ := fun i => ∑ p ∈ primeBinY Y (x i) (x (i + 1)), (1 : ℝ) / ((p : ℝ) - 2)
  let W₂ : ℕ → ℝ := fun j => ∑ p ∈ primeBinY Y (y j) (y (j + 1)), (1 : ℝ) / ((p : ℝ) - 2)
  have hw₁_nn : ∀ i, 0 ≤ w₁ i := fun i =>
    Real.log_nonneg ((one_le_div (hx_pos i)).mpr (hx_step i))
  have hw₂_nn : ∀ j, 0 ≤ w₂ j := fun j =>
    Real.log_nonneg ((one_le_div (hy_pos j)).mpr (hy_step j))
  have hw₁_le : ∀ i < L, w₁ i ≤ 5 / (L : ℝ) := fun i _ => by
    have hstep : x (i + 1) = x i + h₁ := by dsimp [x]; push_cast; ring
    have h1 : w₁ i ≤ h₁ / a₁ := by
      dsimp [w₁]; rw [hstep]
      exact log_div_step_le (by linarith) (by dsimp [x]; nlinarith) hh₁_pos.le
    calc w₁ i ≤ h₁ / a₁ := h1
      _ ≤ (1 / (L : ℝ)) / (1 / 5) := div_le_div₀ (by positivity) hh₁_le (by norm_num) ha₁
      _ = 5 / (L : ℝ) := by ring
  have hw₂_le : ∀ j < L, w₂ j ≤ 5 / (L : ℝ) := fun j _ => by
    have hstep : y (j + 1) = y j + h₂ := by dsimp [y]; push_cast; ring
    have h1 : w₂ j ≤ h₂ / a₂ := by
      dsimp [w₂]; rw [hstep]
      exact log_div_step_le (by linarith) (by dsimp [y]; nlinarith) hh₂_pos.le
    calc w₂ j ≤ h₂ / a₂ := h1
      _ ≤ (1 / (L : ℝ)) / (1 / 5) := div_le_div₀ (by positivity) hh₂_le (by norm_num) ha₂
      _ = 5 / (L : ℝ) := by ring
  have hU_bd : ∀ i < L, ∀ j < L, 0 ≤ U i j ∧ U i j ≤ 5 * M := fun i hi j hj => by
    have h1 := hg_bd _ (hx_mem i hi.le) _ (hy_mem j hj.le)
    have hden : 1 / 5 ≤ 1 - x (i + 1) - y (j + 1) := by
      have := (hx_mem (i + 1) hi).2; have := (hy_mem (j + 1) hj).2; linarith
    refine ⟨div_nonneg h1.1 (by linarith), ?_⟩
    calc U i j ≤ M / (1 / 5) := div_le_div₀ hM.le h1.2 (by norm_num) hden
      _ = 5 * M := by ring
  have hsum_le_U := rect_sum_le_U (N := N) (d := d) ha₁ hab₁ ha₂ hab₂ hb12 hL_pos
    hYgt1 hY5_4 hg_bd hg_t hg_u
  have hMert_step :
      ∑ i ∈ Finset.range L, ∑ j ∈ Finset.range L, U i j * (W₁ i * W₂ j) ≤
        (∑ i ∈ Finset.range L, ∑ j ∈ Finset.range L, U i j * (w₁ i * w₂ j)) + ε / 2 := by
    have hdiff : ∑ i ∈ Finset.range L, ∑ j ∈ Finset.range L, U i j * (W₁ i * W₂ j) ≤
        ∑ i ∈ Finset.range L, ∑ j ∈ Finset.range L,
          (U i j * (w₁ i * w₂ j) + (5 * M) * (11 * η)) := by
      refine Finset.sum_le_sum fun i hi => Finset.sum_le_sum fun j hj => ?_
      have hiL : i < L := Finset.mem_range.mp hi
      have hjL : j < L := Finset.mem_range.mp hj
      have hW₁_le : W₁ i ≤ w₁ i + η := hbin_wt (x i) (x (i + 1))
        (ha₁.trans (hx_mem i hiL.le).1) (hx_step i) (by linarith [(hx_mem (i + 1) hiL).2])
      have hW₂_le : W₂ j ≤ w₂ j + η := hbin_wt (y j) (y (j + 1))
        (ha₂.trans (hy_mem j hjL.le).1) (hy_step j) (by linarith [(hy_mem (j + 1) hjL).2])
      have hW₂_nn : 0 ≤ W₂ j := Finset.sum_nonneg fun p hp => by
        have hp4 : (4 : ℝ) ≤ (p : ℝ) :=
          hY5_4.trans ((Real.rpow_le_rpow_of_exponent_le hYgt1.le
            (ha₂.trans (hy_mem j hjL.le).1)).trans (mem_primeBinY_iff.mp hp).2.1)
        exact div_nonneg zero_le_one (by linarith)
      have hw₁5 : w₁ i ≤ 5 := (hw₁_le i hiL).trans (div_le_self (by norm_num) hL_ge1)
      have hw₂5 : w₂ j ≤ 5 := (hw₂_le j hjL).trans (div_le_self (by norm_num) hL_ge1)
      have hprod_le : W₁ i * W₂ j ≤ w₁ i * w₂ j + 11 * η := by
        have h1 : W₁ i * W₂ j ≤ (w₁ i + η) * (w₂ j + η) :=
          mul_le_mul hW₁_le hW₂_le hW₂_nn (by linarith [hw₁_nn i])
        nlinarith only [h1, hw₁5, hw₂5, hη0, hη1]
      have hU := hU_bd i hiL j hjL
      nlinarith only [hprod_le, hU.1, hU.2, hη0]
    refine hdiff.trans ?_
    simp_rw [Finset.sum_add_distrib]
    have hcnt : ∑ _i ∈ Finset.range L, ∑ _j ∈ Finset.range L, (5 * M) * (11 * η) =
        (L : ℝ) ^ 2 * (5 * M) * (11 * η) := by
      simp [nsmul_eq_mul]; ring
    linarith
  have hUD_step := rect_UD_gap_le ha₁ hab₁ ha₂ hab₂ hb12 hM hL_pos hg_bd hg_t hg_u
  have hInt_step := rect_lower_sum_le_integral ha₁ hab₁ ha₂ hab₂ hb12 hL_pos hg_bd hg_t hg_u hOuter_cont
  linarith

/-- Helper: triangle Riemann upper-minus-lower difference bound. -/
private lemma tri_UD_gap_le {a b M : ℝ} {L : ℕ} {g : ℝ → ℝ → ℝ}
    (ha : 1 / 5 ≤ a) (hab : a < b) (hb : 2 * b ≤ 4 / 5) (hM : 0 < M) (hL_pos : 0 < L)
    (hg_bd : ∀ t ∈ Set.Icc a b, ∀ u ∈ Set.Icc t b, 0 ≤ g t u ∧ g t u ≤ M)
    (hg_t : ∀ t₁ t₂ u, a ≤ t₁ → t₁ ≤ t₂ → t₂ ≤ u → u ≤ b → g t₂ u ≤ g t₁ u)
    (hg_u : ∀ t u₁ u₂, a ≤ t → t ≤ u₁ → u₁ ≤ u₂ → u₂ ≤ b → g t u₂ ≤ g t u₁) :
    let h := (b - a) / (L : ℝ)
    let x := fun i : ℕ => a + (i : ℝ) * h
    let U := fun i j => g (x i) (x j) / (1 - x (i + 1) - x (j + 1))
    let D := fun i j => g (x (i + 1)) (x (j + 1)) / (1 - x i - x j)
    let w := fun i => Real.log (x (i + 1) / x i)
    (∑ i ∈ Finset.range L, ∑ j ∈ Finset.Ico (i + 1) L, U i j * (w i * w j)) -
      (∑ i ∈ Finset.range L, ∑ j ∈ Finset.Ico (i + 1) L, D i j * (w i * w j)) ≤
      450 * M / (L : ℝ) := by
  intro h x U D w
  have hLR : (0 : ℝ) < (L : ℝ) := by exact_mod_cast hL_pos
  have hh_pos : 0 < h := div_pos (by linarith) hLR
  have hh_le : h ≤ 1 / (L : ℝ) := div_le_div_of_nonneg_right (by linarith) hLR.le
  have hx0 : x 0 = a := by simp [x]
  have hxL : x L = b := by dsimp [x, h]; field_simp [hLR.ne']; ring
  have hx_step : ∀ i, x i ≤ x (i + 1) := fun i => by dsimp [x]; push_cast; linarith
  have hx_mono : Monotone x := monotone_nat_of_le_succ hx_step
  have hx_mem : ∀ i ≤ L, x i ∈ Set.Icc a b := fun i hi => by
    have hiR : (i : ℝ) ≤ (L : ℝ) := by exact_mod_cast hi
    exact ⟨by dsimp [x]; nlinarith, by rw [← hxL]; dsimp [x]; nlinarith⟩
  have hx_pos : ∀ i, 0 < x i := fun i => by dsimp [x]; positivity
  have hw_nn : ∀ i, 0 ≤ w i := fun i => Real.log_nonneg ((one_le_div (hx_pos i)).mpr (hx_step i))
  have hw_le : ∀ i < L, w i ≤ 5 / (L : ℝ) := fun i _ => by
    have hstep : x (i + 1) = x i + h := by dsimp [x]; push_cast; ring
    have h1 : w i ≤ h / a := by
      dsimp [w]; rw [hstep]
      exact log_div_step_le (by linarith) (by dsimp [x]; nlinarith) hh_pos.le
    calc w i ≤ h / a := h1
      _ ≤ (1 / (L : ℝ)) / (1 / 5) := div_le_div₀ (by positivity) hh_le (by norm_num) ha
      _ = 5 / (L : ℝ) := by ring
  simp_rw [← Finset.sum_sub_distrib, ← sub_mul]
  have hpw : ∀ i ∈ Finset.range L, ∀ j ∈ Finset.Ico (i + 1) L,
      (U i j - D i j) * (w i * w j) ≤
        (125 / (L : ℝ) ^ 2) * (g (x i) (x j) - g (x (i + 1)) (x (j + 1))) +
        (50 * M / (L : ℝ)) * (w i * w j) := fun i hi j hj => by
    have hiL : i < L := Finset.mem_range.mp hi
    rcases Finset.mem_Ico.mp hj with ⟨hij, hjL⟩
    have hg_diff_nn : 0 ≤ g (x i) (x j) - g (x (i + 1)) (x (j + 1)) := by
      have h1 := hg_t (x i) (x (i + 1)) (x j) (hx_mem i hiL.le).1 (hx_step i)
        (hx_mono hij) (hx_mem j hjL.le).2
      have h2 := hg_u (x (i + 1)) (x j) (x (j + 1)) (hx_mem (i + 1) hiL).1
        (hx_mono hij) (hx_step j) (hx_mem (j + 1) hjL).2
      linarith
    have hd1 : 1 / 5 ≤ 1 - x (i + 1) - x (j + 1) := by
      have := (hx_mem (i + 1) hiL).2; have := (hx_mem (j + 1) hjL).2; linarith
    have hd0 : 1 / 5 ≤ 1 - x i - x j := by
      have := hx_step i; have := hx_step j; linarith
    have hden_diff : 1 / (1 - x (i + 1) - x (j + 1)) - 1 / (1 - x i - x j) ≤ 50 / (L : ℝ) := by
      have hstep_x : x (i + 1) - x i = h := by dsimp [x]; push_cast; ring
      have hstep_y : x (j + 1) - x j = h := by dsimp [x]; push_cast; ring
      have hrew : 1 / (1 - x (i + 1) - x (j + 1)) - 1 / (1 - x i - x j) =
          (2 * h) / ((1 - x (i + 1) - x (j + 1)) * (1 - x i - x j)) := by
        field_simp [show 1 - x (i + 1) - x (j + 1) ≠ 0 by linarith,
          show 1 - x i - x j ≠ 0 by linarith]
        linarith
      rw [hrew]
      have h2h : 2 * h ≤ 2 / (L : ℝ) := by
        have : 2 * (1 / (L : ℝ)) = 2 / (L : ℝ) := by ring
        linarith
      have hprod_ge : 1 / 25 ≤ (1 - x (i + 1) - x (j + 1)) * (1 - x i - x j) := by
        nlinarith only [hd1, hd0]
      calc (2 * h) / ((1 - x (i + 1) - x (j + 1)) * (1 - x i - x j))
          ≤ (2 / (L : ℝ)) / (1 / 25) := div_le_div₀ (by positivity) h2h (by norm_num) hprod_ge
        _ = 50 / (L : ℝ) := by ring
    have hUD_pw : U i j - D i j ≤
        5 * (g (x i) (x j) - g (x (i + 1)) (x (j + 1))) + 50 * M / (L : ℝ) := by
      have hrew : U i j - D i j =
          (g (x i) (x j) - g (x (i + 1)) (x (j + 1))) / (1 - x (i + 1) - x (j + 1)) +
          g (x (i + 1)) (x (j + 1)) *
            (1 / (1 - x (i + 1) - x (j + 1)) - 1 / (1 - x i - x j)) := by
        dsimp [U, D]; ring
      have h1 : (g (x i) (x j) - g (x (i + 1)) (x (j + 1))) / (1 - x (i + 1) - x (j + 1)) ≤
          5 * (g (x i) (x j) - g (x (i + 1)) (x (j + 1))) := by
        calc _ ≤ (g (x i) (x j) - g (x (i + 1)) (x (j + 1))) / (1 / 5) :=
              div_le_div_of_nonneg_left hg_diff_nn (by norm_num) hd1
          _ = _ := by ring
      have h2 : g (x (i + 1)) (x (j + 1)) *
            (1 / (1 - x (i + 1) - x (j + 1)) - 1 / (1 - x i - x j)) ≤ 50 * M / (L : ℝ) := by
        have hg1 := hg_bd _ (hx_mem (i + 1) hiL) _ ⟨hx_mono (by omega), (hx_mem (j + 1) hjL).2⟩
        have hdn_nn : 0 ≤ 1 / (1 - x (i + 1) - x (j + 1)) - 1 / (1 - x i - x j) := by
          have : 1 / (1 - x i - x j) ≤ 1 / (1 - x (i + 1) - x (j + 1)) :=
            one_div_le_one_div_of_le (by linarith) (by linarith [hx_step i, hx_step j])
          linarith
        calc _ ≤ M * (50 / (L : ℝ)) := mul_le_mul hg1.2 hden_diff hdn_nn hM.le
          _ = 50 * M / (L : ℝ) := by ring
      linarith
    have hw_prod_le : w i * w j ≤ 25 / (L : ℝ) ^ 2 := by
      calc w i * w j ≤ (5 / (L : ℝ)) * (5 / (L : ℝ)) :=
            mul_le_mul (hw_le i hiL) (hw_le j hjL) (hw_nn j) (by positivity)
        _ = 25 / (L : ℝ) ^ 2 := by ring
    have hmul := mul_le_mul_of_nonneg_right hUD_pw (mul_nonneg (hw_nn i) (hw_nn j))
    have hmul1 : 5 * (g (x i) (x j) - g (x (i + 1)) (x (j + 1))) * (w i * w j) ≤
        (125 / (L : ℝ) ^ 2) * (g (x i) (x j) - g (x (i + 1)) (x (j + 1))) := by
      calc _ ≤ 5 * (g (x i) (x j) - g (x (i + 1)) (x (j + 1))) * (25 / (L : ℝ) ^ 2) :=
            mul_le_mul_of_nonneg_left hw_prod_le (by linarith)
        _ = _ := by ring
    linarith
  refine (Finset.sum_le_sum fun i hi => Finset.sum_le_sum fun j hj => hpw i hi j hj).trans ?_
  have hrew_sum :
      ∑ i ∈ Finset.range L, ∑ j ∈ Finset.Ico (i + 1) L,
        ((125 / (L : ℝ) ^ 2) * (g (x i) (x j) - g (x (i + 1)) (x (j + 1))) +
          (50 * M / (L : ℝ)) * (w i * w j)) =
      (125 / (L : ℝ) ^ 2) * (∑ i ∈ Finset.range L, ∑ j ∈ Finset.Ico (i + 1) L,
        (g (x i) (x j) - g (x (i + 1)) (x (j + 1)))) +
      (50 * M / (L : ℝ)) * (∑ i ∈ Finset.range L, ∑ j ∈ Finset.Ico (i + 1) L, w i * w j) := by
    simp_rw [Finset.sum_add_distrib]
    congr 1
    · rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => by rw [Finset.mul_sum]
    · rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => by rw [Finset.mul_sum]
  rw [hrew_sum]
  have htele : ∑ i ∈ Finset.range L, ∑ j ∈ Finset.Ico (i + 1) L,
      (g (x i) (x j) - g (x (i + 1)) (x (j + 1))) ≤ 2 * (L : ℝ) * M := by
    have hsplit : ∑ i ∈ Finset.range L, ∑ j ∈ Finset.Ico (i + 1) L,
        (g (x i) (x j) - g (x (i + 1)) (x (j + 1))) =
      (∑ i ∈ Finset.range L, ∑ j ∈ Finset.Ico (i + 1) L, (g (x i) (x j) - g (x (i + 1)) (x j))) +
      (∑ i ∈ Finset.range L, ∑ j ∈ Finset.Ico (i + 1) L,
        (g (x (i + 1)) (x j) - g (x (i + 1)) (x (j + 1)))) := by
      simp_rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
    rw [hsplit]
    have h1 : ∑ i ∈ Finset.range L, ∑ j ∈ Finset.Ico (i + 1) L,
        (g (x i) (x j) - g (x (i + 1)) (x j)) ≤ (L : ℝ) * M := by
      have hswap : ∑ i ∈ Finset.range L, ∑ j ∈ Finset.Ico (i + 1) L,
            (g (x i) (x j) - g (x (i + 1)) (x j)) =
          ∑ j ∈ Finset.range L, ∑ i ∈ Finset.range j,
            (g (x i) (x j) - g (x (i + 1)) (x j)) := by
        have hL1 : ∀ i ∈ Finset.range L, ∑ j ∈ Finset.Ico (i + 1) L,
              (g (x i) (x j) - g (x (i + 1)) (x j)) =
            ∑ j ∈ Finset.range L, if i < j then g (x i) (x j) - g (x (i + 1)) (x j) else 0 :=
          fun i _ => by
            rw [← Finset.sum_filter]
            refine Finset.sum_congr ?_ fun _ _ => rfl
            ext j; simp only [Finset.mem_Ico, Finset.mem_filter, Finset.mem_range]; omega
        have hR1 : ∀ j ∈ Finset.range L, ∑ i ∈ Finset.range j,
              (g (x i) (x j) - g (x (i + 1)) (x j)) =
            ∑ i ∈ Finset.range L, if i < j then g (x i) (x j) - g (x (i + 1)) (x j) else 0 :=
          fun j hj => by
            have hjL : j < L := Finset.mem_range.mp hj
            rw [← Finset.sum_filter]
            refine Finset.sum_congr ?_ fun _ _ => rfl
            ext i; simp only [Finset.mem_filter, Finset.mem_range]; omega
        rw [Finset.sum_congr rfl hL1, Finset.sum_comm]
        exact Finset.sum_congr rfl fun j hj => (hR1 j hj).symm
      rw [hswap]
      calc _ = ∑ j ∈ Finset.range L, (g a (x j) - g (x j) (x j)) := by
            refine Finset.sum_congr rfl fun j _ => ?_
            rw [Finset.sum_range_sub' (fun i => g (x i) (x j)) j, hx0]
        _ ≤ ∑ _j ∈ Finset.range L, M := Finset.sum_le_sum fun j hj => by
            have hjL : j < L := Finset.mem_range.mp hj
            have h0 := hg_bd a ⟨le_rfl, hab.le⟩ (x j) (hx_mem j hjL.le)
            have hd := hg_bd (x j) (hx_mem j hjL.le) (x j) ⟨le_rfl, (hx_mem j hjL.le).2⟩
            linarith
        _ = (L : ℝ) * M := by simp [nsmul_eq_mul]
    have h2 : ∑ i ∈ Finset.range L, ∑ j ∈ Finset.Ico (i + 1) L,
        (g (x (i + 1)) (x j) - g (x (i + 1)) (x (j + 1))) ≤ (L : ℝ) * M := by
      calc _ = ∑ i ∈ Finset.range L, (g (x (i + 1)) (x (i + 1)) - g (x (i + 1)) b) := by
            refine Finset.sum_congr rfl fun i hi => ?_
            have hiL : i < L := Finset.mem_range.mp hi
            rw [Finset.sum_Ico_eq_sub (fun j => g (x (i + 1)) (x j) - g (x (i + 1)) (x (j + 1)))
              (by omega : i + 1 ≤ L),
              Finset.sum_range_sub' (fun j => g (x (i + 1)) (x j)) L,
              Finset.sum_range_sub' (fun j => g (x (i + 1)) (x j)) (i + 1), hxL]
            ring
        _ ≤ ∑ _i ∈ Finset.range L, M := Finset.sum_le_sum fun i hi => by
            have hiL : i < L := Finset.mem_range.mp hi
            have hd := hg_bd (x (i + 1)) (hx_mem (i + 1) hiL) (x (i + 1))
              ⟨le_rfl, (hx_mem (i + 1) hiL).2⟩
            have hb' := hg_bd (x (i + 1)) (hx_mem (i + 1) hiL) b ⟨(hx_mem (i + 1) hiL).2, le_rfl⟩
            linarith
        _ = (L : ℝ) * M := by simp [nsmul_eq_mul]
    linarith
  have hlog_w : ∑ i ∈ Finset.range L, w i ≤ 2 := by
    rw [sum_log_telescope hx_pos L, hx0, hxL]
    have hdiv : b / a ≤ 4 := by rw [div_le_iff₀ (by linarith)]; linarith
    exact (Real.log_le_log (div_pos (by linarith) (by linarith)) hdiv).trans log_four_lt_two.le
  have hw_sum : ∑ i ∈ Finset.range L, ∑ j ∈ Finset.Ico (i + 1) L, w i * w j ≤ 4 := by
    calc ∑ i ∈ Finset.range L, ∑ j ∈ Finset.Ico (i + 1) L, w i * w j
        ≤ ∑ i ∈ Finset.range L, ∑ j ∈ Finset.range L, w i * w j :=
          Finset.sum_le_sum fun i _ => Finset.sum_le_sum_of_subset_of_nonneg
            (fun j hj => Finset.mem_range.mpr (Finset.mem_Ico.mp hj).2)
            (fun j _ _ => mul_nonneg (hw_nn i) (hw_nn j))
      _ = (∑ i ∈ Finset.range L, w i) * (∑ j ∈ Finset.range L, w j) := by
          simp_rw [← Finset.mul_sum, ← Finset.sum_mul]
      _ ≤ 2 * 2 := mul_le_mul hlog_w hlog_w (Finset.sum_nonneg fun j _ => hw_nn j) (by norm_num)
      _ = 4 := by norm_num
  have ht1 : (125 / (L : ℝ) ^ 2) * ∑ i ∈ Finset.range L, ∑ j ∈ Finset.Ico (i + 1) L,
      (g (x i) (x j) - g (x (i + 1)) (x (j + 1))) ≤ 250 * M / (L : ℝ) := by
    calc _ ≤ (125 / (L : ℝ) ^ 2) * (2 * (L : ℝ) * M) :=
          mul_le_mul_of_nonneg_left htele (by positivity)
      _ = 250 * M / (L : ℝ) := by field_simp [hLR.ne']; ring
  have ht2 : (50 * M / (L : ℝ)) * ∑ i ∈ Finset.range L, ∑ j ∈ Finset.Ico (i + 1) L, w i * w j ≤
      200 * M / (L : ℝ) := by
    calc _ ≤ (50 * M / (L : ℝ)) * 4 := mul_le_mul_of_nonneg_left hw_sum (by positivity)
      _ = 200 * M / (L : ℝ) := by ring
  have h450 : 250 * M / (L : ℝ) + 200 * M / (L : ℝ) = 450 * M / (L : ℝ) := by ring
  linarith

/-- Helper: triangle Riemann lower-sum vs iterated integral bound. -/
private lemma tri_lower_sum_le_integral {a b M : ℝ} {L : ℕ} {g : ℝ → ℝ → ℝ}
    (ha : 1 / 5 ≤ a) (hab : a < b) (hb : 2 * b ≤ 4 / 5) (hL_pos : 0 < L)
    (hg_bd : ∀ t ∈ Set.Icc a b, ∀ u ∈ Set.Icc t b, 0 ≤ g t u ∧ g t u ≤ M)
    (hg_t : ∀ t₁ t₂ u, a ≤ t₁ → t₁ ≤ t₂ → t₂ ≤ u → u ≤ b → g t₂ u ≤ g t₁ u)
    (hg_u : ∀ t u₁ u₂, a ≤ t → t ≤ u₁ → u₁ ≤ u₂ → u₂ ≤ b → g t u₂ ≤ g t u₁)
    (hOuter_cont : ContinuousOn (fun t => ∫ u in t..b, g t u / (u * (1 - t - u))) (Set.Icc a b)) :
    let h := (b - a) / (L : ℝ)
    let x := fun i : ℕ => a + (i : ℝ) * h
    let D := fun i j => g (x (i + 1)) (x (j + 1)) / (1 - x i - x j)
    let w := fun i => Real.log (x (i + 1) / x i)
    ∑ i ∈ Finset.range L, ∑ j ∈ Finset.Ico (i + 1) L, D i j * (w i * w j) ≤
      ∫ t in a..b, (1 / t) * ∫ u in t..b, g t u / (u * (1 - t - u)) := by
  intro h x D w
  have hLR : (0 : ℝ) < (L : ℝ) := by exact_mod_cast hL_pos
  have hh_pos : 0 < h := div_pos (by linarith) hLR
  have hx0 : x 0 = a := by simp [x]
  have hxL : x L = b := by dsimp [x, h]; field_simp [hLR.ne']; ring
  have hx_step : ∀ i, x i ≤ x (i + 1) := fun i => by dsimp [x]; push_cast; linarith
  have hx_mono : Monotone x := monotone_nat_of_le_succ hx_step
  have hx_mem : ∀ i ≤ L, x i ∈ Set.Icc a b := fun i hi => by
    have hiR : (i : ℝ) ≤ (L : ℝ) := by exact_mod_cast hi
    exact ⟨by dsimp [x]; nlinarith, by rw [← hxL]; dsimp [x]; nlinarith⟩
  have hx_pos : ∀ i, 0 < x i := fun i => by dsimp [x]; positivity
  have houter_cont' : ContinuousOn
      (fun t => (1 / t) * ∫ u in t..b, g t u / (u * (1 - t - u))) (Set.Icc a b) :=
    (continuousOn_const.div continuousOn_id fun t ht => by
      change t ≠ 0; linarith [ha, ht.1]).mul hOuter_cont
  have hpart := intervalIntegral_sum_partition_1978 (t := x)
    (g := fun t => (1 / t) * ∫ u in t..b, g t u / (u * (1 - t - u))) L (fun i hi => by
      refine (houter_cont'.mono ?_).intervalIntegrable
      rw [Set.uIcc_of_le (hx_step i)]
      exact Set.Icc_subset_Icc (hx_mem i hi.le).1 (hx_mem (i + 1) hi).2)
  rw [hx0, hxL] at hpart
  rw [hpart]
  refine Finset.sum_le_sum fun i hi => ?_
  have hiL : i < L := Finset.mem_range.mp hi
  set c_i : ℝ := ∑ j ∈ Finset.Ico (i + 1) L, D i j * w j
  have hlhs : ∑ j ∈ Finset.Ico (i + 1) L, D i j * (w i * w j) =
      ∫ t in (x i)..(x (i + 1)), (1 / t) * c_i := by
    have heq1 : ∑ j ∈ Finset.Ico (i + 1) L, D i j * (w i * w j) = c_i * w i := by
      dsimp [c_i]; rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun j _ => by ring
    rw [heq1]; dsimp [w]
    rw [← integral_one_div_eq_log_div_1978 (hx_pos i) (hx_step i),
      ← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun t _ => by ring
  rw [hlhs]
  have hi_lhs : IntervalIntegrable (fun t => (1 / t) * c_i) volume (x i) (x (i + 1)) := by
    refine ((continuousOn_const.div continuousOn_id fun t ht => ?_).mul
      continuousOn_const).intervalIntegrable
    rw [Set.uIcc_of_le (hx_step i)] at ht; exact (lt_of_lt_of_le (hx_pos i) ht.1).ne'
  have hi_rhs : IntervalIntegrable
      (fun t => (1 / t) * ∫ u in t..b, g t u / (u * (1 - t - u))) volume (x i) (x (i + 1)) := by
    refine (houter_cont'.mono ?_).intervalIntegrable
    rw [Set.uIcc_of_le (hx_step i)]
    exact Set.Icc_subset_Icc (hx_mem i hiL.le).1 (hx_mem (i + 1) hiL).2
  refine intervalIntegral.integral_mono_on (hx_step i) hi_lhs hi_rhs fun t ht => ?_
  have ht_mem : t ∈ Set.Icc a b :=
    ⟨(hx_mem i hiL.le).1.trans ht.1, ht.2.trans (hx_mem (i + 1) hiL).2⟩
  refine mul_le_mul_of_nonneg_left ?_ (div_nonneg zero_le_one (lt_of_lt_of_le (hx_pos i) ht.1).le)
  have hinner_int : ∀ c₁ c₂ : ℝ, t ≤ c₁ → c₁ ≤ c₂ → c₂ ≤ b →
      IntervalIntegrable (fun u => g t u / (u * (1 - t - u))) volume c₁ c₂ := fun c₁ c₂ hc₁ h12 hc₂ => by
    have hanti : AntitoneOn (fun u => g t u) (Set.Icc c₁ c₂) := fun u₁ hu₁ u₂ hu₂ hu12 =>
      hg_u t u₁ u₂ ht_mem.1 (hc₁.trans hu₁.1) hu12 (hu₂.2.trans hc₂)
    have hcont : ContinuousOn (fun u => (u * (1 - t - u))⁻¹) (Set.Icc c₁ c₂) :=
      (continuousOn_id.mul (continuousOn_const.sub continuousOn_id)).inv₀ fun u hu => by
        change u * (1 - t - u) ≠ 0
        exact mul_ne_zero (by linarith [ht_mem.1, hc₁, hu.1]) (by linarith [ht_mem.2, hc₂, hu.2])
    exact (intervalIntegrable_antitone_mul_continuousOn h12 hanti hcont).congr
      fun u _ => (div_eq_mul_inv _ _).symm
  have hsplit_t : (∫ u in t..b, g t u / (u * (1 - t - u))) =
      (∫ u in t..(x (i + 1)), g t u / (u * (1 - t - u))) +
      ∫ u in (x (i + 1))..b, g t u / (u * (1 - t - u)) :=
    (intervalIntegral.integral_add_adjacent_intervals
      (hinner_int t (x (i + 1)) le_rfl ht.2 (hx_mem (i + 1) hiL).2)
      (hinner_int (x (i + 1)) b ht.2 (hx_mem (i + 1) hiL).2 le_rfl)).symm
  have hfirst_nn : 0 ≤ ∫ u in t..(x (i + 1)), g t u / (u * (1 - t - u)) :=
    intervalIntegral.integral_nonneg ht.2 fun u hu =>
      div_nonneg (hg_bd t ht_mem u ⟨hu.1, hu.2.trans (hx_mem (i + 1) hiL).2⟩).1
        (mul_nonneg (by linarith [ht_mem.1, hu.1]) (by linarith [ht_mem.2, (hx_mem (i + 1) hiL).2, hu.2]))
  have hpart_tail : ∫ u in (x (i + 1))..b, g t u / (u * (1 - t - u)) =
      ∑ j ∈ Finset.Ico (i + 1) L, ∫ u in (x j)..(x (j + 1)), g t u / (u * (1 - t - u)) := by
    let t' : ℕ → ℝ := fun m => x (i + 1 + m)
    have hpt := intervalIntegral_sum_partition_1978 (t := t')
      (g := fun u => g t u / (u * (1 - t - u))) (L - (i + 1)) (fun m hm => by
        dsimp [t']
        rw [show i + 1 + (m + 1) = (i + 1 + m) + 1 by omega]
        exact hinner_int _ _ (ht.2.trans (hx_mono (by omega))) (hx_step _)
          (hx_mem _ (by omega)).2)
    have ht0 : t' 0 = x (i + 1) := by simp [t']
    have htL : t' (L - (i + 1)) = b := by
      dsimp [t']; rw [show i + 1 + (L - (i + 1)) = L by omega, hxL]
    rw [ht0, htL] at hpt
    rw [hpt]
    refine Finset.sum_bij (fun m _ => i + 1 + m) ?_ ?_ ?_ ?_
    · intro m hm; exact Finset.mem_Ico.mpr ⟨by omega, by have := Finset.mem_range.mp hm; omega⟩
    · intro m₁ _ m₂ _ heq; omega
    · intro j hj
      rcases Finset.mem_Ico.mp hj with ⟨h1, h2⟩
      exact ⟨j - (i + 1), Finset.mem_range.mpr (by omega), by omega⟩
    · intro m _; rfl
  have htail_ge : c_i ≤ ∫ u in (x (i + 1))..b, g t u / (u * (1 - t - u)) := by
    rw [hpart_tail]
    refine Finset.sum_le_sum fun j hj => ?_
    rcases Finset.mem_Ico.mp hj with ⟨hij, hjL⟩
    have hDj_eq : D i j * w j = ∫ u in (x j)..(x (j + 1)), D i j * (1 / u) := by
      rw [intervalIntegral.integral_const_mul,
        integral_one_div_eq_log_div_1978 (hx_pos j) (hx_step j)]
    rw [hDj_eq]
    have hi_d : IntervalIntegrable (fun u => D i j * (1 / u)) volume (x j) (x (j + 1)) := by
      refine (continuousOn_const.mul
        (continuousOn_const.div continuousOn_id fun u hu => ?_)).intervalIntegrable
      rw [Set.uIcc_of_le (hx_step j)] at hu; exact (lt_of_lt_of_le (hx_pos j) hu.1).ne'
    refine intervalIntegral.integral_mono_on (hx_step j) hi_d
      (hinner_int (x j) (x (j + 1)) (ht.2.trans (hx_mono hij)) (hx_step j)
        (hx_mem (j + 1) hjL).2) fun u hu => ?_
    have htu : t ≤ u := (ht.2.trans (hx_mono hij)).trans hu.1
    have hg_ge : g (x (i + 1)) (x (j + 1)) ≤ g t u :=
      (hg_u (x (i + 1)) u (x (j + 1)) (hx_mem (i + 1) hiL).1
        ((hx_mono hij).trans hu.1) hu.2 (hx_mem (j + 1) hjL).2).trans
        (hg_t t (x (i + 1)) u ht_mem.1 ht.2 ((hx_mono hij).trans hu.1)
          (hu.2.trans (hx_mem (j + 1) hjL).2))
    have hden_ge : 1 - t - u ≤ 1 - x i - x j := by linarith [ht.1, hu.1]
    have hden_pos : 0 < 1 - t - u := by linarith [ht_mem.2, (hx_mem (j + 1) hjL).2, hu.2]
    have h1 : D i j ≤ g t u / (1 - t - u) :=
      div_le_div₀ (hg_bd t ht_mem u ⟨htu, hu.2.trans (hx_mem (j + 1) hjL).2⟩).1 hg_ge hden_pos hden_ge
    have hu_pos : 0 < u := lt_of_lt_of_le (hx_pos j) hu.1
    calc D i j * (1 / u) ≤ (g t u / (1 - t - u)) * (1 / u) :=
          mul_le_mul_of_nonneg_right h1 (div_nonneg zero_le_one hu_pos.le)
      _ = g t u / (u * (1 - t - u)) := by simp only [div_eq_mul_inv, mul_inv]; ring
  linarith

/-- Uniform 2D prime-sum-to-integral upper bound on a triangle `{a ≤ t ≤ u ≤ b}`
for any nonnegative bounded coordinatewise-antitone kernel `g`. -/
theorem twoPrime_sum_tri_upper {α a b M ε : ℝ}
    (hα : 0 < α) (ha : 1 / 5 ≤ a) (hab : a < b) (hb : 2 * b ≤ 4 / 5) (hM : 0 < M) (hε : 0 < ε) :
    ∃ N₀ : ℕ, 4 ≤ N₀ ∧ ∀ N d : ℕ, ∀ Y : ℝ, ∀ g : ℝ → ℝ → ℝ,
      N₀ ≤ N → 1 ≤ d → d ≤ N → (N : ℝ) ^ α ≤ Y → Y ≤ (N : ℝ) →
      (∀ t ∈ Set.Icc a b, ∀ u ∈ Set.Icc t b, 0 ≤ g t u ∧ g t u ≤ M) →
      (∀ t₁ t₂ u, a ≤ t₁ → t₁ ≤ t₂ → t₂ ≤ u → u ≤ b → g t₂ u ≤ g t₁ u) →
      (∀ t u₁ u₂, a ≤ t → t ≤ u₁ → u₁ ≤ u₂ → u₂ ≤ b → g t u₂ ≤ g t u₁) →
      ContinuousOn (fun t => ∫ u in t..b, g t u / (u * (1 - t - u))) (Set.Icc a b) →
      ∑ p₁ ∈ siftBand N d (Y ^ a) (Y ^ b),
        ∑ p₂ ∈ (siftBand N d (Y ^ a) (Y ^ b)).filter (p₁ < ·),
          g (Real.log (p₁ : ℝ) / Real.log Y) (Real.log (p₂ : ℝ) / Real.log Y) /
            (((p₁ : ℝ) - 2) * ((p₂ : ℝ) - 2) *
              (1 - Real.log (p₁ : ℝ) / Real.log Y - Real.log (p₂ : ℝ) / Real.log Y)) ≤
        (∫ t in a..b, (1 / t) * ∫ u in t..b, g t u / (u * (1 - t - u))) + ε := by
  set L : ℕ := max 1 (Nat.ceil (1500 * M / ε) + 1)
  have hL_pos : 0 < L := Nat.lt_of_lt_of_le Nat.one_pos (le_max_left _ _)
  have hLR : (0 : ℝ) < (L : ℝ) := by exact_mod_cast hL_pos
  have hL_ge1 : (1 : ℝ) ≤ (L : ℝ) := by exact_mod_cast hL_pos
  have hL_bd : 630 * M / (L : ℝ) ≤ ε / 2 := by
    have hgt : 1500 * M / ε < (L : ℝ) := by
      have h1 : Nat.ceil (1500 * M / ε) + 1 ≤ L := le_max_right _ _
      have h2 := Nat.le_ceil (1500 * M / ε)
      have h3 : (Nat.ceil (1500 * M / ε) : ℝ) + 1 ≤ (L : ℝ) := by exact_mod_cast h1
      linarith
    have hmul : 1500 * M < (L : ℝ) * ε := (div_lt_iff₀ hε).mp hgt
    rw [div_le_div_iff₀ hLR (by norm_num : (0 : ℝ) < 2)]
    linarith
  set η : ℝ := min (1 / (L : ℝ)) (ε / (150 * (L : ℝ) ^ 2 * M))
  have hη0 : 0 < η := lt_min (by positivity) (by positivity)
  have hη_L : η ≤ 1 / (L : ℝ) := min_le_left _ _
  have hη1 : η ≤ 1 := hη_L.trans (div_le_one_of_le₀ hL_ge1 hLR.le)
  have hη_bd : (L : ℝ) ^ 2 * (5 * M) * (11 * η) ≤ ε / 2 := by
    have h1 : η ≤ ε / (150 * (L : ℝ) ^ 2 * M) := min_le_right _ _
    have h2 : (L : ℝ) ^ 2 * (5 * M) * (11 * η) ≤
        (L : ℝ) ^ 2 * (5 * M) * (11 * (ε / (150 * (L : ℝ) ^ 2 * M))) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h1 (by norm_num)) (by positivity)
    have h3 : (L : ℝ) ^ 2 * (5 * M) * (11 * (ε / (150 * (L : ℝ) ^ 2 * M))) = (11 / 30) * ε := by
      field_simp [hLR.ne', hM.ne']; ring
    linarith
  obtain ⟨N₀, hN₀4, hbin_all⟩ := exists_bin_weight_upper hα hη0 hη1
  refine ⟨N₀, hN₀4, fun N d Y g hN _ _ hY _ hg_bd hg_t hg_u hOuter_cont => ?_⟩
  obtain ⟨hY5_4, hbin_wt⟩ := hbin_all N hN Y hY
  have hN4 : 4 ≤ N := hN₀4.trans hN
  have hNgt1 : (1 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 1 < N)
  have hYgt1 : 1 < Y := lt_of_lt_of_le (Real.one_lt_rpow hNgt1 hα) hY
  have hlogY : 0 < Real.log Y := Real.log_pos hYgt1
  set h : ℝ := (b - a) / (L : ℝ)
  have hh_pos : 0 < h := div_pos (by linarith) hLR
  have hh_le : h ≤ 1 / (L : ℝ) := div_le_div_of_nonneg_right (by linarith) hLR.le
  let x : ℕ → ℝ := fun i => a + (i : ℝ) * h
  have hx0 : x 0 = a := by simp [x]
  have hxL : x L = b := by dsimp [x, h]; field_simp [hLR.ne']; ring
  have hx_step : ∀ i, x i ≤ x (i + 1) := fun i => by dsimp [x]; push_cast; linarith
  have hx_mono : Monotone x := monotone_nat_of_le_succ hx_step
  have hx_mem : ∀ i ≤ L, x i ∈ Set.Icc a b := fun i hi => by
    have hiR : (i : ℝ) ≤ (L : ℝ) := by exact_mod_cast hi
    exact ⟨by dsimp [x]; nlinarith, by rw [← hxL]; dsimp [x]; nlinarith⟩
  have hx_pos : ∀ i, 0 < x i := fun i => by dsimp [x]; positivity
  let U : ℕ → ℕ → ℝ := fun i j => g (x i) (x j) / (1 - x (i + 1) - x (j + 1))
  let D : ℕ → ℕ → ℝ := fun i j => g (x (i + 1)) (x (j + 1)) / (1 - x i - x j)
  let w : ℕ → ℝ := fun i => Real.log (x (i + 1) / x i)
  let W : ℕ → ℝ := fun i => ∑ p ∈ primeBinY Y (x i) (x (i + 1)), (1 : ℝ) / ((p : ℝ) - 2)
  have hw_nn : ∀ i, 0 ≤ w i := fun i =>
    Real.log_nonneg ((one_le_div (hx_pos i)).mpr (hx_step i))
  have hw_le : ∀ i < L, w i ≤ 5 / (L : ℝ) := fun i _ => by
    have hstep : x (i + 1) = x i + h := by dsimp [x]; push_cast; ring
    have h1 : w i ≤ h / a := by
      dsimp [w]; rw [hstep]
      exact log_div_step_le (by linarith) (by dsimp [x]; nlinarith) hh_pos.le
    calc w i ≤ h / a := h1
      _ ≤ (1 / (L : ℝ)) / (1 / 5) := div_le_div₀ (by positivity) hh_le (by norm_num) ha
      _ = 5 / (L : ℝ) := by ring
  have hW_nn : ∀ i < L, 0 ≤ W i := fun i hi => Finset.sum_nonneg fun p hp => by
    have hp4 : (4 : ℝ) ≤ (p : ℝ) :=
      hY5_4.trans ((Real.rpow_le_rpow_of_exponent_le hYgt1.le
        (ha.trans (hx_mem i hi.le).1)).trans (mem_primeBinY_iff.mp hp).2.1)
    exact div_nonneg zero_le_one (by linarith)
  have hW_le : ∀ i < L, W i ≤ w i + η := fun i hi =>
    hbin_wt (x i) (x (i + 1)) (ha.trans (hx_mem i hi.le).1) (hx_step i)
      (by linarith [(hx_mem (i + 1) hi).2])
  have hU_bd : ∀ i < L, ∀ j ∈ Finset.Ico (i + 1) L, 0 ≤ U i j ∧ U i j ≤ 5 * M := fun i hi j hj => by
    rcases Finset.mem_Ico.mp hj with ⟨hij, hjL⟩
    have h1 := hg_bd _ (hx_mem i hi.le) _ ⟨hx_mono (by omega), (hx_mem j hjL.le).2⟩
    have hden : 1 / 5 ≤ 1 - x (i + 1) - x (j + 1) := by
      have := (hx_mem (i + 1) hi).2; have := (hx_mem (j + 1) hjL).2; linarith
    refine ⟨div_nonneg h1.1 (by linarith), ?_⟩
    calc U i j ≤ M / (1 / 5) := div_le_div₀ hM.le h1.2 (by norm_num) hden
      _ = 5 * M := by ring
  let F : ℕ → ℕ → ℝ := fun p₁ p₂ =>
    g (Real.log (p₁ : ℝ) / Real.log Y) (Real.log (p₂ : ℝ) / Real.log Y) /
      (((p₁ : ℝ) - 2) * ((p₂ : ℝ) - 2) *
        (1 - Real.log (p₁ : ℝ) / Real.log Y - Real.log (p₂ : ℝ) / Real.log Y))
  have hF_nn : ∀ p₁ ∈ primeBinY Y a b, ∀ p₂ ∈ primeBinY Y a b, p₁ ≤ p₂ → 0 ≤ F p₁ p₂ :=
    fun p₁ hp₁ p₂ hp₂ h12 => by
      have ht := log_div_log_mem_Ico_of_mem_primeBinY hYgt1 hp₁
      have hu := log_div_log_mem_Ico_of_mem_primeBinY hYgt1 hp₂
      have htu : Real.log (p₁ : ℝ) / Real.log Y ≤ Real.log (p₂ : ℝ) / Real.log Y :=
        div_le_div_of_nonneg_right
          (Real.log_le_log (by exact_mod_cast (mem_primeBinY_iff.mp hp₁).1.pos) (by exact_mod_cast h12))
          hlogY.le
      have hg0 := (hg_bd _ ⟨ht.1, ht.2.le⟩ _ ⟨htu, hu.2.le⟩).1
      have hp₁4 : (4 : ℝ) ≤ (p₁ : ℝ) :=
        hY5_4.trans ((Real.rpow_le_rpow_of_exponent_le hYgt1.le ha).trans (mem_primeBinY_iff.mp hp₁).2.1)
      have hp₂4 : (4 : ℝ) ≤ (p₂ : ℝ) :=
        hY5_4.trans ((Real.rpow_le_rpow_of_exponent_le hYgt1.le ha).trans (mem_primeBinY_iff.mp hp₂).2.1)
      exact div_nonneg hg0 (mul_nonneg (mul_nonneg (by linarith) (by linarith)) (by linarith))
  have hsum_le_diag_U :
      ∑ p₁ ∈ siftBand N d (Y ^ a) (Y ^ b),
        ∑ p₂ ∈ (siftBand N d (Y ^ a) (Y ^ b)).filter (p₁ < ·), F p₁ p₂ ≤
      (180 * M / (L : ℝ)) +
        ∑ i ∈ Finset.range L, ∑ j ∈ Finset.Ico (i + 1) L, U i j * (W i * W j) := by
    have hstep1 :
        ∑ p₁ ∈ siftBand N d (Y ^ a) (Y ^ b),
          ∑ p₂ ∈ (siftBand N d (Y ^ a) (Y ^ b)).filter (p₁ < ·), F p₁ p₂ ≤
        ∑ p₁ ∈ primeBinY Y a b,
          ∑ p₂ ∈ (primeBinY Y a b).filter (p₁ < ·), F p₁ p₂ := by
      refine (Finset.sum_le_sum fun p₁ hp₁ =>
        Finset.sum_le_sum_of_subset_of_nonneg
          (Finset.filter_subset_filter _ siftBand_subset_primeBinY) fun p₂ hp₂ _ =>
            hF_nn p₁ (siftBand_subset_primeBinY hp₁) p₂ (Finset.mem_filter.mp hp₂).1
              (Finset.mem_filter.mp hp₂).2.le).trans ?_
      exact Finset.sum_le_sum_of_subset_of_nonneg siftBand_subset_primeBinY fun p₁ hp₁ _ =>
        Finset.sum_nonneg fun p₂ hp₂ =>
          hF_nn p₁ hp₁ p₂ (Finset.mem_filter.mp hp₂).1 (Finset.mem_filter.mp hp₂).2.le
    refine hstep1.trans ?_
    have hp1 := primeBinY_sum_partition hYgt1 hx_step (fun p₁ =>
      ∑ p₂ ∈ (primeBinY Y a b).filter (p₁ < ·), F p₁ p₂) L
    rw [hx0, hxL] at hp1
    rw [hp1]
    have hdiag_split :
        ∑ i ∈ Finset.range L, ∑ p₁ ∈ primeBinY Y (x i) (x (i + 1)),
          ∑ p₂ ∈ (primeBinY Y a b).filter (p₁ < ·), F p₁ p₂ ≤
        ∑ i ∈ Finset.range L,
          (5 * M * (W i) ^ 2 + ∑ j ∈ Finset.Ico (i + 1) L, U i j * (W i * W j)) := by
      refine Finset.sum_le_sum fun i hi => ?_
      have hiL : i < L := Finset.mem_range.mp hi
      have hinner_split : ∀ p₁ ∈ primeBinY Y (x i) (x (i + 1)),
          ∑ p₂ ∈ (primeBinY Y a b).filter (p₁ < ·), F p₁ p₂ ≤
          (∑ p₂ ∈ (primeBinY Y (x i) (x (i + 1))).filter (p₁ < ·), F p₁ p₂) +
          ∑ j ∈ Finset.Ico (i + 1) L, ∑ p₂ ∈ primeBinY Y (x j) (x (j + 1)), F p₁ p₂ := fun p₁ hp₁ => by
        have hsub : (primeBinY Y a b).filter (p₁ < ·) ⊆
            (primeBinY Y (x i) (x (i + 1))).filter (p₁ < ·) ∪ primeBinY Y (x (i + 1)) b := by
          intro p₂ hp₂
          rcases Finset.mem_filter.mp hp₂ with ⟨hp₂B, h12⟩
          rcases mem_primeBinY_iff.mp hp₂B with ⟨hp₂P, _, hhi2⟩
          have hp₁lo : Y ^ (x i) ≤ (p₁ : ℝ) := (mem_primeBinY_iff.mp hp₁).2.1
          have h12R : (p₁ : ℝ) < (p₂ : ℝ) := by exact_mod_cast h12
          by_cases hlt : (p₂ : ℝ) < Y ^ (x (i + 1))
          · exact Finset.mem_union_left _
              (Finset.mem_filter.mpr ⟨mem_primeBinY_iff.mpr ⟨hp₂P, hp₁lo.trans h12R.le, hlt⟩, h12⟩)
          · push Not at hlt
            exact Finset.mem_union_right _ (mem_primeBinY_iff.mpr ⟨hp₂P, hlt, hhi2⟩)
        have hdisj : Disjoint ((primeBinY Y (x i) (x (i + 1))).filter (p₁ < ·))
            (primeBinY Y (x (i + 1)) b) := by
          refine Finset.disjoint_left.mpr fun p₂ h1 h2 => ?_
          have hlt := (mem_primeBinY_iff.mp (Finset.mem_filter.mp h1).1).2.2
          have hge := (mem_primeBinY_iff.mp h2).2.1
          linarith
        have hpart2 : ∑ p₂ ∈ primeBinY Y (x (i + 1)) b, F p₁ p₂ =
            ∑ j ∈ Finset.Ico (i + 1) L, ∑ p₂ ∈ primeBinY Y (x j) (x (j + 1)), F p₁ p₂ := by
          let t' : ℕ → ℝ := fun m => x (i + 1 + m)
          have ht' : ∀ m, t' m ≤ t' (m + 1) := fun m => by
            dsimp [t']; rw [show i + 1 + (m + 1) = (i + 1 + m) + 1 by omega]; exact hx_step _
          have hp' := primeBinY_sum_partition hYgt1 ht' (F p₁) (L - (i + 1))
          have ht0 : t' 0 = x (i + 1) := by simp [t']
          have htL : t' (L - (i + 1)) = b := by
            dsimp [t']; rw [show i + 1 + (L - (i + 1)) = L by omega, hxL]
          rw [ht0, htL] at hp'
          rw [hp']
          refine Finset.sum_bij (fun m _ => i + 1 + m) ?_ ?_ ?_ ?_
          · intro m hm; exact Finset.mem_Ico.mpr ⟨by omega, by have := Finset.mem_range.mp hm; omega⟩
          · intro m₁ _ m₂ _ h; omega
          · intro j hj
            rcases Finset.mem_Ico.mp hj with ⟨h1, h2⟩
            exact ⟨j - (i + 1), Finset.mem_range.mpr (by omega), by omega⟩
          · intro m _; rfl
        have hp₁_in : p₁ ∈ primeBinY Y a b := by
          rcases mem_primeBinY_iff.mp hp₁ with ⟨hP, hlo, hhi⟩
          exact mem_primeBinY_iff.mpr ⟨hP,
            (Real.rpow_le_rpow_of_exponent_le hYgt1.le (hx_mem i hiL.le).1).trans hlo,
            lt_of_lt_of_le hhi (Real.rpow_le_rpow_of_exponent_le hYgt1.le (hx_mem (i + 1) hiL).2)⟩
        have hnn_union : ∀ p₂ ∈ (primeBinY Y (x i) (x (i + 1))).filter (p₁ < ·) ∪
            primeBinY Y (x (i + 1)) b, 0 ≤ F p₁ p₂ := fun p₂ hp₂ => by
          rcases Finset.mem_union.mp hp₂ with h1 | h2
          · rcases Finset.mem_filter.mp h1 with ⟨hB, hlt⟩
            rcases mem_primeBinY_iff.mp hB with ⟨hP, hlo, hhi⟩
            have hp₂_in : p₂ ∈ primeBinY Y a b := mem_primeBinY_iff.mpr ⟨hP,
              (Real.rpow_le_rpow_of_exponent_le hYgt1.le (hx_mem i hiL.le).1).trans hlo,
              lt_of_lt_of_le hhi (Real.rpow_le_rpow_of_exponent_le hYgt1.le (hx_mem (i + 1) hiL).2)⟩
            exact hF_nn p₁ hp₁_in p₂ hp₂_in hlt.le
          · rcases mem_primeBinY_iff.mp h2 with ⟨hP, hlo, hhi⟩
            have hp₂_in : p₂ ∈ primeBinY Y a b := mem_primeBinY_iff.mpr ⟨hP,
              (Real.rpow_le_rpow_of_exponent_le hYgt1.le (hx_mem (i + 1) hiL).1).trans hlo, hhi⟩
            have h12 : p₁ ≤ p₂ := by
              have h1 := (mem_primeBinY_iff.mp hp₁).2.2
              exact_mod_cast (lt_of_lt_of_le h1 hlo).le
            exact hF_nn p₁ hp₁_in p₂ hp₂_in h12
        calc ∑ p₂ ∈ (primeBinY Y a b).filter (p₁ < ·), F p₁ p₂
            ≤ ∑ p₂ ∈ (primeBinY Y (x i) (x (i + 1))).filter (p₁ < ·) ∪
                primeBinY Y (x (i + 1)) b, F p₁ p₂ :=
              Finset.sum_le_sum_of_subset_of_nonneg hsub fun p₂ hp₂ _ => hnn_union p₂ hp₂
          _ = (∑ p₂ ∈ (primeBinY Y (x i) (x (i + 1))).filter (p₁ < ·), F p₁ p₂) +
                ∑ p₂ ∈ primeBinY Y (x (i + 1)) b, F p₁ p₂ := Finset.sum_union hdisj
          _ = _ := by rw [hpart2]
      refine (Finset.sum_le_sum hinner_split).trans ?_
      rw [Finset.sum_add_distrib, Finset.sum_comm (s := primeBinY Y (x i) (x (i + 1)))
        (t := Finset.Ico (i + 1) L)]
      refine add_le_add ?_ ?_
      · have hdiag_i :
            ∑ p₁ ∈ primeBinY Y (x i) (x (i + 1)),
              ∑ p₂ ∈ (primeBinY Y (x i) (x (i + 1))).filter (p₁ < ·), F p₁ p₂ ≤
            ∑ p₁ ∈ primeBinY Y (x i) (x (i + 1)),
              ∑ p₂ ∈ primeBinY Y (x i) (x (i + 1)),
                (5 * M) * ((1 / ((p₁ : ℝ) - 2)) * (1 / ((p₂ : ℝ) - 2))) := by
          refine Finset.sum_le_sum fun p₁ hp₁ => ?_
          have h1 : ∑ p₂ ∈ (primeBinY Y (x i) (x (i + 1))).filter (p₁ < ·), F p₁ p₂ ≤
              ∑ p₂ ∈ (primeBinY Y (x i) (x (i + 1))).filter (p₁ < ·),
                (5 * M) * ((1 / ((p₁ : ℝ) - 2)) * (1 / ((p₂ : ℝ) - 2))) := by
            refine Finset.sum_le_sum fun p₂ hp₂ => ?_
            rcases Finset.mem_filter.mp hp₂ with ⟨hp₂B, h12⟩
            have ht := log_div_log_mem_Ico_of_mem_primeBinY hYgt1 hp₁
            have hu := log_div_log_mem_Ico_of_mem_primeBinY hYgt1 hp₂B
            have htu : Real.log (p₁ : ℝ) / Real.log Y ≤ Real.log (p₂ : ℝ) / Real.log Y :=
              div_le_div_of_nonneg_right
                (Real.log_le_log (by exact_mod_cast (mem_primeBinY_iff.mp hp₁).1.pos)
                  (by exact_mod_cast h12.le)) hlogY.le
            have ht_mem : Real.log (p₁ : ℝ) / Real.log Y ∈ Set.Icc a b :=
              ⟨(hx_mem i hiL.le).1.trans ht.1, ht.2.le.trans (hx_mem (i + 1) hiL).2⟩
            have hg_le := (hg_bd _ ht_mem _ ⟨htu, hu.2.le.trans (hx_mem (i + 1) hiL).2⟩).2
            have hden : 1 / 5 ≤ 1 - Real.log (p₁ : ℝ) / Real.log Y - Real.log (p₂ : ℝ) / Real.log Y := by
              linarith [ht_mem.2, hu.2, (hx_mem (i + 1) hiL).2]
            have hratio : g (Real.log (p₁ : ℝ) / Real.log Y) (Real.log (p₂ : ℝ) / Real.log Y) /
                (1 - Real.log (p₁ : ℝ) / Real.log Y - Real.log (p₂ : ℝ) / Real.log Y) ≤ 5 * M := by
              calc _ ≤ M / (1 / 5) := div_le_div₀ hM.le hg_le (by norm_num) hden
                _ = 5 * M := by ring
            have hp₁4 : (4 : ℝ) ≤ (p₁ : ℝ) :=
              hY5_4.trans ((Real.rpow_le_rpow_of_exponent_le hYgt1.le
                (ha.trans (hx_mem i hiL.le).1)).trans (mem_primeBinY_iff.mp hp₁).2.1)
            have hp₂4 : (4 : ℝ) ≤ (p₂ : ℝ) :=
              hY5_4.trans ((Real.rpow_le_rpow_of_exponent_le hYgt1.le
                (ha.trans (hx_mem i hiL.le).1)).trans (mem_primeBinY_iff.mp hp₂B).2.1)
            dsimp [F]; rw [div_mul_mul_eq]
            exact mul_le_mul_of_nonneg_right hratio
              (mul_nonneg (div_nonneg zero_le_one (by linarith)) (div_nonneg zero_le_one (by linarith)))
          refine h1.trans (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
            fun p₂ hp₂ _ => ?_)
          have hp₁4 : (4 : ℝ) ≤ (p₁ : ℝ) :=
            hY5_4.trans ((Real.rpow_le_rpow_of_exponent_le hYgt1.le
              (ha.trans (hx_mem i hiL.le).1)).trans (mem_primeBinY_iff.mp hp₁).2.1)
          have hp₂4 : (4 : ℝ) ≤ (p₂ : ℝ) :=
            hY5_4.trans ((Real.rpow_le_rpow_of_exponent_le hYgt1.le
              (ha.trans (hx_mem i hiL.le).1)).trans (mem_primeBinY_iff.mp hp₂).2.1)
          exact mul_nonneg (by positivity)
            (mul_nonneg (div_nonneg zero_le_one (by linarith)) (div_nonneg zero_le_one (by linarith)))
        refine hdiag_i.trans_eq ?_
        rw [sum_prod_inv_sub_two, sq]
      · refine Finset.sum_le_sum fun j hj => ?_
        rcases Finset.mem_Ico.mp hj with ⟨hij, hjL⟩
        have hcell :
            ∑ p₁ ∈ primeBinY Y (x i) (x (i + 1)), ∑ p₂ ∈ primeBinY Y (x j) (x (j + 1)), F p₁ p₂ ≤
            ∑ p₁ ∈ primeBinY Y (x i) (x (i + 1)), ∑ p₂ ∈ primeBinY Y (x j) (x (j + 1)),
              U i j * ((1 / ((p₁ : ℝ) - 2)) * (1 / ((p₂ : ℝ) - 2))) := by
          refine Finset.sum_le_sum fun p₁ hp₁ => Finset.sum_le_sum fun p₂ hp₂ => ?_
          have ht := log_div_log_mem_Ico_of_mem_primeBinY hYgt1 hp₁
          have hu := log_div_log_mem_Ico_of_mem_primeBinY hYgt1 hp₂
          have hxi_xj : x (i + 1) ≤ x j := hx_mono hij
          have htu : Real.log (p₁ : ℝ) / Real.log Y ≤ Real.log (p₂ : ℝ) / Real.log Y :=
            (ht.2.le.trans hxi_xj).trans hu.1
          have hg_le : g (Real.log (p₁ : ℝ) / Real.log Y) (Real.log (p₂ : ℝ) / Real.log Y) ≤
              g (x i) (x j) :=
            (hg_t (x i) (Real.log (p₁ : ℝ) / Real.log Y) (Real.log (p₂ : ℝ) / Real.log Y)
              (hx_mem i hiL.le).1 ht.1 htu (hu.2.le.trans (hx_mem (j + 1) hjL).2)).trans
              (hg_u (x i) (x j) (Real.log (p₂ : ℝ) / Real.log Y) (hx_mem i hiL.le).1
                (hx_mono (by omega)) hu.1 (hu.2.le.trans (hx_mem (j + 1) hjL).2))
          have hden_pos : 0 < 1 - x (i + 1) - x (j + 1) := by
            have := (hx_mem (i + 1) hiL).2; have := (hx_mem (j + 1) hjL).2; linarith
          have hratio : g (Real.log (p₁ : ℝ) / Real.log Y) (Real.log (p₂ : ℝ) / Real.log Y) /
              (1 - Real.log (p₁ : ℝ) / Real.log Y - Real.log (p₂ : ℝ) / Real.log Y) ≤ U i j :=
            div_le_div₀ (hg_bd _ (hx_mem i hiL.le) _ ⟨hx_mono (by omega), (hx_mem j hjL.le).2⟩).1
              hg_le hden_pos (by linarith)
          have hp₁4 : (4 : ℝ) ≤ (p₁ : ℝ) :=
            hY5_4.trans ((Real.rpow_le_rpow_of_exponent_le hYgt1.le
              (ha.trans (hx_mem i hiL.le).1)).trans (mem_primeBinY_iff.mp hp₁).2.1)
          have hp₂4 : (4 : ℝ) ≤ (p₂ : ℝ) :=
            hY5_4.trans ((Real.rpow_le_rpow_of_exponent_le hYgt1.le
              (ha.trans (hx_mem j hjL.le).1)).trans (mem_primeBinY_iff.mp hp₂).2.1)
          dsimp [F]; rw [div_mul_mul_eq]
          exact mul_le_mul_of_nonneg_right hratio
            (mul_nonneg (div_nonneg zero_le_one (by linarith)) (div_nonneg zero_le_one (by linarith)))
        exact hcell.trans_eq (sum_prod_inv_sub_two _ _ (U i j))
    refine hdiag_split.trans ?_
    rw [Finset.sum_add_distrib]
    refine add_le_add ?_ le_rfl
    calc ∑ i ∈ Finset.range L, 5 * M * (W i) ^ 2
        ≤ ∑ _i ∈ Finset.range L, 5 * M * (6 / (L : ℝ)) ^ 2 := by
          refine Finset.sum_le_sum fun i hi => ?_
          have hiL : i < L := Finset.mem_range.mp hi
          have hWi6 : W i ≤ 6 / (L : ℝ) := by
            have h1 := hW_le i hiL; have h2 := hw_le i hiL
            have h3 : 5 / (L : ℝ) + 1 / (L : ℝ) = 6 / (L : ℝ) := by ring
            linarith
          exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (hW_nn i hiL) hWi6 2) (by positivity)
      _ = (L : ℝ) * (5 * M * (6 / (L : ℝ)) ^ 2) := by simp [nsmul_eq_mul]
      _ = 180 * M / (L : ℝ) := by field_simp [hLR.ne']; ring
  have hMert_step :
      ∑ i ∈ Finset.range L, ∑ j ∈ Finset.Ico (i + 1) L, U i j * (W i * W j) ≤
        (∑ i ∈ Finset.range L, ∑ j ∈ Finset.Ico (i + 1) L, U i j * (w i * w j)) + ε / 2 := by
    have hdiff : ∑ i ∈ Finset.range L, ∑ j ∈ Finset.Ico (i + 1) L, U i j * (W i * W j) ≤
        ∑ i ∈ Finset.range L, ∑ j ∈ Finset.Ico (i + 1) L,
          (U i j * (w i * w j) + (5 * M) * (11 * η)) := by
      refine Finset.sum_le_sum fun i hi => Finset.sum_le_sum fun j hj => ?_
      have hiL : i < L := Finset.mem_range.mp hi
      have hjL : j < L := (Finset.mem_Ico.mp hj).2
      have hwi5 : w i ≤ 5 := (hw_le i hiL).trans (div_le_self (by norm_num) hL_ge1)
      have hwj5 : w j ≤ 5 := (hw_le j hjL).trans (div_le_self (by norm_num) hL_ge1)
      have hprod_le : W i * W j ≤ w i * w j + 11 * η := by
        have h1 : W i * W j ≤ (w i + η) * (w j + η) :=
          mul_le_mul (hW_le i hiL) (hW_le j hjL) (hW_nn j hjL) (by linarith [hw_nn i])
        nlinarith only [h1, hwi5, hwj5, hη0, hη1]
      have hU := hU_bd i hiL j hj
      nlinarith only [hprod_le, hU.1, hU.2, hη0]
    refine hdiff.trans ?_
    simp_rw [Finset.sum_add_distrib]
    have hcnt : ∑ i ∈ Finset.range L, ∑ _j ∈ Finset.Ico (i + 1) L, (5 * M) * (11 * η) ≤
        (L : ℝ) ^ 2 * (5 * M) * (11 * η) := by
      calc ∑ i ∈ Finset.range L, ∑ _j ∈ Finset.Ico (i + 1) L, (5 * M) * (11 * η)
          ≤ ∑ _i ∈ Finset.range L, ∑ _j ∈ Finset.range L, (5 * M) * (11 * η) := by
            refine Finset.sum_le_sum fun i _ =>
              Finset.sum_le_sum_of_subset_of_nonneg (fun j hj => Finset.mem_range.mpr
                (Finset.mem_Ico.mp hj).2) (fun _ _ _ => by positivity)
        _ = (L : ℝ) ^ 2 * (5 * M) * (11 * η) := by simp [nsmul_eq_mul]; ring
    linarith
  have hUD_step := tri_UD_gap_le ha hab hb hM hL_pos hg_bd hg_t hg_u
  have hInt_step := tri_lower_sum_le_integral ha hab hb hL_pos hg_bd hg_t hg_u hOuter_cont
  have h630 : 180 * M / (L : ℝ) + 450 * M / (L : ℝ) = 630 * M / (L : ℝ) := by ring
  linarith

end Chen1978
