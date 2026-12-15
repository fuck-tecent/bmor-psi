import Mathlib

open Finset

theorem Conjectures.TriangleLogSaving.A04a : (∀ z : ℕ → ℝ,
let S := fun n : ℕ => ∑ a ∈ Finset.Icc 1 n, ∑ b ∈ Finset.Icc 1 (n-a), z a * z b
let A := fun n h : ℕ => (∑ j ∈ Finset.range h, S (n-j)) / (h : ℝ)
let L := fun n h : ℕ => A n h - A n (2*h)
∀ (n : ℕ) (H B : ℝ), 1 ≤ H → 0 ≤ B → (∑ j ∈ Finset.Icc 1 n, (z j)^2) ≤ B →
 (∑ i ∈ (Finset.range n).filter (fun i => 2 * 2^i ≤ n ∧ (2 : ℝ)^i ≤ H), |L n (2^i)|) ≤ H * B) := by
  intro z S A L n H B hH hB hz
  have step (k : ℕ) (hk : k ≤ n) : |S (k+1) - S k| ≤ B := by
    have diff : S (k+1) - S k = ∑ a ∈ Icc 1 k, z a * z (k+1-a) := by
      unfold S
      rw [sum_Icc_succ_top (by omega : 1 ≤ k+1)]
      simp only [Nat.sub_self, Icc_eq_empty_of_lt (by decide : 0 < (1:ℕ)), sum_empty, add_zero]
      rw [← sum_sub_distrib]
      apply sum_congr rfl
      intro a ha
      have h := mem_Icc.mp ha
      rw [show k+1-a = k-a+1 by omega, sum_Icc_succ_top (by omega)]
      ring
    have h₁ : (∑ a ∈ Icc 1 k, z a ^ 2) ≤ B :=
      (sum_le_sum_of_subset_of_nonneg (Icc_subset_Icc le_rfl hk) (fun i _ _ => sq_nonneg (z i))).trans hz
    have h₂ : (∑ a ∈ Icc 1 k, z (k+1-a)^2) ≤ B := by
      apply le_trans _ hz
      apply sum_le_sum_of_injOn (fun a => k+1-a)
      · intro a ha b hb e
        have := mem_Icc.mp ha
        have := mem_Icc.mp hb
        dsimp at e
        omega
      · intro j hj
        obtain ⟨i, hi, rfl⟩ := mem_image.mp hj
        have := mem_Icc.mp hi
        apply mem_Icc.mpr
        omega
      · exact fun _ _ => le_rfl
      · exact fun _ _ _ => sq_nonneg _
    rw [diff]
    calc
      _ ≤ ∑ a ∈ Icc 1 k, |z a * z (k+1-a)| := abs_sum_le_sum_abs _ _
      _ ≤ ∑ a ∈ Icc 1 k, (z a^2 + z (k+1-a)^2)/2 := by
        apply sum_le_sum
        intro a _
        apply abs_le.mpr
        constructor
        · nlinarith [sq_nonneg (z a + z (k+1-a))]
        · nlinarith [sq_nonneg (z a - z (k+1-a))]
      _ ≤ B := by rw [← sum_div, sum_add_distrib]; linarith
  have gap (j h : ℕ) (hl : h+j ≤ n) : |S (n-j) - S (n-(h+j))| ≤ (h:ℝ)*B := by
    induction h with
    | zero => simp
    | succ h ih =>
      refine (abs_sub_le _ (S (n-(h+j))) _).trans ?_
      have hstep := step (n-(h+1+j)) (Nat.sub_le _ _)
      rw [show n-(h+1+j)+1 = n-(h+j) by omega] at hstep
      push_cast
      linarith [ih (by omega)]
  have single (h : ℕ) (hh : 0 < h) (hhn : 2*h ≤ n) : |L n h| ≤ h*B/2 := by
    have hp : (0:ℝ) < h := by exact_mod_cast hh
    let D := fun j => S (n-j) - S (n-(h+j))
    have he : L n h = (∑ j ∈ range h, D j) / (2 * (h:ℝ)) := by
      unfold L A D
      rw [two_mul h, sum_range_add, sum_sub_distrib]
      push_cast
      rw [← two_mul (h:ℝ)]
      field_simp
      ring
    have hb : |∑ j ∈ range h, D j| ≤ (h:ℝ)*(h*B) := by
      apply (abs_sum_le_sum_abs _ _).trans
      have ha := sum_le_card_nsmul (range h) (fun j => |D j|) ((h:ℝ)*B)
        (fun j hj => gap j h (by have := mem_range.mp hj; omega))
      simpa only [card_range, nsmul_eq_mul] using ha
    rw [he, abs_div, abs_of_pos (by positivity : 0 < 2*(h:ℝ))]
    apply (div_le_iff₀ (by positivity : 0 < 2*(h:ℝ))).mpr
    nlinarith
  let T := (range n).filter (fun i => 2 * 2^i ≤ n ∧ (2 : ℝ)^i ≤ H)
  by_cases e : T.Nonempty
  · let m := T.max' e
    have hm : (2:ℝ)^m ≤ H := (mem_filter.mp (T.max'_mem e)).2.2
    calc
      _ ≤ ∑ i ∈ T, (2:ℝ)^i * B / 2 := by
        apply sum_le_sum
        intro i hi
        simpa only [Nat.cast_pow, Nat.cast_ofNat] using
          single (2^i) (by positivity) (mem_filter.mp hi).2.1
      _ ≤ ∑ i ∈ range (m+1), (2:ℝ)^i * B / 2 := by
        apply sum_le_sum_of_subset_of_nonneg
        · exact fun i hi => mem_range.mpr (Nat.lt_succ_of_le (T.le_max' i hi))
        · intros; positivity
      _ ≤ H * B := by
        rw [← sum_div, ← sum_mul, geom_sum_eq (by norm_num : (2:ℝ) ≠ 1), pow_succ]
        norm_num
        nlinarith [mul_le_mul_of_nonneg_right hm hB]
  · unfold T at e
    rw [not_nonempty_iff_eq_empty.mp e, sum_empty]
    exact mul_nonneg (by linarith) hB
