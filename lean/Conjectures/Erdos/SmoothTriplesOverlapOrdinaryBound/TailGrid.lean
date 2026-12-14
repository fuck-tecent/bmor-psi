import Mathlib

namespace OrdinaryTailInput
open Finset

private lemma row_count (m : ℕ) (h y : ℝ) (hh : 0 < h) (hy : 0 ≤ y) :
    h * (∑ j ∈ Icc 1 m, if y < (j:ℝ)*h then (1:ℝ) else 0) ≤
      max 0 (((m:ℝ)+1)*h - y) := by
  have hset : (Icc 1 m).filter (fun j : ℕ => y < (j:ℝ)*h) = Icc (⌊y/h⌋₊+1) m := by
    ext j
    rw [mem_filter, mem_Icc, mem_Icc, ← div_lt_iff₀ hh, ← Nat.floor_lt (by positivity)]
    omega
  rw [← sum_filter, hset, sum_const, nsmul_eq_mul, mul_one, Nat.card_Icc]
  by_cases hm : ⌊y/h⌋₊ ≤ m
  · rw [Nat.cast_sub (by omega)]
    push_cast
    apply le_max_of_le_right
    have hlt := (div_lt_iff₀ hh).mp (Nat.lt_floor_add_one (y/h))
    linarith
  · rw [Nat.sub_eq_zero_of_le (by omega), Nat.cast_zero, mul_zero]
    exact le_max_left _ _

theorem grid_le (n : ℕ) (hn : 4 ≤ n) (h x y : ℝ) (hh : 0 < h) (_hx : 0 ≤ x)
    (hy : 0 ≤ y) :
    2*h^2 * (∑ i ∈ Finset.Icc 1 (n-2), ∑ j ∈ Finset.Icc 1 (n-2-i),
      if x < (i:ℝ)*h ∧ y < (j:ℝ)*h then (1:ℝ) else 0) ≤
        (max 0 ((n:ℝ)*h - x - y))^2 := by
  let F (i : ℕ) := -(max 0 ((n:ℝ)*h - max x ((i:ℝ)*h) - y))^2
  rw [mul_sum]
  refine le_trans (b := ∑ i ∈ Icc 1 (n-2), (F (i+1) - F i)) (sum_le_sum ?_) ?_
  · intro i hi
    obtain ⟨_,hi⟩ := mem_Icc.mp hi
    by_cases hi' : x < (i:ℝ)*h
    · simp only [hi', true_and]
      have hrow := row_count (n-2-i) h y hh hy
      rw [Nat.cast_sub hi, Nat.cast_sub (by omega)] at hrow
      push_cast at hrow
      have hi'' : x ≤ (↑(i+1:ℕ):ℝ)*h := by push_cast; linarith
      unfold F
      rw [max_eq_right hi'.le, max_eq_right hi'']
      push_cast
      let z := (n:ℝ)*h - ((i:ℝ)+1)*h - y
      rw [show ((n:ℝ)-2-i+1)*h-y = z by unfold z; ring] at hrow
      rw [show (n:ℝ)*h-i*h-y = z+h by unfold z; ring]
      have hu := mul_le_mul_of_nonneg_left hrow hh.le
      by_cases hz : 0 ≤ z
      · rw [max_eq_right hz] at hu ⊢
        rw [max_eq_right (show 0 ≤ z+h by linarith)]
        nlinarith [sq_nonneg h]
      · rw [max_eq_left (le_of_not_ge hz)] at hu ⊢
        nlinarith [sq_nonneg (max 0 (z+h))]
    · simp only [hi', false_and, ite_false, sum_const_zero, mul_zero, sub_nonneg]
      unfold F
      apply neg_le_neg
      gcongr
      exact Nat.le_succ _
  · rw [sum_Icc_sub (by omega : 1 ≤ n-2) F]
    have hu : F (n-2+1) ≤ 0 := neg_nonpos.mpr (sq_nonneg _)
    refine (sub_le_sub hu (le_refl (F 1))).trans ?_
    change 0 - F 1 ≤ _
    rw [zero_sub]
    unfold F
    rw [neg_neg]
    gcongr
    exact le_max_left _ _

end OrdinaryTailInput
