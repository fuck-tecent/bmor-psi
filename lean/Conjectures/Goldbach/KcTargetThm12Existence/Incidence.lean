import Mathlib

open scoped BigOperators

namespace KCSevenMinor

section Incidence

variable {Row Col : Type*} [Fintype Row] [Fintype Col]

theorem incidence_column_square_sum_le (A : Row → Col → ℝ)
    (hA : ∀ r c, 0 ≤ A r c) {Y : ℝ}
    (hgram : ∀ r, ∑ s, ∑ c, A r c * A s c ≤ Y) (x : Row → ℝ) :
    ∑ c, (∑ r, A r c * x r) ^ 2 ≤ Y * ∑ r, x r ^ 2 := by
  let G : Row → Row → ℝ := fun r s => ∑ c, A r c * A s c
  have hG (r s : Row) : 0 ≤ G r s :=
    Finset.sum_nonneg fun c _ => mul_nonneg (hA r c) (hA s c)
  have hGsymm (r s : Row) : G r s = G s r :=
    Finset.sum_congr rfl fun c _ => mul_comm (A r c) (A s c)
  have hexpand :
      ∑ c, (∑ r, A r c * x r) ^ 2 = ∑ r, ∑ s, G r s * (x r * x s) := by
    simp only [pow_two, Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun s _ => ?_
    simp only [G, Finset.sum_mul]
    exact Finset.sum_congr rfl fun c _ => by ring
  have hswap : ∑ r, ∑ s, G r s * x s ^ 2 = ∑ r, ∑ s, G r s * x r ^ 2 := by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun r _ =>
      Finset.sum_congr rfl fun s _ => by rw [hGsymm s r]
  have hsum : ∑ r, ∑ s, G r s * x r ^ 2 ≤ Y * ∑ r, x r ^ 2 := by
    simp only [← Finset.sum_mul, Finset.mul_sum]
    exact Finset.sum_le_sum fun r _ =>
      mul_le_mul_of_nonneg_right (hgram r) (sq_nonneg (x r))
  rw [hexpand]
  calc
    (∑ r, ∑ s, G r s * (x r * x s)) ≤ ∑ r, ∑ s, G r s * ((x r ^ 2 + x s ^ 2) / 2) := by
      refine Finset.sum_le_sum fun r _ => Finset.sum_le_sum fun s _ => ?_
      exact mul_le_mul_of_nonneg_left (by nlinarith [sq_nonneg (x r - x s)]) (hG r s)
    _ = ∑ r, ∑ s, G r s * x r ^ 2 := by
      simp only [mul_div_assoc', mul_add, ← Finset.sum_div, Finset.sum_add_distrib]
      rw [hswap]
      ring
    _ ≤ _ := hsum

theorem incidence_bilinear_le (A : Row → Col → ℝ)
    (hA : ∀ r c, 0 ≤ A r c) {Y : ℝ}
    (hgram : ∀ r, ∑ s, ∑ c, A r c * A s c ≤ Y) (x : Row → ℝ) (y : Col → ℝ) :
    (∑ r, ∑ c, A r c * (x r * y c)) ^ 2 ≤ Y * (∑ r, x r ^ 2) * ∑ c, y c ^ 2 := by
  have heq :
      ∑ r, ∑ c, A r c * (x r * y c) = ∑ c, (∑ r, A r c * x r) * y c := by
    rw [Finset.sum_comm]
    simp only [Finset.sum_mul, mul_assoc]
  rw [heq]
  exact (Finset.sum_mul_sq_le_sq_mul_sq Finset.univ _ _).trans
    (mul_le_mul_of_nonneg_right (incidence_column_square_sum_le A hA hgram x)
      (Finset.sum_nonneg fun c _ => sq_nonneg (y c)))

end Incidence

section MemoryBlocks

variable {Mem : Type*} [Fintype Mem] {Row Col : Mem → Type*}
  [∀ m, Fintype (Row m)] [∀ m, Fintype (Col m)]

theorem incidence_blocks_le (A : (m : Mem) → Row m → Col m → ℝ)
    (hA : ∀ m r c, 0 ≤ A m r c) {Y : ℝ} (hY : 0 ≤ Y)
    (hgram : ∀ m r, ∑ s, ∑ c, A m r c * A m s c ≤ Y)
    (x : (m : Mem) → Row m → ℝ) (y : (m : Mem) → Col m → ℝ) :
    (∑ m, ∑ r, ∑ c, A m r c * (x m r * y m c)) ^ 2 ≤
      Y * (∑ m, ∑ r, x m r ^ 2) * ∑ m, ∑ c, y m c ^ 2 := by
  calc
    _ ≤ (∑ m, Y * ∑ r, x m r ^ 2) * ∑ m, ∑ c, y m c ^ 2 := by
      apply Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul Finset.univ
      · exact fun _ _ => mul_nonneg hY (Finset.sum_nonneg fun _ _ => sq_nonneg _)
      · exact fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
      · exact fun m _ => incidence_bilinear_le (A m) (hA m) (hgram m) (x m) (y m)
    _ = _ := by rw [← Finset.mul_sum]

end MemoryBlocks

end KCSevenMinor
