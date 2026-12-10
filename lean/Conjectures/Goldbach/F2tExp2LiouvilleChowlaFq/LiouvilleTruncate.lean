import Mathlib

open Finset

namespace LiouvilleReduction

/-- Cutting any one of a list of factors erases that product. Its weighted error is at
most the number of excluded factors, uniformly for all weights bounded by one. -/
theorem product_cut_bound {ι : Type*} [Fintype ι] (f : ι → ℝ) (small : ι → Prop)
    [DecidablePred small] (w : ℝ) (hw : |w| ≤ 1) (hf : ∀ i, |f i| ≤ 1) :
    |w * (∏ i, f i) - w * (∏ i, if small i then f i else 0)| ≤
      ∑ i, (if small i then (0 : ℝ) else 1) := by
  classical
  by_cases h : ∀ i, small i
  · simp [h]
  · obtain ⟨i, hi⟩ := not_forall.mp h
    have hcut : (∏ j, if small j then f j else 0) = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ i) (ite_eq_right hi)
    have hprod : |∏ j, f j| ≤ 1 := by
      rw [Finset.abs_prod]
      exact Finset.prod_le_one₀ (fun j _ => abs_nonneg _) (fun j _ => hf j)
    have hi1 := Finset.single_le_sum (f := fun j => if small j then (0 : ℝ) else 1)
      (fun j _ => by split <;> norm_num) (Finset.mem_univ i)
    rw [ite_eq_right hi] at hi1
    rw [hcut, mul_zero, sub_zero, abs_mul]
    calc |w| * |∏ j, f j| ≤ 1 * 1 := mul_le_mul hw hprod (abs_nonneg _) zero_le_one
         _ ≤ _ := by simpa using hi1

/-- Each translate can be counted separately. The bound holds for arbitrary bounded
tests, so it applies to the ordinary Chowla correlation and all its Fourier coefficients. -/
theorem sum_cut_bound {α ι : Type*} [Fintype α] [Fintype ι] (f : α → ι → ℝ)
    (small : α → ι → Prop) [∀ x, DecidablePred (small x)] (w : α → ℝ)
    (hw : ∀ x, |w x| ≤ 1) (hf : ∀ x i, |f x i| ≤ 1) :
    |(∑ x, w x * ∏ i, f x i) - ∑ x, w x * ∏ i, if small x i then f x i else 0| ≤
      ∑ i, ∑ x, (if small x i then (0 : ℝ) else 1) := by
  classical
  rw [← Finset.sum_sub_distrib, Finset.sum_comm (s := (Finset.univ : Finset ι))]
  exact (Finset.abs_sum_le_sum_abs ..).trans (Finset.sum_le_sum fun x _ =>
    product_cut_bound (f x) (small x) (w x) (hw x) (hf x))

end LiouvilleReduction
