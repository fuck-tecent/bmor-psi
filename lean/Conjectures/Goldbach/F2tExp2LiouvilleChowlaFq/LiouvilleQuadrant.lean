import Mathlib

namespace LiouvilleQuadrant
open Finset

/-- Only the whole truncated matrix must be bounded on the exceptional rectangle.
On the other two pieces we keep each square-divisor tuple separate. This avoids
charging the exceptional rectangle once for every tuple. -/
theorem mixed_square_quadrant {α β ι : Type*} [DecidableEq α] [DecidableEq β]
    (rows : Finset α) (cols : Finset β) (er : Finset α) (ec : Finset β)
    (hr : er ⊆ rows) (hc : ec ⊆ cols) (T : Finset ι)
    (W : ι → α → β → ℝ) (rowBound energy : ι → ℝ)
    (hunit : ∀ x ∈ er, ∀ y ∈ ec, |∑ d ∈ T, W d x y| ≤ 1)
    (hrow : ∀ d ∈ T, ∀ x ∈ rows \ er, |∑ y ∈ cols, W d x y| ≤ rowBound d)
    (henergy : ∀ d ∈ T, ∑ x ∈ rows, (∑ y ∈ cols \ ec, W d x y)^2 ≤ energy d) :
    (∑ x ∈ rows, |∑ y ∈ cols, ∑ d ∈ T, W d x y|) ≤
      ((rows \ er).card : ℝ) * (∑ d ∈ T, rowBound d) + (er.card : ℝ) * ec.card +
      ∑ d ∈ T, Real.sqrt ((er.card : ℝ) * energy d) := by
  classical
  have hgood (x : α) (hx : x ∈ rows \ er) :
      |∑ y ∈ cols, ∑ d ∈ T, W d x y| ≤ ∑ d ∈ T, rowBound d := by
    rw [sum_comm]
    exact (abs_sum_le_sum_abs ..).trans (sum_le_sum fun d hd => hrow d hd x hx)
  have hbad (x : α) (hx : x ∈ er) :
      |∑ y ∈ cols, ∑ d ∈ T, W d x y| ≤ (ec.card : ℝ) + ∑ d ∈ T, |∑ y ∈ cols \ ec, W d x y| := by
    rw [← sum_sdiff hc (f := fun y => ∑ d ∈ T, W d x y), add_comm]
    refine (abs_add_le ..).trans (add_le_add ?_ ?_)
    · apply (abs_sum_le_sum_abs ..).trans
      simpa using (sum_le_sum (s := ec) (g := fun _ => (1 : ℝ)) fun y hy => hunit x hx y hy)
    · rw [sum_comm]
      exact abs_sum_le_sum_abs ..
  have hcs (d : ι) (hd : d ∈ T) :
      (∑ x ∈ er, |∑ y ∈ cols \ ec, W d x y|) ≤ Real.sqrt ((er.card : ℝ) * energy d) := by
    apply Real.le_sqrt_of_sq_le
    have h := sum_mul_sq_le_sq_mul_sq er (fun _ => (1:ℝ)) (fun x => |∑ y ∈ cols \ ec, W d x y|)
    simp only [one_mul, one_pow, sum_const, nsmul_eq_mul, mul_one, sq_abs] at h
    exact h.trans (mul_le_mul_of_nonneg_left ((sum_le_sum_of_subset_of_nonneg hr
      (fun _ _ _ => sq_nonneg _)).trans (henergy d hd)) (Nat.cast_nonneg _))
  rw [← sum_sdiff hr (f := fun x => |∑ y ∈ cols, ∑ d ∈ T, W d x y|)]
  calc
    _ ≤ (∑ _x ∈ rows \ er, ∑ d ∈ T, rowBound d) +
        ∑ x ∈ er, ((ec.card : ℝ) + ∑ d ∈ T, |∑ y ∈ cols \ ec, W d x y|) :=
      by exact add_le_add (sum_le_sum hgood) (sum_le_sum hbad)
    _ = ((rows \ er).card : ℝ) * (∑ d ∈ T, rowBound d) + (er.card : ℝ) * ec.card +
        ∑ d ∈ T, ∑ x ∈ er, |∑ y ∈ cols \ ec, W d x y| := by
      rw [sum_add_distrib, sum_comm (s := er) (t := T)]
      simp [nsmul_eq_mul, add_assoc]
    _ ≤ _ := add_le_add le_rfl (sum_le_sum hcs)

end LiouvilleQuadrant
