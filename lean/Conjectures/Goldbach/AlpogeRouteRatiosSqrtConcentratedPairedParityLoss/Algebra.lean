import Mathlib
open Finset MeasureTheory
open scoped ComplexConjugate
namespace ConcentratedPairedLoss
noncomputable section

def cross (x y : ℂ) : ℝ := (x * conj y).re

lemma polar (x y : ℂ) : ‖x+y‖^2-‖x-y‖^2 = 4 * cross x y := by
  simp [Complex.sq_norm, Complex.normSq_apply, cross, Complex.mul_re]
  ring

lemma cross_bound (x y : ℂ) : |cross x y| ≤ ‖x‖*‖y‖ := by
  simpa [cross] using Complex.abs_re_le_norm (x*conj y)

lemma cross_scale (c : ℝ) (x y : ℂ) :
    cross ((c:ℂ)*x) ((c:ℂ)*y) = c^2*cross x y := by
  simp [cross,Complex.mul_re,Complex.mul_im]
  ring

lemma cross_diff (x y z w : ℂ) :
    |cross x y-cross z w| ≤ ‖x-z‖*‖y‖ + ‖z‖*‖y-w‖ := by
  have hid : cross x y-cross z w = cross (x-z) y+cross z (y-w) := by
    simp [cross, sub_mul, mul_sub]
  rw [hid]
  exact (abs_add_le _ _).trans (add_le_add (cross_bound _ _) (cross_bound _ _))

lemma reflect (A D : ℕ → ℝ) :
    ∑ j ∈ range 65, (Nat.choose 64 j : ℝ)*A j*D (64-j) =
    ∑ j ∈ range 65, (Nat.choose 64 j : ℝ)*D j*A (64-j) := by
  rw [← sum_range_reflect (fun j => (Nat.choose 64 j : ℝ)*D j*A (64-j)) 65]
  apply sum_congr rfl
  intro j hj
  have hj' : j ≤ 64 := mem_range_succ_iff.mp hj
  change _ = (Nat.choose 64 (64-j) : ℝ)*D (64-j)*A (64-(64-j))
  rw [Nat.choose_symm hj', Nat.sub_sub_self hj']
  ring

lemma pair_bound (X Y U V : ℕ → ℂ) (A A' D : ℕ → ℝ)
    (hY : ∀ j ≤ 64, ‖Y j‖ ≤ A (64-j))
    (hU : ∀ j ≤ 64, ‖U j‖ ≤ A' j)
    (hXU : ∀ j ≤ 64, ‖X j-U j‖ ≤ D j)
    (hYV : ∀ j ≤ 64, ‖Y j-V j‖ ≤ D (64-j)) :
    -(∑ j ∈ range 65, (Nat.choose 64 j : ℝ)*D j*(A (64-j)+A' (64-j))) ≤
      (∑ j ∈ range 65, (Nat.choose 64 j : ℝ)*cross (X j) (Y j)) -
      ∑ j ∈ range 65, (Nat.choose 64 j : ℝ)*cross (U j) (V j) := by
  have aux : ∀ j ∈ range 65, -(D j*A (64-j) + A' j*D (64-j)) ≤
      cross (X j) (Y j) - cross (U j) (V j) := by
    intro j hj
    have h : j ≤ 64 := mem_range_succ_iff.mp hj
    exact (abs_le.mp ((cross_diff _ _ _ _).trans (add_le_add
      (mul_le_mul (hXU j h) (hY j h) (norm_nonneg _) ((norm_nonneg _).trans (hXU j h)))
      (mul_le_mul (hU j h) (hYV j h) (norm_nonneg _) ((norm_nonneg _).trans (hU j h)))))).1
  have hh := sum_le_sum (fun j hj => mul_le_mul_of_nonneg_left (aux j hj)
      (Nat.cast_nonneg (Nat.choose 64 j) : 0 ≤ (Nat.choose 64 j:ℝ)))
  simp only [mul_neg, mul_add, mul_sub, ← mul_assoc, sum_neg_distrib,
    sum_add_distrib, sum_sub_distrib] at hh ⊢
  rwa [reflect A' D] at hh

end
end ConcentratedPairedLoss

