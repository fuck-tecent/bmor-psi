import Conjectures.Erdos.SmoothTriplesResiduePrefixAndTripleTransfer.Shift

namespace ST
open Finset

private theorem diff {a b c d : ℤ} (ha : a=0 ∨ a=1) (hd : d=0 ∨ d=1) :
    |a*b - c*d| ≤ |a-c| + |b-d| := by
  calc
    _ = |(a-c)*d + a*(b-d)| := by rw [show (a-c)*d + a*(b-d) = a*b-c*d by ring]
    _ ≤ |(a-c)*d| + |a*(b-d)| := abs_add_le _ _
    _ ≤ _ := by
      rcases ha with rfl|rfl <;> rcases hd with rfl|rfl <;> simp [abs_nonneg, add_nonneg]

theorem pairChange (x y : ℕ → ℤ) (hx : ∀ n, x n=0 ∨ x n=1)
    (hy : ∀ n, y n=0 ∨ y n=1) (hz : x 0=y 0) (M r h : ℕ) :
    |(∑ n ∈ Finset.Icc 1 M, if n % 12=r then x n*x (n-h) else 0) -
     (∑ n ∈ Finset.Icc 1 M, if n % 12=r then y n*y (n-h) else 0)| ≤
      2*(∑ n ∈ Finset.Icc 1 M, |x n-y n|) := by
  rw [← sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ n ∈ Icc 1 M, (|x n-y n| + |x (n-h)-y (n-h)|) := by
      apply sum_le_sum
      intro n _
      split
      · exact diff (hx n) (hy (n-h))
      · rw [sub_self, abs_zero]
        exact add_nonneg (abs_nonneg _) (abs_nonneg _)
    _ ≤ _ := by
      rw [sum_add_distrib, two_mul]
      exact add_le_add le_rfl (shift x y hz M h)

theorem tripleChange (x y : ℕ → ℤ) (hx : ∀ n, x n=0 ∨ x n=1)
    (hy : ∀ n, y n=0 ∨ y n=1) (hz : x 0=y 0) (M : ℕ) :
    |(∑ n ∈ Finset.Icc 1 M, x n*x (n-1)*x (n-2)) -
     (∑ n ∈ Finset.Icc 1 M, y n*y (n-1)*y (n-2))| ≤
      3*(∑ n ∈ Finset.Icc 1 M, |x n-y n|) := by
  rw [← sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ n ∈ Icc 1 M, (|x n-y n| + |x (n-1)-y (n-1)| + |x (n-2)-y (n-2)|) := by
      apply sum_le_sum
      intro n _
      have hp : x n*x (n-1) = 0 ∨ x n*x (n-1) = 1 := by
        rcases hx n with h|h <;> simp [h, hx (n-1)]
      exact (diff hp (hy (n-2))).trans (add_le_add (diff (hx n) (hy (n-1))) le_rfl)
    _ ≤ _ := by
      rw [sum_add_distrib, sum_add_distrib]
      linarith [shift x y hz M 1, shift x y hz M 2]

end ST
