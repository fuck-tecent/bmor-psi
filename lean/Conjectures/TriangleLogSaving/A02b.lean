import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith

theorem Conjectures.TriangleLogSaving.A02b : (∀ (E : ℕ → ℝ) (j N : ℕ), j ≤ N →
 |∑ b ∈ Finset.range (j+1), E b * E (j-b)| ≤ ∑ b ∈ Finset.range (N+1), (E b)^2) := by
  intro E j N hj
  have hr : (∑ b ∈ Finset.range (j+1), E (j-b)^2) =
      ∑ b ∈ Finset.range (j+1), E b ^ 2 :=
    Finset.sum_range_reflect (fun b => E b ^ 2) (j+1)
  refine le_trans ?_ (Finset.sum_le_sum_of_subset_of_nonneg
    (Finset.range_mono (Nat.succ_le_succ hj)) (fun i _ _ => sq_nonneg (E i)))
  apply abs_le.mpr
  have h₁ := Finset.sum_le_sum (s := Finset.range (j+1))
    (fun i _ => show -(E i ^ 2 + E (j-i)^2) ≤ 2 * (E i * E (j-i)) by
      linarith [sq_nonneg (E i + E (j-i))])
  have h₂ := Finset.sum_le_sum (s := Finset.range (j+1))
    (fun i _ => show 2 * (E i * E (j-i)) ≤ E i ^ 2 + E (j-i)^2 by
      linarith [sq_nonneg (E i - E (j-i))])
  rw [Finset.sum_neg_distrib, Finset.sum_add_distrib, hr, ← Finset.mul_sum] at h₁
  rw [Finset.sum_add_distrib, hr, ← Finset.mul_sum] at h₂
  constructor <;> linarith
