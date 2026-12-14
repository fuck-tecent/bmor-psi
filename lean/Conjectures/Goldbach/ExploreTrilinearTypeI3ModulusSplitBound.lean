import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.NumberTheory.Divisors
import Mathlib.Tactic

theorem Conjectures.Goldbach.ExploreTrilinearTypeI3ModulusSplitBound : (letI := Classical.propDecidable;
∀ (Q : Finset ℕ) (lam E : ℕ → ℝ),
  (∀ q ∈ Q, 1 ≤ q ∧ |lam q| ≤ (∑ d ∈ q.divisors, (d.divisors.card : ℝ))) →
  |∑ q ∈ Q, lam q * E q| ^ 2 ≤
    (∑ q ∈ Q, (∑ d ∈ q.divisors, (d.divisors.card : ℝ)) ^ 2) *
      (∑ q ∈ Q, (E q) ^ 2)) := by
  classical
  intro Q lam E h
  rw [sq_abs]
  have hc := Finset.sum_mul_sq_le_sq_mul_sq Q lam E
  have hb : (∑ q ∈ Q, (lam q) ^ 2) ≤
      ∑ q ∈ Q, (∑ d ∈ q.divisors, (d.divisors.card : ℝ)) ^ 2 := by
    apply Finset.sum_le_sum
    intro q hq
    have hq' := (h q hq).2
    have hn : 0 ≤ ∑ d ∈ q.divisors, (d.divisors.card : ℝ) := by positivity
    have hp := mul_nonneg (sub_nonneg.mpr hq') (add_nonneg hn (abs_nonneg (lam q)))
    nlinarith [sq_abs (lam q)]
  exact hc.trans (mul_le_mul_of_nonneg_right hb (by positivity))
