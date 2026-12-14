import Mathlib.Data.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
-- Independent proof of finite_weighted_deduction (Our-Proof, WeightedComparison.lean,
-- e4aa0464dba2d3c313ac80a23d45e551191ef868). Only Mathlib lemmas are used.

theorem Conjectures.Goldbach.PortSignedWeightTripleDeduction : (by
  classical
  exact
    ∀ (α : Type) (indices : Finset α)
      (good triple : α → Prop) (coefficient weight : α → ℝ),
      (∀ i ∈ indices, 0 ≤ weight i) →
      (∀ i ∈ indices, coefficient i ≤ 1) →
      (∀ i ∈ indices, ¬ good i → ¬ triple i → coefficient i ≤ 0) →
      (∑ i ∈ indices, coefficient i * weight i) -
        (∑ i ∈ indices, if triple i then max (coefficient i) 0 * weight i else 0) ≤
        ∑ i ∈ indices, if good i then weight i else 0) := by
  classical
  intro α s good triple c w hw hc hbad
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_le_sum ?_
  intro i hi
  have h := hw i hi
  by_cases ht : triple i
  · rw [if_pos ht]
    have hle := mul_le_mul_of_nonneg_right (le_max_left (c i) 0) h
    exact (sub_nonpos.mpr hle).trans (by split <;> simp [h])
  · rw [if_neg ht, sub_zero]
    by_cases hg : good i
    · rw [if_pos hg]
      simpa using mul_le_mul_of_nonneg_right (hc i hi) h
    · rw [if_neg hg]
      exact mul_nonpos_of_nonpos_of_nonneg (hbad i hi hg ht) h
