import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Real.Basic

theorem Conjectures.Goldbach.ExploreWellFactorableModulusSplitDiscrepancyBound : (letI := Classical.propDecidable;
∀ (Q : Finset ℕ) (D₁ : ℕ) (lam E : ℕ → ℝ) (B₁ B₂ : ℝ),
  (∀ q ∈ Q, |lam q| ≤ 1) →
  (∑ q ∈ Q.filter (fun q : ℕ => q ≤ D₁), |E q|) ≤ B₁ →
  |∑ q ∈ Q.filter (fun q : ℕ => D₁ < q), lam q * E q| ≤ B₂ →
  |∑ q ∈ Q, lam q * E q| ≤ B₁ + B₂) := by
  letI := Classical.propDecidable
  intro Q D₁ lam E B₁ B₂ hlam hsmall hlarge
  have hs : |∑ q ∈ Q.filter (fun q : ℕ => q ≤ D₁), lam q * E q| ≤ B₁ := by
    calc
      |∑ q ∈ Q.filter (fun q : ℕ => q ≤ D₁), lam q * E q| ≤
          ∑ q ∈ Q.filter (fun q : ℕ => q ≤ D₁), |lam q * E q| :=
        Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ q ∈ Q.filter (fun q : ℕ => q ≤ D₁), |E q| := by
        apply Finset.sum_le_sum
        intro q hq
        rw [abs_mul]
        exact le_trans (mul_le_mul_of_nonneg_right (hlam q (Finset.mem_filter.mp hq).1)
          (abs_nonneg (E q))) (by rw [one_mul])
      _ ≤ B₁ := hsmall
  have hsplit :
      (∑ q ∈ Q.filter (fun q : ℕ => q ≤ D₁), lam q * E q) +
      (∑ q ∈ Q.filter (fun q : ℕ => D₁ < q), lam q * E q) =
      ∑ q ∈ Q, lam q * E q := by
    simpa only [not_le] using
      (Finset.sum_filter_add_sum_filter_not Q (fun q : ℕ => q ≤ D₁)
        (fun q => lam q * E q))
  rw [← hsplit]
  exact le_trans (abs_add_le _ _) (add_le_add hs hlarge)
