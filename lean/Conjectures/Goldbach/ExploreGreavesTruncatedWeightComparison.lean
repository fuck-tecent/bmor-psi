import Mathlib


theorem Conjectures.Goldbach.ExploreGreavesTruncatedWeightComparison : (letI := Classical.propDecidable;
∀ (A : Finset ℕ) (w_G w_R : ℕ → ℝ) (Δ : ℝ),
  0 ≤ Δ →
  (∀ n ∈ A, (n.primeFactors.card ≤ 2 → w_G n ≤ 1) ∧ (3 ≤ n.primeFactors.card → w_G n ≤ 0)) →
  (∑ n ∈ A, w_R n) + Δ ≤ (∑ n ∈ A, w_G n) →
  (∑ n ∈ A, w_R n) + Δ ≤ ((A.filter (fun n : ℕ => n.primeFactors.card ≤ 2)).card : ℝ)) := by
  intro A w_G w_R Δ _ h hsum
  refine le_trans hsum ?_
  rw [Finset.card_eq_sum_ones, Nat.cast_sum, Finset.sum_filter]
  apply Finset.sum_le_sum
  intro n hn
  split_ifs with hc
  · have h1 := (h n hn).1 hc
    simpa using h1
  · exact (h n hn).2 (by omega)
