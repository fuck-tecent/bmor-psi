import Mathlib

theorem Conjectures.EhMomentFrontier.EhMomentTail : (by
  classical
  exact ∀ (s : Finset ℕ) (f : ℕ → ℝ) (M : ℝ),
    (∀ i ∈ s, 0 ≤ f i) → (∑ i ∈ s, f i) ≤ M →
    ∀ u : ℝ, 0 < u → u * ((s.filter (fun i => u ≤ f i)).card : ℝ) ≤ M) := by
  classical
  intro s f M hnn hsum u hu
  let t := s.filter (fun i => u ≤ f i)
  have hcard : (∑ i ∈ t, u) = u * (t.card : ℝ) := by
    rw [Finset.sum_const, nsmul_eq_mul, mul_comm]
  have h1 : u * (t.card : ℝ) ≤ ∑ i ∈ t, f i := by
    rw [← hcard]
    exact Finset.sum_le_sum (fun i hi => (Finset.mem_filter.mp hi).2)
  have h2 : (∑ i ∈ t, f i) ≤ ∑ i ∈ s, f i := by
    refine Finset.sum_le_sum_of_subset_of_nonneg ?_ ?_
    · intro i hi
      exact (Finset.mem_filter.mp hi).1
    · intro i hi _
      exact hnn i hi
  exact h1.trans (h2.trans hsum)
