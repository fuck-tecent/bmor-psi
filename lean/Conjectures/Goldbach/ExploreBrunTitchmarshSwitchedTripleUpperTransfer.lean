import Mathlib

theorem Conjectures.Goldbach.ExploreBrunTitchmarshSwitchedTripleUpperTransfer : (letI := Classical.propDecidable;
∀ (A : Finset ℕ) (P : ℕ → Prop) (w : ℕ → ℝ) (L U : ℝ),
  (∀ n ∈ A, 0 ≤ w n ∧ w n ≤ 1) →
  L ≤ (∑ n ∈ A, w n) →
  (∑ n ∈ A.filter (fun n : ℕ => ¬ P n), w n) ≤ U →
  L - U ≤ ((A.filter P).card : ℝ)) := by
  letI := Classical.propDecidable
  intro A P w L U hw hL hU
  have hsplit : (∑ n ∈ A.filter P, w n) + (∑ n ∈ A.filter (fun n : ℕ => ¬ P n), w n) =
      ∑ n ∈ A, w n := Finset.sum_filter_add_sum_filter_not A P w
  have hcard : (∑ n ∈ A.filter P, w n) ≤ ((A.filter P).card : ℝ) := by
    have h1 : (∑ n ∈ A.filter P, w n) ≤ ∑ _n ∈ A.filter P, (1 : ℝ) := by
      refine Finset.sum_le_sum fun n hn => ?_
      exact (hw n (Finset.mem_of_mem_filter n hn)).2
    simpa using h1
  linarith
