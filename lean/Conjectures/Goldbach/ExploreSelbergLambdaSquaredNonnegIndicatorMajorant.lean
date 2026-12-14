import Mathlib

theorem Conjectures.Goldbach.ExploreSelbergLambdaSquaredNonnegIndicatorMajorant : (letI := Classical.propDecidable;
∀ (A : Finset ℕ) (P : ℕ) (lam : ℕ → ℝ), lam 1 = 1 → (∀ n ∈ A, Nat.Coprime n P → (Finset.sum (Nat.divisors (Nat.gcd n P)) lam) ^ 2 = 1) ∧ (((A.filter (fun n => Nat.Coprime n P)).card : ℝ) ≤ Finset.sum A (fun n => (Finset.sum (Nat.divisors (Nat.gcd n P)) lam) ^ 2))) := by
  let _ := Classical.propDecidable
  intro A P lam h
  have hone (n : ℕ) (hn : n.Coprime P) :
      (∑ d ∈ (n.gcd P).divisors, lam d) ^ 2 = 1 := by
    simp [show n.gcd P = 1 from hn, h]
  refine ⟨fun n _ hn => hone n hn, ?_⟩
  calc
    _ = ∑ n ∈ A, (if n.Coprime P then (1 : ℝ) else 0) := by
      rw [← Finset.sum_filter]
      simp
    _ ≤ _ := Finset.sum_le_sum fun n _ => by
      by_cases hn : n.Coprime P
      · simp only [ite_eq_left hn, hone n hn, le_refl]
      · simpa [hn] using sq_nonneg (∑ d ∈ (n.gcd P).divisors, lam d)
