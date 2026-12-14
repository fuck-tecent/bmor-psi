import Mathlib

theorem Conjectures.Goldbach.AntCycloPolyEvalOnePrimePower : (by
  classical
  exact ∀ (p k : ℕ), p.Prime → 1 ≤ k →
    Polynomial.eval (1 : ℤ) (Polynomial.cyclotomic (p ^ k) ℤ) = (p : ℤ)) := by
  intro p k hp hk
  haveI := Fact.mk hp
  obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
  exact Polynomial.eval_one_cyclotomic_prime_pow j
