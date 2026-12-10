import Mathlib

theorem Conjectures.Goldbach.R32PpSuperset : (by
    classical
    exact ∀ n : ℕ, (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ n = p + q) →
      ∃ p k q l : ℕ, p.Prime ∧ q.Prime ∧ 1 ≤ k ∧ 1 ≤ l ∧ n = p ^ k + q ^ l) := by
  rintro n ⟨p, q, hp, hq, hn⟩
  exact ⟨p, 1, q, 1, hp, hq, le_rfl, le_rfl, by simpa using hn⟩
