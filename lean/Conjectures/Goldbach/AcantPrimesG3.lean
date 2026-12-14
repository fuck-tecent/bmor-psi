import Mathlib

theorem Conjectures.Goldbach.AcantPrimesG3 : (by
  classical
  exact ∀ n p q : ℕ, Even n → 4 < n → p.Prime → q.Prime → p+q=n → Odd p ∧ Odd q) := by
  intro n p q hn h4 hp hq h
  obtain ⟨k, hk⟩ := hn
  rw [Nat.odd_iff, Nat.odd_iff]
  rcases hp.eq_two_or_odd with h1 | h1 <;> rcases hq.eq_two_or_odd with h2 | h2 <;> omega
