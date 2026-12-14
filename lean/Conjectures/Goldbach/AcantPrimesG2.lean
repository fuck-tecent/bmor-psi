import Mathlib

theorem Conjectures.Goldbach.AcantPrimesG2 : (by
  classical
  exact ∀ n p q : ℕ, Odd n → p.Prime → q.Prime → p+q=n → (p=2 ∨ q=2)) := by
  intro n p q hn hp hq h
  obtain ⟨k, hk⟩ := hn
  rcases hp.eq_two_or_odd with h1 | h1 <;> rcases hq.eq_two_or_odd with h2 | h2 <;> omega
