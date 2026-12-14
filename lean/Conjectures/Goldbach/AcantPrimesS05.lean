import Mathlib

theorem Conjectures.Goldbach.AcantPrimesS05 : (by
  classical
  exact ∀ n p q : ℕ, Odd n → p.Prime → q.Prime → p+q=n → p ≠ q) := by
  intro n p q hn hp hq h
  subst h
  intro hpq
  subst hpq
  rcases hn with ⟨j, hj⟩
  omega
