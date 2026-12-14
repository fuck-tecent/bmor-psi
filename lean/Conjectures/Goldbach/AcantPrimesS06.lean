import Mathlib

theorem Conjectures.Goldbach.AcantPrimesS06 : (by
  classical
  exact ∀ n p q : ℕ, Even n → p.Prime → q.Prime → p+q=n → (Odd p ↔ Odd q)) := by
  intro n p q hn hp hq hsum
  have h : Even (p + q) := by
    rw [hsum]
    exact hn
  rw [Nat.even_add] at h
  rw [← Nat.not_even_iff_odd, ← Nat.not_even_iff_odd]
  exact not_congr h
