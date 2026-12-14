import Mathlib

theorem Conjectures.Goldbach.AcantPrimesS09 : (by
  classical
  exact ∀ n p q : ℕ, p.Prime → q.Prime → p+q=n → q=n-p) := by
  intro n p q hp hq he
  omega
