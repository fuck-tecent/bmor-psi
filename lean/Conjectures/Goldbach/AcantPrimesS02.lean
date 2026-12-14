import Mathlib

theorem Conjectures.Goldbach.AcantPrimesS02 : (by
  classical
  exact ∀ n p q : ℕ, p.Prime → q.Prime → p+q=n → 4 ≤ n) := by
  intro n p q hp hq h
  subst h
  have hp2 : 2 ≤ p := hp.two_le
  have hq2 : 2 ≤ q := hq.two_le
  omega
