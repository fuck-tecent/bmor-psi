import Mathlib

theorem Conjectures.Goldbach.AcantRomanovS03 : (by
  classical
  exact ∀ n p k : ℕ, p.Prime → 1 ≤ k → n=p+2^k → (Odd n ↔ Odd p)) := by
  classical
  intro n p k hp hk h
  rw [h]
  have h2 : Even (2 ^ k) := even_two.pow_of_ne_zero (by omega)
  rw [Nat.odd_add]
  simp [h2]
