import Mathlib

theorem Conjectures.Goldbach.AcantRomanovS10 : (by
  classical
  exact ∀ n p k : ℕ, p.Prime → n=p+2^k → n ≥ 3) := by
  intro n p k hp hn
  have hp2 : 2 ≤ p := hp.two_le
  have h1 : 1 ≤ 2 ^ k := Nat.one_le_two_pow
  omega
