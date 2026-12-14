import Mathlib

theorem Conjectures.Goldbach.Lucas1878BinomialCongruenceModP : (letI := Classical.propDecidable;
∀ (p m n : ℕ), Nat.Prime p →
  Nat.choose m n % p = (Nat.choose (m / p) (n / p) * Nat.choose (m % p) (n % p)) % p) := by
  intro p m n hp
  haveI : Fact p.Prime := ⟨hp⟩
  have h := Choose.choose_modEq_choose_mod_mul_choose_div_nat (p := p) (n := m) (k := n)
  rw [Nat.mul_comm] at h
  exact h
