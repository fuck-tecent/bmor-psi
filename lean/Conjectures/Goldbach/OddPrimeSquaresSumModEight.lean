import Mathlib

theorem Conjectures.Goldbach.OddPrimeSquaresSumModEight : (by
    classical
    exact ∀ (s : ℕ) (f : Fin s → ℕ), (∀ i, (f i).Prime ∧ Odd (f i)) →
      (∑ i : Fin s, (f i) ^ 2) % 8 = s % 8) := by
  intro s f hf
  -- Each odd square is 1 modulo 8.
  have hsq : ∀ i, (f i) ^ 2 % 8 = 1 := by
    intro i
    have hmod2 : f i % 2 = 1 := Nat.odd_iff.mp (hf i).2
    have hmod8 : f i % 8 = 1 ∨ f i % 8 = 3 ∨ f i % 8 = 5 ∨ f i % 8 = 7 := by
      omega
    rcases hmod8 with h | h | h | h <;> rw [Nat.pow_mod, h]
  -- Reduce every summand modulo 8, then count the ones.
  rw [Finset.sum_nat_mod, Finset.sum_congr rfl (fun i _ => hsq i)]
  simp
