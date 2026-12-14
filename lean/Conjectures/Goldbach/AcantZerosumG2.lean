import Mathlib

theorem Conjectures.Goldbach.AcantZerosumG2 : (by
  classical
  exact ∀ (n : ℕ) [NeZero n], 2 ≤ n → ¬ ∃ S : Finset (Fin (n-1)), S.Nonempty ∧ ∑ _i ∈ S, (1 : ZMod n) = 0) := by
  rintro n _ hn ⟨S, hS, hsum⟩
  rw [Finset.sum_const, nsmul_eq_mul, mul_one] at hsum
  have h1 : S.card ≤ n - 1 := by
    have := Finset.card_le_univ S
    simpa using this
  have h2 : n ∣ S.card := (CharP.cast_eq_zero_iff (ZMod n) n S.card).mp hsum
  have h3 := hS.card_pos
  have h4 := Nat.le_of_dvd h3 h2
  omega
