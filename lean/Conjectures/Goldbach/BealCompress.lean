import Mathlib

theorem Conjectures.Goldbach.BealCompress : (by
  classical
  exact
    ∀ a : ℕ, 3 ≤ a → ∃ d : ℕ, d ∣ a ∧ (d = 4 ∨ (Nat.Prime d ∧ 3 ≤ d))) := by
  intro a ha
  by_cases h4 : 4 ∣ a
  · exact ⟨4, h4, Or.inl rfl⟩
  · have key : ∃ c, c ∣ a ∧ c % 2 = 1 ∧ 3 ≤ c := by
      by_cases hodd : a % 2 = 1
      · exact ⟨a, dvd_refl a, hodd, ha⟩
      · exact ⟨a / 2, Nat.div_dvd_of_dvd (by omega), by omega, by omega⟩
    obtain ⟨c, hca, hc2, hc3⟩ := key
    have hp : (Nat.minFac c).Prime := Nat.minFac_prime (by omega)
    have hpc : Nat.minFac c ∣ c := Nat.minFac_dvd c
    have hp2 := hp.two_le
    have hpne : Nat.minFac c ≠ 2 := by
      intro h
      rw [h] at hpc
      omega
    exact ⟨Nat.minFac c, dvd_trans hpc hca, Or.inr ⟨hp, by omega⟩⟩
