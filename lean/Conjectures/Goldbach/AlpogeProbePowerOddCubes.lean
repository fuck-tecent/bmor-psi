import Mathlib

theorem Conjectures.Goldbach.AlpogeProbePowerOddCubes : (by
  classical
  exact
    ∀ p q : ℕ, p.Prime → q.Prime → 3 < p → 3 < q →
      (p^3+q^3) % 9 ∈ ({0,2,7} : Finset ℕ) ∧ (p+q) ∣ (p^3+q^3)) := by

  classical
  intro p q hp hq hp3 hq3
  have hcube : ∀ r : ℕ, r.Prime → 3 < r → r ^ 3 % 9 = 1 ∨ r ^ 3 % 9 = 8 := by
    intro r hr hr3
    have hndvd : ¬ (3 ∣ r) := by
      intro hd
      rcases hr.eq_one_or_self_of_dvd 3 hd with h | h <;> omega
    have hm3 : r % 3 ≠ 0 := by
      intro h0
      exact hndvd (Nat.dvd_of_mod_eq_zero h0)
    have hrem : r % 9 = 1 ∨ r % 9 = 2 ∨ r % 9 = 4 ∨ r % 9 = 5 ∨ r % 9 = 7 ∨ r % 9 = 8 := by
      omega
    rw [Nat.pow_mod]
    rcases hrem with h | h | h | h | h | h <;> rw [h] <;> decide
  constructor
  · have hp9 := hcube p hp hp3
    have hq9 := hcube q hq hq3
    rw [Nat.add_mod]
    rcases hp9 with h1 | h1 <;> rcases hq9 with h2 | h2 <;> rw [h1, h2] <;> decide
  · rw [← Int.natCast_dvd_natCast]
    push_cast
    exact ⟨(p : ℤ) ^ 2 - (p : ℤ) * (q : ℤ) + (q : ℤ) ^ 2, by ring⟩
