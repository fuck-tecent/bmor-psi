import Mathlib

theorem Conjectures.Goldbach.AlpogeProbePowerOddSquares : (by
  classical
  exact
    ∀ p q : ℕ, p.Prime → q.Prime → Even (p^2+q^2) →
      p^2+q^2 = 8 ∨ (p^2+q^2) % 24 = 2 ∨ (p^2+q^2) % 24 = 10 ∨ p^2+q^2=18) := by

  classical
  intro p q hp hq hev
  have hsq24 : ∀ r : ℕ, r.Prime → r ≠ 2 → r ≠ 3 → r ^ 2 % 24 = 1 := by
    intro r hr hr2 hr3
    have hodd : r % 2 = 1 := by
      rcases hr.eq_two_or_odd with h | h
      · exact absurd h hr2
      · exact h
    have hndvd3 : ¬ (3 ∣ r) := by
      intro hd
      rcases hr.eq_one_or_self_of_dvd 3 hd with h | h
      · omega
      · exact hr3 h.symm
    have hm3 : r % 3 ≠ 0 := fun h0 => hndvd3 (Nat.dvd_of_mod_eq_zero h0)
    have hrem : r % 24 = 1 ∨ r % 24 = 5 ∨ r % 24 = 7 ∨ r % 24 = 11 ∨
        r % 24 = 13 ∨ r % 24 = 17 ∨ r % 24 = 19 ∨ r % 24 = 23 := by omega
    rw [Nat.pow_mod]
    rcases hrem with h | h | h | h | h | h | h | h <;> rw [h]
  by_cases hp2 : p = 2
  · subst hp2
    rcases hq.eq_two_or_odd with rfl | hqodd
    · left; norm_num
    · exfalso
      rcases hev with ⟨k, hk⟩
      have h1 : (2 ^ 2 + q ^ 2) % 2 = 0 := by omega
      have h2 : q ^ 2 % 2 = 1 := by rw [Nat.pow_mod, hqodd]
      omega
  · by_cases hq2 : q = 2
    · subst hq2
      rcases hp.eq_two_or_odd with rfl | hpodd
      · left; norm_num
      · exfalso
        rcases hev with ⟨k, hk⟩
        have h1 : (p ^ 2 + 2 ^ 2) % 2 = 0 := by omega
        have h2 : p ^ 2 % 2 = 1 := by rw [Nat.pow_mod, hpodd]
        omega
    · by_cases hp3 : p = 3
      · subst hp3
        by_cases hq3 : q = 3
        · subst hq3; right; right; right; norm_num
        · right; right; left
          have hq1 := hsq24 q hq hq2 hq3
          rw [Nat.add_mod, hq1]
          decide
      · by_cases hq3 : q = 3
        · subst hq3
          right; right; left
          have hp1 := hsq24 p hp hp2 hp3
          rw [Nat.add_mod, hp1]
          decide
        · right; left
          have hp1 := hsq24 p hp hp2 hp3
          have hq1 := hsq24 q hq hq2 hq3
          rw [Nat.add_mod, hp1, hq1]
