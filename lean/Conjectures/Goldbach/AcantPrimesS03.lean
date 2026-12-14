import Mathlib

theorem Conjectures.Goldbach.AcantPrimesS03 : (by
  classical
  exact ∀ n : ℕ, 3 ≤ n → Odd n → ((∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p+q=n) ↔ (n-2).Prime)) := by
  intro n hn hodd
  constructor
  · rintro ⟨p, q, hp, hq, hpq⟩
    rcases hp.eq_two_or_odd' with hp2 | hpodd
    · have hq' : n - 2 = q := by omega
      rw [hq']
      exact hq
    rcases hq.eq_two_or_odd' with hq2 | hqodd
    · have hp' : n - 2 = p := by omega
      rw [hp']
      exact hp
    · exfalso
      have hev : Even (p + q) := hpodd.add_odd hqodd
      rw [hpq] at hev
      exact (Nat.not_even_iff_odd.mpr hodd) hev
  · intro hprime
    exact ⟨2, n - 2, Nat.prime_two, hprime, by omega⟩
