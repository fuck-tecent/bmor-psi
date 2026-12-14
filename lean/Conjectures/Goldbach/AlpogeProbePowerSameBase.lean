import Mathlib

theorem Conjectures.Goldbach.AlpogeProbePowerSameBase : (by
  classical
  exact
    ∀ p q i j : ℕ, p.Prime → q.Prime → 0 < i → 0 < j →
     Nat.gcd (p^i) (p^i+q^j) = if p=q then p^(min i j) else 1) := by
  classical
  intro p q i j hp hq hi hj
  have hshift : Nat.gcd (p^i) (p^i + q^j) = Nat.gcd (p^i) (q^j) := by
    rw [add_comm (p^i) (q^j), Nat.gcd_add_self_right]
  by_cases hpq : p = q
  · rw [if_pos hpq, hshift, hpq]
    by_cases hij : i ≤ j
    · rw [min_eq_left hij, Nat.gcd_eq_left (Nat.pow_dvd_pow _ hij)]
    · rw [min_eq_right (le_of_lt (Nat.lt_of_not_ge hij)),
        Nat.gcd_eq_right (Nat.pow_dvd_pow _ (le_of_lt (Nat.lt_of_not_ge hij)))]
  · rw [if_neg hpq, hshift]
    exact (Nat.coprime_pow_primes i j hp hq hpq).gcd_eq_one
