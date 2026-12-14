import Mathlib

theorem Conjectures.Goldbach.AlpogeProbeLiftPolarization : (by
  classical
  exact
    ∀ N p : ℕ, p.Prime → ∀ k x y : ℕ, 0 < k → ¬ (p:ℤ) ∣ (N:ℤ)-2*x →
     (p:ℤ)^k ∣ (x:ℤ)*(N-(x:ℤ))-(y:ℤ)*(N-(y:ℤ)) →
     ((p:ℤ)^k ∣ ((x:ℤ)-y)) ∨ ((p:ℤ)^k ∣ (N:ℤ)-x-y)) := by
  intro N p hp k x y _ hreg h
  have hprime : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
  have hprod : (p : ℤ)^k ∣ ((x : ℤ)-y) * ((N : ℤ)-x-y) := by
    convert h using 1
    ring
  by_cases ha : (p : ℤ) ∣ (x : ℤ) - y
  · have hb : ¬ (p : ℤ) ∣ (N : ℤ) - x - y := by
      intro hb
      apply hreg
      convert dvd_sub hb ha using 1
      ring
    exact Or.inl (hprime.pow_dvd_of_dvd_mul_right k hb hprod)
  · exact Or.inr (hprime.pow_dvd_of_dvd_mul_left k ha hprod)
