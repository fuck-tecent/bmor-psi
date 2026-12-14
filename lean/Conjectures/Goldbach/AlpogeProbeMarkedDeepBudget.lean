import Mathlib

theorem Conjectures.Goldbach.AlpogeProbeMarkedDeepBudget : (by
  classical
  exact
    ∀ a b : ℕ, 0 < a → 0 < b → ∀ k : ℕ, 1 ≤ k →
      (∏ p ∈ ((a*b*(a+b)).primeFactors.filter fun p => p^k ∣ a*b*(a+b)), p)^k * 4 ≤ (a+b)^3) := by
  intro a b ha hb k _
  rw [← Finset.prod_pow]
  apply le_trans (b := a*b*(a+b)*4)
  · apply Nat.mul_le_mul_right
    apply Nat.le_of_dvd (by positivity)
    apply Finset.prod_dvd_of_isRelPrime
    · intro p hp q hq hpq
      exact Nat.coprime_iff_isRelPrime.mp (Nat.coprime_pow_primes k k
        (Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hp).1)
        (Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hq).1) hpq)
    · intro p hp
      exact (Finset.mem_filter.mp hp).2
  · have h : a*b*4 ≤ (a+b)^2 := by
      zify
      nlinarith [sq_nonneg ((a:ℤ) - b)]
    calc
      _ = a*b*4*(a+b) := by ring
      _ ≤ (a+b)^2*(a+b) := Nat.mul_le_mul_right _ h
      _ = _ := by ring
