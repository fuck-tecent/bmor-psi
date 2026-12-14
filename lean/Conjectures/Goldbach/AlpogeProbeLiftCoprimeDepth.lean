import Mathlib

theorem Conjectures.Goldbach.AlpogeProbeLiftCoprimeDepth : (by
  classical
  exact
    ∀ N p : ℕ, p.Prime → ¬ p ∣ N → ∀ k x : ℕ, 0 < k →
      (p:ℤ)^k ∣ (x:ℤ)*((N:ℤ)-x) → (p^k ∣ x ∧ ¬ (p:ℤ) ∣ (N:ℤ)-x) ∨ ((p:ℤ)^k ∣ (N:ℤ)-x ∧ ¬ p ∣ x)) := by
  intro N p hp hpN k x hk hdiv
  have hpz : Prime (p:ℤ) := Nat.prime_iff_prime_int.mp hp
  by_cases h : (p:ℤ) ∣ (N:ℤ) - x
  · right
    have hx : ¬ p ∣ x := by
      intro hx
      apply hpN
      have h2 : (p:ℤ) ∣ ((N:ℤ) - x) + x := dvd_add h (Int.natCast_dvd_natCast.mpr hx)
      rw [sub_add_cancel] at h2
      exact Int.natCast_dvd_natCast.mp h2
    have hc0 : IsCoprime (p:ℤ) (x:ℤ) := by
      rw [Prime.coprime_iff_not_dvd hpz]
      intro h3
      exact hx (Int.natCast_dvd_natCast.mp h3)
    have hcop : IsCoprime ((p:ℤ)^k) (x:ℤ) := hc0.pow_left
    refine ⟨?_, hx⟩
    first
      | exact hcop.dvd_of_dvd_mul_left hdiv
      | exact hcop.dvd_of_dvd_mul_right hdiv
  · left
    have hc0 : IsCoprime (p:ℤ) ((N:ℤ) - x) := by
      rw [Prime.coprime_iff_not_dvd hpz]
      exact h
    have hcop : IsCoprime ((p:ℤ)^k) ((N:ℤ) - x) := hc0.pow_left
    refine ⟨?_, h⟩
    have h4 : ((p^k : ℕ) : ℤ) ∣ (x:ℤ) := by
      push_cast
      first
        | exact hcop.dvd_of_dvd_mul_right hdiv
        | exact hcop.dvd_of_dvd_mul_left hdiv
    exact Int.natCast_dvd_natCast.mp h4
