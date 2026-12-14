import Mathlib

theorem Conjectures.Goldbach.AnfoLinearCoupledTripleDivisibilityPin : (by
  classical
  exact
    (∀ k n p q : ℕ, k.Prime → 5 ≤ k → p.Prime → q.Prime → k ∣ n → p + k * q = 2 * n → p = k) ∧
    (∀ n p₁ p₂ q : ℕ, 4 ≤ n → 3 ∣ n → p₁.Prime → p₂.Prime → q.Prime →
      3 ≤ p₁ → 3 ≤ p₂ → 3 ≤ q → p₁ + q = 2 * n → p₂ + 3 * q = 2 * n →
      p₂ = 3 ∧ 3 * (q + 1) = 2 * n ∧ 3 * (p₁ - 1) = 4 * n)) := by
  have pin (k n p q : ℕ) (hk : k.Prime) (hp : p.Prime)
      (hd : k ∣ n) (he : p + k * q = 2 * n) : p = k := by
    have hsum : k ∣ p + k * q := he.symm ▸ (dvd_mul_of_dvd_right hd 2 : k ∣ 2 * n)
    obtain ⟨s, hs⟩ := hsum
    have hdiv : k ∣ p := by
      refine ⟨s - q, ?_⟩
      rw [Nat.mul_sub, ← hs]
      omega
    exact ((Nat.dvd_prime hp).mp hdiv |>.resolve_left hk.ne_one).symm
  constructor
  · intro k n p q hk _ hp _ hd he
    exact pin k n p q hk hp hd he
  · intro n p₁ p₂ q _ hd _ hp₂ _ _ _ _ h₁ h₂
    have h := pin 3 n p₂ q (by decide) hp₂ hd h₂
    exact ⟨h, by omega, by omega⟩
