import Mathlib


theorem Conjectures.Goldbach.AnfLinearPPlus3qMod6Lock : (by
  classical
  exact
    ∀ k : ℕ, 1 ≤ k →
      ((∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 6 * k = p + 3 * q) ↔ (2 * k - 1).Prime)) := by
  intro k hk
  constructor
  · rintro ⟨p, q, hp, hq, h⟩
    have h3 : p = 3 := by
      rcases hp.eq_one_or_self_of_dvd 3 (by omega) with h' | h'
      · omega
      · omega
    have h4 : q = 2 * k - 1 := by omega
    rw [← h4]
    exact hq
  · intro h
    exact ⟨3, 2 * k - 1, Nat.prime_three, h, by have := h.two_le; omega⟩
