import Mathlib


theorem Conjectures.Goldbach.AnfHlpowerSquareTargetCriterion : (by
  classical
  exact
    ∀ k : ℕ, 2 ≤ k →
      ((∃ p m : ℕ, p.Prime ∧ k ^ 2 = p + m ^ 2) ↔ (2 * k - 1).Prime)) := by
  intro k hk
  constructor
  · rintro ⟨p, m, hp, h⟩
    have hmk : m < k := by
      by_contra hc
      have h1 : k ^ 2 ≤ m ^ 2 := Nat.pow_le_pow_left (by omega) 2
      have h2 := hp.two_le
      omega
    have hp' : p = (k + m) * (k - m) := by
      rw [← Nat.sq_sub_sq]
      omega
    rw [hp'] at hp
    rcases Nat.prime_mul_iff.mp hp with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · have h3 : k + m = 2 * k - 1 := by omega
      rw [← h3]
      exact h1
    · omega
  · intro h
    refine ⟨2 * k - 1, k - 1, h, ?_⟩
    obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
    have e1 : 2 * (j + 1) - 1 = 2 * j + 1 := by omega
    rw [e1, Nat.add_sub_cancel]
    ring
