import Mathlib.Data.Nat.Prime.Basic

theorem Conjectures.Goldbach.AnfLemoineImpliesOddTernary : (
by
  classical
  exact
    (∀ n : ℕ, 3 ≤ n → ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 2 * n + 1 = p + 2 * q) →
    (∀ n : ℕ, 3 ≤ n →
      ∃ p₁ p₂ p₃ : ℕ, p₁.Prime ∧ p₂.Prime ∧ p₃.Prime ∧ 2 * n + 1 = p₁ + p₂ + p₃)
) := by
  intro h n hn
  obtain ⟨p, q, hp, hq, hsum⟩ := h n hn
  exact ⟨p, q, q, hp, hq, hq, by omega⟩
