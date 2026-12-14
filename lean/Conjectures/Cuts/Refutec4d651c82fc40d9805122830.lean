import Mathlib

theorem Conjectures.Cuts.Refutec4d651c82fc40d9805122830 : ¬ (by
  classical
  exact (¬ ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ 5 < q ∧ 5 < r ∧ q < 11 ∧ r < 11 ∧ 2 * q + 3 * r = 2 * 11 + 3 * 5) ∧
    (∀ p : ℕ, p.Prime → 13 ≤ p →
      ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ 5 < q ∧ 5 < r ∧ q < p ∧ r < p ∧ 2 * q + 3 * r = 2 * p + 3 * 5)) := by
  intro h
  obtain ⟨q, r, hq, hr, hq5, hr5, hq13, hr13, he⟩ := h.2 13 (by decide) (by decide)
  have h10 : q ≠ 10 := fun e => (by decide : ¬ Nat.Prime 10) (e ▸ hq)
  have h9 : r ≠ 9 := fun e => (by decide : ¬ Nat.Prime 9) (e ▸ hr)
  omega
