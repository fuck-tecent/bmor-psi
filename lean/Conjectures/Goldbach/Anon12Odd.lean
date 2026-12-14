import Mathlib

theorem Conjectures.Goldbach.Anon12Odd : (by
  classical
  exact
    let F := fun p : ℕ => Nat.Prime p ∧ ∃ l m : ℕ, Nat.Prime l ∧ p = l^2+m^2
    ∀ p : ℕ, F p → 2 < p → p % 4 = 1) := by
  intro F p h hp
  obtain ⟨hprime, l, m, _, heq⟩ := h
  have ho := hprime.eq_two_or_odd
  have sq (a : ℕ) : a ^ 2 % 4 = 0 ∨ a ^ 2 % 4 = 1 := by
    rw [Nat.pow_mod]
    have ha : a % 4 < 4 := Nat.mod_lt _ (by decide)
    interval_cases a % 4 <;> decide
  have hl := sq l
  have hm := sq m
  omega
