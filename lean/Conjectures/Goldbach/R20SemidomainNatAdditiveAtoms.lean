import Mathlib

theorem Conjectures.Goldbach.R20SemidomainNatAdditiveAtoms : (by
    classical
    exact ∀ (n : ℕ), (n ≠ 0 ∧ ∀ a b : ℕ, n = a + b → a = 0 ∨ b = 0) ↔ n = 1) := by
  intro n
  constructor
  · rintro ⟨hn, ha⟩
    have hh : 1 + (n - 1) = n := by omega
    rcases ha 1 (n - 1) hh.symm with h | h <;> omega
  · rintro rfl
    exact ⟨by decide, fun a b h => by omega⟩
