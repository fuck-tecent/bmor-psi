import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.Nat.Find

theorem Conjectures.TwinPrimes.Edge168Adjacent : (by
  classical
  exact
    ∀ N a b : ℕ, N ≤ a → a < b → Nat.Prime a → Nat.Prime b → b ≤ N+168 → ∃ p q : ℕ, N ≤ p ∧ p < q ∧ Nat.Prime p ∧ Nat.Prime q ∧ q ≤ p+168 ∧ ∀ r, p < r → r < q → ¬ Nat.Prime r) := by
  classical
  intro N a b hNa hab ha hb hb'
  have ex : ∃ r : ℕ, a < r ∧ Nat.Prime r := ⟨b, hab, hb⟩
  obtain ⟨hlt, hp⟩ := Nat.find_spec ex
  have hle := Nat.find_min' ex (show a < b ∧ Nat.Prime b from ⟨hab, hb⟩)
  refine ⟨a, Nat.find ex, hNa, hlt, ha, hp, by omega, ?_⟩
  intro r har hr hprime
  exact Nat.find_min ex hr ⟨har, hprime⟩
