import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Tactic.Order

theorem Conjectures.Goldbach.OddPrimeSquareModEight : (by
    classical
    exact ∀ p : ℕ, p.Prime → Odd p → p ^ 2 % 8 = 1) := by
  intro p _ hodd
  have hmod2 : p % 2 = 1 := Nat.odd_iff.mp hodd
  have hmod8 : p % 8 = 1 ∨ p % 8 = 3 ∨
      p % 8 = 5 ∨ p % 8 = 7 := by
    omega
  rcases hmod8 with h | h | h | h <;>
    rw [Nat.pow_mod, h]
