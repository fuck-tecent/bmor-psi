import Mathlib

theorem Conjectures.Goldbach.R20ZmodUnitCountEven : (by
    classical
    exact ∀ (n : ℕ), 2 < n → Even (Nat.totient n)) := by
  intro n hn
  exact Nat.totient_even hn
