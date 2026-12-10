import Mathlib

theorem Conjectures.Goldbach.R32RpTwoNotIn : (by
    classical
    exact ¬ ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 2) := by
  rintro ⟨p, q, hp, hq, h⟩
  have hp2 := Nat.Prime.two_le hp
  have hq2 := Nat.Prime.two_le hq
  omega
