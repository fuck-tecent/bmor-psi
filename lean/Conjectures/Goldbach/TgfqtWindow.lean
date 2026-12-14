import Mathlib

theorem Conjectures.Goldbach.TgfqtWindow : (by
  classical
  exact
    ∀ n j k : ℕ, 101*n/200 < j → 2*k ≤ n → n < 200*(j-k)) := by
  intro n j k hj hk
  omega
