import Mathlib

theorem Conjectures.Goldbach.R32SdMod01HalfGe : (by
    classical
    exact ∀ n : ℕ, 1 ≤ n → n ≤ 2 * (n - (n + 1) / 3)) := by
  intro n hn
  omega
