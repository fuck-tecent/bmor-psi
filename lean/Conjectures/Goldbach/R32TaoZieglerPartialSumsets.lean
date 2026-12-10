import Mathlib.Data.Nat.Prime.Basic
import Main
import Conjectures.Goldbach.GrhProgressionError
import Conjectures.Goldbach.R32TaoZieglerPartialSumsets.BergelsonKonig

theorem Conjectures.Goldbach.R32TaoZieglerPartialSumsets : (by
    classical
    exact ∃ (a b : ℕ → ℕ), Function.Injective a ∧ Function.Injective b ∧
      ∀ i j : ℕ, i < j → (a i + b j).Prime) := by
  classical
  exact TZPS.main_theorem (Conjectures.Goldbach.GrhProgressionError LFunction_eq_zero_re)
