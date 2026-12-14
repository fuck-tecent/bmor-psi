import Mathlib.NumberTheory.NumberField.Cyclotomic.Basic
import Mathlib.Tactic.Convert

theorem Conjectures.Goldbach.AntCycloFieldFinrankTotient : (by
  classical
  exact ∀ (n : ℕ) [NeZero n],
    Module.finrank ℚ (CyclotomicField n ℚ) = Nat.totient n) := by
  intro n hn
  have : NeZero (n : ℚ) := ⟨by exact_mod_cast NeZero.ne n⟩
  have : IsCyclotomicExtension {n} ℚ (CyclotomicField n ℚ) := by
    convert! CyclotomicField.isCyclotomicExtension n ℚ using 1
  exact IsCyclotomicExtension.Rat.finrank n (CyclotomicField n ℚ)
