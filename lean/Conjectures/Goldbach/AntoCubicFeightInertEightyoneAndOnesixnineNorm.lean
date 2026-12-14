import Mathlib.Algebra.Ring.Int.Parity

theorem Conjectures.Goldbach.AntoCubicFeightInertEightyoneAndOnesixnineNorm : (by
  classical
  exact
    let nm81 : ℤ → ℤ → ℤ → ℤ := fun a b c =>
      a ^ 3 + 6 * a ^ 2 * c - 3 * a * b ^ 2 - 3 * a * b * c + 9 * a * c ^ 2 + b ^ 3 - 3 * b * c ^ 2 + c ^ 3
    let nm169 : ℤ → ℤ → ℤ → ℤ := fun a b c =>
      a ^ 3 + a ^ 2 * b + 9 * a ^ 2 * c - 4 * a * b ^ 2 - 7 * a * b * c + 14 * a * c ^ 2 +
      b ^ 3 + b ^ 2 * c - 4 * b * c ^ 2 + c ^ 3
    (∀ a b c : ℤ, ¬ (Even a ∧ Even b ∧ Even c) ↔ Odd (nm81 a b c)) ∧
    (∀ a b c : ℤ, ¬ (Even a ∧ Even b ∧ Even c) ↔ Odd (nm169 a b c))) := by
  constructor <;> intro a b c <;>
    simp only [← Int.not_even_iff_odd, Int.even_add, Int.even_sub, Int.even_mul, Int.even_pow] <;>
    by_cases ha : Even a <;> by_cases hb : Even b <;> by_cases hc : Even c <;>
    simp +decide [ha, hb, hc]
