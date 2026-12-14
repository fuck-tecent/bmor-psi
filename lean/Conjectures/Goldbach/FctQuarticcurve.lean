import Mathlib
theorem Conjectures.Goldbach.FctQuarticcurve : (by
  classical
  exact
    ∀ x y z k : ℕ, 1 < x → 1 < y → 1 < z → 5 ≤ k → x^2+y^4=z^k →
    let X := -(y : ℤ)^2
    let Y := (x : ℤ)*y
    X ≠ 0 ∧ Y^2 = X^3 - (z : ℤ)^k*X) := by
  intro x y z k hx hy hz hk h
  constructor
  · have hy0 : (y : ℤ) ≠ 0 := by
      have hypos : (0 : ℤ) < (y : ℤ) := by
        exact_mod_cast (lt_trans Nat.zero_lt_one hy)
      exact ne_of_gt hypos
    exact neg_ne_zero.mpr (pow_ne_zero 2 hy0)
  · have hz' : (x : ℤ)^2 + (y : ℤ)^4 = (z : ℤ)^k := by
      exact_mod_cast h
    calc
      ((x : ℤ) * (y : ℤ))^2 = (x : ℤ)^2 * (y : ℤ)^2 := by ring
      _ = (-(y : ℤ)^2)^3 - (z : ℤ)^k * (-(y : ℤ)^2) := by
        rw [← hz']
        ring
