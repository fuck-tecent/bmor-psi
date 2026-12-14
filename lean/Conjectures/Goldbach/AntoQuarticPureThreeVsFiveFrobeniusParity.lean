import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.Ring.Int.Parity
import Mathlib.Tactic.NormNum.Parity


theorem Conjectures.Goldbach.AntoQuarticPureThreeVsFiveFrobeniusParity : (by
  classical
  exact
    let nmQ3 : ℤ → ℤ → ℤ → ℤ → ℤ := fun a b c d =>
      a ^ 4 - 12 * a ^ 2 * b * d - 6 * a ^ 2 * c ^ 2 + 12 * a * b ^ 2 * c + 36 * a * c * d ^ 2 -
      3 * b ^ 4 + 18 * b ^ 2 * d ^ 2 - 36 * b * c ^ 2 * d + 9 * c ^ 4 - 27 * d ^ 4
    let nmQ5 : ℤ → ℤ → ℤ → ℤ → ℤ := fun a b c d =>
      a ^ 4 - 20 * a ^ 2 * b * d - 10 * a ^ 2 * c ^ 2 + 20 * a * b ^ 2 * c + 100 * a * c * d ^ 2 -
      5 * b ^ 4 + 50 * b ^ 2 * d ^ 2 - 100 * b * c ^ 2 * d + 25 * c ^ 4 - 125 * d ^ 4
    (nmQ3 1 1 0 0 = -2 ∧ ∀ a b c d : ℤ, Odd (nmQ3 a b c d) ↔ Odd (a + b + c + d)) ∧
    (∀ a b c d : ℤ, nmQ5 a b c d ≠ 2 ∧ nmQ5 a b c d ≠ -2) ∧
    (∀ a b c d : ℤ, Odd (nmQ5 a b c d) ↔ Odd (a + b + c + d))) := by
  intro U V
  refine ⟨⟨by decide, ?_⟩, ?_, ?_⟩
  · intro a b c d
    simp +decide [U, Int.odd_add, Int.odd_sub, ← Int.not_odd_iff_even, Int.odd_mul, Int.odd_pow]
  · intro a b c d
    have t : ∀ r : ZMod 5, r^4 ≠ 2 ∧ r^4 ≠ -2 := by decide
    have e : (V a b c d : ZMod 5) = (a : ZMod 5)^4 := by
      dsimp [V]
      push_cast
      have g : (5 : ZMod 5) = 0 := by decide
      have h : (20 : ZMod 5) = 0 := by decide
      have i : (10 : ZMod 5) = 0 := by decide
      have j : (100 : ZMod 5) = 0 := by decide
      have k : (50 : ZMod 5) = 0 := by decide
      have l : (25 : ZMod 5) = 0 := by decide
      have m : (125 : ZMod 5) = 0 := by decide
      simp [g,h,i,j,k,l,m]
    constructor
    · intro h
      apply (t a).1
      rw [← e, h]
      norm_num
    · intro h
      apply (t a).2
      rw [← e, h]
      norm_num
  · intro a b c d
    simp +decide [V, Int.odd_add, Int.odd_sub, ← Int.not_odd_iff_even, Int.odd_mul, Int.odd_pow]
