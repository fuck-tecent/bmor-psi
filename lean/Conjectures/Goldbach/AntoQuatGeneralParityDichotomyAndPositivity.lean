import Mathlib.Algebra.Ring.Int.Parity
import Mathlib.Algebra.Order.Ring.Int


theorem Conjectures.Goldbach.AntoQuatGeneralParityDichotomyAndPositivity : (by
  classical
  exact
    (∀ a b w x y z : ℤ, Odd a → Odd b →
      (Odd (w ^ 2 + a * x ^ 2 + b * y ^ 2 + a * b * z ^ 2) ↔ Odd (w + x + y + z))) ∧
    (∀ k b w x y z : ℤ, Odd b →
      (Odd (w ^ 2 + (2 * k) * x ^ 2 + b * y ^ 2 + (2 * k) * b * z ^ 2) ↔ Odd (w + y))) ∧
    (∀ a b w x y z : ℤ, 0 < a → 0 < b →
      0 ≤ w ^ 2 + a * x ^ 2 + b * y ^ 2 + a * b * z ^ 2)) := by
  refine ⟨?_, ?_, ?_⟩
  · intro a b w x y z ha hb
    simp [Int.odd_add, ← Int.not_odd_iff_even, Int.odd_pow, Int.odd_mul, ha, hb]
  · intro k b w x y z hb
    have ht : ¬Odd (2 : ℤ) := by decide
    simp [Int.odd_add, ← Int.not_odd_iff_even, Int.odd_pow, Int.odd_mul, ht, hb]
  · intro a b w x y z ha hb
    exact add_nonneg (add_nonneg (add_nonneg (sq_nonneg _)
      (mul_nonneg ha.le (sq_nonneg _))) (mul_nonneg hb.le (sq_nonneg _)))
      (mul_nonneg (mul_nonneg ha.le hb.le) (sq_nonneg _))
