import Mathlib

theorem Conjectures.Goldbach.AntoRealZsqrtTwentytwoNarrowVsWideNormTwo : (by
  classical
  exact
    ((14 : ℤ) ^ 2 - 22 * (3 : ℤ) ^ 2 = -2 ∧ ∀ x y : ℤ, x ^ 2 - 22 * y ^ 2 ≠ 2) ∧
    ((5 : ℤ) ^ 2 - 23 * (1 : ℤ) ^ 2 = 2 ∧ (39 : ℤ) ^ 2 - 31 * (7 : ℤ) ^ 2 = 2 ∧
     (6 : ℤ) ^ 2 - 34 * (1 : ℤ) ^ 2 = 2) ∧
    (∀ d a b : ℤ, Odd (a ^ 2 - 2 * d * b ^ 2) → Odd a) ∧
    (∀ m a b : ℤ, Odd (a ^ 2 - (2 * m + 1) * b ^ 2) → Odd (a + b))) := by
  refine ⟨⟨by decide, ?_⟩, by decide, ?_, ?_⟩
  · intro x y h
    have hn : ∀ z : ZMod 11, z ^ 2 ≠ 2 := by decide
    apply hn (x : ZMod 11)
    have he := congrArg (fun t : ℤ => (t : ZMod 11)) h
    push_cast at he
    simpa only [show (22 : ZMod 11) = 0 by decide, zero_mul, sub_zero] using he
  · intro d a b h
    simpa [Int.odd_sub, Int.odd_pow, Int.even_mul] using h
  · intro m a b h
    rw [Int.odd_add]
    simpa [Int.odd_sub, Int.odd_pow, Int.even_mul, Int.even_pow,
      Int.odd_mul, show ¬ Odd (2 : ℤ) by decide] using h
