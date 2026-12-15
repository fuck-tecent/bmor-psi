import Mathlib

theorem Conjectures.Erdos.BealStepRoots : ((∀ (G : Type) [CommGroup G] (b : G) (e : ℕ), (e = 3 ∨ e = 5) → ∀ x : G, (x^e = b^11 ↔ ∃! y : G, y^e = b ∧ y^11 = x))) := by
  intro G _ b e he x
  constructor
  · intro hx
    rcases he with rfl | rfl
    · refine ⟨x ^ 2 * (b ^ 7)⁻¹, ⟨?_, ?_⟩, ?_⟩
      · rw [mul_pow, ← pow_mul, inv_pow, ← pow_mul, Nat.mul_comm 2 3, pow_mul, hx, ← pow_mul]
        rw [show 11 * 2 = 1 + 7 * 3 by decide, pow_add, pow_one, mul_inv_cancel_right]
      · rw [mul_pow, ← pow_mul, inv_pow, ← pow_mul]
        have h1 : x ^ (2 * 11) = x * (x ^ 3) ^ 7 := by
          rw [← pow_mul, show 2 * 11 = 1 + 3 * 7 by decide, pow_add, pow_one]
        rw [h1, hx, ← pow_mul, show 11 * 7 = 7 * 11 by decide, mul_inv_cancel_right]
      · rintro y ⟨hy1, hy2⟩
        have h : y = (y ^ 11) ^ 2 * ((y ^ 3) ^ 7)⁻¹ := by
          rw [← pow_mul, ← pow_mul, show 11 * 2 = 1 + 3 * 7 by decide, pow_add, pow_one, mul_inv_cancel_right]
        rw [hy1, hy2] at h
        exact h
    · refine ⟨x * (b ^ 2)⁻¹, ⟨?_, ?_⟩, ?_⟩
      · rw [mul_pow, inv_pow, ← pow_mul, hx]
        rw [show (11 : ℕ) = 1 + 2 * 5 by decide, pow_add, pow_one, mul_inv_cancel_right]
      · rw [mul_pow, inv_pow, ← pow_mul]
        have h1 : x ^ 11 = x * (x ^ 5) ^ 2 := by
          rw [← pow_mul, show (11 : ℕ) = 1 + 5 * 2 by decide, pow_add, pow_one]
        rw [h1, hx, ← pow_mul, show 11 * 2 = 2 * 11 by decide, mul_inv_cancel_right]
      · rintro y ⟨hy1, hy2⟩
        have h : y = y ^ 11 * ((y ^ 5) ^ 2)⁻¹ := by
          rw [← pow_mul, show (11 : ℕ) = 1 + 5 * 2 by decide, pow_add, pow_one, mul_inv_cancel_right]
        rw [hy1, hy2] at h
        exact h
  · rintro ⟨y, ⟨hy1, hy2⟩, _⟩
    rw [← hy2, ← hy1, ← pow_mul, ← pow_mul, Nat.mul_comm]
