import Mathlib

namespace Conjectures.QuadraticPrimes.LpfNext

/-- A fixed dyadic factor of two can be absorbed at any strictly smaller rational exponent. -/
theorem transfer_dyadic_exponent {A D a b : ℕ} (hlt : a * D < A * b)
    (blocks : ∀ X : ℕ, ∃ x n p : ℕ, X < x ∧ x ≤ n ∧ n ≤ 2 * x ∧
      p.Prime ∧ p ∣ n ^ 2 + 1 ∧ x ^ A < p ^ D) :
    ∀ B : ℕ, ∃ n p : ℕ, B < n ∧ p.Prime ∧ p ∣ n ^ 2 + 1 ∧ n ^ a < p ^ b := by
  intro B
  obtain ⟨x, n, p, hX, hxn, hnx, hp, hdvd, hpow⟩ := blocks (max B (2 ^ (a * D)))
  have hsize : 2 ^ (a * D) < x := (le_max_right _ _).trans_lt hX
  have hx : 0 < x := (Nat.zero_le _).trans_lt hsize
  have hb : b ≠ 0 := by
    rintro rfl
    simp at hlt
  refine ⟨n, p, ((le_max_left _ _).trans_lt hX).trans_le hxn, hp, hdvd, ?_⟩
  have hcross : (n ^ a) ^ D < (p ^ b) ^ D := calc
    (n ^ a) ^ D = n ^ (a * D) := (Nat.pow_mul ..).symm
    _ ≤ (2 * x) ^ (a * D) := Nat.pow_le_pow_left hnx _
    _ = 2 ^ (a * D) * x ^ (a * D) := Nat.mul_pow ..
    _ < x * x ^ (a * D) := Nat.mul_lt_mul_of_pos_right hsize (Nat.pow_pos hx)
    _ = x ^ (a * D + 1) := by rw [pow_succ, Nat.mul_comm]
    _ ≤ x ^ (A * b) := Nat.pow_le_pow_right hx hlt
    _ = (x ^ A) ^ b := Nat.pow_mul ..
    _ < (p ^ D) ^ b := Nat.pow_lt_pow_left hpow hb
    _ = (p ^ b) ^ D := by rw [← Nat.pow_mul, ← Nat.pow_mul, Nat.mul_comm D b]
  exact lt_of_not_ge fun h => hcross.not_ge (Nat.pow_le_pow_left h D)

end Conjectures.QuadraticPrimes.LpfNext
