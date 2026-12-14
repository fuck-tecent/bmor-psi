import Mathlib

theorem Conjectures.Goldbach.TgfqtBettiSum : (by
  classical
  exact
    ∀ d r : ℕ, (∑ k ∈ Finset.range (d+1), 2^r * Nat.choose (r+k) k) = 2^r * Nat.choose (r+d+1) (r+1)) := by
  intro d r
  rw [← Finset.mul_sum, Nat.add_comm r d, ← Nat.sum_range_add_choose]
  exact congrArg (fun x : ℕ => 2^r * x) (Finset.sum_congr rfl fun k _ => by
    rw [← Nat.choose_symm_add, Nat.add_comm r k])
