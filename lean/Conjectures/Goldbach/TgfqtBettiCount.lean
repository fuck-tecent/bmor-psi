import Mathlib.Data.Nat.Choose.Sum

theorem Conjectures.Goldbach.TgfqtBettiCount : (by
  classical
  exact
    ∀ m k : ℕ, k ≤ m → (∑ s ∈ (Finset.range m).powerset, Nat.choose s.card k) = 2^(m-k) * Nat.choose m k) := by
  intro m k hk
  rw [Finset.sum_powerset_apply_card (fun i => Nat.choose i k), Finset.card_range]
  simp only [nsmul_eq_mul, Nat.cast_id]
  rw [show m + 1 = k + (m - k + 1) by omega, Finset.sum_range_add]
  have hz : (∑ i ∈ Finset.range k, m.choose i * i.choose k) = 0 := by
    exact Finset.sum_eq_zero fun i hi => by
      rw [Nat.choose_eq_zero_of_lt (Finset.mem_range.mp hi), mul_zero]
  rw [hz, zero_add, mul_comm, ← Nat.sum_range_choose, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Nat.choose_mul (Nat.le_add_right k i), Nat.add_sub_cancel_left]
