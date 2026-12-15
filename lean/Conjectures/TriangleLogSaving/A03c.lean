import Mathlib.Data.Nat.Log
import Mathlib.Data.Finset.Range
import Mathlib.Data.Finset.Filter

theorem Conjectures.TriangleLogSaving.A03c : (∀ n : ℕ, 2 ≤ n →
 let k := Nat.log 2 n
 n < 2 * 2^k ∧ 2^k ≤ n ∧ ((Finset.range n).filter (fun i => 2 * 2^i ≤ n)) = Finset.range k) := by
  intro n hn k
  have hpos : n ≠ 0 := by omega
  have hpow := Nat.lt_pow_succ_log_self (by decide : 1 < 2) n
  rw [Nat.pow_succ, Nat.mul_comm] at hpow
  refine ⟨hpow, Nat.pow_log_le_self _ hpos, ?_⟩
  ext i
  simp only [Finset.mem_filter, Finset.mem_range]
  have hiff : 2 * 2^i ≤ n ↔ i < k := by
    rw [Nat.mul_comm, ← Nat.pow_succ, ← Nat.le_log_iff_pow_le (by decide : 1 < 2) hpos]
    exact Iff.rfl
  rw [hiff]
  have : k ≤ n := Nat.log_le_self _ _
  omega
