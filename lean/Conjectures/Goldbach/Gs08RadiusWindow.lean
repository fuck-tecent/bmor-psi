import Mathlib.Data.Nat.Log
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Order.Interval.Finset.Nat

theorem Conjectures.Goldbach.Gs08RadiusWindow : (by
  classical
  exact
    ∀ n : ℕ, 65536 ≤ n → Even n → let P := (Finset.Ico 3 n).filter Nat.Prime; let k := Nat.log 2 n + 1; 17 ≤ k ∧ 2*k^3 < n) := by
  intro n hn _ P k
  have hl : 16 ≤ Nat.log 2 n := Nat.le_log_of_pow_le (by decide : 1 < 2) hn
  have h : ∀ j : ℕ, 16 ≤ j → 2 * (j + 1)^3 < 2^j := by
    intro j hj
    induction j, hj using Nat.le_induction with
    | base => decide
    | succ j hj ih =>
      have hpow := Nat.pow_le_pow_left (show 4 * (j + 1 + 1) ≤ 5 * (j + 1) by omega) 3
      rw [Nat.mul_pow, Nat.mul_pow] at hpow
      rw [pow_succ 2 j]
      omega
  exact ⟨Nat.succ_le_succ hl, (h _ hl).trans_le (Nat.pow_log_le_self 2 (by omega))⟩
