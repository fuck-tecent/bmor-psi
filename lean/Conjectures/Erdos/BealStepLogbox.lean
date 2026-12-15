import Mathlib

theorem Conjectures.Erdos.BealStepLogbox : ((∀ H x a : ℕ, 1 < x → 3 ≤ a → x^a ≤ H → a ≤ Nat.log 2 H ∧ x^3 ≤ H)) := by
  intro H x a hx ha hxa
  have h2a : 2 ^ a ≤ H := Nat.le_trans (Nat.pow_le_pow_left hx a) hxa
  have hH_pos : H ≠ 0 := by
    have : 0 < 2 ^ a := Nat.pow_pos (by decide)
    omega
  constructor
  · exact (Nat.le_log_iff_pow_le (by decide) hH_pos).mpr h2a
  · exact Nat.le_trans (Nat.pow_le_pow_right (by omega) ha) hxa
