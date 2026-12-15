import Mathlib

theorem Conjectures.Erdos.BealStepThreshold : ((∀ H R a b c : ℕ, 1 < H → 0 < a → 0 < b → 0 < c → H^3 < R^5 → R^(a*b*c) ≤ H^(b*c+a*c+a*b) → 3*(a*b*c) < 5*(b*c+a*c+a*b))) := by
  intro H R a b c hH ha hb hc hR h
  by_contra! bad
  have q := Nat.pow_lt_pow_left hR (show a*b*c ≠ 0 by positivity)
  rw [← pow_mul, ← pow_mul, Nat.mul_comm 5, pow_mul R] at q
  have z := Nat.pow_le_pow_left h 5
  rw [← pow_mul H, Nat.mul_comm _ 5] at z
  exact (not_lt_of_ge (Nat.pow_le_pow_right (by omega : 0 < H) bad)) (q.trans_le z)
