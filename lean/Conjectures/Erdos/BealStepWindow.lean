import Mathlib

theorem Conjectures.Erdos.BealStepWindow : ((∀ u d U e f : ℕ, 0 < e → e*f=15 → u^e ≤ U → U < d^15 → ∀ r : ℕ, u % (d^f) = r % (d^f) → u = r % (d^f))) := by
  intro u d U e f he h hu hd r hr
  have lt : u < d^f := by
    by_contra! bad
    have z := Nat.pow_le_pow_left bad e
    rw [←pow_mul, Nat.mul_comm f, h] at z
    exact (not_le_of_gt (hu.trans_lt hd)) z
  exact (Nat.mod_eq_of_lt lt).symm.trans hr
