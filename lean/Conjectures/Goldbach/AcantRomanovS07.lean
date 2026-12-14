import Mathlib.Algebra.Divisibility.Basic
import Mathlib.Algebra.Group.Nat.Defs

theorem Conjectures.Goldbach.AcantRomanovS07 : (by
  classical
  exact ∀ n p k m : ℕ, m ≤ k → n=p+2^k → n % 2^m = p % 2^m) := by
  intro n p k m hmk hn
  have hd : 2 ^ m ∣ (2 : ℕ) ^ k := pow_dvd_pow 2 hmk
  rw [hn, Nat.add_mod, Nat.mod_eq_zero_of_dvd hd, Nat.add_zero, Nat.mod_mod]
