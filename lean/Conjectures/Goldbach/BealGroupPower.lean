import Mathlib

theorem Conjectures.Goldbach.BealGroupPower : (by
  classical
  exact
    ∀ e : ℕ, 2 ≤ e →
    let j := (e+4095)/4096
    let d := e/j
    ∀ x : ℕ, (x^j)^d ∣ x^e) := by
  intro e _he j d x
  rw [← pow_mul, Nat.mul_comm j d]
  exact pow_dvd_pow x (Nat.div_mul_le_self e j)
