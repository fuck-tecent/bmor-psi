import Mathlib

theorem Conjectures.TwinPrimes.Edge168Normal : (by
  classical
  exact
    ∀ (x : ℝ) (W : ℕ), 1 < x → 0 < W → 0 < x / W * ((Nat.totient W : ℝ) / W * Real.log x) ^ (-37 : ℤ)) := by
  intro x W hx hW
  have h1 : (0 : ℝ) < (Nat.totient W : ℝ) := by exact_mod_cast Nat.totient_pos.mpr hW
  have h2 : 0 < Real.log x := Real.log_pos hx
  have h3 : (0 : ℝ) < (W : ℝ) := by exact_mod_cast hW
  apply mul_pos (div_pos (by linarith) h3)
  apply zpow_pos
  exact mul_pos (div_pos h1 h3) h2
