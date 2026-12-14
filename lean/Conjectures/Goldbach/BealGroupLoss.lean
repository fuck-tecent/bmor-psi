import Mathlib.Data.Nat.Basic

theorem Conjectures.Goldbach.BealGroupLoss : (by
  classical
  exact
    ∀ e : ℕ, 2 ≤ e →
    let j := (e+4095)/4096
    let d := e/j
    4096 * (e % j) < e) := by
  intro e he
  have h : 0 < (e + 4095) / 4096 := by omega
  have hm := Nat.mod_lt e h
  change 4096 * (e % ((e + 4095) / 4096)) < e
  omega
