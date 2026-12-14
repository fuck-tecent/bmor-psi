import Mathlib

theorem Conjectures.Goldbach.BealCarry : (by
  classical
  exact
    ∀ p k : ℕ, Nat.Prime p → 0 < k → k < p → p ∣ Nat.choose p k) := by
  intro p k hp hk hkp
  exact Nat.Prime.dvd_choose_self hp (by omega) hkp
