import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.Abel

theorem Conjectures.Goldbach.AcantZerosumS07 : (by
  classical
  exact ∀ (n : ℕ) [NeZero n] (x y : ZMod n), x+y=0 ↔ y=-x) := by
  intro n _ x y
  constructor
  · intro h
    calc
      y = -x + (x + y) := by abel
      _ = -x := by rw [h, add_zero]
  · rintro rfl
    exact add_neg_cancel x
