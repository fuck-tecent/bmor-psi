import Mathlib

theorem Conjectures.Goldbach.R32QnNegUnits : (by
    classical
    exact ∀ (n : ℕ) [NeZero n],
      (Finset.univ.filter (fun x : ZMod n => IsUnit (-x))) =
      (Finset.univ.filter (fun x : ZMod n => IsUnit x))) := by
  intro n _
  apply Finset.filter_congr
  intro x _
  constructor
  · intro h; simpa using h.neg
  · intro h; exact h.neg
