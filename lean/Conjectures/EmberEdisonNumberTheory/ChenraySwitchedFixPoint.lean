import Mathlib
import Conjectures.EmberEdisonNumberTheory.ChenraySwitchedFixPoint.FixPt

/-
Adapted from Visio-Vanitas and contributors.
https://github.com/Visio-Vanitas/buchstab-switching/blob/e7e6b581bb47c9380d0874cc5c07ac896dbdb2d2/k2/ChenRay/Switched/FixPt.lean
-/

theorem Conjectures.EmberEdisonNumberTheory.ChenraySwitchedFixPoint :
    (by
  classical
  exact
    ∀ (x d : ℕ), 0 < d →
      (x : ℝ) / d ≤ (((x + d - 1) / d : ℕ) : ℝ) ∧ (((x / d : ℕ)) : ℝ) ≤ (x : ℝ) / d) := by
  intro x d hd
  exact ⟨ChenRay.Switched.Fx.cast_div_ceil x d hd, ChenRay.Switched.Fx.cast_div_floor x d⟩
