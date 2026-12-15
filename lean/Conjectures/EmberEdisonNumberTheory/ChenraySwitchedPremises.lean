import Mathlib
import Conjectures.EmberEdisonNumberTheory.ChenraySwitchedPremises.Premises

/-
Adapted from Visio-Vanitas and contributors.
https://github.com/Visio-Vanitas/buchstab-switching/blob/e7e6b581bb47c9380d0874cc5c07ac896dbdb2d2/k2/ChenRay/Switched/Premises.lean
-/

theorem Conjectures.EmberEdisonNumberTheory.ChenraySwitchedPremises :
    (by
  classical
  exact
    ∀ t : ℝ, 60 ≤ t →
      0 ≤ (1 + 1 / (2 * t) + (13 / 20) / t ^ 2) / (2 * t) + t * Real.exp (-t / 2) / 15 +
        8000000 * Real.exp (-2 * t)) := by
  intro t ht
  have ht0 : 0 < t := by linarith
  have h : 0 ≤ ChenRay.Switched.Pup t := by
    unfold ChenRay.Switched.Pup
    positivity
  exact h
