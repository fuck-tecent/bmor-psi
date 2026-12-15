import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Nat.Prime.Defs
import Mathlib.Algebra.Order.Floor.Semiring

/-
Adapted from Visio-Vanitas and contributors.
https://github.com/Visio-Vanitas/buchstab-switching/blob/e7e6b581bb47c9380d0874cc5c07ac896dbdb2d2/k2/ChenRay/Switched/Premises.lean
-/

namespace ChenRay.Switched

/-- `P(x) = Σ_{p ≤ x} p`. -/
noncomputable def psum (x : ℝ) : ℝ :=
  ∑ p ∈ (Finset.range (Nat.floor x + 1)).filter Nat.Prime, (p : ℝ)

noncomputable def Pup (t : ℝ) : ℝ :=
  (1 + 1 / (2 * t) + (13 / 20) / t ^ 2) / (2 * t) + t * Real.exp (-t / 2) / 15 +
    8000000 * Real.exp (-2 * t)

noncomputable def Plow (t : ℝ) : ℝ :=
  (1 + 1 / (2 * t) + (1 / 2) / t ^ 2) / (2 * t) - t * Real.exp (-t / 2) / 15 -
    8000000 * Real.exp (-2 * t)

/-- Upper bound for `Σ_{p ≤ e^t} p`, `t ≥ 60`. -/
def PSumUp : Prop := ∀ t : ℝ, 60 ≤ t → psum (Real.exp t) ≤ Real.exp (2 * t) * Pup t

/-- Lower bound for `Σ_{p ≤ e^t} p`, `t ≥ 60`. -/
def PSumLow : Prop := ∀ t : ℝ, 60 ≤ t → Real.exp (2 * t) * Plow t ≤ psum (Real.exp t)

end ChenRay.Switched
