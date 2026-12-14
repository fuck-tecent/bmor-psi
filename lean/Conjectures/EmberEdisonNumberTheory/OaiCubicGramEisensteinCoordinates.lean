import Mathlib
import Conjectures.EmberEdisonNumberTheory.OaiCubicGramEisensteinCoordinates.Coordinates

/-
SPDX-License-Identifier: Apache-2.0
Adapted from OpenAI/math 0a7d702ba75db81ba09de7600adeefcd637588c1.
Apache License 2.0: https://www.apache.org/licenses/LICENSE-2.0
-/

theorem Conjectures.EmberEdisonNumberTheory.OaiCubicGramEisensteinCoordinates :
    (let ω := Complex.exp (2 * (Real.pi : ℂ) * Complex.I / 3)
    let A := Algebra.adjoin ℤ ({ω} : Set ℂ)
    (∀ z : A, ∃ a b : ℤ, (z : ℂ) = (a : ℂ) + b * ω) ∧
      (∀ X : ℝ, Set.Finite {z : A | Complex.normSq (z : ℂ) ≤ X})) := by
  exact ⟨OAI.CubicFirstMoment.exists_coordinates, OAI.CubicFirstMoment.finite_norm_le⟩
