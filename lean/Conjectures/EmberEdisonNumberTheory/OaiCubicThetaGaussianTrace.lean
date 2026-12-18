import Mathlib
import Conjectures.EmberEdisonNumberTheory.OaiCubicGramCharacterEstimate.LatticePoisson
import Conjectures.EmberEdisonNumberTheory.OaiCubicThetaGaussianTrace.GaussianTrace

/-
SPDX-License-Identifier: Apache-2.0
Goldbach entry for the mathematics of openai.
https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/CubicMoment/Estimates/GaussianTrace.lean
-/

theorem Conjectures.EmberEdisonNumberTheory.OaiCubicThetaGaussianTrace : (∀ (t : ℝ), 0 < t → ∀ (w : ℂ),
      OAI.CubicFirstMoment.traceFourier
        (fun z : ℂ => Complex.exp (-(t : ℂ) * ‖z‖^2)) w =
      ((Real.pi / t : ℝ) : ℂ) * Complex.exp ((-4 * Real.pi^2 / t * Complex.normSq w : ℝ) : ℂ)) := by
  intro t ht w
  exact OAI.CubicFirstMoment.traceFourier_gaussian ht w
