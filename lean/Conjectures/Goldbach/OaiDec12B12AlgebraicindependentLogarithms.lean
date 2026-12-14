import Mathlib
import Conjectures.Goldbach.OaiDec12B12AlgebraicindependentLogarithms.Part126ExponentialAndLogarithmIndependence

/-
Adapted from OpenAI/math 0a7d702ba75db81ba09de7600adeefcd637588c1
https://github.com/openai/math/tree/0a7d702ba75db81ba09de7600adeefcd637588c1/lean
Apache License 2.0, see https://www.apache.org/licenses/LICENSE-2.0
Changes for Goldbach and v4.36.0 include regrouping modules, making
instances and arithmetic certificates explicit, and updating proofs.
Source module names appear below.
-/

theorem Conjectures.Goldbach.OaiDec12B12AlgebraicindependentLogarithms : (by
  classical
  exact
    ∀ (ι : Type) (ℓ : ι → ℂ), (∀ i, Complex.exp (ℓ i) ∈ (algebraicClosure ℚ ℂ)) →
          LinearIndependent ℚ ℓ → AlgebraicIndependent (algebraicClosure ℚ ℂ) ℓ) := by
  exact OAI.NumberTheory.Transcendence.Exponential.LogAI.assembled
