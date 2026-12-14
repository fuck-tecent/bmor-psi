import Mathlib
import Conjectures.Goldbach.OaiDec12A14AlgebraicindependentExpPi.Part023EulerPi

/-
Adapted from OpenAI/math 0a7d702ba75db81ba09de7600adeefcd637588c1
https://github.com/openai/math/tree/0a7d702ba75db81ba09de7600adeefcd637588c1/lean
Apache License 2.0, see https://www.apache.org/licenses/LICENSE-2.0
Changes for Goldbach and v4.36.0 include regrouping modules, making
instances and arithmetic certificates explicit, and updating proofs.
Source module names appear below.
-/

theorem Conjectures.Goldbach.OaiDec12A14AlgebraicindependentExpPi : (by
  classical
  exact
    ∀ (β : ℂ) (hβ : β ∈ (algebraicClosure ℚ ℂ)) (hne : β ≠ 0), AlgebraicIndependent (algebraicClosure ℚ ℂ) (![Complex.exp β, (Real.pi : ℂ)] : Fin 2 → ℂ)) := by
  exact OAI.NumberTheory.Transcendence.Exponential.ExpAndPi.assembled
