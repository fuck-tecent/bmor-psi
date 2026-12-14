import Mathlib
import Conjectures.Goldbach.OaiDec12B19Schanuel.Part119Proof

/-
Adapted from OpenAI/math 0a7d702ba75db81ba09de7600adeefcd637588c1
https://github.com/openai/math/tree/0a7d702ba75db81ba09de7600adeefcd637588c1/lean
Apache License 2.0, see https://www.apache.org/licenses/LICENSE-2.0
Changes for Goldbach and v4.36.0 include regrouping modules, making
instances and arithmetic certificates explicit, and updating proofs.
Source module names appear below.
-/

theorem Conjectures.Goldbach.OaiDec12B19Schanuel : (by
  classical
  exact
    ∀ (n : ℕ) (z : Fin n → ℂ) (hz : LinearIndependent ℚ z), (n : Cardinal) ≤ Algebra.trdeg ℚ (IntermediateField.adjoin ℚ
          (Set.range z ∪ Set.range (Complex.exp ∘ z)))) := by
  exact OAI.NumberTheory.Transcendence.Schanuel.Conjecture.holds
