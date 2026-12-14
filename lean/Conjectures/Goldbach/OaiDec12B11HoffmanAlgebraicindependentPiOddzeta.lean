import Mathlib
import Conjectures.Goldbach.OaiDec12B11HoffmanAlgebraicindependentPiOddzeta.Part114HoffmanBasis

/-
Adapted from OpenAI/math 0a7d702ba75db81ba09de7600adeefcd637588c1
https://github.com/openai/math/tree/0a7d702ba75db81ba09de7600adeefcd637588c1/lean
Apache License 2.0, see https://www.apache.org/licenses/LICENSE-2.0
Changes for Goldbach and v4.36.0 include regrouping modules, making
instances and arithmetic certificates explicit, and updating proofs.
Source module names appear below.
-/

theorem Conjectures.Goldbach.OaiDec12B11HoffmanAlgebraicindependentPiOddzeta : (by
  classical
  exact
    AlgebraicIndependent (algebraicClosure ℚ ℂ) (fun
          | (none : Option ℕ) => (Real.pi : ℂ)
          | some n => riemannZeta (2 * n + 3))) := by
  classical
  exact OAI.NumberTheory.Transcendence.MixedTate.Hoffman.PiOddIndependent.assembled
