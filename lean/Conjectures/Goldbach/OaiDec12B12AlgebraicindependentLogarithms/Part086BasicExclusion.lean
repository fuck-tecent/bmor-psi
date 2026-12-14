import Conjectures.Goldbach.OaiDec12B11HoffmanAlgebraicindependentPiOddzeta.Part035Reindex
import Conjectures.Goldbach.OaiDec12B12AlgebraicindependentLogarithms.Part004Defs

/-
Adapted from OpenAI/math 0a7d702ba75db81ba09de7600adeefcd637588c1
https://github.com/openai/math/tree/0a7d702ba75db81ba09de7600adeefcd637588c1/lean
Apache License 2.0, see https://www.apache.org/licenses/LICENSE-2.0
Changes for Goldbach and v4.36.0 include regrouping modules, making
instances and arithmetic certificates explicit, and updating proofs.
Source module names appear below.
-/

-- OAI.NumberTheory.Transcendence.Exponential.BasicExclusion
section

/-! Binomial exclusion needed for exponential–Tate independence. -/

noncomputable section

namespace OAI.NumberTheory.Transcendence.Exponential

open Arith

def BasicExclusion : Prop :=
  ∀ (σ : Scale) (β : qbar), β ≠ 0 → ∀ m : ℤ,
    Transcendental σ.S (σ.ι (Complex.exp β / tatePeriod ^ m))

end OAI.NumberTheory.Transcendence.Exponential

end
end
