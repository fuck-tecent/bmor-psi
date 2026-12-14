import Conjectures.Goldbach.OaiDec12B11HoffmanAlgebraicindependentPiOddzeta.Part061Horizontal
import Mathlib.RingTheory.AlgebraicIndependent.Basic
import Conjectures.Goldbach.OaiDec12B12AlgebraicindependentLogarithms.Part004Defs

/-
Adapted from OpenAI/math 0a7d702ba75db81ba09de7600adeefcd637588c1
https://github.com/openai/math/tree/0a7d702ba75db81ba09de7600adeefcd637588c1/lean
Apache License 2.0, see https://www.apache.org/licenses/LICENSE-2.0
Changes for Goldbach and v4.36.0 include regrouping modules, making
instances and arithmetic certificates explicit, and updating proofs.
Source module names appear below.
-/

-- OAI.NumberTheory.Transcendence.Exponential.LogScaled
section

/-! Independence with moving coefficients for logarithms, exponentials. -/

noncomputable section

namespace OAI.NumberTheory.Transcendence.Exponential

open Arith

def LogAIScaled.{u} : Prop :=
  ∀ (ι : Type u) (ℓ : ι → ℂ), (∀ i, Complex.exp (ℓ i) ∈ qbar) → LinearIndependent ℚ ℓ →
    ∀ σ : Scale, AlgebraicIndependent σ.S (σ.ι ∘ ℓ)

def ExpOverLogScaled : Prop :=
  ∀ β : qbar, β ≠ 0 → ∀ σ : Scale,
    Transcendental ↥(σ.S ⊔ logField.map σ.ι) (σ.ι (Complex.exp β))

end OAI.NumberTheory.Transcendence.Exponential

end
end

-- OAI.NumberTheory.Transcendence.Exponential.Numerical.OverLog
section

/-! Exponential independence over logarithms. -/

section

namespace OAI.NumberTheory.Transcendence.Exponential

def ExpOverLog : Prop :=
  ∀ β : qbar, β ≠ 0 → Transcendental logField (Complex.exp β)

end OAI.NumberTheory.Transcendence.Exponential

end
end
