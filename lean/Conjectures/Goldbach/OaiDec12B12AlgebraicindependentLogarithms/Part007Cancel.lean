import Conjectures.Goldbach.OaiDec12B12AlgebraicindependentLogarithms.Part004Defs
import Conjectures.Goldbach.OaiDec12B12AlgebraicindependentLogarithms.Part006Witness

/-
Adapted from OpenAI/math 0a7d702ba75db81ba09de7600adeefcd637588c1
https://github.com/openai/math/tree/0a7d702ba75db81ba09de7600adeefcd637588c1/lean
Apache License 2.0, see https://www.apache.org/licenses/LICENSE-2.0
Changes for Goldbach and v4.36.0 include regrouping modules, making
instances and arithmetic certificates explicit, and updating proofs.
Source module names appear below.
-/

-- OAI.NumberTheory.Transcendence.Exponential.Displacement.Cancel
section

/-!
# Ruling out witnesses suffices

This is our internal interface for the character obstruction proof in P4.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Exponential.Displacement

open Matrix Groups Arith

/-- No algebraic displacement witness can occur over `P`. Here the
matrix and extra blocks of `x` are `M*P` (with `P` viewed in the sequence
field) and `z`, respectively. -/
def Cancels {ι : Type} [Fintype ι] [DecidableEq ι]
    (G : Subgroup (GL ι ℂ)) (P : GL ι ℂ) : Prop :=
  ∀ (σ : Scale) (M : GL ι ℂ), (∀ i j, M i j ∈ σ.S) →
  ∀ {ν : Type} [Fintype ν] (z : ν → ℂ), (∀ j, z j ∈ σ.S) →
  ∀ (β : qbar) (a : ℂ), a ∈ σ.S →
  ∀ (x : Coord ι ν → ℂ) (y : ℂ),
    x = glueCoords (M.val * P.val.map σ.ι) z →
    y = a * σ.ι (Complex.exp β) →
    Witness G x y → False

def CancelToChar : Prop :=
  ∀ {ι : Type} [Fintype ι] [DecidableEq ι] (G : Subgroup (GL ι ℂ)) (P : GL ι ℂ),
    ZClosed (G : Set (GL ι ℂ)) → ZConnected (G : Set (GL ι ℂ)) →
    DefinedOver qbar (G : Set (GL ι ℂ)) →
    Cancels G P → TorsorCharObstruction G P

end OAI.NumberTheory.Transcendence.Exponential.Displacement

end
end
end
