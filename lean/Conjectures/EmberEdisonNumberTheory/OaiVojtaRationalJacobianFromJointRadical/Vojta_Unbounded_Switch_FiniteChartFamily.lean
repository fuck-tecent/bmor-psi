import Conjectures.EmberEdisonNumberTheory.OaiVojtaGeneratedJacobianTransport.Unbounded_Switch_AsymptoticBounds
import Conjectures.EmberEdisonNumberTheory.OaiVojtaValuativeDomination.Unbounded_Switch_DominationCriterion

/-
SPDX-License-Identifier: Apache-2.0
Adapted from OpenAI/math 0a7d702ba75db81ba09de7600adeefcd637588c1.
Apache License 2.0: https://www.apache.org/licenses/LICENSE-2.0
-/

section
noncomputable section
open OAI.NumberTheory.Transcendence.Arith OAI.NumberTheory.Vojta.Geometry KaehlerDifferential

namespace OAI.NumberTheory.Vojta.Unbounded.Switch.RationalCharts

structure Menu (s : Stage) (I A : Type) where
  x : I → s.K
  independent : AlgebraicIndependent ℚ x
  ℓ : Ω[s.K⁄ℚ] [⋀^I]→ₗ[s.K] s.K
  norm : ℓ (D ℚ s.K ∘ x) = 1
  f : A → I → s.K
  J : A → s.K
  scale : s.K
  jac (a) : ℓ (dlog ℚ ∘ f a) = scale * J a
  tests : Finset s.K
  mem_x (k) : x k ∈ tests
  mem_f (a k) : f a k ∈ tests
  mem_J (a) : J a ∈ tests
  mem_scale : scale ∈ tests
  nonzero {t} : t ∈ tests → t ≠ 0
  rational : ∀ t ∈ tests, t ∈ IntermediateField.adjoin ℚ (Set.range x)

namespace Menu
variable {s : Stage} {I A : Type} (m : Menu s I A)

def score (i) (v : Place (s.F i)) (a : A) : ℝ :=
  Real.log (v.abv (s.ev (m.J a) i)) -
    ArithmeticJacobian.penalty v (fun k => s.ev (m.f a k) i)

end Menu
end OAI.NumberTheory.Vojta.Unbounded.Switch.RationalCharts
