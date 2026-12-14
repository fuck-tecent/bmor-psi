import Conjectures.EmberEdisonNumberTheory.OaiVojtaGeneratedJacobianMoves.Unbounded_Switch_GeneratedExpressions
import Conjectures.EmberEdisonNumberTheory.OaiVojtaLogarithmicDifferentialLaws.Geometry_LogDifferential_Basic
import Mathlib.FieldTheory.IntermediateField.Adjoin.Defs
import Mathlib.LinearAlgebra.Alternating.Basic

/-
SPDX-License-Identifier: Apache-2.0
Adapted from OpenAI/math 0a7d702ba75db81ba09de7600adeefcd637588c1.
Apache License 2.0: https://www.apache.org/licenses/LICENSE-2.0
-/

section
namespace OAI.NumberTheory.Vojta.Unbounded.Switch

open KaehlerDifferential OAI.NumberTheory.Vojta.Geometry

def ValuativeDominationCriterion : Prop :=
  ∀ {K I : Type} [Field K] [CharZero K] [Fintype I] [DecidableEq I]
    (O : ValuationSubring K) (_ : ∀ q, algebraMap ℚ K q ∈ O)
    (x : I → K) (ℓ : Ω[K⁄ℚ] [⋀^I]→ₗ[K] K) (_ : ℓ (D ℚ K ∘ x) = 1)
    (S : Finset K) (_ : ∀ t ∈ S, t ∈ IntermediateField.adjoin ℚ (Set.range x)),
    ∃ (j : K) (l : Multiset ℕ), Generated x j l ∧
      ∀ f : I → K, (∀ i, f i ∈ S) →
        O.valuation (ℓ (dlog ℚ ∘ f)) ≤ O.valuation j ∧
        ((∀ i, O.valuation (f i) = 1) → (∃ t ∈ S, t ≠ 0 ∧ O.valuation t ≠ 1) →
          O.valuation (ℓ (dlog ℚ ∘ f)) < O.valuation j)

end OAI.NumberTheory.Vojta.Unbounded.Switch
