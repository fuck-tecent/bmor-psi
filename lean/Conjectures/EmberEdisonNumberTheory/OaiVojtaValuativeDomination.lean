import Conjectures.EmberEdisonNumberTheory.OaiVojtaGeneratedJacobianMoves.Unbounded_Switch_GeneratedExpressions
import Conjectures.EmberEdisonNumberTheory.OaiVojtaLogarithmicDifferentialLaws.Geometry_LogDifferential_Basic
import Conjectures.EmberEdisonNumberTheory.OaiHigherAbcRelativeJacobianTransfer.Shared_FieldDerivation
import Conjectures.EmberEdisonNumberTheory.OaiVojtaValuativeDomination.Unbounded_Switch_ValuativeDomination

/-
SPDX-License-Identifier: Apache-2.0
Adapted from OpenAI/math 0a7d702ba75db81ba09de7600adeefcd637588c1.
Apache License 2.0: https://www.apache.org/licenses/LICENSE-2.0
Copyright (c) 2019 Johannes Hölzl. All rights reserved.
-/

theorem Conjectures.EmberEdisonNumberTheory.OaiVojtaValuativeDomination :
    (∀ {K I : Type} [Field K] [CharZero K] [Fintype I] [DecidableEq I]
      (O : ValuationSubring K), (∀ q : ℚ, algebraMap ℚ K q ∈ O) →
      ∀ (x : I → K) (ℓ : AlternatingMap K (KaehlerDifferential ℚ K) K I),
        ℓ (KaehlerDifferential.D ℚ K ∘ x) = 1 →
        ∀ S : Finset K, (∀ t ∈ S, t ∈ IntermediateField.adjoin ℚ (Set.range x)) →
        ∃ (j : K) (l : Multiset ℕ), OAI.NumberTheory.Vojta.Unbounded.Switch.Generated x j l ∧
          ∀ f : I → K, (∀ i, f i ∈ S) →
            O.valuation (ℓ (OAI.NumberTheory.Vojta.Geometry.dlog ℚ ∘ f)) ≤ O.valuation j ∧
            ((∀ i, O.valuation (f i) = 1) → (∃ t ∈ S, t ≠ 0 ∧ O.valuation t ≠ 1) →
              O.valuation (ℓ (OAI.NumberTheory.Vojta.Geometry.dlog ℚ ∘ f)) < O.valuation j)) := by
  exact OAI.NumberTheory.Vojta.Unbounded.Switch.valuativeDomination
