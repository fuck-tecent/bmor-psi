import Conjectures.EmberEdisonNumberTheory.OaiVojtaGeneratedJacobianMoves.Unbounded_Switch_GeneratedExpressions
import Conjectures.EmberEdisonNumberTheory.OaiVojtaGeneratedJacobianMoves.Unbounded_Switch_ProjectiveLineSpecialization
import Conjectures.EmberEdisonNumberTheory.OaiVojtaGeneratedJacobianTransport.Unbounded_Switch_GeneratedJacobianBound

/-
SPDX-License-Identifier: Apache-2.0
Adapted from OpenAI/math 0a7d702ba75db81ba09de7600adeefcd637588c1.
Apache License 2.0: https://www.apache.org/licenses/LICENSE-2.0
-/

theorem Conjectures.EmberEdisonNumberTheory.OaiVojtaGeneratedJacobianTransport :
    (∀ {I K : Type} [Field K] [CharZero K] [Fintype I] [DecidableEq I]
      {x : I → K} {j : K} {l : Multiset ℕ},
      OAI.NumberTheory.Vojta.Unbounded.Switch.Generated x j l → AlgebraicIndependent ℚ x →
      ∀ (y : K → I → K), ∃ g : K → K, (∀ t, OAI.NumberTheory.Vojta.Unbounded.Switch.Generated (y t) (g t) l) ∧
        ∀ z : Option K, (∀ i, OAI.NumberTheory.Vojta.Unbounded.Switch.Specializes z (fun t => y t i) (x i)) →
          OAI.NumberTheory.Vojta.Unbounded.Switch.Specializes z g j) := by
  intro I K _ _ _ _ x j l h hx y
  exact OAI.NumberTheory.Vojta.Unbounded.Switch.Generated.transport h hx y
