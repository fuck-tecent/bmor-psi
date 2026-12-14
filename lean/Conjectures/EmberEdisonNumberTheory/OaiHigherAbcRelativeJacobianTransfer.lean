import Conjectures.EmberEdisonNumberTheory.OaiHigherAbcAffineNormalization
import Conjectures.EmberEdisonNumberTheory.OaiHigherAbcAffineNormalization.Geometry_ArithmeticJacobian_HeightCriterion
import Conjectures.EmberEdisonNumberTheory.OaiHigherAbcAffineNormalization.Arith_AlgHeight_Defs
import Conjectures.EmberEdisonNumberTheory.OaiVojtaBaseFieldCost.Unbounded_RamificationMean
import Conjectures.EmberEdisonNumberTheory.OaiVojtaRamificationChargeNonnegative.Unbounded_FieldTerms
import Conjectures.EmberEdisonNumberTheory.OaiVojtaLogarithmicDifferentialLaws.Geometry_LogDifferential_Basic
import Conjectures.EmberEdisonNumberTheory.OaiHigherAbcRelativeJacobianTransfer.Unbounded_HigherAbc_JacobianBound

/-
SPDX-License-Identifier: Apache-2.0
Adapted from OpenAI/math 0a7d702ba75db81ba09de7600adeefcd637588c1.
Apache License 2.0: https://www.apache.org/licenses/LICENSE-2.0
-/

theorem Conjectures.EmberEdisonNumberTheory.OaiHigherAbcRelativeJacobianTransfer :
    ((∀ {ι K : Type} {F E : ι → Type} [Field K] [CharZero K] [Algebra.EssFiniteType ℚ K]
      [∀ i, Field (F i)] [∀ i, NumberField (F i)] [∀ i, Field (E i)] [∀ i, NumberField (E i)]
      [∀ i, Algebra (F i) (E i)] {u : Ultrafilter ι} {eval : K → ∀ i, E i},
      Filter.Eventually (fun i => eval 0 i = 0) u →
      Filter.Eventually (fun i => eval 1 i = 1) u →
      (∀ x y, Filter.Eventually (fun i => eval (x + y) i = eval x i + eval y i) u) →
      (∀ x y, Filter.Eventually (fun i => eval (x * y) i = eval x i * eval y i) u) →
      (∃ r, ∀ i, Module.finrank (F i) (E i) ≤ r) →
      ∀ {H : ι → ℝ}, Filter.Tendsto H u Filter.atTop →
      (∃ r : ι → ℝ, (∀ i, 0 < r i) ∧
        ∀ C : ℝ → ℝ, Filter.Eventually (fun i => C (r i) * OAI.NumberTheory.Vojta.Unbounded.cost (r i) (F i) ≤ H i) u) →
      (∀ x : K, ∃ C, Filter.Eventually (fun i => OAI.NumberTheory.Transcendence.Arith.height (eval x i) ≤ C * H i) u) →
      ∀ {I : Type} [Fintype I] [DecidableEq I]
        (b : Module.Basis I K (KaehlerDifferential ℚ K)) {A : Type} [Fintype A] [Nonempty A]
        (f : A → I → K), (∀ a j, f a j ≠ 0) →
      ∀ J : A → K, (∀ a, J a = b.det (fun j => OAI.NumberTheory.Vojta.Geometry.dlog ℚ (f a j))) →
        (∀ a, J a ≠ 0) → ∀ {ε : ℝ}, 0 < ε →
      Filter.Eventually (fun i => ∀ sel : OAI.NumberTheory.Transcendence.Arith.Place (E i) → A,
        finsum (fun v : OAI.NumberTheory.Transcendence.Arith.Place (E i) => v.weight *
          (Real.log (v.abv (eval (J (sel v)) i)) -
            OAI.NumberTheory.Vojta.Geometry.ArithmeticJacobian.penalty v (fun j => eval (f (sel v) j) i))) ≤
          OAI.NumberTheory.Vojta.Unbounded.charge (F i) (E i) + ε * H i) u) →
    OAI.NumberTheory.Vojta.Unbounded.SharpHigherAbc) := by
  intro bound
  apply OAI.NumberTheory.Vojta.Unbounded.HigherAbc.of_relativeJacobian
  intro ι K F E _ _ _ _ _ _ _ _ u eval hEval hDeg H hH hCheap hHeight I _ _ b A _ _ f hf J hJ hJ0 ε hε
  exact bound hEval.zero hEval.one hEval.add hEval.mul hDeg hH hCheap hHeight b f hf J hJ hJ0 hε
