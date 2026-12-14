import Conjectures.EmberEdisonNumberTheory.OaiHigherAbcAffineNormalization.Unbounded_FieldTerms
import Conjectures.EmberEdisonNumberTheory.OaiHigherAbcRelativeJacobianTransfer.Geometry_ArithmeticJacobian_HeightCriterion
import Conjectures.EmberEdisonNumberTheory.OaiHigherAbcRelativeJacobianTransfer.Geometry_Ultrafield_Basic

/-
SPDX-License-Identifier: Apache-2.0
Adapted from OpenAI/math 0a7d702ba75db81ba09de7600adeefcd637588c1.
Apache License 2.0: https://www.apache.org/licenses/LICENSE-2.0
-/

section
noncomputable section
open OAI.NumberTheory.Vojta.Geometry Filter Module OAI.NumberTheory.Transcendence.Arith

namespace OAI.NumberTheory.Vojta.Unbounded

def NegligibleFieldCost {ι : Type} (u : Ultrafilter ι) (H : ι → ℝ) (F : ι → Type)
    [∀ i, Field (F i)] [∀ i, NumberField (F i)] : Prop :=
  ∃ r : ι → ℝ, (∀ i, 0 < r i) ∧
    ∀ C : ℝ → ℝ, ∀ᶠ i in u, C (r i) * cost (r i) (F i) ≤ H i

def RelativeJacobianBound : Prop :=
  ∀ {ι K : Type} {F E : ι → Type} [Field K] [CharZero K] [Algebra.EssFiniteType ℚ K]
    [∀ i, Field (F i)] [∀ i, NumberField (F i)]
    [∀ i, Field (E i)] [∀ i, NumberField (E i)] [∀ i, Algebra (F i) (E i)]
    {u : Ultrafilter ι} {eval : K → ∀ i, E i} (_heval : ArithmeticJacobian.IsEval u eval)
    (_hdeg : ∃ r, ∀ i, finrank (F i) (E i) ≤ r)
    {H : ι → ℝ} (_hlim : Tendsto H u atTop) (_cheap : NegligibleFieldCost u H F)
    (_hht : ∀ x : K, ∃ C, ∀ᶠ i in u, height (eval x i) ≤ C * H i)
    {I : Type} [Fintype I] [DecidableEq I]
    (b : Basis I K Ω[K⁄ℚ]) {A : Type} [Fintype A] [Nonempty A]
    (f : A → I → K) (_hf : ∀ a j, f a j ≠ 0)
    (J : A → K) (_hJ : ∀ a, J a = b.det (fun j => dlog ℚ (f a j)))
    (_hJ0 : ∀ a, J a ≠ 0)
    {ε : ℝ} (_hε : 0 < ε),
  ∀ᶠ i in u, ∀ sel : Place (E i) → A,
    (∑ᶠ v : Place (E i), v.weight *
      (Real.log (v.abv (eval (J (sel v)) i)) -
        ArithmeticJacobian.penalty v (fun j => eval (f (sel v) j) i))) ≤
      charge (F i) (E i) + ε * H i

def RationalJacobianBound : Prop :=
  ∀ {ι K : Type} {F : ι → Type} [Field K] [CharZero K] [Countable K]
    [∀ i, Field (F i)] [∀ i, NumberField (F i)]
    {u : Ultrafilter ι} {H : ι → ℝ} (_hlim : Tendsto H u atTop) (_cheap : NegligibleFieldCost u H F)
    (φ : K →+* Ultrafield u F)
    (_hht : ∀ x : K, ∃ C, ∀ᶠ i in u, height ((φ x).rep i) ≤ C * H i)
    {I : Type} [Fintype I] [DecidableEq I] (x : I → K)
    (_ : AlgebraicIndependent ℚ x) (_ : IntermediateField.adjoin ℚ (Set.range x) = ⊤)
    (b : Basis I K Ω[K⁄ℚ]) {A : Type} [Fintype A] [Nonempty A]
    (f : A → I → K) (_hf : ∀ a j, f a j ≠ 0)
    (J : A → K) (_hJ : ∀ a, J a = b.det (fun j => dlog ℚ (f a j)))
    (_hJ0 : ∀ a, J a ≠ 0)
    {ε : ℝ} (_hε : 0 < ε),
  ∀ᶠ i in u, ∀ sel : Place (F i) → A,
    (∑ᶠ v : Place (F i), v.weight *
      (Real.log (v.abv ((φ (J (sel v))).rep i)) -
        ArithmeticJacobian.penalty v (fun j => (φ (f (sel v) j)).rep i))) ≤
      ε * H i

end OAI.NumberTheory.Vojta.Unbounded
