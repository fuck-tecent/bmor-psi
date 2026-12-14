import Conjectures.EmberEdisonNumberTheory.OaiVojtaJointRadicalFiniteSupport.Unbounded_LinearForms_JointRadical
import Conjectures.EmberEdisonNumberTheory.OaiHigherAbcRelativeJacobianTransfer.Unbounded_Transfer_JacobianInequalities
import Conjectures.EmberEdisonNumberTheory.OaiVojtaGeneratedJacobianTransport.Unbounded_Switch_BoundedHeightField
import Conjectures.EmberEdisonNumberTheory.OaiVojtaSeparatedJacobianFromJointRadical.Vojta_Unbounded_Switch_SeparatedJacobianBound

/-
SPDX-License-Identifier: Apache-2.0
Adapted from OpenAI/math 0a7d702ba75db81ba09de7600adeefcd637588c1.
Apache License 2.0: https://www.apache.org/licenses/LICENSE-2.0
-/

theorem Conjectures.EmberEdisonNumberTheory.OaiVojtaSeparatedJacobianFromJointRadical :
    (OAI.NumberTheory.Vojta.Unbounded.LinearForms.JointRadicalBound →
      ∀ (s : OAI.NumberTheory.Vojta.Unbounded.Switch.Stage), OAI.NumberTheory.Vojta.Unbounded.NegligibleFieldCost s.u s.H s.F →
      ∀ (I : Type) [Fintype I] [DecidableEq I] (x : I → s.K),
        AlgebraicIndependent ℚ x → ∀ J : Finset s.K, (∀ j ∈ J, OAI.NumberTheory.Vojta.Unbounded.Switch.Separated x j) →
        ∀ S : ∀ i, Finset (OAI.NumberTheory.Transcendence.Arith.Place (s.F i)),
          (∀ p : Option Nat.Primes, Filter.Eventually
            (fun i => ∀ v : OAI.NumberTheory.Transcendence.Arith.Place (s.F i), v.base = p → v ∈ S i) s.u) →
          (Filter.Eventually (fun i => ∀ v : OAI.NumberTheory.Transcendence.Arith.Place (s.F i), v ∉ S i →
            ∀ k, v.abv ((s.inc (x k)).rep i) ≤ 1) s.u) →
          (∃ C : ℝ, Filter.Eventually (fun i =>
            (S i).sum (fun v => v.weight * OAI.NumberTheory.Vojta.Geometry.ArithmeticJacobian.step v) ≤ C * s.H i) s.u) →
          ∀ ε : ℝ, 0 < ε → Filter.Eventually (fun i =>
            ∀ j : OAI.NumberTheory.Transcendence.Arith.Place (s.F i) → s.K, (∀ v, j v ∈ J) →
            (S i).sum (fun v => v.weight * (Real.log (v.abv ((s.inc (j v)).rep i)) -
              OAI.NumberTheory.Vojta.Geometry.ArithmeticJacobian.step v)) ≤ ε * s.H i) s.u) := by
  intro joint s cheap I _ _ x hx J hJ S exhaust poles small
  exact OAI.NumberTheory.Vojta.Unbounded.Switch.separatedJacobianBound joint s cheap I x hx J hJ S ⟨exhaust, poles, small⟩
