import Conjectures.Goldbach.OaiDec12B01AbcVariantsLtConstantMul.Part015Lattice
import Conjectures.EmberEdisonNumberTheory.OaiHigherAbcAffineNormalization.Geometry_ArithmeticJacobian_HeightCriterion
import Conjectures.EmberEdisonNumberTheory.OaiVojtaJointRadicalFiniteSupport.Unbounded_LinearForms_JointRadical

/-
SPDX-License-Identifier: Apache-2.0
Adapted from OpenAI/math 0a7d702ba75db81ba09de7600adeefcd637588c1.
Apache License 2.0: https://www.apache.org/licenses/LICENSE-2.0
-/

theorem Conjectures.EmberEdisonNumberTheory.OaiVojtaJointRadicalFiniteSupport :
    (∀ (K : Type) [Field K] [NumberField K] (I : Type) [Finite I]
      (z : I → K), (∀ i, z i ≠ 0) → (∀ i, z i ≠ 1) →
      by
        classical
        exact
          let r : OAI.NumberTheory.Transcendence.Arith.Place K → ℝ := fun v =>
            if ∀ i, v.abv (z i) = 1 ∧ v.abv (1 - z i) = 1 then 0 else OAI.NumberTheory.Vojta.Geometry.ArithmeticJacobian.step v
          Function.HasFiniteSupport r ∧ ∀ v, 0 ≤ r v) := by
  intro K _ _ I _ z hz ho
  change Function.HasFiniteSupport (OAI.NumberTheory.Vojta.Unbounded.LinearForms.jointRad z) ∧ ∀ v, 0 ≤ OAI.NumberTheory.Vojta.Unbounded.LinearForms.jointRad z v
  refine ⟨(OAI.NumberTheory.Transcendence.Arith.Gauge.light_place _).mp (OAI.NumberTheory.Vojta.Unbounded.LinearForms.light_jointRad hz ho), ?_⟩
  intro v
  unfold OAI.NumberTheory.Vojta.Unbounded.LinearForms.jointRad
  split
  · exact le_rfl
  · exact OAI.NumberTheory.Vojta.Geometry.ArithmeticJacobian.step_nonneg v
