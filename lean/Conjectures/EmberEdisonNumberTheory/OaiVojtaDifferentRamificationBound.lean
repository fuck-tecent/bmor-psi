import Conjectures.EmberEdisonNumberTheory.OaiHigherAbcAffineNormalization.Geometry_ArithmeticJacobian_Ramification
import Conjectures.EmberEdisonNumberTheory.OaiVojtaBaseFieldCost.Unbounded_RamificationMean
import Conjectures.EmberEdisonNumberTheory.OaiVojtaDifferentRamificationBound.Geometry_ArithmeticJacobian_Ramification

/-
SPDX-License-Identifier: Apache-2.0
Adapted from OpenAI/math 0a7d702ba75db81ba09de7600adeefcd637588c1.
Apache License 2.0: https://www.apache.org/licenses/LICENSE-2.0
-/

theorem Conjectures.EmberEdisonNumberTheory.OaiVojtaDifferentRamificationBound :
    (∀ (K : Type) [Field K] [NumberField K],
      let r : OAI.NumberTheory.Transcendence.Arith.Place K → ℝ := fun v => match v with
        | .inf _ => 0
        | .fin w => ((w.e - 1 : ℕ) : ℝ) * OAI.NumberTheory.Vojta.Geometry.ArithmeticJacobian.step w.place
      Function.HasFiniteSupport r ∧
      finsum (fun v : OAI.NumberTheory.Transcendence.Arith.Place K => v.weight * r v) ≤
        OAI.NumberTheory.Vojta.normalizedLogDiscriminant K) := by
  intro K _ _
  exact ⟨OAI.NumberTheory.Vojta.Geometry.ArithmeticJacobian.finiteSupport_ram, OAI.NumberTheory.Vojta.Geometry.ArithmeticJacobian.ram_sum_le⟩
