import Conjectures.EmberEdisonNumberTheory.OaiVojtaJointRadicalFiniteSupport.Unbounded_LinearForms_JointRadical
import Conjectures.Goldbach.OaiDec12B01AbcVariantsLtConstantMul.Part015Lattice
import Conjectures.EmberEdisonNumberTheory.OaiVojtaProjectiveHeightRadical
import Conjectures.EmberEdisonNumberTheory.OaiVojtaBaseFieldCost.Unbounded_RamificationMean
import Conjectures.EmberEdisonNumberTheory.OaiHigherAbcAffineNormalization.Arith_AlgHeight_Basic
import Conjectures.EmberEdisonNumberTheory.OaiVojtaJointRadicalFromForms.Unbounded_LinearForms_JointRadicalBound

/-
SPDX-License-Identifier: Apache-2.0
Adapted from OpenAI/math 0a7d702ba75db81ba09de7600adeefcd637588c1.
Apache License 2.0: https://www.apache.org/licenses/LICENSE-2.0
-/

theorem Conjectures.EmberEdisonNumberTheory.OaiVojtaJointRadicalFromForms :
    (∀ degreeBound : ℕ → ℕ → ℕ → ℕ,
      (∀ (α β : Type)
        [Fintype α] [DecidableEq α] [Nontrivial α]
        [Fintype β] [DecidableEq β] [Nontrivial β],
        let d := degreeBound (Fintype.card α) (Fintype.card β)
        Computable d ∧
        ∀ (γ : Type) [Fintype γ] [DecidableEq γ] [Nonempty γ]
          (idx : β → α → γ) (base : β) (M : β → (Matrix α α ℤ)ˣ)
          (E : ℕ), 10 * Fintype.card α ≤ E →
          ∃ P : MvPolynomial α ℚ, P ≠ 0 ∧ P.IsHomogeneous (d E) ∧
          ∀ u : ℝ, 0 < u → ∃ C : ℝ,
          ∀ (K : Type) [Field K] [NumberField K] (a : γ → K),
            MvPolynomial.aeval (a ∘ idx base) P ≠ 0 → (∀ i, a i ≠ 0) →
            (∀ b, ((M b).val.map (Int.castRingHom K)).mulVec (a ∘ idx b) = a ∘ idx base) →
            ∀ sel : OAI.NumberTheory.Transcendence.Arith.Place K → β,
              OAI.NumberTheory.Transcendence.Arith.Gauge.mean (fun v =>
                Finset.univ.sum (fun i => Real.log (OAI.NumberTheory.Transcendence.Arith.Place.abvMax v a)
                  - Real.log (v.abv (a (idx (sel v) i))))) ≤
                ((Fintype.card α : ℝ) + 100 * (Fintype.card α : ℝ)^2 *
                  Fintype.card γ / E) * OAI.NumberTheory.Transcendence.Arith.projectiveHeight a
                  + OAI.NumberTheory.Vojta.Unbounded.radical a + C * OAI.NumberTheory.Vojta.Unbounded.cost u K) →
      OAI.NumberTheory.Vojta.Unbounded.LinearForms.JointRadicalBound) := by
  intro degreeBound bound
  exact OAI.NumberTheory.Vojta.Unbounded.LinearForms.JointRadicalBound.of_forms (deg := degreeBound) bound
