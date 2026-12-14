import Conjectures.EmberEdisonNumberTheory.OaiEffectiveVojtaChartCommonGenerators.Vojta_Geometry_JetCounting_TypicalMonomials
import Conjectures.EmberEdisonNumberTheory.OaiVojtaLongWittJets.Geometry_JetCounting_LongJets

/-
SPDX-License-Identifier: Apache-2.0
Adapted from OpenAI/math 0a7d702ba75db81ba09de7600adeefcd637588c1.
Apache License 2.0: https://www.apache.org/licenses/LICENSE-2.0
-/

theorem Conjectures.EmberEdisonNumberTheory.OaiVojtaLongWittJets :
    (∀ (I : Type) [Fintype I] (L : ℕ) (H : ℝ), 0 ≤ H → ∀ δ : ℝ, 0 < δ →
      ∃ m₀ : ℕ, ∀ m : ℕ, m₀ ≤ m → ∃ T₀ : ℕ, ∀ T p : ℕ, T₀ ≤ T → 0 < p →
        ∀ (k : Type) [Field k] {R : Type} [CommRing R] [Nontrivial R] [Algebra k R]
          (S : Finset R), S.card ≤ L → ∀ {A : Type} [Fintype A], Fintype.card A ≤ L →
          ∀ (path : A → List (Module.End R (MvPolynomial (I × Fin m) R))),
          (∀ a, (path a).length ≤ L) →
          let D : ℝ := T * (p : ℝ)^m
          (∀ a t, t ∈ path a → OAI.NumberTheory.Vojta.Geometry.Jacobian.Count.Move k S p D H t) →
          ∃ f : MvPolynomial (I × Fin m) R, f ≠ 0 ∧ OAI.NumberTheory.Vojta.Geometry.Jacobian.Count.Typical k S p D δ f ∧
            ∀ a, ∃ g, OAI.NumberTheory.Vojta.Geometry.Jacobian.Count.Typical k S p D δ g ∧ (path a).prod g = f) := by
  exact OAI.NumberTheory.Vojta.Geometry.Jacobian.Count.long_jets
