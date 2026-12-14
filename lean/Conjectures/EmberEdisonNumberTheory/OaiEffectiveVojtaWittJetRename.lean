import Conjectures.Goldbach.OaiDec12B01AbcVariantsLtConstantMul.Part000AxisPowers
import Conjectures.EmberEdisonNumberTheory.OaiEffectiveVojtaWittJetRename.Jacobian_WittJets

/-
SPDX-License-Identifier: Apache-2.0
Adapted from OpenAI/math 0a7d702ba75db81ba09de7600adeefcd637588c1.
Apache License 2.0: https://www.apache.org/licenses/LICENSE-2.0
-/

theorem Conjectures.EmberEdisonNumberTheory.OaiEffectiveVojtaWittJetRename :
    (∀ {σ τ R : Type} [CommRing R] {p s : ℕ} [Fact p.Prime]
      (j : σ → τ) {z : τ → OAI.NumberTheory.ABC.Witt.W p s R} {d : ℝ} {f g : OAI.NumberTheory.ABC.Witt.WP σ s R},
      OAI.NumberTheory.ABC.Witt.Jet (z ∘ j) d f g →
      OAI.NumberTheory.ABC.Witt.Jet z d (MvPolynomial.rename (Prod.map j id) f) (MvPolynomial.rename (Prod.map j id) g)) := by
  intro σ τ R _ p s _ j z d f g h
  exact OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.jet_rename j h
