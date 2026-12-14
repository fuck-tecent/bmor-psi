import Conjectures.EmberEdisonNumberTheory.OaiPadicHodgeFiltrationSupermodularity.HodgeNumber

/-
SPDX-License-Identifier: Apache-2.0
Adapted from OpenAI/math 0a7d702ba75db81ba09de7600adeefcd637588c1.
Apache License 2.0: https://www.apache.org/licenses/LICENSE-2.0
-/

theorem Conjectures.EmberEdisonNumberTheory.OaiPadicHodgeFiltrationSupermodularity :
    (∀ (K V : Type) [Field K] [AddCommGroup V] [Module K V] [FiniteDimensional K V]
        (F : ℤ → Submodule K V), Antitone F →
      (∃ b : ℤ, F b = ⊥) → (∃ a : ℤ, F a = ⊤) →
      ∀ U W : Submodule K V,
        let h : Submodule K V → ℤ := fun D =>
          finsum (fun i : ℤ => i *
            ((Module.finrank K ↥(D ⊓ F i) : ℤ) - (Module.finrank K ↥(D ⊓ F (i+1)) : ℤ)))
        h U + h W ≤ h (U ⊔ W) + h (U ⊓ W)) := by
  intro K V _ _ _ _ F hanti hhigh hlow U W
  exact OAI.NumberTheory.PadicHodge.FiniteFiltration.supermodular ⟨hanti, hhigh, hlow⟩ U W
