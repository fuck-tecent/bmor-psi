import Mathlib
import Conjectures.EmberEdisonNumberTheory.TauCetiQuadraticFieldDiscriminant.NumberTheory_Multiquadratic_Quadratic_Discriminant

/-
SPDX-License-Identifier: Apache-2.0
Goldbach entry for the mathematics of TauCetiProject.
https://github.com/TauCetiProject/TauCeti/blob/d91980bdc255e6e50506be147ad9bcb88eb9fcc0/TauCeti/NumberTheory/Multiquadratic/Quadratic/Discriminant.lean
-/

theorem Conjectures.EmberEdisonNumberTheory.TauCetiQuadraticFieldDiscriminant : (∀ (K : Type) [Field K] [NumberField K], Module.finrank ℚ K = 2 →
          (∃ d : ℤ, Squarefree d ∧
            NumberField.discr K = if d % 4 = 1 then d else 4 * d) ∧
          Int.IsFundamentalDiscr (NumberField.discr K) ∧
          ∃ δ : K, δ ^ 2 = (NumberField.discr K : K)) := by
  intro K _ _ hK
  constructor
  · obtain ⟨θ, d, hmin, hgen, hsf⟩ :=
      NumberField.exists_minpoly_eq_X_sq_sub_C_and_adjoin_eq_top hK
    refine ⟨d, hsf, ?_⟩
    rw [TauCeti.Multiquadratic.discr_eq_fundamentalDiscriminant hmin hgen hsf,
      TauCeti.Multiquadratic.fundamentalDiscriminant_def]
  · exact ⟨TauCeti.Multiquadratic.isFundamentalDiscr_discr hK,
      TauCeti.Multiquadratic.exists_sq_eq_discr hK⟩
