import Mathlib
import Conjectures.EmberEdisonNumberTheory.DaniilkiKellerFieldGeneratorInverse.ThreeP.Statement

/-
SPDX-License-Identifier: Apache-2.0
Goldbach entry for the mathematics of DaniilKi.
https://github.com/DaniilKi/keller-field-generator/blob/427932688b3a53c6de1d30b88ca4b795963d5dff/lean/RationalFibre/ThreeP/Statement.lean
-/

theorem Conjectures.EmberEdisonNumberTheory.DaniilkiKellerFieldGeneratorInverse : (∀ (K : Type) [Field K] [IsAlgClosed K] [CharZero K],
      ∀ F G : MvPolynomial (Fin 2) K,
      IsUnit (MvPolynomial.pderiv 0 F * MvPolynomial.pderiv 1 G -
        MvPolynomial.pderiv 1 F * MvPolynomial.pderiv 0 G) →
      (∃ t : FractionRing (MvPolynomial (Fin 2) K),
        IntermediateField.adjoin K
          {algebraMap (MvPolynomial (Fin 2) K) (FractionRing (MvPolynomial (Fin 2) K)) F, t} = ⊤) →
      ∃ e : MvPolynomial (Fin 2) K ≃ₐ[K] MvPolynomial (Fin 2) K,
        e.toAlgHom = MvPolynomial.aeval ![F, G]) := by
  intro K _ _ _ F G hK hF
  have bijective := RationalFibre.ThreeP.keller_fieldGenerator_isAut
    (F := F) (G := G) hK hF
  exact ⟨AlgEquiv.ofBijective (RationalFibre.polyMap F G) bijective, rfl⟩
