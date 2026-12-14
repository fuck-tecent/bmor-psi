import Mathlib.NumberTheory.NumberField.Basic
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Conjectures.EmberEdisonNumberTheory.TauCetiEffectiveDiscriminantBounds.LinearAlgebra_Dimension_IsQuadraticExtension

/-
SPDX-License-Identifier: Apache-2.0
Copyright 2026 The Tau Ceti contributors. Adjusted module headers and imports.
https://github.com/TauCetiProject/TauCeti/blob/d91980bdc255e6e50506be147ad9bcb88eb9fcc0/TauCeti/NumberTheory/NumberField/Internal/QuadraticIntegralBasis.lean
-/

open Module

namespace NumberField.Internal


 
theorem exists_basis_eq_one_self_of_notMem_range_of_isIntegral {K : Type*} [Field K]
    [NumberField K] {x : K} (hfin : finrank ℚ K = 2)
    (hx : x ∉ (algebraMap ℚ K).range) (hxint : IsIntegral ℤ x) :
    ∃ b : Module.Basis (Fin 2) ℚ K, ⇑b = ![1, x] ∧ ∀ i, IsIntegral ℤ (b i) := by
  classical
  
  have hli : LinearIndependent ℚ ![1, x] :=
    (TauCeti.linearIndependent_one_iff_notMem_range_algebraMap ℚ K).mpr (by simpa using hx)
  
  have hcard : Fintype.card (Fin 2) = finrank ℚ K := by
    rw [Fintype.card_fin]; exact hfin.symm
  set b := basisOfLinearIndependentOfCardEqFinrank' ![1, x] hli hcard
  have hbcoe : ⇑b = ![1, x] := coe_basisOfLinearIndependentOfCardEqFinrank' _ _ _
  refine ⟨b, hbcoe, ?_⟩
  intro i
  fin_cases i
  · simpa [hbcoe] using (isIntegral_one : IsIntegral ℤ (1 : K))
  · simpa [hbcoe] using hxint

end NumberField.Internal
