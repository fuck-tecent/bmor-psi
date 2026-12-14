import Mathlib
import Conjectures.EmberEdisonNumberTheory.TauCetiExplicitHermiteCount.RootSetUnion

/-
SPDX-License-Identifier: Apache-2.0
Copyright 2026 The Tau Ceti contributors. Adapted module headers for Goldbach.
https://github.com/TauCetiProject/TauCeti/blob/d91980bdc255e6e50506be147ad9bcb88eb9fcc0/TauCeti/NumberTheory/EffectiveBounds/SimpleGenerators.lean
-/

open Polynomial
open scoped IntermediateField

namespace TauCeti

namespace IntermediateField

variable (A : Type*) [Field A] [Algebra ℚ A] [DecidableEq A]





 
theorem finite_image_adjoin_simple_biUnion_roots_natDegree_le_abs_intCoeff_le (d B : ℕ) :
    ((fun x : A ↦ (ℚ⟮x⟯ : IntermediateField ℚ A)) ''
      ⋃ (f : ℤ[X]) (_ : f.natDegree ≤ d ∧ ∀ i, |f.coeff i| ≤ (B : ℤ)),
        ((f.map (algebraMap ℤ A)).roots.toFinset : Set A)).Finite :=
  (Polynomial.finite_biUnion_roots_natDegree_le_abs_intCoeff_le (algebraMap ℤ A) d B).image _






 
theorem ncard_image_adjoin_simple_biUnion_roots_natDegree_le_abs_intCoeff_le (d B : ℕ) :
    ((fun x : A ↦ (ℚ⟮x⟯ : IntermediateField ℚ A)) ''
      ⋃ (f : ℤ[X]) (_ : f.natDegree ≤ d ∧ ∀ i, |f.coeff i| ≤ (B : ℤ)),
        ((f.map (algebraMap ℤ A)).roots.toFinset : Set A)).ncard ≤
      (2 * B + 1) ^ (d + 1) * d :=
  (Set.ncard_image_le
    (Polynomial.finite_biUnion_roots_natDegree_le_abs_intCoeff_le (algebraMap ℤ A) d B)).trans
    (Polynomial.ncard_biUnion_roots_natDegree_le_abs_intCoeff_le (algebraMap ℤ A) d B)

end IntermediateField

end TauCeti
