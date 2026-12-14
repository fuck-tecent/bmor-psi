import Mathlib

/-
SPDX-License-Identifier: Apache-2.0
Adapted from OpenAI/math 0a7d702ba75db81ba09de7600adeefcd637588c1.
Apache License 2.0: https://www.apache.org/licenses/LICENSE-2.0
-/

namespace AlgebraicGeometry

universe u
variable {X : Scheme.{u}}

open Scheme.IdealSheafData TopologicalSpace

namespace Scheme.IdealSheafData

local instance (s : Closeds X) : IsReduced (vanishingIdeal s).subscheme := by
  rw [IsReduced.iff_of_openCover _ (vanishingIdeal s).subschemeCover.openCover]
  intro U
  apply (affine_isReduced_iff _).mpr
  exact (Ideal.isRadical_iff_quotient_reduced _).mp (PrimeSpectrum.isRadical_vanishingIdeal _)

lemma integral_vanishingIdeal {s : Closeds X} (h : IsIrreducible (s : Set X)) :
    IsIntegral (vanishingIdeal s).subscheme := by
  have : IrreducibleSpace (vanishingIdeal s).subscheme := by
    change IrreducibleSpace ((vanishingIdeal s).support : Set X)
    rw [coe_support_vanishingIdeal]
    exact isIrreducible_iff_irreducibleSpace.mp h
  exact isIntegral_of_irreducibleSpace_of_isReduced _

end Scheme.IdealSheafData

end AlgebraicGeometry
