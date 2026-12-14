import Mathlib

/-
SPDX-License-Identifier: Apache-2.0
Adapted from AxiomMath. Finite character algebra for local Euler factors.
https://github.com/AxiomMath/DedekindZetaZeroFree/blob/15f9d0d31f2336fbc38f8c111e8d3b46e337bfe4/DedekindZetaZeroFree/LFunctions/Hecke/PrimeArtinValues.lean
-/

namespace DedekindZetaZeroFree.AbelianQuotient

open scoped NumberField

abbrev ComplexDual (G : Type*) [Group G] := G →* ℂˣ

noncomputable instance instFintypeComplexDual (G : Type*) [CommGroup G] [Finite G] :
    Fintype (ComplexDual G) := by
  letI : Fintype G := Fintype.ofFinite G
  exact Fintype.ofEquiv G
    (CommGroup.monoidHom_mulEquiv_of_hasEnoughRootsOfUnity G ℂ).some.toEquiv.symm


end DedekindZetaZeroFree.AbelianQuotient
