import Mathlib
import Conjectures.EmberEdisonNumberTheory.AxiommathInertiaCharacterEulerPolynomial.Inertia

/-
SPDX-License-Identifier: Apache-2.0
Goldbach entry for the mathematics of AxiomMath.
https://github.com/AxiomMath/DedekindZetaZeroFree/blob/15f9d0d31f2336fbc38f8c111e8d3b46e337bfe4/DedekindZetaZeroFree/LFunctions/Hecke/InertiaCharacterEulerPolynomial.lean
-/

theorem Conjectures.EmberEdisonNumberTheory.AxiommathInertiaCharacterEulerPolynomial : (by
  classical
  exact ∀ (G : Type) [CommGroup G] [Finite G] (H : Subgroup G) (g : G) (x : ℂ),
    letI : Fintype G := Fintype.ofFinite G
    letI : Fintype (G →* ℂˣ) := Fintype.ofEquiv G
      (CommGroup.monoidHom_mulEquiv_of_hasEnoughRootsOfUnity G ℂ).some.toEquiv.symm
    let f := orderOf ((QuotientGroup.mk' H) g)
    (∏ ρ : G →* ℂˣ, (1 - (if H ≤ ρ.ker then (ρ g : ℂ) else 0) * x)) =
      (1 - x ^ f) ^ (Nat.card (G ⧸ H) / f)) := by
  classical
  intro G _ _ H g x
  exact DedekindZetaZeroFree.AbelianQuotient.inertiaCharacterDeterminant H g x
