import Mathlib
import Conjectures.EmberEdisonNumberTheory.TauCetiExplicitHermiteCount.BoundedCoeff

/-
SPDX-License-Identifier: Apache-2.0
Copyright 2026 The Tau Ceti contributors. Adapted module headers for Goldbach.
https://github.com/TauCetiProject/TauCeti/blob/d91980bdc255e6e50506be147ad9bcb88eb9fcc0/TauCeti/Algebra/Polynomial/Card/RootSetUnion.lean
-/

open Polynomial

namespace TauCeti.Polynomial

variable {R S : Type*} [Semiring R] [CommRing S] [IsDomain S] [DecidableEq S]



 
theorem ncard_biUnion_roots_map_le (m : R →+* S) {t : Set R[X]} (ht : t.Finite) {d : ℕ}
    (hd : ∀ f ∈ t, f.natDegree ≤ d) :
    (⋃ f ∈ t, ((f.map m).roots.toFinset : Set S)).ncard ≤ t.ncard * d := by
  set s : R[X] → Set S := fun f => ((f.map m).roots.toFinset : Set S) with hs
  have hbound : ∀ f ∈ t, (s f).ncard ≤ d := by
    intro f hf
    rw [hs, Set.ncard_coe_finset]
    exact (Multiset.toFinset_card_le _).trans ((card_roots_map_le_natDegree f).trans (hd f hf))
  calc (⋃ f ∈ t, s f).ncard
      ≤ ∑ᶠ f ∈ t, (s f).ncard := ht.ncard_biUnion_le s
    _ = ∑ f ∈ ht.toFinset, (s f).ncard := finsum_mem_eq_finite_toFinset_sum _ ht
    _ ≤ ∑ _f ∈ ht.toFinset, d :=
        Finset.sum_le_sum fun f hf => hbound f ((Set.Finite.mem_toFinset ht).mp hf)
    _ = ht.toFinset.card * d := by rw [Finset.sum_const, smul_eq_mul]
    _ = t.ncard * d := by rw [Set.ncard_eq_toFinset_card t ht]





 
theorem ncard_biUnion_roots_natDegree_le_coeff_mem_le (m : R →+* S) (d : ℕ) (U : Finset R) :
    (⋃ (f : R[X]) (_ : f.natDegree ≤ d ∧ ∀ i, f.coeff i ∈ U),
        ((f.map m).roots.toFinset : Set S)).ncard ≤ U.card ^ (d + 1) * d :=
  (ncard_biUnion_roots_map_le m (finite_setOf_natDegree_le_coeff_mem d U.finite_toSet)
    fun _ hf ↦ hf.1).trans (by gcongr; exact ncard_natDegree_le_coeff_mem_le d U)


 
theorem finite_biUnion_roots_natDegree_le_abs_intCoeff_le (m : ℤ →+* S) (d B : ℕ) :
    (⋃ (f : ℤ[X]) (_ : f.natDegree ≤ d ∧ ∀ i, |f.coeff i| ≤ (B : ℤ)),
        ((f.map m).roots.toFinset : Set S)).Finite :=
  (finite_setOf_natDegree_le_abs_intCoeff_le d B).biUnion fun _ _ ↦ Finset.finite_toSet _





 
theorem ncard_biUnion_roots_natDegree_le_abs_intCoeff_le (m : ℤ →+* S) (d B : ℕ) :
    (⋃ (f : ℤ[X]) (_ : f.natDegree ≤ d ∧ ∀ i, |f.coeff i| ≤ (B : ℤ)),
        ((f.map m).roots.toFinset : Set S)).ncard ≤ (2 * B + 1) ^ (d + 1) * d :=
  (ncard_biUnion_roots_map_le m (finite_setOf_natDegree_le_abs_intCoeff_le d B)
    fun _ hf ↦ hf.1).trans (by gcongr; exact (ncard_natDegree_le_abs_intCoeff_le d B).le)


 
theorem finite_biUnion_roots_natDegree_le_coeff_mem_pi (m : R →+* S) (n : ℕ)
    {s : Fin (n + 1) → Set R} (hs : ∀ i, (s i).Finite) :
    (⋃ (f : R[X]) (_ : f.natDegree ≤ n ∧ ∀ i : Fin (n + 1), f.coeff i ∈ s i),
        ((f.map m).roots.toFinset : Set S)).Finite :=
  (finite_setOf_natDegree_le_coeff_mem_pi n hs).biUnion fun _ _ ↦ Finset.finite_toSet _





 
theorem ncard_biUnion_roots_natDegree_le_coeff_mem_pi_le (m : R →+* S) (n : ℕ)
    (s : Fin (n + 1) → Finset R) :
    (⋃ (f : R[X]) (_ : f.natDegree ≤ n ∧ ∀ i : Fin (n + 1), f.coeff i ∈ s i),
        ((f.map m).roots.toFinset : Set S)).ncard ≤ (∏ i, (s i).card) * n :=
  (ncard_biUnion_roots_map_le m
    (finite_setOf_natDegree_le_coeff_mem_pi n fun i ↦ (s i).finite_toSet) fun _ hf ↦ hf.1).trans
    (by gcongr; exact (ncard_natDegree_le_coeff_mem_pi n s).le)

end TauCeti.Polynomial
