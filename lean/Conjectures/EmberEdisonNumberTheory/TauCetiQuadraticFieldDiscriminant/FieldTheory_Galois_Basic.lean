import Mathlib.FieldTheory.Galois.Basic

/-
SPDX-License-Identifier: Apache-2.0
Copyright 2026 The Tau Ceti contributors.
https://github.com/TauCetiProject/TauCeti/blob/d91980bdc255e6e50506be147ad9bcb88eb9fcc0/TauCeti/FieldTheory/Galois/Basic.lean
-/

section

variable (K L : Type*) [Field K] [Field L] [Algebra K L] [Algebra.IsQuadraticExtension K L]

namespace Algebra.IsQuadraticExtension

 
theorem card_algEquiv_le_two : Nat.card (L ≃ₐ[K] L) ≤ 2 := by
  simpa [Nat.card_eq_fintype_card, finrank_eq_two] using AlgEquiv.card_le (F := K) (K := L)

 
theorem card_algEquiv_eq_two [Algebra.IsSeparable K L] : Nat.card (L ≃ₐ[K] L) = 2 :=
  (IsGalois.card_aut_eq_finrank K L).trans (finrank_eq_two K L)


 
theorem algEquiv_eq_one_or_eq {σ : L ≃ₐ[K] L} (hσ : σ ≠ 1) (φ : L ≃ₐ[K] L) : φ = 1 ∨ φ = σ := by
  have : Nontrivial (L ≃ₐ[K] L) := ⟨σ, 1, hσ⟩
  have h2 := (card_algEquiv_le_two K L).antisymm Finite.one_lt_card
  exact or_iff_not_imp_left.mpr fun h1 ↦ ((Nat.card_eq_two_iff' 1).mp h2).unique h1 hσ


 
@[simp]
theorem algEquiv_mul_self (σ : L ≃ₐ[K] L) : σ * σ = 1 := by
  rcases eq_or_ne σ 1 with rfl | hσ
  · exact one_mul 1
  · exact (algEquiv_eq_one_or_eq K L hσ (σ * σ)).resolve_right (by simpa using hσ)


 
theorem isGalois_of_algEquiv_ne_one {σ : L ≃ₐ[K] L} (hσ : σ ≠ 1) : IsGalois K L :=
  have : Nontrivial (L ≃ₐ[K] L) := ⟨σ, 1, hσ⟩
  .of_card_aut_eq_finrank K L <|
    ((card_algEquiv_le_two K L).antisymm Finite.one_lt_card).trans (finrank_eq_two K L).symm



 
theorem mem_range_algebraMap_iff_apply_eq_self {σ : L ≃ₐ[K] L} (hσ : σ ≠ 1) {x : L} :
    x ∈ Set.range (algebraMap K L) ↔ σ x = x := by
  refine ⟨fun ⟨y, hy⟩ ↦ hy ▸ σ.commutes y, fun hx ↦ ?_⟩
  have := isGalois_of_algEquiv_ne_one K L hσ
  refine (IsGalois.mem_range_algebraMap_iff_fixed x).mpr fun φ ↦ ?_
  rcases algEquiv_eq_one_or_eq K L hσ φ with rfl | rfl <;> simp_all



 
theorem apply_sub_self_ne_zero {σ : L ≃ₐ[K] L} (hσ : σ ≠ 1) {x : L}
    (hx : x ∉ Set.range (algebraMap K L)) : σ x - x ≠ 0 :=
  sub_ne_zero.mpr fun heq ↦ hx ((mem_range_algebraMap_iff_apply_eq_self K L hσ).mpr heq)

 
theorem exists_algEquiv_ne_one [Algebra.IsSeparable K L] : ∃ σ : L ≃ₐ[K] L, σ ≠ 1 :=
  ((Nat.card_eq_two_iff' 1).mp (card_algEquiv_eq_two K L)).exists


 
theorem univ_eq_pair [DecidableEq (L ≃ₐ[K] L)] {σ : L ≃ₐ[K] L} (hσ : σ ≠ 1) :
    (Finset.univ : Finset (L ≃ₐ[K] L)) = {1, σ} :=
  (Finset.eq_univ_of_forall fun φ ↦ by simpa using algEquiv_eq_one_or_eq K L hσ φ).symm

 

open scoped Classical in




 
noncomputable def quadraticCharacter : (L ≃ₐ[K] L) →* ℤˣ where
  toFun σ := if σ = 1 then 1 else -1
  map_one' := by simp
  map_mul' σ τ := by
    rcases eq_or_ne σ 1 with rfl | hσ
    · simp
    · rcases algEquiv_eq_one_or_eq K L hσ τ with rfl | rfl <;> simp [hσ]

 
@[simp]
theorem quadraticCharacter_eq_one_iff {σ : L ≃ₐ[K] L} :
    quadraticCharacter K L σ = 1 ↔ σ = 1 := by
  classical
  simp [quadraticCharacter]


 
@[simp]
theorem quadraticCharacter_eq_neg_one_iff {σ : L ≃ₐ[K] L} :
    quadraticCharacter K L σ = -1 ↔ σ ≠ 1 := by
  classical
  simp [quadraticCharacter]

end Algebra.IsQuadraticExtension

end
