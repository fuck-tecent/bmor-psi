import Mathlib.NumberTheory.MulChar.Basic

/-
SPDX-License-Identifier: Apache-2.0
Copyright 2026 The Tau Ceti contributors.
https://github.com/TauCetiProject/TauCeti/blob/d91980bdc255e6e50506be147ad9bcb88eb9fcc0/TauCeti/NumberTheory/MulChar/Basic.lean
-/

section

namespace MulChar


 
theorem apply_mem_of_forall_unit {R R' S : Type*} [CommMonoid R]
    [CommMonoidWithZero R'] [SetLike S R'] [ZeroMemClass S R'] (χ : MulChar R R') (s : S)
    (hχ : ∀ u : Rˣ, χ (u : R) ∈ s) (a : R) : χ a ∈ s := by
  by_cases ha : IsUnit a
  · rw [← ha.unit_spec]
    exact hχ _
  · rw [MulChar.map_nonunit _ ha]
    exact zero_mem s



 
theorem map_one_apply {R S R' R'' F G : Type*} [CommMonoid R] [CommMonoid S]
    [CommMonoidWithZero R'] [CommMonoidWithZero R''] [FunLike F R' R'']
    [MonoidWithZeroHomClass F R' R''] [FunLike G R S] [MonoidHomClass G R S] (f : F) (e : G)
    [IsLocalHom e] (a : R) : f ((1 : MulChar R R') a) = (1 : MulChar S R'') (e a) := by
  by_cases ha : IsUnit a
  · rw [one_apply ha, one_apply (ha.map e), map_one]
  · rw [map_nonunit _ ha, map_nonunit _ (by rwa [isUnit_map_iff]), map_zero]


 
@[simp]
theorem equivToUnitHom_one {R R' : Type*} [CommMonoid R] [CommMonoidWithZero R'] :
    equivToUnitHom (1 : MulChar R R') = 1 :=
  map_one mulEquivToUnitHom

 
@[simp]
theorem equivToUnitHom_symm_one {R R' : Type*} [CommMonoid R] [CommMonoidWithZero R'] :
    equivToUnitHom.symm (1 : Rˣ →* R'ˣ) = 1 :=
  map_one mulEquivToUnitHom.symm

 
theorem toUnitHom_one {R R' : Type*} [CommMonoid R] [CommMonoidWithZero R'] :
    (1 : MulChar R R').toUnitHom = 1 :=
  equivToUnitHom_one

 
@[simp]
theorem apply_neg_one_mul_self {R R' : Type*} [CommMonoid R] [HasDistribNeg R]
    [CommMonoidWithZero R'] (χ : MulChar R R') : χ (-1) * χ (-1) = 1 := by
  rw [← map_mul, neg_one_mul, neg_neg, map_one]

 
theorem apply_sq_eq_one_of_sq_eq_one {R R' : Type*} [CommMonoid R] [CommMonoidWithZero R']
    {χ : MulChar R R'} (hχ : χ ^ 2 = 1) {a : R} (ha : IsUnit a) : χ (a ^ 2) = 1 := by
  rw [map_pow, ← pow_apply' χ two_ne_zero, hχ, one_apply ha]

 
theorem ringHomComp_intCast_apply_of_apply_eq {R R' : Type*} [CommMonoid R] [CommRing R']
    (χ : MulChar R ℤ) {a : R} {b : ℤ} (h : χ a = b) :
    χ.ringHomComp (Int.castRingHom R') a = b := by
  rw [ringHomComp_apply, h, eq_intCast]


 
@[simp]
theorem orderOf_ringHomComp {R R' R'' : Type*} [CommMonoid R] [CommRing R'] [CommRing R'']
    {f : R' →+* R''} (hf : Function.Injective f) (χ : MulChar R R') :
    orderOf (χ.ringHomComp f) = orderOf χ := by
  rw [← ringHomCompHom_apply, orderOf_injective _ (injective_ringHomComp hf)]

 
theorem IsQuadratic.apply_eq_one_or_eq_neg_one {M R : Type*} [CommMonoid M] [CommRing R]
    {χ : MulChar M R} (hχ : χ.IsQuadratic) {a : M} (ha : IsUnit a) : χ a = 1 ∨ χ a = -1 := by
  rcases hχ a with h | h | h
  · exact Or.inl (h.trans (isUnit_zero_iff.mp (h ▸ ha.map χ)))
  · exact Or.inl h
  · exact Or.inr h

 
theorem IsQuadratic.mul {M R : Type*} [CommMonoid M] [CommRing R] {χ ψ : MulChar M R}
    (hχ : χ.IsQuadratic) (hψ : ψ.IsQuadratic) : (χ * ψ).IsQuadratic := by
  intro a
  rw [mul_apply]
  rcases hχ a with h | h | h <;> rcases hψ a with h' | h' | h' <;> simp [h, h']

 
@[simp]
theorem isQuadratic_one {M R : Type*} [CommMonoid M] [CommRing R] :
    (1 : MulChar M R).IsQuadratic := by
  intro a
  by_cases ha : IsUnit a
  · exact Or.inr (Or.inl (one_apply ha))
  · exact Or.inl (map_nonunit 1 ha)

 
theorem isQuadratic_prod {M R ι : Type*} [CommMonoid M] [CommRing R]
    {s : Finset ι} {χ : ι → MulChar M R} (hχ : ∀ i ∈ s, (χ i).IsQuadratic) :
    (∏ i ∈ s, χ i).IsQuadratic :=
  Finset.prod_induction χ IsQuadratic (fun _ _ ↦ IsQuadratic.mul) isQuadratic_one hχ

section Transport

variable {R S R' R'' F : Type*} [CommMonoid R] [CommMonoid S] [CommMonoidWithZero R']
  [CommMonoidWithZero R''] [FunLike F R' R''] [MonoidWithZeroHomClass F R' R''] {f : F}
  {e : R → S} {χ : MulChar R R'} {χ' : MulChar S R''}


 
theorem map_inv_apply_of_map_apply (h : ∀ a, f (χ a) = χ' (e a)) (a : R) :
    f (χ⁻¹ a) = χ'⁻¹ (e a) := by
  rw [inv_apply_eq_inv, inv_apply_eq_inv, ← h]
  by_cases ha : IsUnit a
  · exact (ha.map χ).map_ringInverse f
  · rw [map_nonunit _ ha, map_zero, Ring.inverse_zero, map_zero, Ring.inverse_zero]


 
theorem map_pow_apply_of_map_apply (h : ∀ a, f (χ a) = χ' (e a)) (n : ℕ) (a : R) :
    f ((χ ^ n) a) = (χ' ^ n) (e a) := by
  rcases eq_or_ne n 0 with rfl | hn
  · rw [pow_zero, pow_zero, ← inv_mul χ, ← inv_mul χ', mul_apply, mul_apply, map_mul,
      map_inv_apply_of_map_apply h, h]
  · rw [pow_apply' _ hn, pow_apply' _ hn, map_pow, h]

end Transport

end MulChar
