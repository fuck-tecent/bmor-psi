import Mathlib
import Conjectures.EmberEdisonNumberTheory.TauCetiClassNumberTimesUnitSquareIndex.GroupIndex
import Conjectures.EmberEdisonNumberTheory.TauCetiEffectiveClassNumber

/-
SPDX-License-Identifier: Apache-2.0
Copyright 2026 The Tau Ceti contributors. Unit-square proof from TauCeti/NumberTheory/EffectiveBounds/UnitSquares/Basic.lean
https://github.com/TauCetiProject/TauCeti/blob/d91980bdc255e6e50506be147ad9bcb88eb9fcc0/TauCeti/NumberTheory/EffectiveBounds/ClassNumber/Basic.lean
-/

open scoped NumberField
open Module NumberField NumberField.Units

namespace NumberField

theorem units_sq_index_le (F : Type*) [Field F] [NumberField F] :
    (Subgroup.square (𝓞 F)ˣ).index ≤ 2 ^ Module.finrank ℚ F := by
  classical
  
  obtain ⟨ζ, hζ⟩ := IsCyclic.exists_generator (α := torsion F)
  set S : Finset (𝓞 F)ˣ :=
    insert (ζ : (𝓞 F)ˣ) (Finset.image (fundSystem F) Finset.univ) with hSdef
  have hζS : (ζ : (𝓞 F)ˣ) ∈ Subgroup.closure (S : Set (𝓞 F)ˣ) :=
    Subgroup.subset_closure (Finset.mem_coe.mpr (Finset.mem_insert_self _ _))
  have hgen : Subgroup.closure (S : Set (𝓞 F)ˣ) = ⊤ := by
    refine top_le_iff.mp ?_
    rw [← closure_fundSystem_sup_torsion_eq_top F, sup_le_iff]
    refine ⟨Subgroup.closure_mono ?_, ?_⟩
    · rw [hSdef]
      simp only [Finset.coe_insert, Finset.coe_image, Finset.coe_univ, Set.image_univ]
      exact Set.subset_insert _ _
    · intro t ht
      obtain ⟨n, hn⟩ := Subgroup.mem_zpowers_iff.mp (hζ ⟨t, ht⟩)
      have ht' : (ζ : (𝓞 F)ˣ) ^ n = t := by
        simpa [SubgroupClass.coe_zpow] using congrArg Subtype.val hn
      rw [← ht']
      exact zpow_mem hζS n
  
  refine (TauCeti.index_square_le_of_closure_eq_top hgen).trans
    (Nat.pow_le_pow_right (by norm_num) ?_)
  calc S.card ≤ (Finset.image (fundSystem F) Finset.univ).card + 1 := Finset.card_insert_le _ _
    _ ≤ rank F + 1 := by
        gcongr
        exact Finset.card_image_le.trans_eq (by rw [Finset.card_univ, Fintype.card_fin])
    _ ≤ Module.finrank ℚ F := by
        have h1 := InfinitePlace.card_eq_nrRealPlaces_add_nrComplexPlaces F
        have h2 := InfinitePlace.card_add_two_mul_card_eq_rank F
        have h3 : 0 < Fintype.card (InfinitePlace F) :=
          Fintype.card_pos_iff.mpr ⟨Classical.arbitrary _⟩
        simp only [rank]
        omega

theorem units_sq_index_le_of_finrank_le (F : Type*) [Field F] [NumberField F] {n : ℕ}
    (hn : finrank ℚ F ≤ n) : (Subgroup.square (𝓞 F)ˣ).index ≤ 2 ^ n :=
  (units_sq_index_le F).trans (Nat.pow_le_pow_right (by norm_num) hn)

private lemma abs_discr_le_natAbs (F : Type*) [Field F] [NumberField F] :
    |discr F| ≤ (discr F).natAbs := by
  rw [Int.abs_eq_natAbs]

private lemma four_pow_mul_two_pow (n : ℕ) : 4 ^ n * 2 ^ n = 8 ^ n := by
  rw [← mul_pow]
  norm_num


 
theorem classNumber_mul_units_sq_index_le (F : Type*) [Field F] [NumberField F] :
    classNumber F * (Subgroup.square (𝓞 F)ˣ).index ≤
      (discr F).natAbs * 8 ^ finrank ℚ F := by
  have hclass :
      classNumber F ≤ (discr F).natAbs * 4 ^ finrank ℚ F :=
    classNumber_le_nat_of_abs_discr_le F (abs_discr_le_natAbs F)
  have hunits : (Subgroup.square (𝓞 F)ˣ).index ≤ 2 ^ finrank ℚ F :=
    units_sq_index_le F
  calc
    classNumber F * (Subgroup.square (𝓞 F)ˣ).index
        ≤ ((discr F).natAbs * 4 ^ finrank ℚ F) * 2 ^ finrank ℚ F :=
          Nat.mul_le_mul hclass hunits
    _ = (discr F).natAbs * 8 ^ finrank ℚ F := by
      rw [mul_assoc, four_pow_mul_two_pow]



 
theorem classNumber_mul_units_sq_index_le_of_abs_discr_le_of_finrank_le
    (F : Type*) [Field F] [NumberField F] {D n : ℕ}
    (hD : |discr F| ≤ D) (hn : finrank ℚ F ≤ n) :
    classNumber F * (Subgroup.square (𝓞 F)ˣ).index ≤ D * 8 ^ n := by
  have hclass : classNumber F ≤ D * 4 ^ n :=
    classNumber_le_nat_of_abs_discr_le_of_finrank_le F hD hn
  have hunits : (Subgroup.square (𝓞 F)ˣ).index ≤ 2 ^ n :=
    units_sq_index_le_of_finrank_le F hn
  calc
    classNumber F * (Subgroup.square (𝓞 F)ˣ).index
        ≤ (D * 4 ^ n) * 2 ^ n := Nat.mul_le_mul hclass hunits
    _ = D * 8 ^ n := by
      rw [mul_assoc, four_pow_mul_two_pow]


 
theorem classNumber_mul_units_sq_index_le_of_abs_discr_le
    (F : Type*) [Field F] [NumberField F] {D : ℕ} (hD : |discr F| ≤ D) :
    classNumber F * (Subgroup.square (𝓞 F)ˣ).index ≤
      D * 8 ^ finrank ℚ F :=
  classNumber_mul_units_sq_index_le_of_abs_discr_le_of_finrank_le F hD le_rfl


 
theorem classNumber_mul_units_sq_index_le_of_finrank_le
    (F : Type*) [Field F] [NumberField F] {n : ℕ} (hn : finrank ℚ F ≤ n) :
    classNumber F * (Subgroup.square (𝓞 F)ˣ).index ≤
      (discr F).natAbs * 8 ^ n :=
  classNumber_mul_units_sq_index_le_of_abs_discr_le_of_finrank_le F
    (abs_discr_le_natAbs F) hn

end NumberField
