import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic.LinearCombination

/-
SPDX-License-Identifier: Apache-2.0
Copyright 2026 The Tau Ceti contributors.
https://github.com/TauCetiProject/TauCeti/blob/d91980bdc255e6e50506be147ad9bcb88eb9fcc0/TauCeti/LinearAlgebra/Matrix/Commute.lean
-/

section

open Matrix

namespace TauCeti

variable {R : Type*} {M N P : Matrix (Fin 2) (Fin 2) R}


 
theorem mem_range_scalar_fin_two_iff [Semiring R] :
    M ∈ Set.range (Matrix.scalar (Fin 2)) ↔ M 0 1 = 0 ∧ M 1 0 = 0 ∧ M 0 0 = M 1 1 := by
  constructor
  · rintro ⟨c, rfl⟩
    simp [Matrix.scalar_apply]
  · rintro ⟨h01, h10, h00⟩
    refine ⟨M 0 0, ?_⟩
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.scalar_apply, h01, h10, h00]

section CommRing

variable [CommRing R]




 
theorem commute_fin_two_iff_entries :
    Commute M N ↔ M 0 1 * N 1 0 = N 0 1 * M 1 0 ∧
      M 0 1 * (N 0 0 - N 1 1) = N 0 1 * (M 0 0 - M 1 1) ∧
      M 1 0 * (N 0 0 - N 1 1) = N 1 0 * (M 0 0 - M 1 1) := by
  rw [Commute, SemiconjBy, ← Matrix.ext_iff, Fin.forall_fin_two, Fin.forall_fin_two,
    Fin.forall_fin_two]
  simp only [Matrix.mul_apply, Fin.sum_univ_two]
  constructor
  · rintro ⟨⟨h00, h01⟩, h10, -⟩
    exact ⟨by linear_combination h00, by linear_combination -h01, by linear_combination h10⟩
  · rintro ⟨h1, h2, h3⟩
    exact ⟨⟨by linear_combination h1, by linear_combination -h2⟩,
      by linear_combination h3, by linear_combination -h1⟩


 
private theorem exists_eq_scalar_add_smul_fin_two (b : R) (h01 : N 0 1 = b * M 0 1)
    (h10 : N 1 0 = b * M 1 0) (hd : N 0 0 - N 1 1 = b * (M 0 0 - M 1 1)) :
    ∃ a b : R, N = Matrix.scalar (Fin 2) a + b • M := by
  refine ⟨N 0 0 - b * M 0 0, b, ?_⟩
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.scalar_apply, h01, h10]
  linear_combination -hd






 
theorem commute_of_commute_fin_two [NoZeroDivisors R]
    (hM : M ∉ Set.range (Matrix.scalar (Fin 2))) (hN : Commute M N) (hP : Commute M P) :
    Commute N P := by
  rw [commute_fin_two_iff_entries] at hN hP ⊢
  rw [mem_range_scalar_fin_two_iff] at hM
  
  
  by_cases h01 : M 0 1 = 0
  · by_cases h10 : M 1 0 = 0
    · have hd : M 0 0 - M 1 1 ≠ 0 := sub_ne_zero.mpr fun h => hM ⟨h01, h10, h⟩
      refine ⟨mul_left_cancel₀ hd ?_, mul_left_cancel₀ hd ?_, mul_left_cancel₀ hd ?_⟩ <;> grind
    · refine ⟨mul_left_cancel₀ h10 ?_, mul_left_cancel₀ h10 ?_, mul_left_cancel₀ h10 ?_⟩ <;> grind
  · refine ⟨mul_left_cancel₀ h01 ?_, mul_left_cancel₀ h01 ?_, mul_left_cancel₀ h01 ?_⟩ <;> grind

end CommRing

section Field

variable {F : Type*} [Field F] {M N : Matrix (Fin 2) (Fin 2) F}





 
theorem commute_fin_two_iff (hM : M ∉ Set.range (Matrix.scalar (Fin 2))) :
    Commute M N ↔ ∃ a b : F, N = Matrix.scalar (Fin 2) a + b • M := by
  refine ⟨fun h => ?_, ?_⟩
  · obtain ⟨h1, h2, h3⟩ := commute_fin_two_iff_entries.mp h
    rw [mem_range_scalar_fin_two_iff] at hM
    
    
    by_cases h01 : M 0 1 = 0
    · by_cases h10 : M 1 0 = 0
      · have _ : M 0 0 - M 1 1 ≠ 0 := sub_ne_zero.mpr fun h => hM ⟨h01, h10, h⟩
        refine exists_eq_scalar_add_smul_fin_two ((N 0 0 - N 1 1) / (M 0 0 - M 1 1)) ?_ ?_ ?_ <;>
          grind
      · refine exists_eq_scalar_add_smul_fin_two (N 1 0 / M 1 0) ?_ ?_ ?_ <;> grind
    · refine exists_eq_scalar_add_smul_fin_two (N 0 1 / M 0 1) ?_ ?_ ?_ <;> grind
  · rintro ⟨a, b, rfl⟩
    exact ((Matrix.scalar_commute a (Commute.all a) M).symm).add_right
      ((Commute.refl M).smul_right b)

end Field

end TauCeti
