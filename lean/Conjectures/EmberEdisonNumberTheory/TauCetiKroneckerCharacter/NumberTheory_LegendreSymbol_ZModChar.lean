import Mathlib.Algebra.Ring.NegOnePow
import Mathlib.NumberTheory.LegendreSymbol.ZModChar
import Conjectures.EmberEdisonNumberTheory.TauCetiKroneckerCharacter.Data_ZMod_Divisibility

/-
SPDX-License-Identifier: Apache-2.0
Copyright 2026 The Tau Ceti contributors.
https://github.com/TauCetiProject/TauCeti/blob/d91980bdc255e6e50506be147ad9bcb88eb9fcc0/TauCeti/NumberTheory/LegendreSymbol/ZModChar.lean
-/

section

namespace ZMod

 
theorem χ₄_neg (x : ZMod 4) : χ₄ (-x) = -χ₄ x := by
  revert x
  decide

 
theorem χ₈_neg (x : ZMod 8) : χ₈ (-x) = χ₈ x := by
  revert x
  decide

 
theorem χ₄_natCast_eq_neg_of_dvd_add {b b' : ℕ} (h : 4 ∣ b + b') : χ₄ b' = -χ₄ b := by
  rw [natCast_eq_neg_of_dvd_add h, χ₄_neg]

 
theorem χ₈_natCast_eq_of_dvd_add {b b' : ℕ} (h : 8 ∣ b + b') : χ₈ b' = χ₈ b := by
  rw [natCast_eq_neg_of_dvd_add h, χ₈_neg]

 
theorem χ₄_natCast_mul_self {a : ℕ} (ha : Odd a) : χ₄ a * χ₄ a = 1 := by
  rcases Nat.odd_mod_four_iff.mp (Nat.odd_iff.mp ha) with h | h
  · rw [χ₄_nat_one_mod_four h, one_mul]
  · rw [χ₄_nat_three_mod_four h, neg_one_mul, neg_neg]


 
theorem int_mul_χ₄_modEq_one {m : ℤ} (hm : Odd m) : m * χ₄ m ≡ 1 [ZMOD 4] := by
  have hm2 := Int.odd_iff.mp hm
  rw [χ₄_int_eq_if_mod_four, ite_eq_right (by omega)]
  split_ifs with h
  · simpa [Int.ModEq] using h
  · simp only [mul_neg_one, Int.ModEq]
    omega

 
theorem χ₈_intCast_eq_zero_iff (a : ℤ) : χ₈ a = 0 ↔ 2 ∣ a := by
  rw [χ₈_int_eq_if_mod_eight, Int.dvd_iff_emod_eq_zero]
  split_ifs <;> simp_all


 
theorem χ₈_intCast_eq_negOnePow {a : ℤ} (ha : Odd a) :
    (χ₈ a : ℤ) = ((a ^ 2 - 1) / 8).negOnePow := by
  
  obtain ⟨m, r, hr0, hr8, rfl⟩ : ∃ m r : ℤ, 0 ≤ r ∧ r < 8 ∧ a = 8 * m + r :=
    ⟨a / 8, a % 8, Int.emod_nonneg _ (by norm_num), Int.emod_lt_of_pos _ (by norm_num), by omega⟩
  have hdiv (c : ℤ) (h : (8 * m + r) ^ 2 - 1 = 8 * c) : ((8 * m + r) ^ 2 - 1) / 8 = c := by
    rw [h, Int.mul_ediv_cancel_left _ (by norm_num)]
  have hr : r = 1 ∨ r = 3 ∨ r = 5 ∨ r = 7 := by
    obtain ⟨t, ht⟩ := ha
    omega
  rw [χ₈_int_eq_if_mod_eight]
  rcases hr with rfl | rfl | rfl | rfl
  · rw [hdiv (8 * m ^ 2 + 2 * m) (by ring), Int.negOnePow_even _ ⟨4 * m ^ 2 + m, by ring⟩]
    split_ifs <;> first | rfl | omega
  · rw [hdiv (8 * m ^ 2 + 6 * m + 1) (by ring), Int.negOnePow_odd _ ⟨4 * m ^ 2 + 3 * m, by ring⟩]
    split_ifs <;> first | rfl | omega
  · rw [hdiv (8 * m ^ 2 + 10 * m + 3) (by ring),
      Int.negOnePow_odd _ ⟨4 * m ^ 2 + 5 * m + 1, by ring⟩]
    split_ifs <;> first | rfl | omega
  · rw [hdiv (8 * m ^ 2 + 14 * m + 6) (by ring),
      Int.negOnePow_even _ ⟨4 * m ^ 2 + 7 * m + 3, by ring⟩]
    split_ifs <;> first | rfl | omega

end ZMod
