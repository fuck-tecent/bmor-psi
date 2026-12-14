import Mathlib.Algebra.Order.Ring.Int
import Mathlib.Tactic.Linarith

/-
SPDX-License-Identifier: Apache-2.0
Copyright 2026 The Tau Ceti contributors.
https://github.com/TauCetiProject/TauCeti/blob/d91980bdc255e6e50506be147ad9bcb88eb9fcc0/TauCeti/Data/Int/Sign.lean
-/

section

namespace Int

 
theorem ite_lt_zero_eq_sign {x : ℤ} (hx : x ≠ 0) :
    (if x < 0 then -1 else 1 : ℤ) = x.sign := by
  rcases hx.lt_or_gt with h | h
  · rw [Int.sign_eq_neg_one_of_neg h, ite_eq_left h]
  · rw [Int.sign_eq_one_of_pos h, ite_eq_right h.not_gt]

 
theorem ite_and_mul_lt_zero {p : Prop} [Decidable p] {x y : ℤ} (hx : x ≠ 0) (hy : y ≠ 0) :
    (if p ∧ x * y < 0 then -1 else 1 : ℤ) =
      (if p ∧ x < 0 then -1 else 1) * (if p ∧ y < 0 then -1 else 1) := by
  rcases hx.lt_or_gt with hx | hx <;> rcases hy.lt_or_gt with hy | hy <;> by_cases hp : p <;>
    simp [hp, hx, hy, hx.not_gt, hy.not_gt, mul_neg_iff]


 
theorem sign_sub_mul_add_sign {a M : ℤ} (ha₀ : 0 ≤ a) (ha : a < M) (m : ℤ) :
    (a - m * M).sign + m.sign = if m = 0 ∧ a ≠ 0 then 1 else 0 := by
  rcases lt_trichotomy m 0 with hm | rfl | hm
  · rw [Int.sign_eq_one_of_pos (by nlinarith), Int.sign_eq_neg_one_of_neg hm]
    simp [hm.ne]
  · rcases eq_or_ne a 0 with rfl | ha'
    · simp
    · simp [Int.sign_eq_one_of_pos (lt_of_le_of_ne ha₀ ha'.symm), ha']
  · rw [Int.sign_eq_neg_one_of_neg (by nlinarith), Int.sign_eq_one_of_pos hm]
    simp [hm.ne']

end Int

end
