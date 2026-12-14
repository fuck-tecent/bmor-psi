import Mathlib.Algebra.Order.Ring.Basic
import Mathlib.Data.Nat.Squarefree
import Mathlib.Data.Rat.Lemmas
import Mathlib.Tactic.NormNum.IsSquare

/-
SPDX-License-Identifier: Apache-2.0
Copyright 2026 The Tau Ceti contributors.
https://github.com/TauCetiProject/TauCeti/blob/d91980bdc255e6e50506be147ad9bcb88eb9fcc0/TauCeti/NumberTheory/Multiquadratic/Prime/Discriminant/Even.lean
-/

section

namespace TauCeti.Multiquadratic

 
def IsEvenPrimeDiscriminant (D : ℤ) : Prop :=
  D = -4 ∨ D = 8 ∨ D = -8

 
theorem isEvenPrimeDiscriminant_iff {D : ℤ} :
    IsEvenPrimeDiscriminant D ↔ D = -4 ∨ D = 8 ∨ D = -8 :=
  Iff.rfl

@[simp] theorem isEvenPrimeDiscriminant_neg_four :
    IsEvenPrimeDiscriminant (-4) :=
  Or.inl rfl

@[simp] theorem isEvenPrimeDiscriminant_eight :
    IsEvenPrimeDiscriminant 8 :=
  Or.inr (Or.inl rfl)

@[simp] theorem isEvenPrimeDiscriminant_neg_eight :
    IsEvenPrimeDiscriminant (-8) :=
  Or.inr (Or.inr rfl)


 
def evenPrimeDiscriminantRadicand (D : ℤ) : ℤ :=
  D / 4

@[simp] theorem evenPrimeDiscriminantRadicand_neg_four :
    evenPrimeDiscriminantRadicand (-4) = -1 := by
  norm_num [evenPrimeDiscriminantRadicand]

@[simp] theorem evenPrimeDiscriminantRadicand_eight :
    evenPrimeDiscriminantRadicand 8 = 2 := by
  norm_num [evenPrimeDiscriminantRadicand]

@[simp] theorem evenPrimeDiscriminantRadicand_neg_eight :
    evenPrimeDiscriminantRadicand (-8) = -2 := by
  norm_num [evenPrimeDiscriminantRadicand]

 
theorem evenPrimeDiscriminant_eq_four_mul_radicand {D : ℤ} (hD : IsEvenPrimeDiscriminant D) :
    D = 4 * evenPrimeDiscriminantRadicand D := by
  rcases hD with rfl | rfl | rfl <;> simp


 
theorem evenPrimeDiscriminantRadicand_eq_neg_one_or_eq_two_or_eq_neg_two {D : ℤ}
    (hD : IsEvenPrimeDiscriminant D) :
    evenPrimeDiscriminantRadicand D = -1 ∨
      evenPrimeDiscriminantRadicand D = 2 ∨
        evenPrimeDiscriminantRadicand D = -2 := by
  rcases hD with rfl | rfl | rfl <;> simp

 
theorem evenPrimeDiscriminantRadicand_natAbs_eq_one_or_two {D : ℤ}
    (hD : IsEvenPrimeDiscriminant D) : (evenPrimeDiscriminantRadicand D).natAbs = 1 ∨
      (evenPrimeDiscriminantRadicand D).natAbs = 2 := by
  rcases hD with rfl | rfl | rfl <;> simp

 
theorem evenPrimeDiscriminantRadicand_ne_zero {D : ℤ} (hD : IsEvenPrimeDiscriminant D) :
    evenPrimeDiscriminantRadicand D ≠ 0 := by
  rcases hD with rfl | rfl | rfl <;> simp

 
theorem squarefree_evenPrimeDiscriminantRadicand {D : ℤ} (hD : IsEvenPrimeDiscriminant D) :
    Squarefree (evenPrimeDiscriminantRadicand D) := by
  rcases hD with rfl | rfl | rfl <;> simp [← Int.squarefree_natAbs, Nat.squarefree_two]

 
theorem two_dvd_evenPrimeDiscriminant {D : ℤ} (hD : IsEvenPrimeDiscriminant D) : (2 : ℤ) ∣ D := by
  rcases hD with rfl | rfl | rfl <;> norm_num


 
theorem evenPrimeDiscriminantRadicand_mod_four_eq_three_or_two {D : ℤ}
    (hD : IsEvenPrimeDiscriminant D) :
    evenPrimeDiscriminantRadicand D % 4 = 3 ∨
      evenPrimeDiscriminantRadicand D % 4 = 2 := by
  rcases hD with rfl | rfl | rfl <;> norm_num

 
theorem not_isSquare_evenPrimeDiscriminantRadicand_rat {D : ℤ} (hD : IsEvenPrimeDiscriminant D) :
    ¬ IsSquare (evenPrimeDiscriminantRadicand D : ℚ) := by
  rcases hD with rfl | rfl | rfl <;> norm_num

 
theorem evenPrimeDiscriminantRadicand_eq_neg_one_iff {D : ℤ} (hD : IsEvenPrimeDiscriminant D) :
    evenPrimeDiscriminantRadicand D = -1 ↔ D = -4 := by
  rcases hD with rfl | rfl | rfl <;> norm_num

 
theorem evenPrimeDiscriminantRadicand_eq_two_iff {D : ℤ} (hD : IsEvenPrimeDiscriminant D) :
    evenPrimeDiscriminantRadicand D = 2 ↔ D = 8 := by
  rcases hD with rfl | rfl | rfl <;> norm_num

 
theorem evenPrimeDiscriminantRadicand_eq_neg_two_iff {D : ℤ} (hD : IsEvenPrimeDiscriminant D) :
    evenPrimeDiscriminantRadicand D = -2 ↔ D = -8 := by
  rcases hD with rfl | rfl | rfl <;> norm_num

end TauCeti.Multiquadratic
