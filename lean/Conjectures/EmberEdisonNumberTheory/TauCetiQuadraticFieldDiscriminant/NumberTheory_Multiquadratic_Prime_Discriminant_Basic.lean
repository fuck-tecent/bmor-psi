import Mathlib.Algebra.Squarefree.Basic
import Mathlib.NumberTheory.LegendreSymbol.ZModChar
import Mathlib.RingTheory.Int.Basic

/-
SPDX-License-Identifier: Apache-2.0
Copyright 2026 The Tau Ceti contributors.
https://github.com/TauCetiProject/TauCeti/blob/d91980bdc255e6e50506be147ad9bcb88eb9fcc0/TauCeti/NumberTheory/Multiquadratic/Prime/Discriminant/Basic.lean
-/

section

namespace TauCeti.Multiquadratic





 
def oddPrimeDiscriminant (p : ℕ) : ℤ :=
  if p % 4 = 1 then p else -(p : ℤ)

 
theorem oddPrimeDiscriminant_def (p : ℕ) :
    oddPrimeDiscriminant p = if p % 4 = 1 then (p : ℤ) else -(p : ℤ) := rfl

 
@[simp] theorem oddPrimeDiscriminant_of_mod_four_eq_one {p : ℕ} (hp : p % 4 = 1) :
    oddPrimeDiscriminant p = p := by
  simp [oddPrimeDiscriminant, hp]


 
@[simp] theorem oddPrimeDiscriminant_of_mod_four_ne_one {p : ℕ} (hp : p % 4 ≠ 1) :
    oddPrimeDiscriminant p = -(p : ℤ) := by
  simp [oddPrimeDiscriminant, hp]

 
theorem oddPrimeDiscriminant_of_mod_four_eq_three {p : ℕ} (hp : p % 4 = 3) :
    oddPrimeDiscriminant p = -(p : ℤ) :=
  oddPrimeDiscriminant_of_mod_four_ne_one (by omega)

 
@[simp] theorem oddPrimeDiscriminant_natAbs (p : ℕ) : (oddPrimeDiscriminant p).natAbs = p := by
  by_cases hp : p % 4 = 1 <;> simp [oddPrimeDiscriminant, hp]

 
@[simp] theorem oddPrimeDiscriminant_ne_zero {p : ℕ} :
    oddPrimeDiscriminant p ≠ 0 ↔ p ≠ 0 := by
  rw [← Int.natAbs_ne_zero, oddPrimeDiscriminant_natAbs]

 
@[simp] theorem prime_oddPrimeDiscriminant_iff {p : ℕ} :
    Prime (oddPrimeDiscriminant p) ↔ p.Prime := by
  rw [Int.prime_iff_natAbs_prime, oddPrimeDiscriminant_natAbs]

 
@[simp] theorem squarefree_oddPrimeDiscriminant_iff {p : ℕ} :
    Squarefree (oddPrimeDiscriminant p) ↔ Squarefree p := by
  rw [← Int.squarefree_natAbs, oddPrimeDiscriminant_natAbs]

 
@[simp] theorem oddPrimeDiscriminant_dvd_iff {p : ℕ} {D : ℤ} :
    oddPrimeDiscriminant p ∣ D ↔ (p : ℤ) ∣ D := by
  by_cases hp : p % 4 = 1 <;> simp [hp]


 
@[simp] theorem dvd_oddPrimeDiscriminant_iff {p : ℕ} {q : ℤ} :
    q ∣ oddPrimeDiscriminant p ↔ q ∣ (p : ℤ) := by
  by_cases hp : p % 4 = 1 <;> simp [hp]

 
@[simp] theorem odd_oddPrimeDiscriminant_iff {p : ℕ} :
    Odd (oddPrimeDiscriminant p) ↔ Odd p := by
  rw [← Int.natAbs_odd, oddPrimeDiscriminant_natAbs]

 
@[simp] theorem oddPrimeDiscriminant_mod_four_eq_one_iff {p : ℕ} :
    oddPrimeDiscriminant p % 4 = 1 ↔ Odd p := by
  rw [Nat.odd_iff]
  by_cases hp : p % 4 = 1 <;> simp [hp] <;> omega

 
theorem oddPrimeDiscriminant_eq_or_eq_neg {p : ℕ} :
    oddPrimeDiscriminant p = (p : ℤ) ∨ oddPrimeDiscriminant p = -(p : ℤ) := by
  by_cases hp : p % 4 = 1 <;> simp [hp]

 
theorem oddPrimeDiscriminant_pos_iff {p : ℕ} :
    0 < oddPrimeDiscriminant p ↔ p % 4 = 1 := by
  by_cases hp : p % 4 = 1 <;> simp [hp]
  omega

 
theorem oddPrimeDiscriminant_neg_iff {p : ℕ} (hp : Odd p) :
    oddPrimeDiscriminant p < 0 ↔ p % 4 = 3 := by
  rw [Nat.odd_iff] at hp
  by_cases h : p % 4 = 1 <;> simp [h]
  omega

 
theorem oddPrimeDiscriminant_eq_neg_one_pow_div_two_mul {p : ℕ} (hp : Odd p) :
    oddPrimeDiscriminant p = (-1 : ℤ) ^ (p / 2) * p := by
  rcases Nat.odd_mod_four_iff.mp (Nat.odd_iff.mp hp) with hp1 | hp3
  · rw [oddPrimeDiscriminant_of_mod_four_eq_one hp1,
      ZMod.neg_one_pow_div_two_of_one_mod_four hp1]
    simp
  · rw [oddPrimeDiscriminant_of_mod_four_eq_three hp3,
      ZMod.neg_one_pow_div_two_of_three_mod_four hp3]
    simp


 
theorem oddPrimeDiscriminant_eq_neg_one_pow_pred_div_two_mul {p : ℕ} (hp : Odd p) :
    oddPrimeDiscriminant p = (-1 : ℤ) ^ ((p - 1) / 2) * p := by
  rw [oddPrimeDiscriminant_eq_neg_one_pow_div_two_mul hp]
  congr 2
  rcases hp with ⟨k, rfl⟩
  omega

end TauCeti.Multiquadratic
