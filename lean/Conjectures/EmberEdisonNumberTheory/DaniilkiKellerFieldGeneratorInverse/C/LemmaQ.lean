import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Tactic

/-
SPDX-License-Identifier: Apache-2.0
Copyright 2026 Daniil Kiselev. Adapted module paths and instance declarations for Goldbach.
https://github.com/DaniilKi/keller-field-generator/blob/427932688b3a53c6de1d30b88ca4b795963d5dff/lean/RationalFibre/C/LemmaQ.lean
-/

open Polynomial

namespace RationalFibre.C2

variable {κ : Type*} [Field κ]

 
noncomputable def q1 (i : κ) (P : κ[X]) : κ[X] := C i * P + X * derivative P

lemma q1_eval_zero (i : κ) (P : κ[X]) : (q1 i P).eval 0 = i * P.eval 0 := by
  simp [q1]

 
lemma rootMultiplicity_q1 [CharZero κ] (i : κ) {P : κ[X]} (hP : P ≠ 0) {α : κ} (hα : α ≠ 0)
    (hroot : P.IsRoot α) :
    (q1 i P).rootMultiplicity α + 1 = P.rootMultiplicity α ∧ q1 i P ≠ 0 := by
  obtain ⟨R, hPR, hR⟩ := exists_eq_pow_rootMultiplicity_mul_and_not_dvd P hP α
  have hpos : 0 < P.rootMultiplicity α := (rootMultiplicity_pos hP).2 hroot
  obtain ⟨m, hm⟩ : ∃ m, P.rootMultiplicity α = m + 1 := ⟨_, (Nat.succ_pred_eq_of_pos hpos).symm⟩
  rw [hm] at hPR
  have hRα : R.eval α ≠ 0 := by
    intro h0; exact hR (dvd_iff_isRoot.2 h0)
  set W : κ[X] := C i * (X - C α) * R + X * (C ((m : κ) + 1) * R + (X - C α) * derivative R) with hW
  have hQ : q1 i P = W * (X - C α) ^ m := by
    rw [q1, hPR, derivative_mul, derivative_X_sub_C_pow, hW]
    simp only [add_tsub_cancel_right, pow_succ, Nat.cast_add, Nat.cast_one, map_add, map_one,
      map_natCast]
    ring
  have hWα : W.eval α ≠ 0 := by
    rw [hW]
    simp only [eval_add, eval_mul, eval_C, eval_sub, eval_X, sub_self, zero_mul, mul_zero, zero_add,
      (add_zero)]
    refine mul_ne_zero hα (mul_ne_zero ?_ hRα)
    exact_mod_cast Nat.succ_ne_zero m
  have hW0 : W ≠ 0 := by rintro h; rw [h] at hWα; simp at hWα
  have hQ0 : q1 i P ≠ 0 := by
    rw [hQ]; exact mul_ne_zero hW0 (pow_ne_zero _ (X_sub_C_ne_zero α))
  refine ⟨?_, hQ0⟩
  rw [hQ, rootMultiplicity_mul_X_sub_C_pow hW0, hm,
    rootMultiplicity_eq_zero (fun h => hWα h)]
  ring

 
theorem exists_root_q1_not_root [IsAlgClosed κ] [CharZero κ] (P : κ[X]) (hP0 : P.eval 0 ≠ 0)
    (hdeg : 1 ≤ P.natDegree) (i : κ) (hi : i ≠ 0) (hiD : i + (P.natDegree : κ) ≠ 0) :
    ∃ σ : κ, σ ≠ 0 ∧ (q1 i P).IsRoot σ ∧ ¬ P.IsRoot σ := by
  classical
  have hP : P ≠ 0 := by rintro rfl; simp at hP0
  
  have hcoeff : (q1 i P).coeff P.natDegree = (i + P.natDegree) * P.leadingCoeff := by
    obtain ⟨D, hD⟩ : ∃ D, P.natDegree = D + 1 := ⟨P.natDegree - 1, by omega⟩
    rw [q1, coeff_add, coeff_C_mul, hD, coeff_X_mul, coeff_derivative, ← hD]
    simp only [leadingCoeff, hD]
    push_cast; ring
  have hQ0 : q1 i P ≠ 0 := by
    intro h
    have := hcoeff
    rw [h, coeff_zero] at this
    exact mul_ne_zero hiD (leadingCoeff_ne_zero.2 hP) this.symm
  have hdegQ : (q1 i P).natDegree = P.natDegree := by
    apply le_antisymm
    · rw [q1]
      refine (natDegree_add_le _ _).trans (max_le ?_ ?_)
      · exact (natDegree_C_mul_le _ _)
      · refine (natDegree_mul_le).trans ?_
        rw [natDegree_X]
        have := natDegree_derivative_le P
        omega
    · exact le_natDegree_of_ne_zero (by rw [hcoeff]; exact mul_ne_zero hiD (leadingCoeff_ne_zero.2 hP))
  by_contra hcon
  push Not at hcon
  
  have hle : (q1 i P).roots + P.roots.dedup ≤ P.roots := by
    rw [Multiset.le_iff_count]
    intro α
    rw [Multiset.count_add, count_roots, count_roots, Multiset.count_dedup]
    by_cases hQα : (q1 i P).IsRoot α
    · have hα0 : α ≠ 0 := by
        rintro rfl
        rw [IsRoot, q1_eval_zero] at hQα
        exact mul_ne_zero hi hP0 hQα
      have hPα : P.IsRoot α := hcon α hα0 hQα
      have hmem : α ∈ P.roots := (mem_roots hP).2 hPα
      rw [ite_eq_left hmem]
      exact ((rootMultiplicity_q1 i hP hα0 hPα).1).le
    · rw [rootMultiplicity_eq_zero hQα, zero_add]
      split_ifs with hmem
      · exact (rootMultiplicity_pos hP).2 ((mem_roots hP).1 hmem)
      · exact Nat.zero_le _
  have hcard := Multiset.card_le_card hle
  rw [Multiset.card_add, IsAlgClosed.card_roots_eq_natDegree, IsAlgClosed.card_roots_eq_natDegree,
    hdegQ] at hcard
  have hded : P.roots.dedup.card = 0 := by omega
  rw [Multiset.card_eq_zero, Multiset.dedup_eq_zero] at hded
  have := IsAlgClosed.card_roots_eq_natDegree (p := P)
  rw [hded, Multiset.card_zero] at this
  omega

end RationalFibre.C2
