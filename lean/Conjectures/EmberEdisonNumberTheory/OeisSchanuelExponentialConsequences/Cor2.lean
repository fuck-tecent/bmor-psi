import Mathlib
import Conjectures.EmberEdisonNumberTheory.OeisSchanuelExponentialConsequences.Cor1

/-
SPDX-License-Identifier: MIT
Formalization by Mark Vladimir Prizmic.
https://github.com/markprizmic1-source/oeis-conjecture-proofs/blob/29a7eb0ae0cd519dcfa63a843d899efddb5f7c78/lean/schanuel_consequences/Mark/Cor2.lean
Adapted for Goldbach.

MIT License

Copyright (c) 2026 Mark Vladimir Prizmic

Permission is hereby granted, free of charge, to any person obtaining a copy
of this software and associated documentation files (the ”Software”), to deal
in the Software without restriction, including without limitation the rights
to use, copy, modify, merge, publish, distribute, sublicense, and/or sell
copies of the Software, and to permit persons to whom the Software is
furnished to do so, subject to the following conditions:

The above copyright notice and this permission notice shall be included in all
copies or substantial portions of the Software.

THE SOFTWARE IS PROVIDED ”AS IS”, WITHOUT WARRANTY OF ANY KIND, EXPRESS OR
IMPLIED, INCLUDING BUT NOT LIMITED TO THE WARRANTIES OF MERCHANTABILITY,
FITNESS FOR A PARTICULAR PURPOSE AND NONINFRINGEMENT. IN NO EVENT SHALL THE
AUTHORS OR COPYRIGHT HOLDERS BE LIABLE FOR ANY CLAIM, DAMAGES OR OTHER
LIABILITY, WHETHER IN AN ACTION OF CONTRACT, TORT OR OTHERWISE, ARISING FROM,
OUT OF OR IN CONNECTION WITH THE SOFTWARE OR THE USE OR OTHER DEALINGS IN THE
SOFTWARE.
-/

open Set Complex
open scoped Real

namespace MarkSchanuel

theorem linInd_of {n : ℕ} (z : Fin n → ℂ)
    (h : ∀ g : Fin n → ℚ, ∑ i, (g i : ℂ) * z i = 0 → ∀ i, g i = 0) :
    LinearIndependent ℚ z :=
  Fintype.linearIndependent_iff.mpr (by simpa [Rat.smul_def] using h)

theorem enc1 (a : ℂ) : ({a} : Set ℂ).encard ≤ 1 := by simp
theorem enc2 (a b : ℂ) : ({a, b} : Set ℂ).encard ≤ 2 :=
  (Set.encard_insert_le _ _).trans (by simp; norm_num)
theorem enc3 (a b c : ℂ) : ({a, b, c} : Set ℂ).encard ≤ 3 :=
  (Set.encard_insert_le _ _).trans (by
    have := enc2 b c
    calc ({b, c} : Set ℂ).encard + 1 ≤ 2 + 1 := by gcongr
      _ = 3 := by norm_num)
theorem enc4 (a b c d : ℂ) : ({a, b, c, d} : Set ℂ).encard ≤ 4 :=
  (Set.encard_insert_le _ _).trans (by
    have := enc3 b c d
    calc ({b, c, d} : Set ℂ).encard + 1 ≤ 3 + 1 := by gcongr
      _ = 4 := by norm_num)

theorem cpow_pi (x : ℝ) : ((π ^ x : ℝ) : ℂ) = Complex.exp (((x * Real.log π : ℝ)) : ℂ) := by
  rw [Real.rpow_def_of_pos Real.pi_pos, mul_comm, Complex.ofReal_exp]

theorem exp_log_pi : Complex.exp ((Real.log π : ℝ) : ℂ) = π := by
  rw [← Complex.ofReal_exp, Real.exp_log Real.pi_pos]

theorem pi_irr_aux {a b : ℚ} (h : (a : ℝ) + b * π = 0) : a = 0 ∧ b = 0 := by
  by_cases hb : b = 0
  · subst hb; simp at h; exact ⟨by exact_mod_cast h, rfl⟩
  · exfalso
    apply irrational_pi
    refine ⟨-a / b, ?_⟩
    have hb' : (b : ℝ) ≠ 0 := by exact_mod_cast hb
    push_cast
    field_simp
    linarith

 
theorem transcendental_exp_pi_sq (hS : SchanuelStatement) :
    Transcendental ℚ (Real.exp (π ^ 2)) := by
  intro halg
  have hz : LinearIndependent ℚ ![(π : ℂ) * I, ((π ^ 2 : ℝ) : ℂ)] := by
    rw [LinearIndependent.pair_iff]
    intro s t h
    simp only [Rat.smul_def] at h
    have him := congrArg Complex.im h
    have hre := congrArg Complex.re h
    simp [-Complex.ofReal_pow] at him hre
    refine ⟨him, ?_⟩
    have hp : (π : ℝ) ^ 2 ≠ 0 := pow_ne_zero 2 Real.pi_ne_zero
    exact hre
  have := le_encard hS 2 _ hz {(π : ℂ)} ?_
  · have h1 := enc1 (π : ℂ); have := this.trans h1; norm_num at this
  intro g hg
  simp only [Set.mem_union, Set.mem_range, Fin.exists_fin_two, Function.comp_apply,
    Matrix.cons_val_zero, Matrix.cons_val_one] at hg
  rcases hg with (rfl | rfl) | (rfl | rfl)
  · exact alg_mul (alg_mem rfl) (alg_rat alg_I)
  · push_cast; rw [pow_two]; exact alg_mul (alg_mem rfl) (alg_mem rfl)
  · rw [Complex.exp_pi_mul_I]; exact alg_neg (alg_rat isAlgebraic_one)
  · rw [← Complex.ofReal_exp]; exact alg_rat (alg_ofReal halg)

 
theorem pi_pow_pi_strong (hS : SchanuelStatement)
    (halg : IsAlgebraic (Algebra.adjoin ℚ {(π : ℂ), ((Real.log π : ℝ) : ℂ)})
      ((π ^ π : ℝ) : ℂ)) : False := by
  have hz : LinearIndependent ℚ
      ![(π : ℂ) * I, ((Real.log π : ℝ) : ℂ), ((π * Real.log π : ℝ) : ℂ)] := by
    apply linInd_of
    intro g h
    rw [Fin.sum_univ_three] at h
    have him := congrArg Complex.im h
    have hre := congrArg Complex.re h
    simp [-Complex.ofReal_mul] at him hre
    have hg0 : g 0 = 0 := him
    have h2 : ((g 1 : ℝ) + g 2 * π) * Real.log π = 0 := by rw [← hre]; ring
    rcases mul_eq_zero.mp h2 with h3 | h3
    · obtain ⟨h1, h2⟩ := pi_irr_aux h3
      intro i; fin_cases i <;> simp [hg0, h1, h2]
    · exact absurd h3 log_pi_pos.ne'
  have := le_encard hS 3 _ hz {(π : ℂ), ((Real.log π : ℝ) : ℂ)} ?_
  · have := this.trans (enc2 _ _); norm_num at this
  intro g hg
  simp only [Set.mem_union, Set.mem_range, Fin.exists_fin_succ, IsEmpty.exists_iff, or_false,
    Function.comp_apply, Matrix.cons_val_zero, Matrix.cons_val_succ, Fin.succ_zero_eq_one,
    Fin.succ_one_eq_two] at hg
  rcases hg with (rfl | rfl | rfl) | (rfl | rfl | rfl)
  · exact alg_mul (alg_mem (by simp)) (alg_rat alg_I)
  · exact alg_mem (by simp)
  · push_cast; exact alg_mul (alg_mem (by simp)) (alg_mem (by simp))
  · rw [Complex.exp_pi_mul_I]; exact alg_neg (alg_rat isAlgebraic_one)
  · rw [exp_log_pi]; exact alg_mem (by simp)
  · rw [← cpow_pi]; exact halg

theorem transcendental_pi_pow_pi (hS : SchanuelStatement) : Transcendental ℚ (π ^ π) :=
  fun h => pi_pow_pi_strong hS (alg_rat (alg_ofReal h))

end MarkSchanuel
