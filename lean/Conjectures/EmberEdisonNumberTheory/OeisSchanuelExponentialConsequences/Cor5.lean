import Mathlib
import Conjectures.EmberEdisonNumberTheory.OeisSchanuelExponentialConsequences.Cor4

/-
SPDX-License-Identifier: MIT
Formalization by Mark Vladimir Prizmic.
https://github.com/markprizmic1-source/oeis-conjecture-proofs/blob/29a7eb0ae0cd519dcfa63a843d899efddb5f7c78/lean/schanuel_consequences/Mark/Cor5.lean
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






theorem lne : ((Real.log π : ℝ) : ℂ) ≠ 0 := by exact_mod_cast log_pi_pos.ne'

 
theorem pi3_strong (hS : SchanuelStatement)
    (h : IsAlgebraic (Algebra.adjoin ℚ {(π : ℂ), ((Real.log π : ℝ) : ℂ), ((π ^ π : ℝ) : ℂ)}) ((π ^ (π ^ π) : ℝ) : ℂ)) : False := by
  have hz : LinearIndependent ℚ ![(π : ℂ) * I, ((Real.log π : ℝ) : ℂ), ((π * Real.log π : ℝ) : ℂ),
      ((π ^ π * Real.log π : ℝ) : ℂ)] := by
    apply linInd_of
    intro g hg
    rw [Fin.sum_univ_four] at hg
    have him := congrArg Complex.im hg
    have hre := congrArg Complex.re hg
    simp [-Complex.ofReal_mul] at him hre
    have h2 : ((g 1 : ℝ) + g 2 * π + g 3 * π ^ π) * Real.log π = 0 := by rw [← hre]; ring
    have h4 := (mul_eq_zero.mp h2).resolve_right log_pi_pos.ne'
    by_cases h3 : g 3 = 0
    · rw [h3] at h4; simp at h4
      obtain ⟨h1, h2⟩ := irr_aux irrational_pi h4
      intro i; fin_cases i <;> simp [him, h1, h2, h3]
    · exfalso
      apply pi_pow_pi_strong hS
      have hg3 : (g 3 : ℂ) ≠ 0 := by exact_mod_cast h3
      have heq : ((π ^ π : ℝ) : ℂ) = -((g 1 : ℂ) + (g 2 : ℂ) * π) * (g 3 : ℂ)⁻¹ := by
        have := congrArg (fun r : ℝ => (r : ℂ)) h4
        push_cast at this
        field_simp
        linear_combination this
      rw [heq]
      exact alg_mul (alg_neg (alg_add (alg_ratc _) (alg_mul (alg_ratc _) (alg_mem (by simp)))))
        (alg_inv (alg_ratc _))
  have := le_encard hS 4 _ hz {(π : ℂ), ((Real.log π : ℝ) : ℂ), ((π ^ π : ℝ) : ℂ)} ?_
  · have := this.trans (enc3 _ _ _); norm_num at this
  intro g hg
  simp only [Set.mem_union, Set.mem_range, Fin.exists_fin_succ, IsEmpty.exists_iff, or_false,
    Function.comp_apply, Matrix.cons_val_zero, Matrix.cons_val_succ] at hg
  rcases hg with (rfl | rfl | rfl | rfl) | (rfl | rfl | rfl | rfl)
  · exact alg_mul (alg_mem (by simp)) (alg_rat alg_I)
  · exact alg_mem (by simp)
  · push_cast; exact alg_mul (alg_mem (by simp)) (alg_mem (by simp))
  · rw [Complex.ofReal_mul]; exact alg_mul (alg_mem (by simp)) (alg_mem (by simp))
  · exact alg_minusone
  · rw [exp_log_pi]; exact alg_mem (by simp)
  · rw [← cpow_pi]; exact alg_mem (by simp)
  · rw [← cpow_pi]; exact h

 
theorem pi4_strong (hS : SchanuelStatement)
    (h : IsAlgebraic (Algebra.adjoin ℚ {(π : ℂ), ((Real.log π : ℝ) : ℂ), ((π ^ π : ℝ) : ℂ), ((π ^ (π ^ π) : ℝ) : ℂ)}) ((π ^ (π ^ (π ^ π)) : ℝ) : ℂ)) : False := by
  have hz : LinearIndependent ℚ ![(π : ℂ) * I, ((Real.log π : ℝ) : ℂ), ((π * Real.log π : ℝ) : ℂ),
      ((π ^ π * Real.log π : ℝ) : ℂ), ((π ^ (π ^ π) * Real.log π : ℝ) : ℂ)] := by
    apply linInd_of
    intro g hg
    rw [Fin.sum_univ_five] at hg
    have him := congrArg Complex.im hg
    have hre := congrArg Complex.re hg
    simp [-Complex.ofReal_mul] at him hre
    have h2 : ((g 1 : ℝ) + g 2 * π + g 3 * π ^ π + g 4 * π ^ (π ^ π)) * Real.log π = 0 := by
      rw [← hre]; ring
    have h5 := (mul_eq_zero.mp h2).resolve_right log_pi_pos.ne'
    by_cases h4 : g 4 = 0
    · rw [h4] at h5; simp at h5
      by_cases h3 : g 3 = 0
      · rw [h3] at h5; simp at h5
        obtain ⟨h1, h2⟩ := irr_aux irrational_pi h5
        intro i; fin_cases i <;> simp [him, h1, h2, h3, h4]
      · exfalso
        apply pi_pow_pi_strong hS
        have hg3 : (g 3 : ℂ) ≠ 0 := by exact_mod_cast h3
        have heq : ((π ^ π : ℝ) : ℂ) = -((g 1 : ℂ) + (g 2 : ℂ) * π) * (g 3 : ℂ)⁻¹ := by
          have := congrArg (fun r : ℝ => (r : ℂ)) h5
          push_cast at this
          field_simp
          linear_combination this
        rw [heq]
        exact alg_mul (alg_neg (alg_add (alg_ratc _) (alg_mul (alg_ratc _) (alg_mem (by simp)))))
          (alg_inv (alg_ratc _))
    · exfalso
      apply pi3_strong hS
      have hg4 : (g 4 : ℂ) ≠ 0 := by exact_mod_cast h4
      have heq : ((π ^ (π ^ π) : ℝ) : ℂ) = -((g 1 : ℂ) + (g 2 : ℂ) * π + (g 3 : ℂ) * ((π ^ π : ℝ) : ℂ)) * (g 4 : ℂ)⁻¹ := by
        have := congrArg (fun r : ℝ => (r : ℂ)) h5
        push_cast at this
        field_simp
        linear_combination this
      rw [heq]
      exact alg_mul (alg_neg (alg_add (alg_add (alg_ratc _) (alg_mul (alg_ratc _)
        (alg_mem (by simp)))) (alg_mul (alg_ratc _) (alg_mem (by simp))))) (alg_inv (alg_ratc _))
  have := le_encard hS 5 _ hz {(π : ℂ), ((Real.log π : ℝ) : ℂ), ((π ^ π : ℝ) : ℂ), ((π ^ (π ^ π) : ℝ) : ℂ)} ?_
  · have := this.trans (enc4 _ _ _ _); norm_num at this
  intro g hg
  simp only [Set.mem_union, Set.mem_range, Fin.exists_fin_succ, IsEmpty.exists_iff, or_false,
    Function.comp_apply, Matrix.cons_val_zero, Matrix.cons_val_succ] at hg
  rcases hg with (rfl | rfl | rfl | rfl | rfl) | (rfl | rfl | rfl | rfl | rfl)
  · exact alg_mul (alg_mem (by simp)) (alg_rat alg_I)
  · exact alg_mem (by simp)
  · push_cast; exact alg_mul (alg_mem (by simp)) (alg_mem (by simp))
  · rw [Complex.ofReal_mul]; exact alg_mul (alg_mem (by simp)) (alg_mem (by simp))
  · rw [Complex.ofReal_mul]; exact alg_mul (alg_mem (by simp)) (alg_mem (by simp))
  · exact alg_minusone
  · rw [exp_log_pi]; exact alg_mem (by simp)
  · rw [← cpow_pi]; exact alg_mem (by simp)
  · rw [← cpow_pi]; exact alg_mem (by simp)
  · rw [← cpow_pi]; exact h

theorem transcendental_pi_pow_pi_pow_pi (hS : SchanuelStatement) :
    Transcendental ℚ (π ^ (π ^ π)) :=
  fun h => pi3_strong hS (alg_rat (alg_ofReal h))

theorem transcendental_pi_pow_pi_pow_pi_pow_pi (hS : SchanuelStatement) :
    Transcendental ℚ (π ^ (π ^ (π ^ π))) :=
  fun h => pi4_strong hS (alg_rat (alg_ofReal h))

theorem pi_tower4_not_integer (hS : SchanuelStatement) :
    ¬ ∃ n : ℤ, π ^ π ^ π ^ π = n := by
  rintro ⟨n, hn⟩
  apply transcendental_pi_pow_pi_pow_pi_pow_pi hS
  rw [hn]
  exact isAlgebraic_intCast n

end MarkSchanuel
