import Mathlib
import Conjectures.EmberEdisonNumberTheory.OeisSchanuelExponentialConsequences.Cor5

/-
SPDX-License-Identifier: MIT
Formalization by Mark Vladimir Prizmic.
https://github.com/markprizmic1-source/oeis-conjecture-proofs/blob/29a7eb0ae0cd519dcfa63a843d899efddb5f7c78/lean/schanuel_consequences/Mark/Cor6.lean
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

theorem log2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)

theorem two_rpow_rat_alg {T : Set ℂ} (q : ℚ) :
    IsAlgebraic (Algebra.adjoin ℚ T) (((2 : ℝ) ^ (q : ℝ) : ℝ) : ℂ) := by
  apply alg_of_pow (n := q.den) q.den_pos
  have h1 : ((2 : ℝ) ^ (q : ℝ)) ^ q.den = (2 : ℝ) ^ (q.num : ℝ) := by
    rw [← Real.rpow_mul_natCast (by norm_num)]
    congr 1
    have := Rat.mul_den_eq_num q
    exact_mod_cast this
  rw [← Complex.ofReal_pow, h1, Real.rpow_intCast]
  have : (((2 : ℝ) ^ q.num : ℝ) : ℂ) = (((2 : ℚ) ^ q.num : ℚ) : ℂ) := by push_cast; rfl
  rw [this]
  exact alg_ratc _

 
theorem transcendental_log_log_two (hS : SchanuelStatement) :
    Transcendental ℚ (Real.log (Real.log 2)) := by
  intro halg
  
  have hlog2 : ¬ IsAlgebraic (Algebra.adjoin ℚ (∅ : Set ℂ)) ((Real.log 2 : ℝ) : ℂ) := by
    intro h
    have hz : LinearIndependent ℚ ![((Real.log 2 : ℝ) : ℂ)] := by
      rw [linearIndependent_unique_iff]
      show ((Real.log 2 : ℝ) : ℂ) ≠ 0
      exact_mod_cast log2_pos.ne'
    have := le_encard hS 1 _ hz ∅ ?_
    · simp at this
    intro g hg
    simp only [Set.mem_union, Set.mem_range, Fin.exists_fin_one, Function.comp_apply,
      Matrix.cons_val_zero] at hg
    rcases hg with rfl | rfl
    · exact h
    · rw [← Complex.ofReal_exp, Real.exp_log (by norm_num)]
      have := alg_ratc (T := (∅ : Set ℂ)) 2
      push_cast at this ⊢; exact this
  have hz : LinearIndependent ℚ ![((Real.log 2 : ℝ) : ℂ), ((Real.log (Real.log 2) : ℝ) : ℂ)] := by
    rw [LinearIndependent.pair_iff]
    intro s t h
    simp only [Rat.smul_def] at h
    have hre := congrArg Complex.re h
    simp only [Complex.add_re, Complex.mul_re, Complex.ratCast_re, Complex.ratCast_im,
      Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero, Complex.zero_re] at hre
    by_cases ht : t = 0
    · subst ht; simp at hre
      refine ⟨?_, rfl⟩
      rcases hre with h | h
      · exact h
      · norm_num at h
    · exfalso
      apply hlog2
      have ht' : (t : ℝ) ≠ 0 := by exact_mod_cast ht
      have hq : Real.log (Real.log 2) = Real.log 2 * ((-s / t : ℚ) : ℝ) := by
        push_cast; field_simp; linarith
      have : Real.log 2 = (2 : ℝ) ^ (((-s / t : ℚ)) : ℝ) := by
        rw [Real.rpow_def_of_pos (by norm_num), ← hq, Real.exp_log log2_pos]
      rw [this]
      exact two_rpow_rat_alg _
  have := le_encard hS 2 _ hz {((Real.log 2 : ℝ) : ℂ)} ?_
  · have := this.trans (enc1 _); norm_num at this
  intro g hg
  simp only [Set.mem_union, Set.mem_range, Fin.exists_fin_two, Function.comp_apply,
    Matrix.cons_val_zero, Matrix.cons_val_one] at hg
  rcases hg with (rfl | rfl) | (rfl | rfl)
  · exact alg_mem rfl
  · exact alg_rat (alg_ofReal halg)
  · rw [← Complex.ofReal_exp, Real.exp_log (by norm_num)]
    have := alg_ratc (T := ({((Real.log 2 : ℝ) : ℂ)} : Set ℂ)) 2
    push_cast at this ⊢; exact this
  · rw [← Complex.ofReal_exp, Real.exp_log log2_pos]; exact alg_mem rfl

end MarkSchanuel
