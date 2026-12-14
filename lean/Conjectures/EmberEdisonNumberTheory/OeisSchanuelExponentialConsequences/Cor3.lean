import Mathlib
import Conjectures.EmberEdisonNumberTheory.OeisSchanuelExponentialConsequences.Cor2

/-
SPDX-License-Identifier: MIT
Formalization by Mark Vladimir Prizmic.
https://github.com/markprizmic1-source/oeis-conjecture-proofs/blob/29a7eb0ae0cd519dcfa63a843d899efddb5f7c78/lean/schanuel_consequences/Mark/Cor3.lean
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

theorem irr_aux {x : ℝ} (hx : Irrational x) {a b : ℚ} (h : (a : ℝ) + b * x = 0) :
    a = 0 ∧ b = 0 := by
  by_cases hb : b = 0
  · subst hb; simp at h; exact ⟨by exact_mod_cast h, rfl⟩
  · exfalso
    apply hx
    refine ⟨-a / b, ?_⟩
    have hb' : (b : ℝ) ≠ 0 := by exact_mod_cast hb
    push_cast
    field_simp
    linarith

theorem alg_sqrt2 {T : Set ℂ} : IsAlgebraic (Algebra.adjoin ℚ T) ((√2 : ℝ) : ℂ) := by
  apply alg_of_pow (n := 2) (by norm_num)
  rw [← Complex.ofReal_pow, Real.sq_sqrt (by norm_num)]
  exact alg_rat (by simpa using (isAlgebraic_algebraMap (2 : ℚ) : IsAlgebraic ℚ ((2 : ℚ) : ℂ)))

 
theorem transcendental_pi_pow_sqrt_two (hS : SchanuelStatement) :
    Transcendental ℚ (π ^ √2) := by
  intro halg
  have hz : LinearIndependent ℚ
      ![(π : ℂ) * I, ((Real.log π : ℝ) : ℂ), ((√2 * Real.log π : ℝ) : ℂ)] := by
    apply linInd_of
    intro g h
    rw [Fin.sum_univ_three] at h
    have him := congrArg Complex.im h
    have hre := congrArg Complex.re h
    simp [-Complex.ofReal_mul] at him hre
    have h2 : ((g 1 : ℝ) + g 2 * √2) * Real.log π = 0 := by rw [← hre]; ring
    rcases mul_eq_zero.mp h2 with h3 | h3
    · obtain ⟨h1, h2⟩ := irr_aux irrational_sqrt_two h3
      intro i; fin_cases i <;> simp [him, h1, h2]
    · exact absurd h3 log_pi_pos.ne'
  have := le_encard hS 3 _ hz {(π : ℂ), ((Real.log π : ℝ) : ℂ)} ?_
  · have := this.trans (enc2 _ _); norm_num at this
  intro g hg
  simp only [Set.mem_union, Set.mem_range, Fin.exists_fin_succ, IsEmpty.exists_iff, or_false,
    Function.comp_apply, Matrix.cons_val_zero, Matrix.cons_val_succ] at hg
  rcases hg with (rfl | rfl | rfl) | (rfl | rfl | rfl)
  · exact alg_mul (alg_mem (by simp)) (alg_rat alg_I)
  · exact alg_mem (by simp)
  · push_cast; exact alg_mul alg_sqrt2 (alg_mem (by simp))
  · rw [Complex.exp_pi_mul_I]; exact alg_neg (alg_rat isAlgebraic_one)
  · rw [exp_log_pi]; exact alg_mem (by simp)
  · rw [← cpow_pi]; exact alg_rat (alg_ofReal halg)

 
theorem transcendental_sin_e (hS : SchanuelStatement) :
    Transcendental ℚ (Real.sin (Real.exp 1)) := by
  intro halg
  have hz : LinearIndependent ℚ ![(1 : ℂ), ((Real.exp 1 : ℝ) : ℂ) * I] := by
    rw [LinearIndependent.pair_iff]
    intro s t h
    simp only [Rat.smul_def] at h
    have him := congrArg Complex.im h
    have hre := congrArg Complex.re h
    simp [-Complex.ofReal_exp] at him hre
    have ht : t = 0 := him
    exact ⟨by simpa [ht] using hre, ht⟩
  have := le_encard hS 2 _ hz {((Real.exp 1 : ℝ) : ℂ)} ?_
  · have := this.trans (enc1 _); norm_num at this
  have hs : IsAlgebraic (Algebra.adjoin ℚ {((Real.exp 1 : ℝ) : ℂ)})
      ((Real.sin (Real.exp 1) : ℝ) : ℂ) := alg_rat (alg_ofReal halg)
  have hc : IsAlgebraic (Algebra.adjoin ℚ {((Real.exp 1 : ℝ) : ℂ)})
      ((Real.cos (Real.exp 1) : ℝ) : ℂ) := by
    apply alg_of_pow (n := 2) (by norm_num)
    have : ((Real.cos (Real.exp 1) : ℝ) : ℂ) ^ 2 =
        1 + -(((Real.sin (Real.exp 1) : ℝ) : ℂ) * ((Real.sin (Real.exp 1) : ℝ) : ℂ)) := by
      rw [← Complex.ofReal_pow, Real.cos_sq']; push_cast; ring
    rw [this]
    exact alg_add (alg_rat isAlgebraic_one) (alg_neg (alg_mul hs hs))
  intro g hg
  simp only [Set.mem_union, Set.mem_range, Fin.exists_fin_two, Function.comp_apply,
    Matrix.cons_val_zero, Matrix.cons_val_one] at hg
  rcases hg with (rfl | rfl) | (rfl | rfl)
  · exact alg_rat isAlgebraic_one
  · exact alg_mul (alg_mem rfl) (alg_rat alg_I)
  · rw [← Complex.ofReal_one, ← Complex.ofReal_exp]; exact alg_mem rfl
  · rw [Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
    exact alg_add hc (alg_mul hs (alg_rat alg_I))

end MarkSchanuel
