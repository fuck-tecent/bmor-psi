import Mathlib
import Conjectures.EmberEdisonNumberTheory.OeisSchanuelAlgebraicSpan.Core

/-
SPDX-License-Identifier: MIT
Formalization by Mark Vladimir Prizmic.
https://github.com/markprizmic1-source/oeis-conjecture-proofs/blob/29a7eb0ae0cd519dcfa63a843d899efddb5f7c78/lean/schanuel_consequences/Mark/Cor1.lean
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

variable {T : Set ℂ}

theorem alg_rat {x : ℂ} (h : IsAlgebraic ℚ x) : IsAlgebraic (Algebra.adjoin ℚ T) x :=
  h.extendScalars (algebraMap ℚ (Algebra.adjoin ℚ T)).injective

theorem alg_mem {x : ℂ} (h : x ∈ T) : IsAlgebraic (Algebra.adjoin ℚ T) x :=
  isAlgebraic_algebraMap (⟨x, Algebra.subset_adjoin h⟩ : Algebra.adjoin ℚ T)

theorem alg_iff {x : ℂ} : IsAlgebraic (Algebra.adjoin ℚ T) x ↔
    IsIntegral (IntermediateField.adjoin ℚ T) x := by
  rw [← IntermediateField.isAlgebraic_adjoin_iff, isAlgebraic_iff_isIntegral]

theorem alg_mul {x y : ℂ} (hx : IsAlgebraic (Algebra.adjoin ℚ T) x)
    (hy : IsAlgebraic (Algebra.adjoin ℚ T) y) : IsAlgebraic (Algebra.adjoin ℚ T) (x * y) :=
  alg_iff.mpr ((alg_iff.mp hx).mul (alg_iff.mp hy))

theorem alg_add {x y : ℂ} (hx : IsAlgebraic (Algebra.adjoin ℚ T) x)
    (hy : IsAlgebraic (Algebra.adjoin ℚ T) y) : IsAlgebraic (Algebra.adjoin ℚ T) (x + y) :=
  alg_iff.mpr ((alg_iff.mp hx).add (alg_iff.mp hy))

theorem alg_neg {x : ℂ} (hx : IsAlgebraic (Algebra.adjoin ℚ T) x) :
    IsAlgebraic (Algebra.adjoin ℚ T) (-x) :=
  alg_iff.mpr (alg_iff.mp hx).neg

theorem alg_inv {x : ℂ} (hx : IsAlgebraic (Algebra.adjoin ℚ T) x) :
    IsAlgebraic (Algebra.adjoin ℚ T) x⁻¹ := by
  rw [alg_iff, ← isAlgebraic_iff_isIntegral] at *
  exact hx.inv

theorem alg_of_pow {x : ℂ} {n : ℕ} (hn : 0 < n) (hx : IsAlgebraic (Algebra.adjoin ℚ T) (x ^ n)) :
    IsAlgebraic (Algebra.adjoin ℚ T) x := by
  rw [alg_iff, ← isAlgebraic_iff_isIntegral] at *
  exact (IsAlgebraic.of_pow hn hx)

theorem alg_ofReal {r : ℝ} (h : IsAlgebraic ℚ r) : IsAlgebraic ℚ (r : ℂ) :=
  h.algHom (Complex.ofRealAm.restrictScalars ℚ)

theorem alg_I : IsAlgebraic ℚ Complex.I := by
  refine ⟨Polynomial.X ^ 2 + 1, ?_, ?_⟩
  · intro h
    have := congrArg (Polynomial.eval 0) h
    simp at this
  · simp

theorem log_pi_pos : 0 < Real.log π := Real.log_pos (by linarith [Real.pi_gt_three])

theorem linInd_piI_log_pi : LinearIndependent ℚ ![(π : ℂ) * I, ((Real.log π : ℝ) : ℂ)] := by
  rw [LinearIndependent.pair_iff]
  intro s t h
  simp only [Rat.smul_def] at h
  have him := congrArg Complex.im h
  have hre := congrArg Complex.re h
  simp at him hre
  refine ⟨him, ?_⟩
  rcases hre with h | h | h
  · exact h
  · linarith [Real.pi_gt_three]
  · linarith [Real.pi_gt_three]

 
theorem transcendental_log_pi (hS : SchanuelStatement) : Transcendental ℚ (Real.log π) := by
  intro halg
  have := le_encard hS 2 _ linInd_piI_log_pi {(π : ℂ)} ?_
  · simp at this
  intro g hg
  simp only [Set.mem_union, Set.mem_range, Fin.exists_fin_two, Function.comp_apply,
    Matrix.cons_val_zero, Matrix.cons_val_one] at hg
  rcases hg with (rfl | rfl) | (rfl | rfl)
  · exact alg_mul (alg_mem rfl) (alg_rat alg_I)
  · exact alg_rat (alg_ofReal halg)
  · rw [Complex.exp_pi_mul_I]
    exact alg_neg (alg_rat isAlgebraic_one)
  · rw [← Complex.ofReal_exp, Real.exp_log Real.pi_pos]
    exact alg_mem rfl

end MarkSchanuel
