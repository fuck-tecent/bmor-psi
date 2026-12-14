import Mathlib
import Conjectures.Goldbach.OaiDec12B11HoffmanAlgebraicindependentPiOddzeta

/-
SPDX-License-Identifier: MIT
Formalization by Mark Vladimir Prizmic.
https://github.com/markprizmic1-source/oeis-conjecture-proofs/blob/29a7eb0ae0cd519dcfa63a843d899efddb5f7c78/lean/schanuel_consequences/Mark/A114362.lean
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

open scoped Real

namespace MarkA114362

theorem zeta_nat_real (n : ℕ) (hn : 1 < n) :
    riemannZeta (n : ℂ) = ((∑' k : ℕ, 1 / (k : ℝ) ^ n : ℝ) : ℂ) := by
  rw [zeta_nat_eq_tsum_of_gt_one hn, Complex.ofReal_tsum]
  push_cast; rfl

theorem key (n : ℕ) (hn : 1 < n)
    (hind : AlgebraicIndependent ℚ ![(π : ℂ), riemannZeta (n : ℂ)]) :
    Irrational ((riemannZeta (2 * n : ℂ) / (riemannZeta (n : ℂ)) ^ 2).re) := by
  set r : ℝ := ∑' k : ℕ, 1 / (k : ℝ) ^ n with hr_def
  have hzr : riemannZeta (n : ℂ) = (r : ℂ) := zeta_nat_real n hn
  set c : ℚ := (-1) ^ (n + 1) * 2 ^ (2 * n - 1) * bernoulli (2 * n) / ((2 * n).factorial : ℚ)
  have hz2 : riemannZeta (2 * n : ℂ) = (c : ℂ) * (π : ℂ) ^ (2 * n) := by
    rw [riemannZeta_two_mul_nat (by omega)]
    simp only [c]; push_cast; ring
  have hz2ne : riemannZeta (2 * n : ℂ) ≠ 0 :=
    riemannZeta_ne_zero_of_one_lt_re (by simp; exact_mod_cast (by omega : 1 < 2 * n))
  have hc : c ≠ 0 := by
    intro h; apply hz2ne; rw [hz2, h]; simp
  have hzne : riemannZeta (n : ℂ) ≠ 0 :=
    riemannZeta_ne_zero_of_one_lt_re (by simp; exact_mod_cast hn)
  have hr : r ≠ 0 := by intro h; apply hzne; rw [hzr, h]; simp
  have hratio : riemannZeta (2 * n : ℂ) / (riemannZeta (n : ℂ)) ^ 2 =
      ((c * π ^ (2 * n) / r ^ 2 : ℝ) : ℂ) := by
    rw [hz2, hzr]; push_cast; ring
  rw [hratio, Complex.ofReal_re]
  rintro ⟨q, hq⟩
  
  let p : MvPolynomial (Fin 2) ℚ :=
    MvPolynomial.C c * MvPolynomial.X 0 ^ (2 * n) - MvPolynomial.C q * MvPolynomial.X 1 ^ 2
  have hp : MvPolynomial.aeval ![(π : ℂ), riemannZeta (n : ℂ)] p = 0 := by
    simp only [p, map_sub, map_mul, map_pow, MvPolynomial.aeval_C, MvPolynomial.aeval_X,
      Matrix.cons_val_zero, Matrix.cons_val_one]
    rw [hzr]
    have hq' : (q : ℝ) * r ^ 2 = c * π ^ (2 * n) := by
      rw [hq]; field_simp
    have := congrArg (fun x : ℝ => (x : ℂ)) hq'
    push_cast at this
    simp only [eq_ratCast]
    linear_combination -this
  have hp0 := (algebraicIndependent_iff.mp hind) p hp
  have := congrArg (MvPolynomial.eval ![(1 : ℚ), 0]) hp0
  simp [p] at this
  exact hc this

end MarkA114362
