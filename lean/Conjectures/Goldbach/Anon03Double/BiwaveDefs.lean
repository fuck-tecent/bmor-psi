import Conjectures.Goldbach.MoebiusShiftedPrimesLargeShift
import New.Main

/-!
SPDX-License-Identifier: Apache-2.0
Adapted from Goldbach-Proofs contributors, ChowlaLiouvilleUniformShifts.CuBiwaveDefs.
For the positive translate we reverse the two frequencies of the pool variable.
The kernel acting on the difference of products keeps its original sign.
-/

open Finset ArithmeticFunction
open scoped ArithmeticFunction.Moebius BigOperators Classical
noncomputable section
namespace ADouble.MA

def cTerm {k : ℕ} (_P : GoldbachQuasiRh.PrimePoolData k) (h Z : ℕ) (j : ℤ)
    (β : ℕ → ℂ) (a b m n r s : ℕ) : ℂ :=
    (GoldbachVaughan.jv j a : ℂ) * (GoldbachVaughan.jv j b : ℂ) *
    ((if m.Coprime h then (1 : ℂ) else 0) * ((moebius m : ℤ) : ℂ) * GoldbachQuasiRh.q25 Z m) *
    star ((if r.Coprime h then (1 : ℂ) else 0) * ((moebius r : ℤ) : ℂ) * GoldbachQuasiRh.q25 Z r) *
    β n * star (β s)

def ph (h : ℕ) (j : ℤ) (q j_arc : ℕ) (ω t u : ℝ) (a b m n r s : ℕ) : ℂ :=
    if (b * m * n) % h = (a * r * s) % h then
      GoldbachVaughan.eC (-(j_arc : ℝ) / (q : ℝ) * ((((b * m * n) / h) % q : ℕ) : ℝ)) *
      star (GoldbachVaughan.eC (-(j_arc : ℝ) / (q : ℝ) * ((((a * r * s) / h) % q : ℕ) : ℝ))) *
      GoldbachVaughan.eC ((-(j_arc : ℝ) / (q : ℝ) + -ω / (2 : ℝ) ^ j) * (b : ℝ)) *
      star (GoldbachVaughan.eC ((-(j_arc : ℝ) / (q : ℝ) + -ω / (2 : ℝ) ^ j) * (a : ℝ))) *
      ((b : ℂ) * (m : ℂ) * (n : ℂ)) ^ ((t : ℂ) * Complex.I) *
      star (((a : ℂ) * (r : ℂ) * (s : ℂ)) ^ (((t-u : ℝ) : ℂ) * Complex.I))
    else 0

theorem star_wave (k : ℕ) (t u : ℝ) :
    star ((k:ℂ)^(((t-u:ℝ):ℂ) * Complex.I)) =
      (k:ℂ)^(((u-t:ℝ):ℂ) * Complex.I) := by
  have hk : (k:ℂ).arg ≠ Real.pi := by rw [Complex.natCast_arg]; exact Real.pi_ne_zero.symm
  have hc := Complex.cpow_conj (k:ℂ) (((t-u:ℝ):ℂ) * Complex.I) hk
  rw [map_natCast] at hc
  rw [Complex.star_def, ← hc, map_mul, Complex.conj_ofReal, Complex.conj_I,
    mul_neg, ← neg_mul, ← Complex.ofReal_neg, neg_sub]

end ADouble.MA
end
