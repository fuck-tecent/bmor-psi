import Conjectures.Cuts.Refutefa24c3bbd3ba3543bb064125.LowerAmplified

/-
Copyright (c) 2026 Ezzeri Esa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ezzeri Esa

来源：https://github.com/savarin/NLA-SP-09-orbit-distance-block-repetition
固定版本：e05a1b8cf34c46e1d86622c4f2db563b08a1aa69。
此包保留原数学证明和证书，将源码适配至平台的4.36.0工具链。
-/

namespace AimeOrbitProof.LowerSchur
open Matrix
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem gram_le (A : (Matrix ι ι ℂ)) (ell : ℝ) (h : ‖A‖ ^ 2 ≤ ell) : Aᴴ * A ≤ (ell : ℂ) • 1 := by
  have hg := CStarAlgebra.star_mul_le_algebraMap_norm_sq A
  simp only [Matrix.star_eq_conjTranspose, Algebra.algebraMap_eq_smul_one] at hg
  have hs (r : ℝ) : (r : ℂ) • (1 : (Matrix ι ι ℂ)) = r • (1 : (Matrix ι ι ℂ)) := by
    ext i j
    simp only [Matrix.smul_apply, Complex.real_smul, smul_eq_mul]
  rw [hs ell]
  exact hg.trans (by
    have hh : (‖A‖ ^ 2 : ℝ) • (1 : (Matrix ι ι ℂ)) ≤ ell • (1 : (Matrix ι ι ℂ)) :=
      smul_le_smul_of_nonneg_right h Matrix.PosSemidef.one.nonneg
    exact hh)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem test_gram_le (A Y : (Matrix ι ι ℂ)) (ell : ℝ) (h : ‖A‖ ^ 2 ≤ ell) :
    Yᴴ * (Aᴴ * A) * Y ≤ (ell : ℂ) • (Yᴴ * Y) := by
  have hh := star_left_conjugate_le_conjugate (gram_le A ell h) Y
  simpa only [Matrix.star_eq_conjTranspose, Matrix.mul_smul, Matrix.smul_mul,
    Matrix.mul_one] using hh
end AimeOrbitProof.LowerSchur
