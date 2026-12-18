import Conjectures.Cuts.Refutefa24c3bbd3ba3543bb064125.LowerRate

/-
Copyright (c) 2026 Ezzeri Esa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ezzeri Esa

来源：https://github.com/savarin/NLA-SP-09-orbit-distance-block-repetition
固定版本：e05a1b8cf34c46e1d86622c4f2db563b08a1aa69。
此包保留原数学证明和证书，将源码适配至平台的4.36.0工具链。
-/

namespace AimeOrbitProof.LowerSecondVariation
open Matrix UpperGeometry
open scoped Matrix.Norms.L2Operator
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
noncomputable def flatJ := (1 / 2 : ℂ) •
  (inputX 3 * inputM 3 - inputM 3 * inputX 3)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
noncomputable def flatXHint : Matrix (Fin 3) (Fin 3) ℂ :=
  !![0,
      (((-3 / 40 : ℂ) * q5) * q2),
      ((1 / 20 : ℂ) * q5);
      (((3 / 40 : ℂ) * q2) * q5),
      0,
      ((1 / 8 : ℂ) * q2);
      ((-1 / 20 : ℂ) * q5),
      ((-1 / 8 : ℂ) * q2),
      0]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
noncomputable def flatJHint : Matrix (Fin 3) (Fin 3) ℂ :=
  !![((-7 / 1040 : ℂ) + (-11 / 2080 : ℂ) * iSqrt3),
      ((((-7 / 832 : ℂ) + (31 / 4160 : ℂ) * iSqrt3) * q5) * q2),
      (((-9 / 2080 : ℂ) + (-1 / 260 : ℂ) * iSqrt3) * q5);
      ((((-7 / 832 : ℂ) + (31 / 4160 : ℂ) * iSqrt3) * q2) * q5),
      ((-7 / 1040 : ℂ) + (7 / 520 : ℂ) * iSqrt3),
      (((-129 / 4160 : ℂ) + (37 / 4160 : ℂ) * iSqrt3) * q2);
      (((-9 / 2080 : ℂ) + (-1 / 260 : ℂ) * iSqrt3) * q5),
      (((-129 / 4160 : ℂ) + (37 / 4160 : ℂ) * iSqrt3) * q2),
      ((7 / 520 : ℂ) + (-17 / 2080 : ℂ) * iSqrt3)]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
noncomputable def flatH2Hint : Matrix (Fin 3) (Fin 3) ℂ :=
  !![(-23 / 1040 : ℂ),
      ((((-7 / 1040 : ℂ) + (1 / 520 : ℂ) * iSqrt3) * q5) * q2),
      (((-3 / 260 : ℂ) + (-1 / 208 : ℂ) * iSqrt3) * q5);
      ((((-7 / 1040 : ℂ) + (-1 / 520 : ℂ) * iSqrt3) * q2) * q5),
      (7 / 260 : ℂ),
      (((-9 / 520 : ℂ) + (11 / 1040 : ℂ) * iSqrt3) * q2);
      (((-3 / 260 : ℂ) + (1 / 208 : ℂ) * iSqrt3) * q5),
      (((-9 / 520 : ℂ) + (-11 / 1040 : ℂ) * iSqrt3) * q2),
      (-1 / 1040 : ℂ)]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
noncomputable def flatSHint : Matrix (Fin 3) (Fin 3) ℂ :=
  !![(-259 / 110032 : ℂ),
      ((((-4189 / 550160 : ℂ) + (35 / 13754 : ℂ) * iSqrt3) * q5) * q2),
      (((-291 / 34385 : ℂ) + (-445 / 110032 : ℂ) * iSqrt3) * q5);
      ((((-4189 / 550160 : ℂ) + (-35 / 13754 : ℂ) * iSqrt3) * q2) * q5),
      (1919 / 68770 : ℂ),
      (((-4851 / 275080 : ℂ) + (5459 / 550160 : ℂ) * iSqrt3) * q2);
      (((-291 / 34385 : ℂ) + (445 / 110032 : ℂ) * iSqrt3) * q5),
      (((-4851 / 275080 : ℂ) + (-5459 / 550160 : ℂ) * iSqrt3) * q2),
      (1031 / 550160 : ℂ)]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
noncomputable def flatQHint : Matrix (Fin 3) (Fin 3) ℂ :=
  !![(-677 / 55016 : ℂ),
      ((((-9059 / 1100320 : ℂ) + (-73 / 220064 : ℂ) * iSqrt3) * q5) * q2),
      (((-2157 / 550160 : ℂ) + (73 / 110032 : ℂ) * iSqrt3) * q5);
      ((((-9059 / 1100320 : ℂ) + (73 / 220064 : ℂ) * iSqrt3) * q2) * q5),
      (3683 / 275080 : ℂ),
      (((-5409 / 1100320 : ℂ) + (-365 / 220064 : ℂ) * iSqrt3) * q2);
      (((-2157 / 550160 : ℂ) + (-73 / 110032 : ℂ) * iSqrt3) * q5),
      (((-5409 / 1100320 : ℂ) + (365 / 220064 : ℂ) * iSqrt3) * q2),
      (-112 / 34385 : ℂ)]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem flatX_eq : inputX 3 = flatXHint := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [flatXHint, inputX, rot, roots, q2, q5,
      AimeOrbitProof.RigidityCertificate.MatrixUnits.unit, Matrix.single,
      Matrix.smul_apply, Matrix.sub_apply, Matrix.add_apply, Matrix.of_apply,
      Pi.smul_apply, Pi.sub_apply, Pi.add_apply] <;> ring

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem flatJ_eq : flatJ = flatJHint := by
  rw [flatJ, inputM_eq, flatX_eq]
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [flatJHint, inputMHint, flatXHint, q2, q5, iSqrt3,
      AimeOrbitProof.RigidityCertificate.MatrixUnits.unit, Matrix.single, Matrix.mul_apply,
      Fin.sum_univ_three, Matrix.vecMul, dotProduct, Matrix.of_apply] <;> (
        have h2 := ofReal_sqrt_sq 2 (by norm_num)
        have h3 := ofReal_sqrt_sq 3 (by norm_num)
        have h5 := ofReal_sqrt_sq 5 (by norm_num)
        push_cast at h2 h3 h5
        have h2_3 := root_pow_reduce _ _ h2 3
        have h2_4 := root_pow_reduce _ _ h2 4
        have h2_5 := root_pow_reduce _ _ h2 5
        have h2_6 := root_pow_reduce _ _ h2 6
        have h2_7 := root_pow_reduce _ _ h2 7
        have h2_8 := root_pow_reduce _ _ h2 8
        norm_num at h2_3 h2_4 h2_5 h2_6 h2_7 h2_8
        have h3_3 := root_pow_reduce _ _ h3 3
        have h3_4 := root_pow_reduce _ _ h3 4
        have h3_5 := root_pow_reduce _ _ h3 5
        have h3_6 := root_pow_reduce _ _ h3 6
        have h3_7 := root_pow_reduce _ _ h3 7
        have h3_8 := root_pow_reduce _ _ h3 8
        norm_num at h3_3 h3_4 h3_5 h3_6 h3_7 h3_8
        have h5_3 := root_pow_reduce _ _ h5 3
        have h5_4 := root_pow_reduce _ _ h5 4
        have h5_5 := root_pow_reduce _ _ h5 5
        have h5_6 := root_pow_reduce _ _ h5 6
        have h5_7 := root_pow_reduce _ _ h5 7
        have h5_8 := root_pow_reduce _ _ h5 8
        norm_num at h5_3 h5_4 h5_5 h5_6 h5_7 h5_8
        have hI_3 := root_pow_reduce _ _ Complex.I_sq 3
        have hI_4 := root_pow_reduce _ _ Complex.I_sq 4
        have hI_5 := root_pow_reduce _ _ Complex.I_sq 5
        have hI_6 := root_pow_reduce _ _ Complex.I_sq 6
        have hI_7 := root_pow_reduce _ _ Complex.I_sq 7
        have hI_8 := root_pow_reduce _ _ Complex.I_sq 8
        norm_num at hI_3 hI_4 hI_5 hI_6 hI_7 hI_8
        ring_nf <;>
          (try simp only [h2, h3, h5,
            h2_3, h2_4, h2_5, h2_6, h2_7, h2_8,
            h3_3, h3_4, h3_5, h3_6, h3_7, h3_8,
            h5_3, h5_4, h5_5, h5_6, h5_7, h5_8,
            hI_3, hI_4, hI_5, hI_6, hI_7, hI_8,
            Complex.I_sq, map_ofNat]) <;> norm_num <;> ring_nf
      )
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
noncomputable def flatH2 : Matrix (Fin 3) (Fin 3) ℂ :=
  (inputM 3)ᴴ * inputM 3 + h flatJ

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem flatH2_eq : flatH2 = flatH2Hint := by
  simp only [flatH2, h, D, refD_eq, flatJ_eq, inputM_eq]
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [flatH2Hint, flatJHint, inputMHint, q2, q5, iSqrt3,
      Matrix.mul_apply, Fin.sum_univ_three, conjTranspose_apply,
      Matrix.vecMul, dotProduct, Matrix.of_apply] <;> (
        have h2 := ofReal_sqrt_sq 2 (by norm_num)
        have h3 := ofReal_sqrt_sq 3 (by norm_num)
        have h5 := ofReal_sqrt_sq 5 (by norm_num)
        push_cast at h2 h3 h5
        have h2_3 := root_pow_reduce _ _ h2 3
        have h2_4 := root_pow_reduce _ _ h2 4
        have h2_5 := root_pow_reduce _ _ h2 5
        have h2_6 := root_pow_reduce _ _ h2 6
        have h2_7 := root_pow_reduce _ _ h2 7
        have h2_8 := root_pow_reduce _ _ h2 8
        norm_num at h2_3 h2_4 h2_5 h2_6 h2_7 h2_8
        have h3_3 := root_pow_reduce _ _ h3 3
        have h3_4 := root_pow_reduce _ _ h3 4
        have h3_5 := root_pow_reduce _ _ h3 5
        have h3_6 := root_pow_reduce _ _ h3 6
        have h3_7 := root_pow_reduce _ _ h3 7
        have h3_8 := root_pow_reduce _ _ h3 8
        norm_num at h3_3 h3_4 h3_5 h3_6 h3_7 h3_8
        have h5_3 := root_pow_reduce _ _ h5 3
        have h5_4 := root_pow_reduce _ _ h5 4
        have h5_5 := root_pow_reduce _ _ h5 5
        have h5_6 := root_pow_reduce _ _ h5 6
        have h5_7 := root_pow_reduce _ _ h5 7
        have h5_8 := root_pow_reduce _ _ h5 8
        norm_num at h5_3 h5_4 h5_5 h5_6 h5_7 h5_8
        have hI_3 := root_pow_reduce _ _ Complex.I_sq 3
        have hI_4 := root_pow_reduce _ _ Complex.I_sq 4
        have hI_5 := root_pow_reduce _ _ Complex.I_sq 5
        have hI_6 := root_pow_reduce _ _ Complex.I_sq 6
        have hI_7 := root_pow_reduce _ _ Complex.I_sq 7
        have hI_8 := root_pow_reduce _ _ Complex.I_sq 8
        norm_num at hI_3 hI_4 hI_5 hI_6 hI_7 hI_8
        ring_nf <;>
          (try simp only [h2, h3, h5,
            h2_3, h2_4, h2_5, h2_6, h2_7, h2_8,
            h3_3, h3_4, h3_5, h3_6, h3_7, h3_8,
            h5_3, h5_4, h5_5, h5_6, h5_7, h5_8,
            hI_3, hI_4, hI_5, hI_6, hI_7, hI_8,
            Complex.I_sq, map_ofNat]) <;> norm_num <;> ring_nf
      )

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
noncomputable def flatS : Matrix (Fin 3) (Fin 3) ℂ :=
  flatH2 + (13 / 23 : ℂ) • (h (inputM 3) * F * h (inputM 3))

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem flatS_eq : flatS = flatSHint := by
  simp only [flatS, flatH2_eq, inputH_eq, F, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one]
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [flatSHint, flatH2Hint, inputHHint, E, q2, q5, iSqrt3,
      Matrix.mul_apply, Fin.sum_univ_three, Matrix.vecMul, dotProduct,
      Matrix.of_apply, Matrix.smul_apply, Matrix.add_apply, Matrix.sub_apply,
      Pi.smul_apply, Pi.add_apply, Pi.sub_apply] <;> (
        have h2 := ofReal_sqrt_sq 2 (by norm_num)
        have h3 := ofReal_sqrt_sq 3 (by norm_num)
        have h5 := ofReal_sqrt_sq 5 (by norm_num)
        push_cast at h2 h3 h5
        have h2_3 := root_pow_reduce _ _ h2 3
        have h2_4 := root_pow_reduce _ _ h2 4
        have h2_5 := root_pow_reduce _ _ h2 5
        have h2_6 := root_pow_reduce _ _ h2 6
        have h2_7 := root_pow_reduce _ _ h2 7
        have h2_8 := root_pow_reduce _ _ h2 8
        norm_num at h2_3 h2_4 h2_5 h2_6 h2_7 h2_8
        have h3_3 := root_pow_reduce _ _ h3 3
        have h3_4 := root_pow_reduce _ _ h3 4
        have h3_5 := root_pow_reduce _ _ h3 5
        have h3_6 := root_pow_reduce _ _ h3 6
        have h3_7 := root_pow_reduce _ _ h3 7
        have h3_8 := root_pow_reduce _ _ h3 8
        norm_num at h3_3 h3_4 h3_5 h3_6 h3_7 h3_8
        have h5_3 := root_pow_reduce _ _ h5 3
        have h5_4 := root_pow_reduce _ _ h5 4
        have h5_5 := root_pow_reduce _ _ h5 5
        have h5_6 := root_pow_reduce _ _ h5 6
        have h5_7 := root_pow_reduce _ _ h5 7
        have h5_8 := root_pow_reduce _ _ h5 8
        norm_num at h5_3 h5_4 h5_5 h5_6 h5_7 h5_8
        have hI_3 := root_pow_reduce _ _ Complex.I_sq 3
        have hI_4 := root_pow_reduce _ _ Complex.I_sq 4
        have hI_5 := root_pow_reduce _ _ Complex.I_sq 5
        have hI_6 := root_pow_reduce _ _ Complex.I_sq 6
        have hI_7 := root_pow_reduce _ _ Complex.I_sq 7
        have hI_8 := root_pow_reduce _ _ Complex.I_sq 8
        norm_num at hI_3 hI_4 hI_5 hI_6 hI_7 hI_8
        ring_nf <;>
          (try simp only [h2, h3, h5,
            h2_3, h2_4, h2_5, h2_6, h2_7, h2_8,
            h3_3, h3_4, h3_5, h3_6, h3_7, h3_8,
            h5_3, h5_4, h5_5, h5_6, h5_7, h5_8,
            hI_3, hI_4, hI_5, hI_6, hI_7, hI_8,
            Complex.I_sq, map_ofNat]) <;> norm_num <;> ring_nf
      )

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
noncomputable def flatQ : Matrix (Fin 3) (Fin 3) ℂ := E * flatS * E

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem flatQ_eq : flatQ = flatQHint := by
  rw [flatQ, flatS_eq]
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [flatQHint, flatSHint, E, q2, q5, iSqrt3,
      Matrix.mul_apply, Fin.sum_univ_three, Matrix.vecMul, dotProduct,
      Matrix.of_apply] <;> (
        have h2 := ofReal_sqrt_sq 2 (by norm_num)
        have h3 := ofReal_sqrt_sq 3 (by norm_num)
        have h5 := ofReal_sqrt_sq 5 (by norm_num)
        push_cast at h2 h3 h5
        have h2_3 := root_pow_reduce _ _ h2 3
        have h2_4 := root_pow_reduce _ _ h2 4
        have h2_5 := root_pow_reduce _ _ h2 5
        have h2_6 := root_pow_reduce _ _ h2 6
        have h2_7 := root_pow_reduce _ _ h2 7
        have h2_8 := root_pow_reduce _ _ h2 8
        norm_num at h2_3 h2_4 h2_5 h2_6 h2_7 h2_8
        have h3_3 := root_pow_reduce _ _ h3 3
        have h3_4 := root_pow_reduce _ _ h3 4
        have h3_5 := root_pow_reduce _ _ h3 5
        have h3_6 := root_pow_reduce _ _ h3 6
        have h3_7 := root_pow_reduce _ _ h3 7
        have h3_8 := root_pow_reduce _ _ h3 8
        norm_num at h3_3 h3_4 h3_5 h3_6 h3_7 h3_8
        have h5_3 := root_pow_reduce _ _ h5 3
        have h5_4 := root_pow_reduce _ _ h5 4
        have h5_5 := root_pow_reduce _ _ h5 5
        have h5_6 := root_pow_reduce _ _ h5 6
        have h5_7 := root_pow_reduce _ _ h5 7
        have h5_8 := root_pow_reduce _ _ h5 8
        norm_num at h5_3 h5_4 h5_5 h5_6 h5_7 h5_8
        have hI_3 := root_pow_reduce _ _ Complex.I_sq 3
        have hI_4 := root_pow_reduce _ _ Complex.I_sq 4
        have hI_5 := root_pow_reduce _ _ Complex.I_sq 5
        have hI_6 := root_pow_reduce _ _ Complex.I_sq 6
        have hI_7 := root_pow_reduce _ _ Complex.I_sq 7
        have hI_8 := root_pow_reduce _ _ Complex.I_sq 8
        norm_num at hI_3 hI_4 hI_5 hI_6 hI_7 hI_8
        ring_nf <;>
          (try simp only [h2, h3, h5,
            h2_3, h2_4, h2_5, h2_6, h2_7, h2_8,
            h3_3, h3_4, h3_5, h3_6, h3_7, h3_8,
            h5_3, h5_4, h5_5, h5_6, h5_7, h5_8,
            hI_3, hI_4, hI_5, hI_6, hI_7, hI_8,
            Complex.I_sq, map_ofNat]) <;> norm_num <;> ring_nf
      )

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem flat_trace : trace (rho * flatQ) = (1 / 52 : ℂ) := by
  rw [flatQ_eq]
  simp only [rho, vProjection, Matrix.sub_mul, Matrix.smul_mul,
    Matrix.one_mul, trace_sub, trace_smul]
  norm_num [flatQHint, E, rho, vProjection, refR_eq, Matrix.trace, Matrix.diag,
    Matrix.mul_apply, Fin.sum_univ_three, q2, q5, iSqrt3, Matrix.vecMul,
    dotProduct, Matrix.of_apply]
  (
    have h2 := ofReal_sqrt_sq 2 (by norm_num)
    have h3 := ofReal_sqrt_sq 3 (by norm_num)
    have h5 := ofReal_sqrt_sq 5 (by norm_num)
    push_cast at h2 h3 h5
    have h2_3 := root_pow_reduce _ _ h2 3
    have h2_4 := root_pow_reduce _ _ h2 4
    have h2_5 := root_pow_reduce _ _ h2 5
    have h2_6 := root_pow_reduce _ _ h2 6
    have h2_7 := root_pow_reduce _ _ h2 7
    have h2_8 := root_pow_reduce _ _ h2 8
    norm_num at h2_3 h2_4 h2_5 h2_6 h2_7 h2_8
    have h3_3 := root_pow_reduce _ _ h3 3
    have h3_4 := root_pow_reduce _ _ h3 4
    have h3_5 := root_pow_reduce _ _ h3 5
    have h3_6 := root_pow_reduce _ _ h3 6
    have h3_7 := root_pow_reduce _ _ h3 7
    have h3_8 := root_pow_reduce _ _ h3 8
    norm_num at h3_3 h3_4 h3_5 h3_6 h3_7 h3_8
    have h5_3 := root_pow_reduce _ _ h5 3
    have h5_4 := root_pow_reduce _ _ h5 4
    have h5_5 := root_pow_reduce _ _ h5 5
    have h5_6 := root_pow_reduce _ _ h5 6
    have h5_7 := root_pow_reduce _ _ h5 7
    have h5_8 := root_pow_reduce _ _ h5 8
    norm_num at h5_3 h5_4 h5_5 h5_6 h5_7 h5_8
    have hI_3 := root_pow_reduce _ _ Complex.I_sq 3
    have hI_4 := root_pow_reduce _ _ Complex.I_sq 4
    have hI_5 := root_pow_reduce _ _ Complex.I_sq 5
    have hI_6 := root_pow_reduce _ _ Complex.I_sq 6
    have hI_7 := root_pow_reduce _ _ Complex.I_sq 7
    have hI_8 := root_pow_reduce _ _ Complex.I_sq 8
    norm_num at hI_3 hI_4 hI_5 hI_6 hI_7 hI_8
    ring_nf <;>
      (try simp only [h2, h3, h5,
        h2_3, h2_4, h2_5, h2_6, h2_7, h2_8,
        h3_3, h3_4, h3_5, h3_6, h3_7, h3_8,
        h5_3, h5_4, h5_5, h5_6, h5_7, h5_8,
        hI_3, hI_4, hI_5, hI_6, hI_7, hI_8,
        Complex.I_sq, map_ofNat]) <;> norm_num <;> ring_nf
  )
end AimeOrbitProof.LowerSecondVariation
