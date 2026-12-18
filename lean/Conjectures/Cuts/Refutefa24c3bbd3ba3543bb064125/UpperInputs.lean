import Conjectures.Cuts.Refutefa24c3bbd3ba3543bb064125.UpperNorm

/-
Copyright (c) 2026 Ezzeri Esa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ezzeri Esa

来源：https://github.com/savarin/NLA-SP-09-orbit-distance-block-repetition
固定版本：e05a1b8cf34c46e1d86622c4f2db563b08a1aa69。
此包保留原数学证明和证书，将源码适配至平台的4.36.0工具链。
-/

namespace AimeOrbitProof.UpperGeometry

open Matrix
open scoped Matrix.Norms.L2Operator

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
noncomputable def roots : Fin 3 → ℂ := ![q5, q2, 1]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
noncomputable def rot (i j : Fin 3) : Matrix (Fin 3) (Fin 3) ℂ :=
  (roots i * roots j / 8) •
    (RigidityCertificate.MatrixUnits.unit i j - RigidityCertificate.MatrixUnits.unit j i)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
noncomputable def inputX : Fin 4 → Matrix (Fin 3) (Fin 3) ℂ :=
  ![(26 : ℂ) • rot 0 2, (156 / 5 : ℂ) • rot 0 1 - (104 / 5 : ℂ) • rot 0 2,
    (26 : ℂ) • rot 0 1, (-3 / 5 : ℂ) • rot 0 1 + (2 / 5 : ℂ) • rot 0 2 + rot 1 2]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
noncomputable def inputL : Fin 4 → Matrix (Fin 3) (Fin 3) ℂ :=
  ![etaCoeff 0 • RigidityCertificate.MatrixUnits.unit 0 0,
    etaCoeff 1 • RigidityCertificate.MatrixUnits.unit 1 1, 0, 0]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
noncomputable def inputN : Fin 4 → Matrix (Fin 3) (Fin 3) ℂ :=
  ![0, 0, etaCoeff 2 • (refRᴴ * RigidityCertificate.MatrixUnits.unit 0 0 * refR), 0]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
noncomputable def inputM (i : Fin 4) := inputL i + inputN i + (inputX i * C - C * inputX i)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem rot_star (i j : Fin 3) : (rot i j)ᴴ = -rot i j := by
  have hs (k : Fin 3) : star (roots k) = roots k := by
    fin_cases k <;> simp [roots, q2, q5]
  simp only [rot, conjTranspose_smul, conjTranspose_sub,
    RigidityCertificate.MatrixUnits.unit_star, star_div₀, star_mul, hs, star_ofNat]
  module

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem inputX_star (i : Fin 4) : (inputX i)ᴴ = -inputX i := by
  fin_cases i <;> simp [inputX, rot_star] <;> module

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
noncomputable def inputMHint : Fin 4 → Matrix (Fin 3) (Fin 3) ℂ :=
  ![!![((-45 / 4 : ℂ) + (141 / 8 : ℂ) * iSqrt3),
      ((((15 / 16 : ℂ) + (-1 / 4 : ℂ) * iSqrt3) * q5) * q2),
      (((1 / 4 : ℂ) + (-1 / 2 : ℂ) * iSqrt3) * q5);
      ((((15 / 16 : ℂ) + (-1 / 4 : ℂ) * iSqrt3) * q2) * q5),
      0,
      (((-5 / 16 : ℂ) + (5 / 8 : ℂ) * iSqrt3) * q2);
      (((1 / 4 : ℂ) + (-1 / 2 : ℂ) * iSqrt3) * q5),
      (((-5 / 16 : ℂ) + (5 / 8 : ℂ) * iSqrt3) * q2),
      ((-15 / 4 : ℂ) + (-5 / 8 : ℂ) * iSqrt3)],
    !![((-3 / 2 : ℂ) + (-7 / 2 : ℂ) * iSqrt3),
      ((((21 / 20 : ℂ) + (-19 / 40 : ℂ) * iSqrt3) * q5) * q2),
      (((41 / 20 : ℂ) + (-1 / 5 : ℂ) * iSqrt3) * q5);
      ((((21 / 20 : ℂ) + (-19 / 40 : ℂ) * iSqrt3) * q2) * q5),
      ((-21 / 2 : ℂ) + 8 * iSqrt3),
      ((-2 + (-7 / 8 : ℂ) * iSqrt3) * q2);
      (((41 / 20 : ℂ) + (-1 / 5 : ℂ) * iSqrt3) * q5),
      ((-2 + (-7 / 8 : ℂ) * iSqrt3) * q2),
      (3 + (1 / 2 : ℂ) * iSqrt3)],
    !![((5 / 16 : ℂ) + (-23 / 16 : ℂ) * iSqrt3),
      ((((9 / 16 : ℂ) + (1 / 2 : ℂ) * iSqrt3) * q5) * q2),
      (((15 / 16 : ℂ) + (9 / 16 : ℂ) * iSqrt3) * q5);
      ((((9 / 16 : ℂ) + (1 / 2 : ℂ) * iSqrt3) * q2) * q5),
      ((-85 / 8 : ℂ) + (105 / 8 : ℂ) * iSqrt3),
      (((-105 / 16 : ℂ) + 5 * iSqrt3) * q2);
      (((15 / 16 : ℂ) + (9 / 16 : ℂ) * iSqrt3) * q5),
      (((-105 / 16 : ℂ) + 5 * iSqrt3) * q2),
      ((-75 / 16 : ℂ) + (85 / 16 : ℂ) * iSqrt3)],
    !![((3 / 104 : ℂ) + (7 / 104 : ℂ) * iSqrt3),
      ((((-3 / 520 : ℂ) + (3 / 260 : ℂ) * iSqrt3) * q5) * q2),
      (((-23 / 520 : ℂ) + (7 / 520 : ℂ) * iSqrt3) * q5);
      ((((-3 / 520 : ℂ) + (3 / 260 : ℂ) * iSqrt3) * q2) * q5),
      ((9 / 52 : ℂ) + (-5 / 52 : ℂ) * iSqrt3),
      (((-1 / 104 : ℂ) + (1 / 52 : ℂ) * iSqrt3) * q2);
      (((-23 / 520 : ℂ) + (7 / 520 : ℂ) * iSqrt3) * q5),
      (((-1 / 104 : ℂ) + (1 / 52 : ℂ) * iSqrt3) * q2),
      ((-21 / 104 : ℂ) + (3 / 104 : ℂ) * iSqrt3)]]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
noncomputable def inputHHint : Fin 4 → Matrix (Fin 3) (Fin 3) ℂ :=
  ![!![(15 / 4 : ℂ),
      ((((-9 / 16 : ℂ) + (7 / 16 : ℂ) * iSqrt3) * q5) * q2),
      (((-3 / 4 : ℂ) + (-11 / 4 : ℂ) * iSqrt3) * q5);
      ((((-9 / 16 : ℂ) + (-7 / 16 : ℂ) * iSqrt3) * q2) * q5),
      0,
      (((15 / 16 : ℂ) + (5 / 16 : ℂ) * iSqrt3) * q2);
      (((-3 / 4 : ℂ) + (11 / 4 : ℂ) * iSqrt3) * q5),
      (((15 / 16 : ℂ) + (-5 / 16 : ℂ) * iSqrt3) * q2),
      (-15 / 4 : ℂ)],
    !![-6,
      ((((33 / 40 : ℂ) + (-7 / 40 : ℂ) * iSqrt3) * q5) * q2),
      (((18 / 5 : ℂ) + (1 / 10 : ℂ) * iSqrt3) * q5);
      ((((33 / 40 : ℂ) + (7 / 40 : ℂ) * iSqrt3) * q2) * q5),
      3,
      (((-63 / 8 : ℂ) + (-5 / 8 : ℂ) * iSqrt3) * q2);
      (((18 / 5 : ℂ) + (-1 / 10 : ℂ) * iSqrt3) * q5),
      (((-63 / 8 : ℂ) + (5 / 8 : ℂ) * iSqrt3) * q2),
      3],
    !![(-5 / 4 : ℂ),
      ((((9 / 16 : ℂ) + (9 / 16 : ℂ) * iSqrt3) * q5) * q2),
      (((3 / 4 : ℂ) + (3 / 4 : ℂ) * iSqrt3) * q5);
      ((((9 / 16 : ℂ) + (-9 / 16 : ℂ) * iSqrt3) * q2) * q5),
      5,
      (((-75 / 16 : ℂ) + (55 / 16 : ℂ) * iSqrt3) * q2);
      (((3 / 4 : ℂ) + (-3 / 4 : ℂ) * iSqrt3) * q5),
      (((-75 / 16 : ℂ) + (-55 / 16 : ℂ) * iSqrt3) * q2),
      (-15 / 4 : ℂ)],
    !![(3 / 26 : ℂ),
      ((((3 / 520 : ℂ) + (3 / 520 : ℂ) * iSqrt3) * q5) * q2),
      (((-9 / 130 : ℂ) + (1 / 130 : ℂ) * iSqrt3) * q5);
      ((((3 / 520 : ℂ) + (-3 / 520 : ℂ) * iSqrt3) * q2) * q5),
      0,
      (((3 / 104 : ℂ) + (1 / 104 : ℂ) * iSqrt3) * q2);
      (((-9 / 130 : ℂ) + (-1 / 130 : ℂ) * iSqrt3) * q5),
      (((3 / 104 : ℂ) + (-1 / 104 : ℂ) * iSqrt3) * q2),
      (-3 / 26 : ℂ)]]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem inputM_eq (i : Fin 4) : inputM i = inputMHint i := by
  simp only [inputM, C, D, refD_eq]
  fin_cases i <;> ext j k <;> fin_cases j <;> fin_cases k <;>
    norm_num [inputMHint, inputX, inputL, inputN, rot, roots,
      AimeOrbitProof.RigidityCertificate.MatrixUnits.unit, Matrix.single, refR_eq,
      refA, centre, etaCoeff, q2, q5, iSqrt3, Matrix.mul_apply, Fin.sum_univ_three,
      Matrix.conjTranspose_apply, Matrix.vecMul, dotProduct, Matrix.of_apply] <;> (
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
theorem inputH_eq (i : Fin 4) : h (inputM i) = inputHHint i := by
  rw [inputM_eq]
  simp only [h, D, refD_eq]
  fin_cases i <;> ext j k <;> fin_cases j <;> fin_cases k <;>
    norm_num [inputMHint, inputHHint, q2, q5, iSqrt3, Matrix.mul_apply,
      Fin.sum_univ_three, Matrix.conjTranspose_apply, Matrix.vecMul, dotProduct,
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
theorem input_linear_zero (i : Fin 4) : E * h (inputM i) * E = 0 := by
  rw [inputH_eq]
  fin_cases i <;> ext j k <;> fin_cases j <;> fin_cases k <;>
    norm_num [inputHHint, E, q2, q5, iSqrt3, Matrix.mul_apply, Fin.sum_univ_three,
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

end AimeOrbitProof.UpperGeometry
