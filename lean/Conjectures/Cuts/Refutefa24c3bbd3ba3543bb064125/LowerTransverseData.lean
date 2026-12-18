import Conjectures.Cuts.Refutefa24c3bbd3ba3543bb064125.LowerWeighted

/-
Copyright (c) 2026 Ezzeri Esa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ezzeri Esa

来源：https://github.com/savarin/NLA-SP-09-orbit-distance-block-repetition
固定版本：e05a1b8cf34c46e1d86622c4f2db563b08a1aa69。
此包保留原数学证明和证书，将源码适配至平台的4.36.0工具链。
-/

namespace AimeOrbitProof.LowerTransverseData
open Matrix UpperGeometry LowerTangent LowerStationarity
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
noncomputable def basis : Fin 3 → Matrix (Fin 3) (Fin 3) ℂ :=
  ![rot 0 1,rot 0 2,(iSqrt3 * q2 * q5 / 8) •
    (RigidityCertificate.MatrixUnits.unit 0 1 + RigidityCertificate.MatrixUnits.unit 1 0)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
noncomputable def weights : Fin 3 → ℂ := ![1,q2 * q5 / 5,q5 / 5]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
noncomputable def commHint : Fin 3 → Matrix (Fin 3) (Fin 3) ℂ :=
  ![!![((5 / 104 : ℂ) + (-5 / 52 : ℂ) * iSqrt3),
      ((((3 / 52 : ℂ) + (-9 / 416 : ℂ) * iSqrt3) * q5) * q2),
      (((15 / 208 : ℂ) + (-1 / 52 : ℂ) * iSqrt3) * q5);
      ((((3 / 52 : ℂ) + (-9 / 416 : ℂ) * iSqrt3) * q2) * q5),
      ((-5 / 104 : ℂ) + (5 / 52 : ℂ) * iSqrt3),
      (((-15 / 208 : ℂ) + (-5 / 416 : ℂ) * iSqrt3) * q2);
      (((15 / 208 : ℂ) + (-1 / 52 : ℂ) * iSqrt3) * q5),
      (((-15 / 208 : ℂ) + (-5 / 416 : ℂ) * iSqrt3) * q2),
      0],
    !![((15 / 104 : ℂ) + (5 / 208 : ℂ) * iSqrt3),
      ((((15 / 416 : ℂ) + (-1 / 104 : ℂ) * iSqrt3) * q5) * q2),
      (((1 / 104 : ℂ) + (-1 / 52 : ℂ) * iSqrt3) * q5);
      ((((15 / 416 : ℂ) + (-1 / 104 : ℂ) * iSqrt3) * q2) * q5),
      0,
      (((-5 / 416 : ℂ) + (5 / 208 : ℂ) * iSqrt3) * q2);
      (((1 / 104 : ℂ) + (-1 / 52 : ℂ) * iSqrt3) * q5),
      (((-5 / 416 : ℂ) + (5 / 208 : ℂ) * iSqrt3) * q2),
      ((-15 / 104 : ℂ) + (-5 / 208 : ℂ) * iSqrt3)],
    !![0,
      ((((27 / 416 : ℂ) + (3 / 52 : ℂ) * iSqrt3) * q5) * q2),
      (((3 / 52 : ℂ) + (15 / 208 : ℂ) * iSqrt3) * q5);
      ((((-27 / 416 : ℂ) + (-3 / 52 : ℂ) * iSqrt3) * q2) * q5),
      0,
      (((-15 / 416 : ℂ) + (15 / 208 : ℂ) * iSqrt3) * q2);
      (((-3 / 52 : ℂ) + (-15 / 208 : ℂ) * iSqrt3) * q5),
      (((15 / 416 : ℂ) + (-15 / 208 : ℂ) * iSqrt3) * q2),
      0]]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
noncomputable def hHint : Fin 3 → Matrix (Fin 3) (Fin 3) ℂ :=
  ![!![(5 / 52 : ℂ),
      ((((3 / 32 : ℂ) + (3 / 416 : ℂ) * iSqrt3) * q5) * q2),
      (((3 / 26 : ℂ) + (-1 / 104 : ℂ) * iSqrt3) * q5);
      ((((3 / 32 : ℂ) + (-3 / 416 : ℂ) * iSqrt3) * q2) * q5),
      (5 / 26 : ℂ),
      (((-45 / 416 : ℂ) + (5 / 416 : ℂ) * iSqrt3) * q2);
      (((3 / 26 : ℂ) + (1 / 104 : ℂ) * iSqrt3) * q5),
      (((-45 / 416 : ℂ) + (-5 / 416 : ℂ) * iSqrt3) * q2),
      0],
    !![(45 / 104 : ℂ),
      ((((27 / 416 : ℂ) + (3 / 416 : ℂ) * iSqrt3) * q5) * q2),
      (((-1 / 52 : ℂ) * iSqrt3) * q5);
      ((((27 / 416 : ℂ) + (-3 / 416 : ℂ) * iSqrt3) * q2) * q5),
      0,
      (((15 / 416 : ℂ) + (5 / 416 : ℂ) * iSqrt3) * q2);
      (((1 / 52 : ℂ) * iSqrt3) * q5),
      (((15 / 416 : ℂ) + (-5 / 416 : ℂ) * iSqrt3) * q2),
      (-15 / 104 : ℂ)],
    !![0,
      ((((-9 / 416 : ℂ) + (3 / 32 : ℂ) * iSqrt3) * q5) * q2),
      (((3 / 104 : ℂ) + (3 / 26 : ℂ) * iSqrt3) * q5);
      ((((-9 / 416 : ℂ) + (-3 / 32 : ℂ) * iSqrt3) * q2) * q5),
      0,
      (((15 / 416 : ℂ) + (45 / 416 : ℂ) * iSqrt3) * q2);
      (((3 / 104 : ℂ) + (-3 / 26 : ℂ) * iSqrt3) * q5),
      (((15 / 416 : ℂ) + (-45 / 416 : ℂ) * iSqrt3) * q2),
      0]]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
noncomputable def linearHint : Fin 3 → Matrix (Fin 3) (Fin 3) ℂ :=
  ![!![(10395 / 55016 : ℂ),
      ((((8289 / 110032 : ℂ) + (423 / 110032 : ℂ) * iSqrt3) * q5) * q2),
      (((2637 / 55016 : ℂ) + (-27 / 6877 : ℂ) * iSqrt3) * q5);
      ((((8289 / 110032 : ℂ) + (-423 / 110032 : ℂ) * iSqrt3) * q2) * q5),
      (675 / 6877 : ℂ),
      (((7785 / 110032 : ℂ) + (45 / 110032 : ℂ) * iSqrt3) * q2);
      (((2637 / 55016 : ℂ) + (27 / 6877 : ℂ) * iSqrt3) * q5),
      (((7785 / 110032 : ℂ) + (-45 / 110032 : ℂ) * iSqrt3) * q2),
      (2835 / 55016 : ℂ)],
    !![(16605 / 55016 : ℂ),
      ((((3213 / 55016 : ℂ) + (-99 / 55016 : ℂ) * iSqrt3) * q5) * q2),
      (((1629 / 27508 : ℂ) + (-9 / 55016 : ℂ) * iSqrt3) * q5);
      ((((3213 / 55016 : ℂ) + (99 / 55016 : ℂ) * iSqrt3) * q2) * q5),
      (-405 / 27508 : ℂ),
      (((45 / 1058 : ℂ) + (135 / 13754 : ℂ) * iSqrt3) * q2);
      (((1629 / 27508 : ℂ) + (9 / 55016 : ℂ) * iSqrt3) * q5),
      (((45 / 1058 : ℂ) + (-135 / 13754 : ℂ) * iSqrt3) * q2),
      (2835 / 55016 : ℂ)],
    !![(135 / 2392 : ℂ),
      ((((-27 / 1196 : ℂ) + (189 / 2392 : ℂ) * iSqrt3) * q5) * q2),
      (((81 / 2392 : ℂ) + (27 / 1196 : ℂ) * iSqrt3) * q5);
      ((((-27 / 1196 : ℂ) + (-189 / 2392 : ℂ) * iSqrt3) * q2) * q5),
      (-135 / 1196 : ℂ),
      (((-135 / 2392 : ℂ) * iSqrt3) * q2);
      (((81 / 2392 : ℂ) + (-27 / 1196 : ℂ) * iSqrt3) * q5),
      (((135 / 2392 : ℂ) * iSqrt3) * q2),
      (135 / 2392 : ℂ)]]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
noncomputable def rankRows : Matrix (Fin 3) (Fin 3) ℂ :=
  !![(10395 / 55016 : ℂ), (16605 / 55016 : ℂ), (135 / 2392 : ℂ);
      (8289 / 55016 : ℂ), (3213 / 27508 : ℂ), (-27 / 598 : ℂ);
      (2637 / 55016 : ℂ), (1629 / 27508 : ℂ), (81 / 2392 : ℂ)]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
noncomputable def inverseRows : Matrix (Fin 3) (Fin 3) ℂ :=
  !![(-1717456 / 195075 : ℂ), (356408 / 39015 : ℂ), (349232 / 13005 : ℂ);
      (1882504 / 195075 : ℂ), (-38272 / 7803 : ℂ), (-98072 / 4335 : ℂ);
      (-19136 / 4335 : ℂ), (-169832 / 39015 : ℂ), (404248 / 13005 : ℂ)]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem comm_eq (i : Fin 3) : basis i * C - C * basis i = commHint i := by
  rw [C_eq_hint]
  fin_cases i <;> ext a b <;> fin_cases a <;> fin_cases b <;>
    norm_num [basis,commHint,CHint,rot,roots,RigidityCertificate.MatrixUnits.unit,
      Matrix.single,q2,q5,iSqrt3,Matrix.mul_apply,Fin.sum_univ_three,
      Matrix.smul_apply,Matrix.add_apply,Matrix.sub_apply,Matrix.of_apply,Matrix.vecMul,dotProduct,
      Matrix.vecHead,Matrix.vecTail] <;> (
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
theorem h_eq (i : Fin 3) : h (commHint i) = hHint i := by
  simp only [h,D,refD_eq]
  fin_cases i <;> ext a b <;> fin_cases a <;> fin_cases b <;>
    norm_num [commHint,hHint,q2,q5,iSqrt3,Matrix.mul_apply,Fin.sum_univ_three,
      conjTranspose_apply] <;> (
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
theorem linear_eq (i : Fin 3) : UpperGeometry.linear (basis i) = linearHint i := by
  simp only [UpperGeometry.linear,comm_eq,h_eq]
  fin_cases i <;> ext a b <;> fin_cases a <;> fin_cases b <;>
    norm_num [E,hHint,linearHint,q2,q5,iSqrt3,Matrix.mul_apply,Fin.sum_univ_three] <;> (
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
theorem rank_inverse : inverseRows * rankRows = 1 := by
  ext a b
  fin_cases a <;> fin_cases b <;>
    norm_num [rankRows,inverseRows,Matrix.mul_apply,Fin.sum_univ_three]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem sampled_row (a i : Fin 3) :
    weights a * ((linearHint i 0 a).re : ℂ) = rankRows a i := by
  fin_cases a <;> fin_cases i <;>
    norm_num [weights,linearHint,rankRows,q2,q5,iSqrt3] <;> (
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
end AimeOrbitProof.LowerTransverseData
