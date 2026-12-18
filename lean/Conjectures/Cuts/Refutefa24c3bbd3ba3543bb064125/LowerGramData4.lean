import Conjectures.Cuts.Refutefa24c3bbd3ba3543bb064125.LowerGramData3

/-
Copyright (c) 2026 Ezzeri Esa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ezzeri Esa

来源：https://github.com/savarin/NLA-SP-09-orbit-distance-block-repetition
固定版本：e05a1b8cf34c46e1d86622c4f2db563b08a1aa69。
此包保留原数学证明和证书，将源码适配至平台的4.36.0工具链。
-/

namespace AimeOrbitProof.LowerGramData
open Matrix UpperGeometry LowerStationarity
open scoped Matrix.Norms.L2Operator
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
noncomputable def ZX : Fin 4 → Matrix (Fin 3) (Fin 3) ℂ :=
  ![!![((-45 / 224 : ℂ) + (15 / 32 : ℂ) * iSqrt3),
      0,
      (((153 / 112 : ℂ) + (-45 / 112 : ℂ) * iSqrt3) * q5);
      ((((-135 / 448 : ℂ) + (-75 / 448 : ℂ) * iSqrt3) * q2) * q5),
      0,
      (((-675 / 448 : ℂ) + (405 / 448 : ℂ) * iSqrt3) * q2);
      0,
      0,
      ((45 / 224 : ℂ) + (-15 / 32 : ℂ) * iSqrt3)],
    !![((423 / 112 : ℂ) + (-285 / 112 : ℂ) * iSqrt3),
      ((((459 / 280 : ℂ) + (-27 / 56 : ℂ) * iSqrt3) * q5) * q2),
      (((-153 / 140 : ℂ) + (9 / 28 : ℂ) * iSqrt3) * q5);
      ((((-243 / 112 : ℂ) + (177 / 112 : ℂ) * iSqrt3) * q2) * q5),
      ((-405 / 112 : ℂ) + (243 / 112 : ℂ) * iSqrt3),
      (((135 / 112 : ℂ) + (-81 / 112 : ℂ) * iSqrt3) * q2);
      (((-81 / 112 : ℂ) + (-45 / 112 : ℂ) * iSqrt3) * q5),
      (((27 / 112 : ℂ) + (-9 / 16 : ℂ) * iSqrt3) * q2),
      ((-9 / 56 : ℂ) + (3 / 8 : ℂ) * iSqrt3)],
    !![((675 / 224 : ℂ) + (-405 / 224 : ℂ) * iSqrt3),
      ((((153 / 112 : ℂ) + (-45 / 112 : ℂ) * iSqrt3) * q5) * q2),
      0;
      ((((-225 / 112 : ℂ) + (135 / 112 : ℂ) * iSqrt3) * q2) * q5),
      ((-675 / 224 : ℂ) + (405 / 224 : ℂ) * iSqrt3),
      0;
      (((-135 / 224 : ℂ) + (-75 / 224 : ℂ) * iSqrt3) * q5),
      (((45 / 224 : ℂ) + (-15 / 32 : ℂ) * iSqrt3) * q2),
      0],
    !![((-423 / 5824 : ℂ) + (285 / 5824 : ℂ) * iSqrt3),
      ((((-963 / 29120 : ℂ) + (75 / 5824 : ℂ) * iSqrt3) * q5) * q2),
      (((-9 / 4160 : ℂ) + (45 / 5824 : ℂ) * iSqrt3) * q5);
      ((((243 / 5824 : ℂ) + (-177 / 5824 : ℂ) * iSqrt3) * q2) * q5),
      ((135 / 2912 : ℂ) + (-159 / 2912 : ℂ) * iSqrt3),
      (((45 / 832 : ℂ) + (-27 / 832 : ℂ) * iSqrt3) * q2);
      (((81 / 5824 : ℂ) + (45 / 5824 : ℂ) * iSqrt3) * q5),
      (((-27 / 5824 : ℂ) + (9 / 832 : ℂ) * iSqrt3) * q2),
      ((153 / 5824 : ℂ) + (33 / 5824 : ℂ) * iSqrt3)]]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem ZX_eq (i : Fin 4) : rhoDStarHint * inputX i = ZX i := by
  fin_cases i <;> ext a b <;> fin_cases a <;> fin_cases b <;>
    norm_num [ZX,rhoDStarHint,inputX,rot,roots,RigidityCertificate.MatrixUnits.unit,Matrix.single,
      q2,q5,iSqrt3,Matrix.mul_apply,Fin.sum_univ_three,
      conjTranspose_apply,Matrix.smul_apply,Matrix.add_apply,Matrix.sub_apply,
      Matrix.of_apply,Matrix.vecMul,dotProduct,Matrix.vecHead,Matrix.vecTail] <;> (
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
end AimeOrbitProof.LowerGramData
