import Conjectures.Cuts.Refutefa24c3bbd3ba3543bb064125.LowerGramData1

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
noncomputable def rhoH : Fin 4 → Matrix (Fin 3) (Fin 3) ℂ :=
  ![!![((705 / 896 : ℂ) + (95 / 128 : ℂ) * iSqrt3),
      ((((-129 / 896 : ℂ) + (137 / 896 : ℂ) * iSqrt3) * q5) * q2),
      (((-447 / 896 : ℂ) + (-939 / 896 : ℂ) * iSqrt3) * q5);
      ((((-285 / 896 : ℂ) + (-185 / 896 : ℂ) * iSqrt3) * q2) * q5),
      ((135 / 448 : ℂ) + (-235 / 448 : ℂ) * iSqrt3),
      (((165 / 128 : ℂ) + (1395 / 896 : ℂ) * iSqrt3) * q2);
      (((165 / 896 : ℂ) + (5 / 896 : ℂ) * iSqrt3) * q5),
      (((75 / 896 : ℂ) + (85 / 896 : ℂ) * iSqrt3) * q2),
      ((-975 / 896 : ℂ) + (-195 / 896 : ℂ) * iSqrt3)],
    !![((-969 / 448 : ℂ) + (5 / 64 : ℂ) * iSqrt3),
      ((((-537 / 2240 : ℂ) + (-467 / 2240 : ℂ) * iSqrt3) * q5) * q2),
      (((5919 / 2240 : ℂ) + (759 / 2240 : ℂ) * iSqrt3) * q5);
      ((((465 / 448 : ℂ) + (-47 / 448 : ℂ) * iSqrt3) * q2) * q5),
      ((303 / 224 : ℂ) + (209 / 224 : ℂ) * iSqrt3),
      (((-2931 / 448 : ℂ) + (-183 / 448 : ℂ) * iSqrt3) * q2);
      (((-3 / 64 : ℂ) + (79 / 448 : ℂ) * iSqrt3) * q5),
      (((-129 / 448 : ℂ) + (29 / 448 : ℂ) * iSqrt3) * q2),
      ((363 / 448 : ℂ) + (-453 / 448 : ℂ) * iSqrt3)],
    !![((-685 / 896 : ℂ) + (375 / 896 : ℂ) * iSqrt3),
      ((((-181 / 896 : ℂ) + (-31 / 896 : ℂ) * iSqrt3) * q5) * q2),
      (((1047 / 896 : ℂ) + (-313 / 896 : ℂ) * iSqrt3) * q5);
      ((((325 / 896 : ℂ) + (-355 / 896 : ℂ) * iSqrt3) * q2) * q5),
      ((695 / 448 : ℂ) + (-15 / 448 : ℂ) * iSqrt3),
      (((-3015 / 896 : ℂ) + (1805 / 896 : ℂ) * iSqrt3) * q2);
      (((135 / 896 : ℂ) + (5 / 128 : ℂ) * iSqrt3) * q5),
      (((15 / 896 : ℂ) + (85 / 896 : ℂ) * iSqrt3) * q2),
      ((-705 / 896 : ℂ) + (-345 / 896 : ℂ) * iSqrt3)],
    !![((141 / 5824 : ℂ) + (-15 / 5824 : ℂ) * iSqrt3),
      ((((93 / 29120 : ℂ) + (9 / 4160 : ℂ) * iSqrt3) * q5) * q2),
      (((-891 / 29120 : ℂ) + (-51 / 29120 : ℂ) * iSqrt3) * q5);
      ((((-45 / 5824 : ℂ) + (3 / 5824 : ℂ) * iSqrt3) * q2) * q5),
      ((-27 / 2912 : ℂ) + (-3 / 416 : ℂ) * iSqrt3),
      (((279 / 5824 : ℂ) + (27 / 5824 : ℂ) * iSqrt3) * q2);
      (((9 / 5824 : ℂ) + (-11 / 5824 : ℂ) * iSqrt3) * q5),
      (((3 / 832 : ℂ) + (-1 / 5824 : ℂ) * iSqrt3) * q2),
      ((-87 / 5824 : ℂ) + (57 / 5824 : ℂ) * iSqrt3)]]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem rhoH_eq (i : Fin 4) : rho * h (inputM i) = rhoH i := by
  rw [inputH_eq]
  fin_cases i <;> ext a b <;> fin_cases a <;> fin_cases b <;>
    norm_num [rhoH,rho,vProjection,E,refR_eq,inputHHint,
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
