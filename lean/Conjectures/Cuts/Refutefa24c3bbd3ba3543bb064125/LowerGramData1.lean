import Conjectures.Cuts.Refutefa24c3bbd3ba3543bb064125.LowerGramData0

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
noncomputable def weightedM : Fin 4 → Matrix (Fin 3) (Fin 3) ℂ :=
  ![!![((-2055 / 448 : ℂ) + (-1353 / 224 : ℂ) * iSqrt3),
      ((((75 / 224 : ℂ) + (27 / 448 : ℂ) * iSqrt3) * q5) * q2),
      (((-13 / 448 : ℂ) + (13 / 56 : ℂ) * iSqrt3) * q5);
      ((((477 / 224 : ℂ) + (725 / 448 : ℂ) * iSqrt3) * q2) * q5),
      ((-15 / 14 : ℂ) + (-25 / 224 : ℂ) * iSqrt3),
      (((-65 / 224 : ℂ) + (-195 / 448 : ℂ) * iSqrt3) * q2);
      (((-583 / 448 : ℂ) + (-37 / 224 : ℂ) * iSqrt3) * q5),
      (((5 / 28 : ℂ) + (-5 / 64 : ℂ) * iSqrt3) * q2),
      ((75 / 448 : ℂ) + (5 / 112 : ℂ) * iSqrt3)],
    !![((-243 / 224 : ℂ) + (95 / 112 : ℂ) * iSqrt3),
      ((((543 / 560 : ℂ) + (1067 / 1120 : ℂ) * iSqrt3) * q5) * q2),
      (((1331 / 1120 : ℂ) + (-1 / 70 : ℂ) * iSqrt3) * q5);
      ((((81 / 112 : ℂ) + (-27 / 224 : ℂ) * iSqrt3) * q2) * q5),
      ((-207 / 28 : ℂ) + (-577 / 112 : ℂ) * iSqrt3),
      (((-253 / 112 : ℂ) + (93 / 224 : ℂ) * iSqrt3) * q2);
      (((25 / 224 : ℂ) + (25 / 112 : ℂ) * iSqrt3) * q5),
      (((5 / 4 : ℂ) + (-103 / 224 : ℂ) * iSqrt3) * q2),
      ((51 / 224 : ℂ) + (-5 / 14 : ℂ) * iSqrt3)],
    !![((-115 / 448 : ℂ) + (197 / 224 : ℂ) * iSqrt3),
      ((((7 / 8 : ℂ) + (381 / 448 : ℂ) * iSqrt3) * q5) * q2),
      (((615 / 448 : ℂ) + (67 / 112 : ℂ) * iSqrt3) * q5);
      ((((47 / 224 : ℂ) + (-215 / 448 : ℂ) * iSqrt3) * q2) * q5),
      ((-935 / 112 : ℂ) + (-1595 / 224 : ℂ) * iSqrt3),
      (((-165 / 32 : ℂ) + (-1175 / 448 : ℂ) * iSqrt3) * q2);
      (((117 / 448 : ℂ) + (13 / 224 : ℂ) * iSqrt3) * q5),
      (((45 / 32 : ℂ) + (-365 / 448 : ℂ) * iSqrt3) * q2),
      ((495 / 448 : ℂ) + (-55 / 56 : ℂ) * iSqrt3)],
    !![((27 / 2912 : ℂ) + (-25 / 1456 : ℂ) * iSqrt3),
      ((((-51 / 3640 : ℂ) + (-213 / 14560 : ℂ) * iSqrt3) * q5) * q2),
      (((-37 / 2080 : ℂ) + (-19 / 3640 : ℂ) * iSqrt3) * q5);
      ((((-9 / 1456 : ℂ) + (3 / 2912 : ℂ) * iSqrt3) * q2) * q5),
      ((81 / 728 : ℂ) + (103 / 1456 : ℂ) * iSqrt3),
      (((17 / 1456 : ℂ) + (3 / 2912 : ℂ) * iSqrt3) * q2);
      (((-5 / 2912 : ℂ) + (-5 / 1456 : ℂ) * iSqrt3) * q5),
      (((-25 / 1456 : ℂ) + (17 / 2912 : ℂ) * iSqrt3) * q2),
      (-3 / 224 : ℂ)]]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem weightedM_eq (i : Fin 4) : rho * (inputM i)ᴴ = weightedM i := by
  rw [inputM_eq]
  fin_cases i <;> ext a b <;> fin_cases a <;> fin_cases b <;>
    norm_num [weightedM,rho,vProjection,E,refR_eq,inputMHint,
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
