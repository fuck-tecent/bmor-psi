import Conjectures.Cuts.Refutefa24c3bbd3ba3543bb064125.LowerTransverse

/-
Copyright (c) 2026 Ezzeri Esa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ezzeri Esa

来源：https://github.com/savarin/NLA-SP-09-orbit-distance-block-repetition
固定版本：e05a1b8cf34c46e1d86622c4f2db563b08a1aa69。
此包保留原数学证明和证书，将源码适配至平台的4.36.0工具链。
-/

namespace AimeOrbitProof.LowerPhi
open Matrix LowerTangent LowerAmplified LowerPartialTrace LowerWeighted LowerSchurGeometry
open UpperGeometry
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
noncomputable def Phi : Big 6 →L[ℝ] Small 6 where
  toFun A := overThree 6 (blockRepeat 6 rho * A)
  map_add' A B := by rw [Matrix.mul_add,partial_add]
  map_smul' r A := by
    ext i j
    simp [overThree,Finset.smul_sum]
  cont := by unfold overThree; fun_prop

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem overThree_smul (c : ℂ) (A : Big 6) :
    overThree 6 (c • A) = c • overThree 6 A := by
  ext i j
  simp [overThree,Finset.mul_sum]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem overThree_lift (A : Matrix (Fin 3) (Fin 3) ℂ) (H : Small 6) :
    overThree 6 (lift 6 A H) = trace A • H := by
  ext i j
  simp [overThree,Matrix.trace,Finset.sum_mul]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem Phi_lift (A : Matrix (Fin 3) (Fin 3) ℂ) (H : Small 6) :
    Phi (lift 6 A H) = trace (rho * A) • H := by
  change overThree 6 (blockRepeat 6 rho * lift 6 A H) = _
  rw [← lift_one,lift_mul,Matrix.one_mul,overThree_lift]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem Phi_one : Phi 1 = 1 := by
  have ho : (1 : Big 6) = lift 6 (1 : Matrix (Fin 3) (Fin 3) ℂ) 1 := by
    rw [lift_one,blockRepeat_one]
  rw [ho,Phi_lift,Matrix.mul_one,rho_trace,one_smul]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem trace_Phi (A : Big 6) : trace (Phi A) = trace (blockRepeat 6 rho * A) := by
  change trace (overThree 6 (blockRepeat 6 rho * A)) = _
  simp [Matrix.trace,overThree,Fintype.sum_prod_type]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem psi_eq (A : Big 6) : psi A = (trace (Phi A)).re := by
  rw [trace_Phi]
  rfl

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem variation_zero (X : Big 6) (hX : Xᴴ = -X) :
    Phi (LowerTransverse.variation 6 X) = 0 := by
  exact compressed_linear_zero 6 X hX

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem psi_variation_zero (X : Big 6) (hX : Xᴴ = -X) :
    psi (LowerTransverse.variation 6 X) = 0 := by
  rw [psi_eq,variation_zero X hX]
  simp

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem variation_star (X : Big 6) :
    (LowerTransverse.variation 6 X)ᴴ = LowerTransverse.variation 6 X := by
  change (Em 6 * LowerSchurGeometry.linear 6
    (X * blockRepeat 6 C - blockRepeat 6 C * X) * Em 6)ᴴ =
      Em 6 * LowerSchurGeometry.linear 6 (X * blockRepeat 6 C - blockRepeat 6 C * X) * Em 6
  simp only [conjTranspose_mul,Em_star,linear_star,Matrix.mul_assoc]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem variation_supported (X : Big 6) :
    Em 6 * LowerTransverse.variation 6 X * Em 6 = LowerTransverse.variation 6 X := by
  change Em 6 * (Em 6 * LowerSchurGeometry.linear 6
    (X * blockRepeat 6 C - blockRepeat 6 C * X) * Em 6) * Em 6 =
      Em 6 * LowerSchurGeometry.linear 6 (X * blockRepeat 6 C - blockRepeat 6 C * X) * Em 6
  simp only [Matrix.mul_assoc,Em_square]
  simp only [← Matrix.mul_assoc,Em_square]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem overThree_nonneg (A : Big 6) (ha : 0 ≤ A) : 0 ≤ overThree 6 A := by
  have hp := Matrix.nonneg_iff_posSemidef.mp ha
  have he : overThree 6 A =
      A.submatrix (fun i => (i,0)) (fun i => (i,0)) +
      A.submatrix (fun i => (i,1)) (fun i => (i,1)) +
      A.submatrix (fun i => (i,2)) (fun i => (i,2)) := by
    ext i j
    simp [overThree,Fin.sum_univ_three]
  rw [he]
  exact ((hp.submatrix (fun i => (i,0))).add
    (hp.submatrix (fun i => (i,1)))).add (hp.submatrix (fun i => (i,2))) |>.nonneg

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem projection_partial_nonneg (Q : Matrix (Fin 3) (Fin 3) ℂ)
    (hq : Qᴴ = Q) (hi : Q * Q = Q) (A : Big 6) (ha : 0 ≤ A) :
    0 ≤ overThree 6 (blockRepeat 6 Q * A) := by
  have hp := (Matrix.nonneg_iff_posSemidef.mp ha).mul_mul_conjTranspose_same (blockRepeat 6 Q)
  rw [blockRepeat_conjTranspose,hq] at hp
  have he : overThree 6 (blockRepeat 6 Q * A * blockRepeat 6 Q) =
      overThree 6 (blockRepeat 6 Q * A) := by
    rw [← cyclic_constant,← Matrix.mul_assoc,blockRepeat_mul,hi]
  have hh := overThree_nonneg _ hp.nonneg
  rwa [he] at hh

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem Phi_nonneg (A : Big 6) (ha : 0 ≤ A) : 0 ≤ Phi A := by
  have he := projection_partial_nonneg E E_star E_idempotent A ha
  have hp := projection_partial_nonneg P P_star P_square A ha
  have hid : Phi A = (5 / 28 : ℝ) • overThree 6 (blockRepeat 6 E * A) +
      (18 / 28 : ℝ) • overThree 6 (blockRepeat 6 P * A) := by
    change overThree 6 (blockRepeat 6 rho * A) = _
    rw [rho_split,blockRepeat_add,blockRepeat_smul,blockRepeat_smul,
      Matrix.add_mul,Matrix.smul_mul,Matrix.smul_mul,partial_add,
      overThree_smul,overThree_smul]
    ext i j
    norm_num [Matrix.smul_apply,Complex.real_smul]
  rw [hid]
  exact add_nonneg (smul_nonneg (by norm_num) he) (smul_nonneg (by norm_num) hp)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem Phi_mono {A B : Big 6} (h : A ≤ B) : Phi A ≤ Phi B := by
  have hp := Phi_nonneg (B - A) (sub_nonneg.mpr h)
  rw [map_sub] at hp
  exact sub_nonneg.mp hp

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem Phi_algebraMap (a : ℝ) : Phi (algebraMap ℝ (Big 6) a) = a • (1 : Small 6) := by
  rw [Algebra.algebraMap_eq_smul_one,map_smul,Phi_one]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem psi_nonneg (A : Big 6) (ha : 0 ≤ A) : 0 ≤ psi A := by
  rw [psi_eq]
  exact (RCLike.nonneg_iff.mp (Matrix.nonneg_iff_posSemidef.mp (Phi_nonneg A ha)).trace_nonneg).1

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem psi_mono {A B : Big 6} (h : A ≤ B) : psi A ≤ psi B := by
  have hp := psi_nonneg (B - A) (sub_nonneg.mpr h)
  change 0 ≤ psiMap (B - A) at hp
  rw [map_sub] at hp
  exact sub_nonneg.mp hp

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem Phi_compress (A : Big 6) : Phi (Em 6 * A * Em 6) = Phi A := by
  change overThree 6 (blockRepeat 6 rho * (Em 6 * A * Em 6)) =
    overThree 6 (blockRepeat 6 rho * A)
  calc overThree 6 (blockRepeat 6 rho * (Em 6 * A * Em 6)) =
      overThree 6 ((blockRepeat 6 rho * Em 6 * A) * Em 6) := by
        simp only [Matrix.mul_assoc]
       _ = overThree 6 (Em 6 * (blockRepeat 6 rho * Em 6 * A)) :=
         (cyclic_constant 6 E _).symm
       _ = _ := by simp only [← Matrix.mul_assoc,Em_rho,rho_Em]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem Phi_linear_lift (A : Matrix (Fin 3) (Fin 3) ℂ) (H : Small 6) (hh : Hᴴ = H) :
    Phi (LowerSchurGeometry.linear 6 (lift 6 A H)) = trace (rho * h A) • H := by
  change Phi (hBig 6 (lift 6 A H)) = _
  rw [hBig_lift 6 A H hh,Phi_lift]
end AimeOrbitProof.LowerPhi
