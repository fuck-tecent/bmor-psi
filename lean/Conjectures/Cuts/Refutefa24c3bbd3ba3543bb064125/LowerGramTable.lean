import Conjectures.Cuts.Refutefa24c3bbd3ba3543bb064125.LowerGramLift

/-
Copyright (c) 2026 Ezzeri Esa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ezzeri Esa

来源：https://github.com/savarin/NLA-SP-09-orbit-distance-block-repetition
固定版本：e05a1b8cf34c46e1d86622c4f2db563b08a1aa69。
此包保留原数学证明和证书，将源码适配至平台的4.36.0工具链。
-/

namespace AimeOrbitProof.LowerGramTable
open Matrix UpperGeometry LowerGramData LowerGramLift LowerStationarity LowerTangent
open scoped Matrix.Norms.L2Operator
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
noncomputable def G : Matrix (Fin 4) (Fin 4) ℂ :=
  !![11791/28,403/28,897/56,1/28;
     403/28,6331/28,11661/56,-83/28;
     897/56,11661/56,49179/112,-33/56;
     1/28,-83/28,-33/56,1/52]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem zu_actual (i j : Fin 4) : trace (rho * (Dᴴ * u i j)) = zuTable i j := by
  rw [← Matrix.mul_assoc,rhoDStar_eq]
  simp only [u,ci,commHint_eq,Matrix.mul_add,Matrix.mul_sub,Matrix.mul_smul,
    ← Matrix.mul_assoc,ZX_eq,ZN_eq,ZC_eq]
  exact zu_eq i j

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem adjoint_trace (A : Matrix (Fin 3) (Fin 3) ℂ) :
    trace (rho * Aᴴ * D) = star (trace (rho * (Dᴴ * A))) := by
  rw [← trace_conjTranspose]
  simp only [conjTranspose_mul,conjTranspose_conjTranspose,rho_star]
  rw [trace_mul_comm]
  simp only [Matrix.mul_assoc]
  rw [← Matrix.mul_assoc,trace_mul_comm (D * rho) Aᴴ]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem coefficient_eq (i j : Fin 4) : coefficient i j =
    mmTable i j + zuTable i j + star (zuTable i j) + (13 / 23 : ℂ) * hhTable i j := by
  unfold coefficient
  rw [← Matrix.mul_assoc rho (inputM i)ᴴ,weightedM_eq,mm_eq,zu_actual,
    adjoint_trace,zu_actual]
  have hh := hh_eq i j
  rw [← inputH_eq,← weightedH_eq] at hh
  have htrace : trace (rho * (h (inputM i) * F * h (inputM j))) = hhTable i j := by
    simpa only [Matrix.mul_assoc] using hh
  exact congrArg (fun z : ℂ => mmTable i j + zuTable i j + star (zuTable i j) +
    (13 / 23 : ℂ) * z) htrace

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem symmetrized (i j : Fin 4) : (coefficient i j + coefficient j i) / 2 = G i j := by
  rw [coefficient_eq,coefficient_eq]
  fin_cases i <;> fin_cases j <;> norm_num [mmTable,zuTable,hhTable,G,iSqrt3] <;> ring

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem symmetrize (Z : Fin 4 → Small 6) :
    (∑ i : Fin 4, ∑ j : Fin 4, coefficient i j * trace (Z i * Z j)) =
      ∑ i : Fin 4, ∑ j : Fin 4, G i j * trace (Z i * Z j) := by
  have he : (∑ i : Fin 4, ∑ j : Fin 4, coefficient j i * trace (Z i * Z j)) =
      ∑ i : Fin 4, ∑ j : Fin 4, coefficient i j * trace (Z i * Z j) := by
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    rw [trace_mul_comm]
  simp_rw [← symmetrized]
  simp only [div_eq_mul_inv,add_mul,Finset.sum_add_distrib]
  have hf (a b c : ℂ) : (a * b) * c = (a * c) * b := by ring
  simp_rw [hf _ (2⁻¹ : ℂ)]
  simp only [← Finset.sum_mul]
  rw [he]
  ring
end AimeOrbitProof.LowerGramTable
