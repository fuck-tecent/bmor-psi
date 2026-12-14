import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.LinearAlgebra.Matrix.Trace
import Conjectures.EmberEdisonNumberTheory.TauCetiQuadraticFieldDiscriminant.LinearAlgebra_Matrix_Module

/-
SPDX-License-Identifier: Apache-2.0
Copyright 2026 The Tau Ceti contributors.
https://github.com/TauCetiProject/TauCeti/blob/d91980bdc255e6e50506be147ad9bcb88eb9fcc0/TauCeti/LinearAlgebra/Matrix/Adjugate/Basic.lean
-/

section

namespace Matrix

variable {R : Type*} [CommRing R]

 
@[simp]
theorem adjugate_mul_self_eq_one_iff_det_eq_one {n : Type*} [Fintype n] [DecidableEq n]
    (A : Matrix n n R) :
    Matrix.adjugate A * A = 1 ↔ A.det = 1 := by
  rw [adjugate_mul]
  refine ⟨fun h ↦ ?_, fun h ↦ by rw [h, one_smul]⟩
  cases isEmpty_or_nonempty n
  · simp
  · inhabit n
    simpa using congr($h default default)

 
theorem adjugate_eq_det_smul_of_mul_eq_one {n : Type*} [Fintype n] [DecidableEq n]
    {A B : Matrix n n R} (h : A * B = 1) : A.adjugate = A.det • B := by
  rw [← Matrix.mul_one A.adjugate, ← h, ← Matrix.mul_assoc, adjugate_mul, Matrix.smul_mul,
    Matrix.one_mul]


 
theorem det_smul_eq_zero_of_sum_smul_eq_zero {ι M : Type*} [Fintype ι] [DecidableEq ι]
    [AddCommMonoid M] [Module R M] (A : Matrix ι ι R) {v : ι → M}
    (hv : ∀ i, ∑ j, A i j • v j = 0) (k : ι) : A.det • v k = 0 := by
  calc A.det • v k = ∑ j, (A.adjugate * A) k j • v j := by
        simp [adjugate_mul, Matrix.smul_apply, Matrix.one_apply, ite_smul]
    _ = ∑ i, A.adjugate k i • ∑ j, A i j • v j := Matrix.sum_mul_apply_smul A.adjugate A v k
    _ = 0 := by simp [hv]


 
theorem mul_eq_smul_one_comm {n : Type*} [Fintype n] [DecidableEq n] {A B : Matrix n n R} {c : R}
    (hc : c ∈ nonZeroDivisors R) : A * B = c • 1 ↔ B * A = c • 1 := by
  suffices key : ∀ A B : Matrix n n R, A * B = c • 1 → B * A = c • 1 from ⟨key A B, key B A⟩
  intro A B h
  
  have hdet : IsLeftRegular A.det := by
    have hBA : B.det * A.det = c ^ Fintype.card n := by
      rw [mul_comm, ← det_mul, h, det_smul, det_one, mul_one]
    exact .of_mul (hBA ▸ (isRegular_iff_mem_nonZeroDivisors.mpr hc).left.pow _)
  apply (isRegular_of_isLeftRegular_det hdet).left
  simp only [← Matrix.mul_assoc, h, Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul,
    Matrix.mul_one]




 
theorem mul_mul_transpose_eq_of_mul_eq_smul_one {ι κ : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype κ] [DecidableEq κ] {c : R} (hc : c ∈ nonZeroDivisors R) {P : Matrix κ ι R}
    {P' : Matrix ι κ R} {B₁ D₁ : Matrix ι ι R} {B₂ D₂ : Matrix κ κ R} (hPP' : P * P' = 1)
    (hG : B₁ = Pᵀ * B₂ * P) (h₁ : B₁ * D₁ = c • 1) (h₂ : B₂ * D₂ = c • 1) :
    P' * D₂ * P'ᵀ = D₁ := by
  have hHG := (mul_eq_smul_one_comm hc).mp h₁
  have hcancel {X Y : Matrix ι ι R} (h : c • X = c • Y) : X = Y :=
    (isRegular_iff_mem_nonZeroDivisors.mpr hc).left.matrix h
  
  have hQ : D₁ * Pᵀ * B₂ = c • P' := by
    calc D₁ * Pᵀ * B₂ = D₁ * Pᵀ * B₂ * (P * P') := by rw [hPP', Matrix.mul_one]
      _ = D₁ * B₁ * P' := by rw [hG]; simp only [Matrix.mul_assoc]
      _ = c • P' := by rw [hHG, Matrix.smul_mul, Matrix.one_mul]
  have hP'P : P' * P = 1 := hcancel <| by
    rw [← Matrix.smul_mul, ← hQ, ← hHG, hG]
    simp only [Matrix.mul_assoc]
  refine hcancel ?_
  calc c • (P' * D₂ * P'ᵀ)
      = D₁ * Pᵀ * (B₂ * D₂) * P'ᵀ := by
        rw [← Matrix.smul_mul, ← Matrix.smul_mul, ← hQ]
        simp only [Matrix.mul_assoc]
    _ = c • D₁ := by
        rw [h₂, Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul, Matrix.mul_assoc,
          ← Matrix.transpose_mul, hP'P, Matrix.transpose_one, Matrix.mul_one]



 
theorem sum_det_updateRow_eq_trace_adjugate_mul {n : Type*} [Fintype n] [DecidableEq n]
    (A B : Matrix n n R) : ∑ i, (A.updateRow i (B i)).det = (adjugate A * B).trace := by
  simp only [← cramer_transpose_apply, cramer_eq_adjugate_mulVec, ← adjugate_transpose, trace,
    diag_apply, Matrix.mul_apply, mulVec, dotProduct, transpose_apply]
  exact Finset.sum_comm



 
theorem sum_det_updateCol_eq_trace_adjugate_mul {n : Type*} [Fintype n] [DecidableEq n]
    (A B : Matrix n n R) : ∑ j, (A.updateCol j fun i ↦ B i j).det = (adjugate A * B).trace := by
  simp only [← cramer_apply, cramer_eq_adjugate_mulVec, trace, diag_apply, Matrix.mul_apply, mulVec,
    dotProduct]

end Matrix
