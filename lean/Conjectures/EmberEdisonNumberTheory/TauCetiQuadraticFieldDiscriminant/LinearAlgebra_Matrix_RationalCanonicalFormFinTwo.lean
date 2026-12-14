import Conjectures.EmberEdisonNumberTheory.TauCetiQuadraticFieldDiscriminant.LinearAlgebra_Matrix_Commute
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.Trace
import Conjectures.EmberEdisonNumberTheory.TauCetiQuadraticFieldDiscriminant.LinearAlgebra_Matrix_Trace_FinTwo
import Mathlib.Tactic.LinearCombination

/-
SPDX-License-Identifier: Apache-2.0
Copyright 2026 The Tau Ceti contributors.
https://github.com/TauCetiProject/TauCeti/blob/d91980bdc255e6e50506be147ad9bcb88eb9fcc0/TauCeti/LinearAlgebra/Matrix/RationalCanonicalFormFinTwo.lean
-/

section

open Matrix

namespace TauCeti

 

section CommRing

variable {R : Type*} [CommRing R] (t d : R)




 
def companionFinTwo : Matrix (Fin 2) (Fin 2) R := !![0, -d; 1, t]

 
theorem companionFinTwo_def : companionFinTwo t d = !![0, -d; 1, t] := (rfl)

@[simp]
theorem det_companionFinTwo : (companionFinTwo t d).det = d := by
  simp [companionFinTwo, Matrix.det_fin_two_of]

@[simp]
theorem trace_companionFinTwo : (companionFinTwo t d).trace = t := by
  simp [companionFinTwo, Matrix.trace_fin_two_of]

 
theorem companionFinTwo_notMem_range_scalar [Nontrivial R] :
    companionFinTwo t d ∉ Set.range (Matrix.scalar (Fin 2)) := by
  rw [mem_range_scalar_fin_two_iff]
  rintro ⟨-, h10, -⟩
  simp [companionFinTwo] at h10

end CommRing

 

section Semiring

variable {R : Type*} [Semiring R] {M : Matrix (Fin 2) (Fin 2) R}


 
theorem exists_forall_mulVec_ne_smul (hM : M ∉ Set.range (Matrix.scalar (Fin 2))) :
    ∃ v : Fin 2 → R, ∀ c : R, M *ᵥ v ≠ c • v := by
  by_contra! hcon
  obtain ⟨a, ha⟩ := hcon ![1, 0]
  obtain ⟨b, hb⟩ := hcon ![0, 1]
  obtain ⟨c, hc⟩ := hcon ![1, 1]
  have ha1 : M 1 0 = 0 := by simpa [mulVec, dotProduct] using congrFun ha 1
  have hb0 : M 0 1 = 0 := by simpa [mulVec, dotProduct] using congrFun hb 0
  have hc0 : M 0 0 + M 0 1 = c := by simpa [mulVec, dotProduct] using congrFun hc 0
  have hc1 : M 1 0 + M 1 1 = c := by simpa [mulVec, dotProduct] using congrFun hc 1
  rw [hb0, add_zero] at hc0
  rw [ha1, zero_add] at hc1
  exact hM (mem_range_scalar_fin_two_iff.2 ⟨hb0, ha1, hc0.trans hc1.symm⟩)

end Semiring

 

section CommRing

variable {R : Type*} [CommRing R] {M : Matrix (Fin 2) (Fin 2) R}









 
theorem exists_det_ne_zero_mul_eq_mul_companionFinTwo
    (hM : M ∉ Set.range (Matrix.scalar (Fin 2))) :
    ∃ P : Matrix (Fin 2) (Fin 2) R,
      P.det ≠ 0 ∧ M * P = P * companionFinTwo M.trace M.det := by
  suffices ∃ v : Fin 2 → R, (of ![v, M *ᵥ v])ᵀ.det ≠ 0 by
    obtain ⟨v, hv⟩ := this
    have hCH : M *ᵥ (M *ᵥ v) = M.trace • (M *ᵥ v) - M.det • v := by
      rw [mulVec_mulVec, ← sq, sq_eq_trace_smul_sub_det_smul_one_fin_two, sub_mulVec,
        smul_mulVec, smul_mulVec, one_mulVec]
    refine ⟨_, hv, ext_col fun j => ?_⟩
    rw [col_mul_eq_mulVec_col, col_mul_eq_mulVec_col, mulVec_transpose]
    fin_cases j <;> simp [companionFinTwo, col_apply', hCH, sub_eq_neg_add]
  by_contra! h
  simp only [det_transpose, det_fin_two, of_apply, cons_val_zero, cons_val_one] at h
  have h10 : M 1 0 = 0 := by simpa [mulVec, dotProduct] using h ![1, 0]
  have h01 : M 0 1 = 0 := by simpa [mulVec, dotProduct] using h ![0, 1]
  have h11 : M 1 0 + M 1 1 - (M 0 0 + M 0 1) = 0 := by
    simpa [mulVec, dotProduct] using h ![1, 1]
  exact hM (mem_range_scalar_fin_two_iff.2 ⟨h01, h10, by linear_combination h10 - h01 - h11⟩)

end CommRing

end TauCeti
