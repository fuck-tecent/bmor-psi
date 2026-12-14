import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Data.Matrix.Block
import Mathlib.RingTheory.Polynomial.Resultant.Basic

namespace B1GaussDet

def findPivot {F : Type*} [Field F] [DecidableEq F] {n : ℕ} (col : Fin n → F) : Option (Fin n) :=
  (List.finRange n).find? fun i => decide (col i ≠ 0)

theorem findPivot_none {F : Type*} [Field F] [DecidableEq F] {n : ℕ} (col : Fin n → F)
    (h : findPivot col = none) (i : Fin n) : col i = 0 := by
  have h1 := List.find?_eq_none.mp h i (List.mem_finRange i)
  simpa using h1

theorem findPivot_some {F : Type*} [Field F] [DecidableEq F] {n : ℕ} (col : Fin n → F) (p : Fin n)
    (h : findPivot col = some p) : col p ≠ 0 := by
  have h1 := List.find?_some h
  simpa using h1

def gaussDet {F : Type*} [Field F] [DecidableEq F] : (n : ℕ) → (Fin n → Fin n → F) → F
  | 0, _ => 1
  | n + 1, M =>
    match findPivot (fun i => M i 0) with
    | none => 0
    | some p =>
      let piv := M p 0
      let sgn : F := if p.val = 0 then 1 else -1
      let M' : Fin (n + 1) → Fin (n + 1) → F := fun i j =>
        M (Equiv.swap (0 : Fin (n + 1)) p i) j
      let sub : Fin n → Fin n → F := fun i j =>
        M' i.succ j.succ - (M' i.succ 0 * piv⁻¹) * M' 0 j.succ
      sgn * piv * gaussDet n sub

theorem gaussDet_eq_det {F : Type*} [Field F] [DecidableEq F] :
    ∀ (n : ℕ) (M : Fin n → Fin n → F), gaussDet n M = (Matrix.of M).det
  | 0, M => by simp [gaussDet]
  | n + 1, M => by
    unfold gaussDet
    cases hp : findPivot (fun i => M i 0) with
    | none =>
      symm
      apply Matrix.det_eq_zero_of_column_eq_zero (0 : Fin (n + 1))
      intro i
      exact findPivot_none (fun k => M k 0) hp i
    | some p =>
      have hpiv : M p 0 ≠ 0 := findPivot_some (fun k => M k 0) p hp
      let σ : Equiv.Perm (Fin (n + 1)) := Equiv.swap 0 p
      let M' : Matrix (Fin (n + 1)) (Fin (n + 1)) F := Matrix.of fun i j => M (σ i) j
      have hM'det : M'.det = (Equiv.Perm.sign σ : F) * (Matrix.of M).det := by
        change ((Matrix.of M).submatrix σ id).det = _
        rw [← Matrix.det_transpose ((Matrix.of M).submatrix σ id),
            Matrix.transpose_submatrix, Matrix.det_permute' σ (Matrix.of M).transpose,
            Matrix.det_transpose]
      have hsgn : (if p.val = 0 then (1 : F) else -1) = (Equiv.Perm.sign σ : F) := by
        by_cases h0 : p = 0
        · subst h0; simp [σ]
        · have hv : p.val ≠ 0 := fun h => h0 (Fin.ext h)
          have hne : (0 : Fin (n + 1)) ≠ p := Ne.symm h0
          simp [σ, hv, Equiv.Perm.sign_swap hne]
      have hsgn_sq : (Equiv.Perm.sign σ : F) * (Equiv.Perm.sign σ : F) = 1 := by
        rw [← hsgn]; split_ifs <;> norm_num
      let E : Matrix (Fin (n + 1)) (Fin (n + 1)) F := Matrix.of fun i j =>
        if i = j then 1 else if j = 0 then -(M' i 0 * (M p 0)⁻¹) else 0
      have hEt_tri : E.transpose.BlockTriangular id := by
        intro i j hij
        have hne : j ≠ i := ne_of_lt hij
        have hi0 : i ≠ 0 := by
          intro h; subst h; exact Nat.not_lt_zero j.val hij
        simp [E, hne, hi0]
      have hE_det : E.det = 1 := by
        rw [← Matrix.det_transpose E, Matrix.det_of_isUpperTriangular hEt_tri]
        apply Finset.prod_eq_one
        intro i _; simp [E]
      let N : Matrix (Fin (n + 1)) (Fin (n + 1)) F := E * M'
      have hN_det : N.det = M'.det := by
        rw [Matrix.det_mul, hE_det, one_mul]
      have hM'00 : M' 0 0 = M p 0 := by simp [M', σ]
      have hN0 : ∀ j, N 0 j = M' 0 j := by
        intro j
        simp only [N, Matrix.mul_apply]
        rw [Finset.sum_eq_single (0 : Fin (n + 1))]
        · simp [E]
        · intro k _ hk; simp [E, hk, hk.symm]
        · intro h; exact absurd (Finset.mem_univ _) h
      have hNsucc : ∀ (i : Fin n) (j : Fin (n + 1)),
          N i.succ j = M' i.succ j - (M' i.succ 0 * (M p 0)⁻¹) * M' 0 j := by
        intro i j
        simp only [N, Matrix.mul_apply]
        rw [Fin.sum_univ_succ]
        have htail :
            ∑ k : Fin n, E i.succ k.succ * M' k.succ j = M' i.succ j := by
          rw [Finset.sum_eq_single i]
          · simp [E]
          · intro k _ hk
            have hne : i.succ ≠ k.succ := fun h => hk (Fin.succ_injective _ h).symm
            simp [E, hne, Fin.succ_ne_zero]
          · intro h; exact absurd (Finset.mem_univ _) h
        rw [htail]
        have h0 : E i.succ 0 = -(M' i.succ 0 * (M p 0)⁻¹) := by
          simp [E, Fin.succ_ne_zero]
        rw [h0]
        ring
      have hN_col0 : ∀ i : Fin n, N i.succ 0 = 0 := by
        intro i
        rw [hNsucc i 0, hM'00, mul_assoc, inv_mul_cancel₀ hpiv, mul_one, sub_self]
      have hN_expand : N.det = M p 0 * (Matrix.of fun (i j : Fin n) =>
          M' i.succ j.succ - (M' i.succ 0 * (M p 0)⁻¹) * M' 0 j.succ).det := by
        rw [Matrix.det_succ_column_zero N, Fin.sum_univ_succ]
        have hzero : ∑ i : Fin n,
            (-1 : F) ^ (i.succ : ℕ) * N i.succ 0 * (N.submatrix i.succ.succAbove Fin.succ).det = 0 := by
          apply Finset.sum_eq_zero; intro i _; simp [hN_col0 i]
        rw [hzero, add_zero]
        simp only [Fin.val_zero, pow_zero, one_mul, hN0 0, hM'00]
        congr 1
        apply congrArg Matrix.det
        ext i j
        simp [Matrix.submatrix_apply, Fin.succAbove_zero, hNsucc]
      dsimp only
      rw [gaussDet_eq_det n, hsgn, mul_assoc]
      have hdet : M p 0 * (Matrix.of fun (i j : Fin n) =>
          M ((Equiv.swap 0 p) i.succ) j.succ -
            M ((Equiv.swap 0 p) i.succ) 0 * (M p 0)⁻¹ * M ((Equiv.swap 0 p) 0) j.succ).det =
          (Equiv.Perm.sign σ : F) * (Matrix.of M).det := by
        simpa only [M', σ, Matrix.of_apply] using hN_expand.symm.trans (hN_det.trans hM'det)
      rw [hdet, ← mul_assoc, hsgn_sq, one_mul]

end B1GaussDet
