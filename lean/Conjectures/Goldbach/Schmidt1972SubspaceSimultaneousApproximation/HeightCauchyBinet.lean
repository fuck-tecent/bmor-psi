import Conjectures.Goldbach.Schmidt1972SubspaceSimultaneousApproximation.HeightRowSpace
import Mathlib.Analysis.RCLike.Basic
import Mathlib.LinearAlgebra.Dual.Basis

/-
Copyright (c) 2026 Ralf Stephan. All rights reserved.
Authors: Ralf Stephan
Released under the Apache License, Version 2.0. The complete license is included
at lean/Migrated/abc/.lean-packages/mathlib/LICENSE in this repository.
Modified for the Goldbach 4.36 toolchain from the following source revision.
https://github.com/rwst/Subspace-Theorems/tree/d12aa25a9725e8d28c1bfc018c664b7ceb8d35c5
-/

-- Adapted from ArithmeticHeights.CauchyBinet
section

namespace exteriorPower
end exteriorPower
section Scope2
open exteriorPower

open Matrix Module

section Dual

variable {R : Type*} [CommRing R] {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem Pi.basisFun_toDual_apply (x y : ι → R) :
    (Pi.basisFun R ι).toDual x y = x ⬝ᵥ y := by
  conv_lhs => rw [← (Pi.basisFun R ι).sum_repr y]
  rw [map_sum]
  simp only [map_smul, Basis.toDual_apply_left, Pi.basisFun_repr, smul_eq_mul, dotProduct]
  exact Finset.sum_congr rfl fun i _ ↦ mul_comm _ _

end Dual

section Basis

variable {R : Type*} [CommRing R] {ι : Type*} [Finite ι] [LinearOrder ι]

private lemma exteriorPower.pairingDual_map_toDual_basis (k : ℕ) (s : Set.powersetCard ι k)
    (y : ⋀[R]^k (ι → R)) :
    pairingDual R (ι → R) k
        (map k (Pi.basisFun R ι).toDual ((Pi.basisFun R ι).exteriorPower k s)) y
      = ((Pi.basisFun R ι).exteriorPower k).repr y s := by
  rw [basis_apply, map_apply_ιMulti_family,
    show (Pi.basisFun R ι).toDual ∘ (Pi.basisFun R ι) = (Pi.basisFun R ι).coord from
      funext fun i ↦ Basis.coe_toDual_self _ i, basis_repr_apply]
  rfl

end Basis

section CauchyBinet

variable {R : Type*} [CommRing R] {ι : Type*} [Fintype ι] [LinearOrder ι] {k : ℕ}

private lemma exteriorPower.pairingDual_map_toDual (k : ℕ) (x y : ⋀[R]^k (ι → R)) :
    pairingDual R (ι → R) k (map k (Pi.basisFun R ι).toDual x) y
      = ∑ s : Set.powersetCard ι k, ((Pi.basisFun R ι).exteriorPower k).repr x s *
          ((Pi.basisFun R ι).exteriorPower k).repr y s := by
  conv_lhs => rw [← ((Pi.basisFun R ι).exteriorPower k).sum_repr x]
  rw [map_sum, map_sum, LinearMap.sum_apply]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  rw [map_smul, map_smul, LinearMap.smul_apply, pairingDual_map_toDual_basis, smul_eq_mul]

theorem exteriorPower.sum_plucker_mul_plucker (k : ℕ) (v w : Fin k → (ι → R)) :
    ∑ s : Set.powersetCard ι k, plucker k v s * plucker k w s
      = (Matrix.of fun i j ↦ v i ⬝ᵥ w j).det := by
  have h := pairingDual_map_toDual k (ιMulti R k v) (ιMulti R k w)
  rw [map_apply_ιMulti, pairingDual_ιMulti_ιMulti] at h
  simp only [plucker, Basis.equivFun_apply]
  rw [← h]
  simp only [Function.comp_apply, Pi.basisFun_toDual_apply]
  rw [← Matrix.det_transpose (Matrix.of fun i j ↦ v i ⬝ᵥ w j)]
  rfl

theorem exteriorPower.plucker_map {S : Type*} [CommRing S] (f : R →+* S) (k : ℕ) (v : Fin k → (ι → R))
    (s : Set.powersetCard ι k) : plucker k (fun i ↦ f ∘ v i) s = f (plucker k v s) := by
  rw [plucker_apply, plucker_apply, RingHom.map_det]
  rfl

end CauchyBinet

end Scope2

namespace Matrix
end Matrix
section Scope71
open Matrix

open Module exteriorPower

section CauchyBinet

variable {R : Type*} [CommRing R] {ι : Type*} [Fintype ι] [LinearOrder ι] {m : ℕ}

theorem Matrix.plucker_row_map {S : Type*} [CommRing S] (f : R →+* S) (A : Matrix (Fin m) ι R)
    (s : Set.powersetCard ι m) : plucker m (A.map f).row s = f (plucker m A.row s) :=
  plucker_map f m A.row s

theorem Matrix.det_mul_transpose_eq_sum_plucker (A B : Matrix (Fin m) ι R) :
    (A * Bᵀ).det = ∑ s : Set.powersetCard ι m, plucker m A.row s * plucker m B.row s :=
  (sum_plucker_mul_plucker m A.row B.row).symm

theorem Matrix.det_mul_eq_sum_plucker (A : Matrix (Fin m) ι R) (B : Matrix ι (Fin m) R) :
    (A * B).det = ∑ s : Set.powersetCard ι m, plucker m A.row s * plucker m B.col s := by
  conv_lhs => rw [← Matrix.transpose_transpose B]
  exact (sum_plucker_mul_plucker m A.row Bᵀ.row).symm

theorem Matrix.det_mul_transpose_eq_sum_det_submatrix (A B : Matrix (Fin m) ι R) :
    (A * Bᵀ).det = ∑ s : Set.powersetCard ι m,
      (A.submatrix id ((s : Finset ι).orderEmbOfFin (Set.powersetCard.card_eq s))).det *
        (B.submatrix id ((s : Finset ι).orderEmbOfFin (Set.powersetCard.card_eq s))).det := by
  rw [det_mul_transpose_eq_sum_plucker]
  exact Finset.sum_congr rfl fun s _ ↦ by
    rw [plucker_row_eq_det_submatrix, plucker_row_eq_det_submatrix]

theorem Matrix.det_mul_eq_sum_det_submatrix (A : Matrix (Fin m) ι R) (B : Matrix ι (Fin m) R) :
    (A * B).det = ∑ s : Set.powersetCard ι m,
      (A.submatrix id ((s : Finset ι).orderEmbOfFin (Set.powersetCard.card_eq s))).det *
        (B.submatrix ((s : Finset ι).orderEmbOfFin (Set.powersetCard.card_eq s)) id).det := by
  rw [det_mul_eq_sum_plucker]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  rw [plucker_row_eq_det_submatrix, show B.col = Bᵀ.row from rfl, plucker_row_eq_det_submatrix,
    ← Matrix.det_transpose (B.submatrix _ id), Matrix.transpose_submatrix]

end CauchyBinet

section Gram

variable {R : Type*} [CommRing R] {ι : Type*} [Fintype ι] [LinearOrder ι] {m : ℕ}

theorem Matrix.det_mul_transpose_self_eq_sum_sq (A : Matrix (Fin m) ι R) :
    (A * Aᵀ).det = ∑ s : Set.powersetCard ι m, plucker m A.row s ^ 2 := by
  rw [det_mul_transpose_eq_sum_plucker]
  exact Finset.sum_congr rfl fun s _ ↦ (sq _).symm

variable {S : Type*} [CommRing S] [LinearOrder S] [IsStrictOrderedRing S]

theorem Matrix.det_mul_transpose_self_nonneg (A : Matrix (Fin m) ι S) : 0 ≤ (A * Aᵀ).det := by
  rw [det_mul_transpose_self_eq_sum_sq]
  exact Finset.sum_nonneg fun s _ ↦ sq_nonneg _

variable {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

theorem Matrix.det_mul_transpose_self_eq_zero_iff (A : Matrix (Fin m) ι K) :
    (A * Aᵀ).det = 0 ↔ ¬ LinearIndependent K A.row := by
  rw [det_mul_transpose_self_eq_sum_sq, ← plucker_eq_zero_iff m A.row,
    Finset.sum_eq_zero_iff_of_nonneg fun s _ ↦ sq_nonneg _]
  simp [funext_iff]

theorem Matrix.det_mul_transpose_self_pos_iff (A : Matrix (Fin m) ι K) :
    0 < (A * Aᵀ).det ↔ LinearIndependent K A.row :=
  ⟨fun h ↦ by
    by_contra hA
    exact h.ne' ((det_mul_transpose_self_eq_zero_iff A).2 hA),
   fun hA ↦ lt_of_le_of_ne (det_mul_transpose_self_nonneg A)
    (Ne.symm fun h ↦ (det_mul_transpose_self_eq_zero_iff A).1 h hA)⟩

theorem Matrix.linearIndependent_row_iff_det_mul_transpose_self_ne_zero (A : Matrix (Fin m) ι K) :
    LinearIndependent K A.row ↔ (A * Aᵀ).det ≠ 0 :=
  ⟨fun hA h ↦ (det_mul_transpose_self_eq_zero_iff A).1 h hA,
   fun h ↦ not_not.1 fun hA ↦ h ((det_mul_transpose_self_eq_zero_iff A).2 hA)⟩

end Gram

section Star

variable {R : Type*} [CommRing R] [StarRing R] {ι : Type*} [Fintype ι] [LinearOrder ι] {m : ℕ}

theorem Matrix.det_mul_conjTranspose_self_eq_sum (A : Matrix (Fin m) ι R) :
    (A * Aᴴ).det =
      ∑ s : Set.powersetCard ι m, plucker m A.row s * star (plucker m A.row s) := by
  rw [show Aᴴ = (A.map (starRingEnd R))ᵀ from rfl, det_mul_transpose_eq_sum_plucker]
  exact Finset.sum_congr rfl fun s _ ↦ by rw [plucker_row_map]; rfl

variable {K : Type*} [RCLike K]

theorem Matrix.det_mul_conjTranspose_self_eq_sum_sq_norm (A : Matrix (Fin m) ι K) :
    (A * Aᴴ).det = ((∑ s : Set.powersetCard ι m, ‖plucker m A.row s‖ ^ 2 : ℝ) : K) := by
  rw [det_mul_conjTranspose_self_eq_sum]
  push_cast
  exact Finset.sum_congr rfl fun s _ ↦ RCLike.mul_conj _

end Star

end Scope71

namespace NumberField.InfinitePlace
end NumberField.InfinitePlace
section Scope174
open NumberField.InfinitePlace

open Matrix exteriorPower

variable {K : Type*} [Field K] {ι : Type*} [Fintype ι] [LinearOrder ι] {m : ℕ}

theorem NumberField.InfinitePlace.det_map_embedding_mul_conjTranspose_self (v : InfinitePlace K) (A : Matrix (Fin m) ι K) :
    ((A.map v.embedding) * (A.map v.embedding)ᴴ).det
      = ((∑ s : Set.powersetCard ι m, v (plucker m A.row s) ^ 2 : ℝ) : ℂ) := by
  rw [Matrix.det_mul_conjTranspose_self_eq_sum_sq_norm]
  exact congrArg _ (Finset.sum_congr rfl fun s _ ↦ by
    rw [Matrix.plucker_row_map, norm_embedding_eq])

end Scope174

section Examples

open Matrix exteriorPower

example : (∑ s : Set.powersetCard (Fin 3) 2,
    plucker 2 (Matrix.of ![![1, 0, 2], ![0, 1, 3]] : Matrix (Fin 2) (Fin 3) ℚ).row s ^ 2) = 14 := by
  rw [← Matrix.det_mul_transpose_self_eq_sum_sq, Matrix.det_fin_two]
  norm_num [Matrix.mul_apply, Fin.sum_univ_succ]

example : ((Matrix.of ![![1, 0, 2], ![0, 1, 3]] : Matrix (Fin 2) (Fin 3) ℚ)ᵀ *
    (Matrix.of ![![1, 0, 2], ![0, 1, 3]] : Matrix (Fin 2) (Fin 3) ℚ)).det = 0 := by
  rw [Matrix.det_fin_three]
  norm_num [Matrix.mul_apply, Fin.sum_univ_succ]

example {R : Type*} [CommRing R] {ι : Type*} [Fintype ι] [LinearOrder ι] {m : ℕ}
    (A B : Matrix (Fin m) ι R) (C : Matrix (Fin m) ι ℂ) :
    (A * Bᵀ).det = ∑ s : Set.powersetCard ι m, plucker m A.row s * plucker m B.row s ∧
      (A * Aᵀ).det = ∑ s : Set.powersetCard ι m, plucker m A.row s ^ 2 ∧
      (C * Cᴴ).det = ((∑ s : Set.powersetCard ι m, ‖plucker m C.row s‖ ^ 2 : ℝ) : ℂ) :=
  ⟨Matrix.det_mul_transpose_eq_sum_plucker A B, Matrix.det_mul_transpose_self_eq_sum_sq A,
    Matrix.det_mul_conjTranspose_self_eq_sum_sq_norm C⟩

end Examples

end
