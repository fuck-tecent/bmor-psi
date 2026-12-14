import Mathlib.LinearAlgebra.Dual.Defs
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.LinearAlgebra.Pi
import Mathlib.RingTheory.Norm.Basic
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.ToLin

/-
Copyright (c) 2026 Ralf Stephan. All rights reserved.
Authors: Ralf Stephan
Released under the Apache License, Version 2.0. The complete license is included
at lean/Migrated/abc/.lean-packages/mathlib/LICENSE in this repository.
Modified for the Goldbach 4.36 toolchain from the following source revision.
https://github.com/rwst/Subspace-Theorems/tree/d12aa25a9725e8d28c1bfc018c664b7ceb8d35c5
-/

-- Adapted from DiophantineApproximation.FormBaseChange
section

open Matrix Module

namespace Module.Dual

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
variable {F E : Type*} [CommRing F] [CommRing E]

theorem eq_sum_coeff (M : Dual F (ι → F)) (x : ι → F) :
    M x = ∑ j, M (Pi.single j 1) * x j := by
  rw [LinearMap.pi_apply_eq_sum_univ M x]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [smul_eq_mul, mul_comm]
  congr 2
  funext k
  simp [Pi.single_apply, eq_comm]

def compRingHom (M : Dual F (ι → F)) (f : F →+* E) : Dual E (ι → E) :=
  ∑ j, f (M (Pi.single j 1)) • (LinearMap.proj j : Dual E (ι → E))

theorem compRingHom_apply (M : Dual F (ι → F)) (f : F →+* E) (z : ι → E) :
    M.compRingHom f z = ∑ j, f (M (Pi.single j 1)) * z j := by
  simp [compRingHom]

@[simp] theorem compRingHom_single (M : Dual F (ι → F)) (f : F →+* E) (j : ι) :
    M.compRingHom f (Pi.single j 1) = f (M (Pi.single j 1)) := by
  rw [compRingHom_apply, Finset.sum_eq_single j (fun b _ hb ↦ by
    rw [Pi.single_eq_of_ne hb, mul_zero]) (fun h ↦ absurd (Finset.mem_univ j) h),
    Pi.single_eq_same, mul_one]

theorem compRingHom_comp (M : Dual F (ι → F)) (f : F →+* E) (x : ι → F) :
    M.compRingHom f (fun i ↦ f (x i)) = f (M x) := by
  rw [compRingHom_apply, eq_sum_coeff M x, map_sum]
  exact Finset.sum_congr rfl fun j _ ↦ by rw [map_mul]

theorem compRingHom_compRingHom {E' : Type*} [CommRing E'] (M : Dual F (ι → F)) (f : F →+* E)
    (g : E →+* E') : (M.compRingHom f).compRingHom g = M.compRingHom (g.comp f) := by
  refine LinearMap.ext fun z ↦ ?_
  rw [compRingHom_apply, compRingHom_apply]
  exact Finset.sum_congr rfl fun j _ ↦ by rw [compRingHom_single]; rfl

section Field

variable {F E : Type*} [Field F] [Field E]

def coeffMatrix (L : ι → Dual F (ι → F)) : Matrix ι ι F :=
  Matrix.of fun i j ↦ L i (Pi.single j 1)

theorem sum_smul_eq_zero_iff (L : ι → Dual F (ι → F)) (c : ι → F) :
    ∑ i, c i • L i = 0 ↔ ∑ i, c i • coeffMatrix L i = 0 := by
  constructor
  · intro h
    funext j
    have := congrFun (congrArg (fun (M : Dual F (ι → F)) ↦ (M : (ι → F) → F)) h) (Pi.single j 1)
    simpa [coeffMatrix, Finset.sum_apply] using this
  · intro h
    refine LinearMap.ext fun z ↦ ?_
    have hz : ∀ j, ∑ i, c i * L i (Pi.single j 1) = 0 := fun j ↦ by
      have := congrFun h j
      simpa [coeffMatrix, Finset.sum_apply] using this
    simp only [LinearMap.zero_apply]
    calc (∑ i, c i • L i) z = ∑ i, c i * L i z := by simp [Finset.sum_apply]
      _ = ∑ i, c i * ∑ j, L i (Pi.single j 1) * z j := by
          exact Finset.sum_congr rfl fun i _ ↦ by rw [eq_sum_coeff (L i) z]
      _ = ∑ j, (∑ i, c i * L i (Pi.single j 1)) * z j := by
          simp_rw [Finset.mul_sum, Finset.sum_mul, ← mul_assoc]
          exact Finset.sum_comm
      _ = 0 := by simp [hz]

theorem linearIndependent_iff_isUnit_coeffMatrix (L : ι → Dual F (ι → F)) :
    LinearIndependent F L ↔ IsUnit (coeffMatrix L) := by
  rw [← Matrix.linearIndependent_rows_iff_isUnit, Fintype.linearIndependent_iff,
    Fintype.linearIndependent_iff]
  exact forall_congr' fun c ↦ imp_congr_left (sum_smul_eq_zero_iff L c)

theorem linearIndependent_compRingHom {L : ι → Dual F (ι → F)} (hL : LinearIndependent F L)
    (f : F →+* E) : LinearIndependent E fun i ↦ (L i).compRingHom f := by
  rw [linearIndependent_iff_isUnit_coeffMatrix] at hL ⊢
  have hmap : coeffMatrix (fun i ↦ (L i).compRingHom f) = (coeffMatrix L).map f := by
    ext i j
    simp [coeffMatrix, compRingHom_single]
  have hdet : ((coeffMatrix L).map f).det = f (coeffMatrix L).det := by
    rw [← RingHom.mapMatrix_apply, ← RingHom.map_det]
  rw [hmap, Matrix.isUnit_iff_isUnit_det, hdet]
  rw [Matrix.isUnit_iff_isUnit_det] at hL
  exact hL.map f

end Field

end Module.Dual

-- Adapted from ArithmeticHeights.NormProd
section

open Module Matrix

theorem Algebra.norm_prod {R : Type*} [CommRing R] {A B : Type*} [CommRing A] [CommRing B]
    [Algebra R A] [Algebra R B] [Module.Free R A] [Module.Finite R A] [Module.Free R B]
    [Module.Finite R B] (x : A × B) :
    Algebra.norm R x = Algebra.norm R x.1 * Algebra.norm R x.2 := by
  have h : (LinearMap.mul R (A × B)) x
      = LinearMap.prodMap (LinearMap.mul R A x.1) (LinearMap.mul R B x.2) :=
    LinearMap.ext fun _ ↦ rfl
  rw [Algebra.norm_apply, Algebra.norm_apply, Algebra.norm_apply, show
    (Algebra.lmul R (A × B)) x = (LinearMap.mul R (A × B)) x from rfl, h, LinearMap.det_prodMap]
  rfl

theorem Algebra.norm_pi {R : Type*} [CommRing R] {η : Type*} [Fintype η]
    {A : Type*} [CommRing A] [Algebra R A] [Module.Free R A] [Module.Finite R A]
    (x : η → A) : Algebra.norm R x = ∏ i, Algebra.norm R (x i) := by
  classical
  set b := Module.Free.chooseBasis R A with hb
  set B := Pi.basis (fun _ : η ↦ b) with hB
  set e : ((_ : η) × Module.Free.ChooseBasisIndex R A) ≃
      (Module.Free.ChooseBasisIndex R A × η) :=
    (Equiv.sigmaEquivProd η _).trans (Equiv.prodComm η _) with he
  have key : Algebra.leftMulMatrix B x
      = (Matrix.blockDiagonal (fun i ↦ Algebra.leftMulMatrix b (x i))).submatrix e e := by
    ext ⟨i, k⟩ ⟨j, l⟩
    rw [Algebra.leftMulMatrix_apply, Algebra.toMatrix_lmul' B x]
    simp only [Matrix.submatrix_apply, he, Equiv.trans_apply, Equiv.sigmaEquivProd_apply,
      Equiv.prodComm_apply, Prod.swap_prod_mk, Matrix.blockDiagonal_apply]
    rw [hB, Pi.basis_apply, Pi.basis_repr]
    by_cases h : i = j
    · subst h
      simp only [Pi.mul_apply, Pi.single_eq_same, Algebra.leftMulMatrix_apply,
        Algebra.toMatrix_lmul', ite_true]
    · simp [h]
  rw [Algebra.norm_eq_matrix_det B, key, Matrix.det_submatrix_equiv_self,
    Matrix.det_blockDiagonal]
  exact Finset.prod_congr rfl fun i _ ↦ (Algebra.norm_eq_matrix_det b (x i)).symm

end
