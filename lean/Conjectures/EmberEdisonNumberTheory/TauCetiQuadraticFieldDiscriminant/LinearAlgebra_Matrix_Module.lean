import Mathlib.LinearAlgebra.Matrix.Module
import Mathlib.LinearAlgebra.Matrix.ToLin

/-
SPDX-License-Identifier: Apache-2.0
Copyright 2026 The Tau Ceti contributors.
https://github.com/TauCetiProject/TauCeti/blob/d91980bdc255e6e50506be147ad9bcb88eb9fcc0/TauCeti/LinearAlgebra/Matrix/Module.lean
-/

section

open scoped Matrix.Module

namespace TauCeti



 
theorem eq_zero_of_isUnit_one_sub_of_forall_eq_sum_smul {A : Type*} [Ring A] {n : Type*}
    [Fintype n] [DecidableEq n] {P : Type*} [AddCommGroup P] [Module A P]
    {B : Matrix n n A} (hU : IsUnit (1 - B))
    {y : n → P} (hy : ∀ i, y i = ∑ j, B i j • y j) : y = 0 := by
  refine hU.smul_eq_zero.mp ?_
  rw [sub_smul, one_smul, sub_eq_zero]
  ext i
  rw [Matrix.Module.smul_apply, ← hy i]

end TauCeti

 
theorem Matrix.sum_mul_apply_smul {R M ι κ μ : Type*} [Semiring R] [AddCommMonoid M]
    [Module R M] [Fintype ι] [Fintype κ] (B : Matrix μ κ R) (A : Matrix κ ι R) (v : ι → M)
    (j : μ) : ∑ l, (B * A) j l • v l = ∑ i, B j i • ∑ l, A i l • v l := by
  simp_rw [Matrix.mul_apply, Finset.sum_smul, Finset.smul_sum, smul_smul]
  exact Finset.sum_comm

namespace Matrix.Module

variable {R ι : Type*} [CommRing R] [Fintype ι] [DecidableEq ι]

 
theorem lsmul_eq_toLinAlgEquiv' :
    (Algebra.lsmul R R (ι → R) : Matrix ι ι R →ₐ[R] _) =
      Matrix.toLinAlgEquiv'.toAlgHom := by
  ext a v i
  simp [Matrix.Module.smul_apply, Matrix.mulVec, dotProduct]

 
theorem lsmul_bijective :
    Function.Bijective (Algebra.lsmul R R (ι → R) : Matrix ι ι R →ₐ[R] _) := by
  rw [lsmul_eq_toLinAlgEquiv']
  exact Matrix.toLinAlgEquiv'.bijective

end Matrix.Module
