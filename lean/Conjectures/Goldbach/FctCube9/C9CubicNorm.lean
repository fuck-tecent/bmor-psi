import Conjectures.Goldbach.FctCube9.C9CubicField
import Mathlib.RingTheory.Discriminant
import Mathlib.NumberTheory.NumberField.Discriminant.Defs
import Mathlib.RingTheory.Ideal.Norm.AbsNorm
open Polynomial NumberField Module
open scoped nonZeroDivisors
namespace FctCube9.PureCubic

noncomputable def pb : PowerBasis ℚ K := AdjoinRoot.powerBasis irr_FQ.ne_zero
theorem pb_gen : pb.gen = a := rfl
theorem dim : pb.dim = 3 := pb.finrank.symm.trans degree
noncomputable def basis3 : Basis (Fin 3) ℚ K := pb.basis.reindex (finCongr dim)
theorem basis3_apply (i:Fin 3) : basis3 i = a^i.val := by
  rw [basis3,Basis.reindex_apply,pb.basis_eq_pow,pb_gen]
  rfl

def N {R : Type*} [CommRing R] (u v w : R) :=
  u^3-3*u^2*v+9*u^2*w-18*u*v*w+36*u*w^2+6*v^3-18*v^2*w+36*w^3

def M (u v w : ℚ) : Matrix (Fin 3) (Fin 3) ℚ :=
  !![u,6*w,6*v-18*w; v,u,6*w; w,v-3*w,u-3*v+9*w]

theorem matrix_column (u v w : ℤ) (j : Fin 3) :
    basis3.equivFun (((u:K)+v*a+w*a^2)*basis3 j) = fun i => M u v w i j := by
  apply basis3.equivFun.symm.injective
  rw [LinearEquiv.symm_apply_apply,Basis.equivFun_symm_apply,Fin.sum_univ_three]
  fin_cases j <;> norm_num [M,basis3_apply,Algebra.smul_def]
  · linear_combination (w:K)*a_relation
  · linear_combination ((v:K)+w*(a-3))*a_relation

theorem mul_matrix (u v w : ℤ) :
    Algebra.leftMulMatrix basis3 ((u:K)+v*a+w*a^2) = M u v w := by
  ext i j
  rw [Algebra.leftMulMatrix_eq_repr_mul]
  exact congrFun (matrix_column u v w j) i

theorem norm_q (u v w : ℤ) :
    Algebra.norm ℚ ((u:K)+v*a+w*a^2) = (N u v w : ℤ) := by
  rw [Algebra.norm_eq_matrix_det basis3, mul_matrix,Matrix.det_fin_three]
  simp [N,M]
  ring

theorem norm_z (u v w : ℤ) :
    Algebra.norm ℤ ((u:𝓞 K)+v*A+w*A^2) = N u v w := by
  apply (IsFractionRing.injective ℤ ℚ)
  rw [← Algebra.norm_localization (Rₘ:=ℚ) (Sₘ:=K) ℤ (nonZeroDivisors ℤ)]
  simp only [map_add,map_mul,map_pow,map_intCast]
  exact norm_q u v w

theorem discr_power : Algebra.discr ℚ pb.basis = -324 := by
  have hq : minpoly ℚ a = X^3+C (3:ℚ)*X^2-C 6 := by
    rw [minpoly.isIntegrallyClosed_eq_field_fractions' ℚ (integral_b a_relation), minpoly_b a_relation]
    rw [F,Polynomial.map_sub,Polynomial.map_add,Polynomial.map_mul,Polynomial.map_pow,Polynomial.map_pow,Polynomial.map_X,Polynomial.map_C,Polynomial.map_C]; norm_num
  have hh : aeval a (minpoly ℚ a).derivative = (6:K)*a+3*a^2 := by
    rw [hq,derivative_sub,derivative_add,derivative_C_mul,derivative_X_pow,derivative_X_pow,derivative_C]
    norm_num
    ring
  have hn : Algebra.norm ℚ ((6:K)*a+3*a^2) = 324 := by
    simpa [N] using norm_q 0 6 3
  rw [Algebra.discr_powerBasis_eq_norm,degree,pb_gen,hh,hn]
  norm_num



end FctCube9.PureCubic
