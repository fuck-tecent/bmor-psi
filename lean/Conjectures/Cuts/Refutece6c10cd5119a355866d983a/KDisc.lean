import Mathlib.NumberTheory.NumberField.ClassNumber
import Mathlib.NumberTheory.NumberField.Units.DirichletTheorem
import Mathlib.RingTheory.Polynomial.Eisenstein.Basic
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Tauto

/-
Adapted from helpscott/erdos-672-lean d0ccc2c54899f5123578501929eca24dfcf9ae2e
(Next672 and Step672; parts adapt openai/math d8a83e95f2784780115951f4e26343f0de305676, Apache-2.0,
and herakles-dev/erdos672-four-squares-lean 68adec55180c6103ac5511a5c91c84b25a5044f9, Apache-2.0).
SPDX-License-Identifier: Apache-2.0
Changes for Goldbach: port to v4.36.0, merge modules, use the accepted Oai14Beal modules.
-/

section

noncomputable section
namespace Next672.K6
open NumberField Module
open scoped NumberField nonZeroDivisors

open Polynomial
set_option maxHeartbeats 3600000 in
set_option maxRecDepth 100000 in
def poly : ℚ[X] := X^6-C (-3)

set_option maxHeartbeats 3600000 in
set_option maxRecDepth 100000 in
instance polynomial_irred : Fact (Irreducible poly) := by
  have h := monic_X_pow_sub_C (-3:ℤ) (by decide : 6≠0)
  have e := degree_X_pow_sub_C (by decide : 0<6) (-3:ℤ)
  have g : Irreducible ((X:ℤ[X])^6-C (-3)) := by
    apply Polynomial.irreducible_of_eisenstein_criterion
      ((Ideal.span_singleton_prime (by decide : (3:ℤ)≠0)).mpr Int.prime_three) _ _ _ _ h.isPrimitive
    · rw [h.leadingCoeff,Ideal.mem_span_singleton];decide
    · intro n hn
      rw [e,Nat.cast_lt] at hn
      rw [Ideal.mem_span_singleton,coeff_sub,coeff_X_pow,ite_eq_right hn.ne,coeff_C]
      split <;> decide
    · rw [e];norm_num
    · rw [Ideal.span_singleton_pow, Ideal.mem_span_singleton,coeff_sub,coeff_X_pow,coeff_C]
      decide
  constructor
  simpa [poly,map_ofNat] using (IsPrimitive.Int.irreducible_iff_irreducible_map_cast h.isPrimitive).mp g

set_option maxHeartbeats 3600000 in
set_option maxRecDepth 100000 in
abbrev M := AdjoinRoot poly
set_option maxHeartbeats 3600000 in
set_option maxRecDepth 100000 in
instance nf : NumberField M := by
  let _ := (AdjoinRoot.powerBasis polynomial_irred.out.ne_zero).finite
  exact NumberField.mk

set_option maxHeartbeats 3600000 in
set_option maxRecDepth 100000 in
theorem dim : finrank ℚ M=6 := by
  have hne : poly ≠ 0 := polynomial_irred.out.ne_zero
  have h1 : Module.finrank ℚ (AdjoinRoot poly) = (AdjoinRoot.powerBasis hne).dim :=
    (AdjoinRoot.powerBasis hne).finrank
  have h2 : (AdjoinRoot.powerBasis hne).dim = poly.natDegree := AdjoinRoot.powerBasis_dim hne
  rw [h1, h2]
  exact natDegree_X_pow_sub_C (R := ℚ) (n := 6) (-3)

set_option maxHeartbeats 3600000 in
set_option maxRecDepth 100000 in
def ρ : M := AdjoinRoot.root poly
set_option maxHeartbeats 3600000 in
set_option maxRecDepth 100000 in
def θ : M := -ρ^2
set_option maxHeartbeats 3600000 in
set_option maxRecDepth 100000 in
def w : M := ρ^3
set_option maxHeartbeats 3600000 in
set_option maxRecDepth 100000 in
def ζ : M := (w-1)/2
set_option maxHeartbeats 3600000 in
set_option maxRecDepth 100000 in
def ε : M := ζ+θ+ρ
set_option maxHeartbeats 3600000 in
set_option maxRecDepth 100000 in
def f : M := θ^2-2
set_option maxHeartbeats 3600000 in
set_option maxRecDepth 100000 in
def p₀ : M := θ-1
set_option maxHeartbeats 3600000 in
set_option maxRecDepth 100000 in
def π₁ : M := 1+ζ+ρ
set_option maxHeartbeats 3600000 in
set_option maxRecDepth 100000 in
def π₂ : M := -ζ-ρ

set_option maxHeartbeats 3600000 in
set_option maxRecDepth 100000 in
lemma eval_poly {F : Type} [Field F] (i : ℚ →+* F) (x : F) :
    eval₂ i x poly=x^6-(-3) := by
  unfold poly
  rw [eval₂_sub,eval₂_pow,eval₂_X,eval₂_C,map_neg,map_ofNat]

set_option maxHeartbeats 3600000 in
set_option maxRecDepth 100000 in
theorem ρ6 : ρ^6 = -3 := by
  have h : eval₂ (AdjoinRoot.of poly) ρ poly = 0 := AdjoinRoot.eval₂_root poly
  rw [eval_poly (F:=M)] at h
  exact sub_eq_zero.mp h

set_option maxHeartbeats 3600000 in
set_option maxRecDepth 100000 in
theorem ρne : ρ≠0 := by intro e;have h:=ρ6;rw [e] at h;norm_num at h
set_option maxHeartbeats 3600000 in
set_option maxRecDepth 100000 in
theorem θ3 : θ^3=3 := by unfold θ; linear_combination -ρ6
set_option maxHeartbeats 3600000 in
set_option maxRecDepth 100000 in
theorem θne : θ≠0 := neg_ne_zero.mpr (pow_ne_zero _ ρne)
set_option maxHeartbeats 3600000 in
set_option maxRecDepth 100000 in
theorem w2 : w^2= -3 := by rw [w,←pow_mul];exact ρ6
set_option maxHeartbeats 3600000 in
set_option maxRecDepth 100000 in
theorem wne : w≠0 := pow_ne_zero _ ρne
set_option maxHeartbeats 3600000 in
set_option maxRecDepth 100000 in
theorem ζ2 : ζ^2+ζ+1=0 := by unfold ζ;linear_combination w2/4
set_option maxHeartbeats 3600000 in
set_option maxRecDepth 100000 in
theorem ζ3 : ζ^3=1 := by linear_combination (ζ-1)*ζ2

set_option maxHeartbeats 3600000 in
set_option maxRecDepth 100000 in
lemma eval_minus {F : Type} [Field F] (h : ℚ →+* F) (x : F) (e : x^6= -3) :
    eval₂ h (-x) poly=0 := by
  rw [eval_poly]
  linear_combination e

set_option maxHeartbeats 3600000 in
set_option maxRecDepth 100000 in
def bar : M →ₐ[ℚ] M :=
  AdjoinRoot.liftAlgHom poly (Algebra.ofId ℚ M) (-ρ) (eval_minus _ _ ρ6)

set_option maxHeartbeats 3600000 in
set_option maxRecDepth 100000 in
@[simp] theorem barρ : bar ρ= -ρ := AdjoinRoot.liftAlgHom_root ..
set_option maxHeartbeats 3600000 in
set_option maxRecDepth 100000 in
@[simp] theorem barθ : bar θ=θ := by simp [θ]
set_option maxHeartbeats 3600000 in
set_option maxRecDepth 100000 in
@[simp] theorem barw : bar w= -w := by simp [w];ring
set_option maxHeartbeats 3600000 in
set_option maxRecDepth 100000 in
@[simp] theorem barζ : bar ζ= -1-ζ := by simp [ζ,map_ofNat];ring
set_option maxHeartbeats 3600000 in
set_option maxRecDepth 100000 in
@[simp] theorem barf : bar f=f := by simp [f,map_ofNat]
set_option maxHeartbeats 3600000 in
set_option maxRecDepth 100000 in
@[simp] theorem barp₀ : bar p₀=p₀ := by simp [p₀]
set_option maxHeartbeats 3600000 in
set_option maxRecDepth 100000 in
@[simp] theorem barπ₁ : bar π₁=π₂ := by simp [π₁,π₂];ring
set_option maxHeartbeats 3600000 in
set_option maxRecDepth 100000 in
@[simp] theorem barπ₂ : bar π₂=π₁ := by simp [π₁,π₂];ring

set_option maxHeartbeats 3600000 in
set_option maxRecDepth 100000 in
@[simp] theorem invol (x : M) : bar (bar x)=x := by
  have h : bar.comp bar = AlgHom.id ℚ M := by
    apply AdjoinRoot.algHom_ext
    change bar (bar ρ)=ρ
    simp
  exact DFunLike.congr_fun h x

set_option maxHeartbeats 3600000 in
set_option maxRecDepth 100000 in
theorem norm_eps : ε*bar ε=1 := by
  simp only [ε,barζ,barθ,barρ,map_add]
  unfold ζ w θ
  linear_combination -ρ6/4
set_option maxHeartbeats 3600000 in
set_option maxRecDepth 100000 in
theorem norm_f : f*(4+3*θ+2*θ^2)=1 := by
  unfold f
  linear_combination (2*θ+3)*θ3
set_option maxHeartbeats 3600000 in
set_option maxRecDepth 100000 in
theorem two : p₀*π₁*π₂=2*f := by
  unfold p₀ π₁ π₂ ζ w f θ
  linear_combination (ρ^2/4 + 5/4)*ρ6

set_option maxHeartbeats 3600000 in
set_option maxRecDepth 100000 in
theorem intρ : IsIntegral ℤ ρ :=
  IsIntegral.of_pow (by decide : 0<6) (by rw [ρ6];simpa using (isIntegral_natCast (R:=ℤ) (B:=M) 3).neg)
set_option maxHeartbeats 3600000 in
set_option maxRecDepth 100000 in
theorem intθ : IsIntegral ℤ θ := (intρ.pow _).neg
set_option maxHeartbeats 3600000 in
set_option maxRecDepth 100000 in
theorem intζ : IsIntegral ℤ ζ :=
  IsIntegral.of_pow (by decide : 0<3) (by rw [ζ3];exact isIntegral_one)
set_option maxHeartbeats 3600000 in
set_option maxRecDepth 100000 in
theorem intε : IsIntegral ℤ ε := (intζ.add intθ).add intρ
set_option maxHeartbeats 3600000 in
set_option maxRecDepth 100000 in
theorem intf : IsIntegral ℤ f := (intθ.pow _).sub (by simpa using (isIntegral_natCast (R:=ℤ) (B:=M) 2))
set_option maxHeartbeats 3600000 in
set_option maxRecDepth 100000 in
theorem intp₀ : IsIntegral ℤ p₀ := intθ.sub isIntegral_one
set_option maxHeartbeats 3600000 in
set_option maxRecDepth 100000 in
theorem intπ₁ : IsIntegral ℤ π₁ := (isIntegral_one.add intζ).add intρ
set_option maxHeartbeats 3600000 in
set_option maxRecDepth 100000 in
theorem intπ₂ : IsIntegral ℤ π₂ := intζ.neg.sub intρ
end Next672.K6
end

end

section

noncomputable section
namespace Next672.K6
open NumberField Module
open scoped NumberField nonZeroDivisors
open Polynomial InfinitePlace
open scoped Matrix

set_option maxHeartbeats 3600000 in
set_option maxRecDepth 100000 in
instance tc : IsTotallyComplex M := by
  constructor
  intro v
  apply not_isReal_iff_isComplex.mp
  intro h
  have e := congrArg (embedding_of_isReal h) w2
  rw [map_pow,map_neg,map_ofNat] at e
  nlinarith [sq_nonneg (embedding_of_isReal h w)]

set_option maxHeartbeats 3600000 in
set_option maxRecDepth 100000 in
theorem places : nrComplexPlaces M=3 := by
  have h := card_add_two_mul_card_eq_rank M
  rw [dim,IsTotallyComplex.nrRealPlaces_eq_zero] at h
  omega

set_option maxHeartbeats 3600000 in
set_option maxRecDepth 100000 in
theorem rank : NumberField.Units.rank M=2 := by
  rw [NumberField.Units.rank,card_eq_nrRealPlaces_add_nrComplexPlaces,
    places,IsTotallyComplex.nrRealPlaces_eq_zero]

set_option maxHeartbeats 3600000 in
set_option maxRecDepth 100000 in
theorem pol_norm : |Algebra.norm ℚ ρ| = 3 := by
  apply (pow_left_inj₀ (abs_nonneg _) (by norm_num : (0:ℚ)≤3)
    (by decide : 6≠0)).mp
  rw [←abs_pow,←map_pow,ρ6,show (-3:M)=(algebraMap ℚ M) (-3) by norm_num,
    Algebra.norm_algebraMap,dim]
  norm_num

set_option maxHeartbeats 3600000 in
set_option maxRecDepth 100000 in
theorem mon : poly.Monic := monic_X_pow_sub_C _ (by decide)

set_option maxHeartbeats 3600000 in
set_option maxRecDepth 100000 in
def powB : PowerBasis ℚ M := AdjoinRoot.powerBasis polynomial_irred.out.ne_zero

set_option maxHeartbeats 3600000 in
set_option maxRecDepth 100000 in
theorem minρ : minpoly ℚ ρ=poly := by
  exact minpoly.eq_of_irreducible_of_monic polynomial_irred.out (by
    rw [aeval_def,eval_poly,ρ6,sub_self]) mon |>.symm

set_option maxHeartbeats 3600000 in
set_option maxRecDepth 100000 in
theorem derivative_eval : (aeval ρ (derivative poly)) = 6*ρ^5 := by
  have h (x : M) : aeval x (derivative ((X:ℚ[X])^6-C (-3))) = 6*x^5 := by
    rw [derivative_sub,derivative_pow,derivative_X,derivative_C]
    simp [map_ofNat]
  exact h _

set_option maxHeartbeats 3600000 in
set_option maxRecDepth 100000 in
theorem power_disc :
    |Algebra.discr ℚ (fun i : Fin 6 => ρ^(i:ℕ))| = 11337408 := by
  have d : powB.dim=6 := by rw [←powB.finrank];exact dim
  let e : Fin powB.dim ≃ Fin 6 := finCongr d
  have eq : (fun i : Fin 6 => ρ^(i:ℕ))=powB.basis ∘ e.symm := by
    funext i
    rw [Function.comp_apply,PowerBasis.basis_eq_pow];rfl
  have gen : powB.gen=ρ := AdjoinRoot.powerBasis_gen ..
  rw [eq,Algebra.discr_reindex,Algebra.discr_powerBasis_eq_norm ℚ powB,gen,minρ,derivative_eval,
    dim,map_mul,map_pow,show (6:M)=(algebraMap ℚ M) 6 by norm_num,
    Algebra.norm_algebraMap,dim,abs_mul,abs_mul,abs_pow (Algebra.norm ℚ ρ),pol_norm]
  norm_num

set_option maxHeartbeats 3600000 in
set_option maxRecDepth 100000 in
def B : Fin 6 → M := ![1,ρ,ρ^2,ζ,ζ*ρ,ζ*ρ^2]
set_option maxHeartbeats 3600000 in
set_option maxRecDepth 100000 in
def A : Matrix (Fin 6) (Fin 6) ℚ :=
  !![1,0,0,1,0,0;0,1,0,0,1,0;0,0,1,0,0,1;0,0,0,2,0,0;0,0,0,0,2,0;0,0,0,0,0,2]

set_option maxHeartbeats 3600000 in
set_option maxRecDepth 100000 in
theorem detA : A.det=8 := by
  have h : A.IsUpperTriangular := by
    intro i j e
    fin_cases i <;> fin_cases j <;> norm_num [A] at *
  rw [Matrix.det_of_isUpperTriangular h]
  norm_num [Fin.prod_univ_succ,A]

set_option maxHeartbeats 3600000 in
set_option maxRecDepth 100000 in
theorem discrB : |Algebra.discr ℚ B|=177147 := by
  have e : Matrix.vecMul B (A.map (algebraMap ℚ M)) = fun i : Fin 6 => ρ^(i:ℕ) := by
    funext i
    fin_cases i <;> norm_num [Matrix.vecMul,dotProduct,Fin.sum_univ_succ,A,B,ζ,w,map_ofNat] <;> ring
  have z := power_disc
  rw [←e,Algebra.discr_of_matrix_vecMul,detA,abs_mul] at z
  norm_num at z
  linarith

set_option maxHeartbeats 3600000 in
set_option maxRecDepth 100000 in
theorem integersB (i : Fin 6) : IsIntegral ℤ (B i) := by
  fin_cases i
  · exact isIntegral_one
  · exact intρ
  · exact intρ.pow _
  · exact intζ
  · exact intζ.mul intρ
  · exact intζ.mul (intρ.pow _)

end Next672.K6
end

end
