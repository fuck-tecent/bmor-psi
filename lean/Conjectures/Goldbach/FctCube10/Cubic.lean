import Mathlib.NumberTheory.NumberField.Basic
import Mathlib.RingTheory.AdjoinRoot
import Mathlib.RingTheory.Polynomial.Eisenstein.Basic
import Mathlib.RingTheory.Polynomial.GaussLemma
import Mathlib.FieldTheory.Minpoly.IsIntegrallyClosed
import Mathlib.RingTheory.Adjoin.PowerBasis
import Mathlib.Tactic
import Mathlib.RingTheory.Discriminant
import Mathlib.NumberTheory.NumberField.Discriminant.Defs
import Mathlib.RingTheory.Ideal.Norm.AbsNorm
import Mathlib.RingTheory.Polynomial.Eisenstein.IsIntegral
import Mathlib.NumberTheory.NumberField.ClassNumber
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.NumberTheory.NumberField.Units.DirichletTheorem

section
-- C10CubicField
open Polynomial Algebra NumberField Module
namespace FctCube10.PureCubic
noncomputable def F : ℤ[X] := X^3-C 2
theorem monic_F : F.Monic := by unfold F; monicity!
theorem degree_F : F.natDegree=3 := by unfold F; compute_degree!
theorem eisenstein_F : F.IsEisensteinAt (Ideal.span {(2:ℤ)}) := by
  constructor
  · rw [monic_F.leadingCoeff, Ideal.mem_span_singleton]; decide
  · intro n hn
    rw [degree_F] at hn
    rw [Ideal.mem_span_singleton]
    interval_cases n <;> norm_num [F,coeff_X_pow,coeff_C_mul_X_pow]
  · rw [Ideal.span_singleton_pow,Ideal.mem_span_singleton]
    norm_num [F,coeff_X_pow,coeff_C_mul_X_pow]
theorem irreducible_F : Irreducible F :=
  eisenstein_F.irreducible ((Ideal.span_singleton_prime (by decide : (2:ℤ) ≠ 0)).mpr
    (Int.prime_iff_natAbs_prime.mpr (by decide))) monic_F.isPrimitive (by rw [degree_F]; decide)
variable {O : Type*} [CommRing O]
theorem aeval_F {b : O} (hb : b^3-2=0) : aeval b F = 0 := by
  rw [F,map_sub,map_pow,aeval_C,aeval_X,map_ofNat]; exact hb
theorem integral_b {b : O} (hb : b^3-2=0) : IsIntegral ℤ b :=
  ⟨F,monic_F,aeval_F hb⟩
theorem adjoinCoordinates {b x : O} (hb : b^3-2=0) (hx : x ∈ adjoin ℤ ({b}:Set O)) :
    ∃ p q r : ℤ, x=(p:O)+q*b+r*b^2 := by
  induction hx using Algebra.adjoin_induction with
  | mem y hy =>
    obtain rfl := Set.mem_singleton_iff.mp hy
    exact ⟨0,1,0,by simp⟩
  | algebraMap a => exact ⟨a,0,0,by simp⟩
  | add x y _ _ h1 h2 =>
    obtain ⟨p,q,r,rfl⟩ := h1
    obtain ⟨i,j,k,rfl⟩ := h2
    exact ⟨p+i,q+j,r+k,by push_cast; ring⟩
  | mul x y _ _ h1 h2 =>
    obtain ⟨p,q,r,rfl⟩ := h1
    obtain ⟨i,j,k,rfl⟩ := h2
    refine ⟨p*i+2*(q*k+r*j),p*j+q*i+2*r*k,p*k+q*j+r*i,?_⟩
    push_cast
    linear_combination ((q:O)*k+r*j+b*r*k)*hb
variable [IsDomain O] [CharZero O]
theorem minpoly_b {b : O} (hb : b^3-2=0) : minpoly ℤ b = F := by
  have hi := integral_b hb
  have hd : minpoly ℤ b ∣ F := minpoly.isIntegrallyClosed_dvd hi (aeval_F hb)
  have hd' : F ∣ minpoly ℤ b := (minpoly.irreducible hi).dvd_symm irreducible_F hd
  exact (minpoly.IsIntegrallyClosed.unique_of_degree_le_degree_minpoly monic_F (aeval_F hb)
    (degree_le_of_dvd hd' (minpoly.ne_zero hi))).symm
theorem coordinates_unique {b : O} (hb : b^3-2=0) {p q r : ℤ}
    (h : (p:O)+q*b+r*b^2=0) : p=0 ∧ q=0 ∧ r=0 := by
  let P : ℤ[X] := C p+C q*X^1+C r*X^2
  have hP : aeval b P = 0 := by simpa [P] using h
  have h0 : P=0 := by
    by_contra hn
    have hd := minpoly.IsIntegrallyClosed.degree_le_of_ne_zero hn hP
    rw [minpoly_b hb,degree_eq_natDegree monic_F.ne_zero,degree_F] at hd
    apply (not_lt.mpr hd)
    apply (degree_lt_iff_coeff_zero _ _).mpr
    intro i hi
    have h0 : i≠0 := by omega
    have h1 : i≠1 := by omega
    have h2 : i≠2 := by omega
    simp only [P,coeff_add,coeff_C_mul_X_pow,coeff_C,ite_eq_right h0,ite_eq_right h1,ite_eq_right h2,add_zero]
  have hcoeff (i : ℕ) := congrArg (fun Q : ℤ[X] => Q.coeff i) h0
  have t0 := hcoeff 0
  have t1 := hcoeff 1
  have t2 := hcoeff 2
  simp only [P,coeff_add,coeff_C_mul_X_pow,coeff_C,coeff_zero] at t0 t1 t2
  norm_num at t0 t1 t2
  exact ⟨t0,t1,t2⟩
noncomputable def FQ : ℚ[X] := F.map (Int.castRingHom ℚ)
theorem irr_FQ : Irreducible FQ :=
  (Polynomial.IsPrimitive.Int.irreducible_iff_irreducible_map_cast monic_F.isPrimitive).mp irreducible_F
instance : Fact (Irreducible FQ) := ⟨irr_FQ⟩
abbrev K := AdjoinRoot FQ
noncomputable def a : K := AdjoinRoot.root FQ
theorem a_relation : a^3-2=0 := by
  have h : AdjoinRoot.mk FQ FQ=0 := AdjoinRoot.mk_self
  have e : FQ=X^3-2 := by simp [FQ,F]
  conv at h => enter [1,2]; rw [e]
  simp only [map_sub,map_pow,AdjoinRoot.mk_X,map_ofNat] at h
  exact h
theorem degree : finrank ℚ K=3 := by
  rw [(AdjoinRoot.powerBasis irr_FQ.ne_zero).finrank]
  change FQ.natDegree=3
  rw [FQ,monic_F.natDegree_map,degree_F]
noncomputable def A : 𝓞 K := ⟨a,integral_b a_relation⟩
theorem A_relation : A^3-2=0 := by
  apply RingOfIntegers.coe_injective
  simpa only [map_sub,map_add,map_mul,map_pow,map_ofNat,map_zero] using
    (show (algebraMap (𝓞 K) K A)^3-2=0 from a_relation)
end FctCube10.PureCubic
end
section
-- C10CubicNorm
open Polynomial NumberField Module
open scoped nonZeroDivisors
namespace FctCube10.PureCubic
noncomputable def pb : PowerBasis ℚ K := AdjoinRoot.powerBasis irr_FQ.ne_zero
theorem pb_gen : pb.gen = a := rfl
theorem dim : pb.dim = 3 := pb.finrank.symm.trans degree
noncomputable def basis3 : Basis (Fin 3) ℚ K := pb.basis.reindex (finCongr dim)
theorem basis3_apply (i:Fin 3) : basis3 i = a^i.val := by
  rw [basis3,Basis.reindex_apply,pb.basis_eq_pow,pb_gen]
  rfl
def N {R : Type*} [CommRing R] (u v w : R) :=
  u^3+2*v^3+4*w^3-6*u*v*w
def M (u v w : ℚ) : Matrix (Fin 3) (Fin 3) ℚ :=
  !![u,2*w,2*v; v,u,2*w; w,v,u]
theorem matrix_column (u v w : ℤ) (j : Fin 3) :
    basis3.equivFun (((u:K)+v*a+w*a^2)*basis3 j) = fun i => M u v w i j := by
  apply basis3.equivFun.symm.injective
  rw [LinearEquiv.symm_apply_apply,Basis.equivFun_symm_apply,Fin.sum_univ_three]
  fin_cases j <;> norm_num [M,basis3_apply,Algebra.smul_def]
  · linear_combination (w:K)*a_relation
  · linear_combination ((v:K)+w*a)*a_relation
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
theorem discr_power : Algebra.discr ℚ pb.basis = -108 := by
  have hq : minpoly ℚ a = X^3-C 2 := by
    rw [minpoly.isIntegrallyClosed_eq_field_fractions' ℚ (integral_b a_relation), minpoly_b a_relation]
    rw [F,Polynomial.map_sub,Polynomial.map_pow,Polynomial.map_X,Polynomial.map_C]; norm_num
  have hh : aeval a (minpoly ℚ a).derivative = (3:K)*a^2 := by
    rw [hq,derivative_sub,derivative_X_pow,derivative_C]
    norm_num
  have hn : Algebra.norm ℚ ((3:K)*a^2) = 108 := by
    simpa [N] using norm_q 0 0 3
  rw [Algebra.discr_powerBasis_eq_norm,degree,pb_gen,hh,hn]
  norm_num
end FctCube10.PureCubic
end
section
-- C10CubicMaximal
open Polynomial Algebra NumberField Module
namespace FctCube10.PureCubic
theorem norm_three {u v w : ℤ} (h : 27 ∣ N u v w) :
    3 ∣ u ∧ 3 ∣ v ∧ 3 ∣ w := by
  have pp : Prime (3:ℤ) := Int.prime_iff_natAbs_prime.mpr (by decide)
  let x := u-v+w
  let y := v-2*w
  have eq : N u v w = x^3 + 3*(y^3 + 3*y^2*w + y^2*x + 3*y*w^2 + y*x^2 +
            3*w^3 - 3*w^2*x + w*x^2) := by unfold N x y;ring
  obtain ⟨q,hq⟩ := h
  have xx : 3 ∣ x^3 := by omega
  obtain ⟨r,hr⟩ := pp.dvd_of_dvd_pow xx
  rw [hr] at eq
  have yy : 3 ∣ y^3 := by
    have ee : 3*(y^3 + 3*(3*r^3 + y^2*w + y^2*r + y*w^2 + 3*y*r^2 +
             w^3 - 3*w^2*r + 3*w*r^2)) = 27*q := by linear_combination hq - eq
    omega
  obtain ⟨s,hs⟩ := pp.dvd_of_dvd_pow yy
  rw [hs] at eq
  have ww : 3 ∣ w^3 := by
    have ee : 9*(w^3 + 3*(r^3 + 3*s^3 + 3*s^2*w + 3*s^2*r + s*w^2 +
            3*s*r^2 - w^2*r + w*r^2)) = 27*q := by linear_combination hq - eq
    omega
  have hw := pp.dvd_of_dvd_pow ww
  unfold x at hr; unfold y at hs
  exact ⟨by omega,by omega,hw⟩
theorem norm_dvd27 {u v w : ℤ} {x : K} (hx : IsIntegral ℤ x)
    (he : 3*x = (u:K)+v*a+w*a^2) : 27 ∣ N u v w := by
  let y : 𝓞 K := ⟨x,hx⟩
  have hi : 3*y=(u:𝓞 K)+v*A+w*A^2 := by
    apply RingOfIntegers.coe_injective
    simp only [map_add,map_mul,map_pow,map_intCast,map_ofNat]
    exact he
  rw [← norm_z,← hi,map_mul]
  have hn : Algebra.norm ℤ (3:𝓞 K) = 27 := by
    simpa [RingOfIntegers.rank,degree] using (Algebra.norm_natCast (S:=𝓞 K) ℤ 3)
  rw [hn]; exact dvd_mul_right _ _
theorem third {x : K} (hx : IsIntegral ℤ x) (hd : (3:ℤ) • x ∈ adjoin ℤ ({a}:Set K)) :
    x ∈ adjoin ℤ ({a}:Set K) := by
  obtain ⟨u,v,w,he⟩ := adjoinCoordinates a_relation hd
  rw [zsmul_eq_mul,Int.cast_ofNat] at he
  obtain ⟨⟨u',rfl⟩,⟨v',rfl⟩,⟨w',rfl⟩⟩ := norm_three (norm_dvd27 hx he)
  have ex : x = (u':K)+v'*a+w'*a^2 := by
    apply mul_left_cancel₀ (by norm_num : (3:K)≠0)
    rw [he]; push_cast; ring
  rw [ex]
  have hA : a ∈ adjoin ℤ ({a}:Set K) := subset_adjoin (Set.mem_singleton _)
  exact add_mem (add_mem (intCast_mem _ _) (mul_mem (intCast_mem _ _) hA))
    (mul_mem (intCast_mem _ _) (pow_mem hA 2))
theorem in_adjoin {x : K} (hx : IsIntegral ℤ x) : x ∈ adjoin ℤ ({a}:Set K) := by
  have h1 := Algebra.discr_mul_isIntegral_mem_adjoin ℚ (B:=pb) (integral_b
    (show pb.gen^3-2=0 from a_relation)) hx
  rw [discr_power,pb_gen] at h1
  have h2 : (3:ℤ) • ((3:ℤ) • ((3:ℤ) • ((2:ℤ)^2 • x))) ∈ adjoin ℤ ({a}:Set K) := by
    rw [show (3:ℤ) • ((3:ℤ) • ((3:ℤ) • ((2:ℤ)^2 • x))) = -((-108:ℚ) • x) by
      rw [← mul_smul, ← mul_smul, ← mul_smul, zsmul_eq_mul,Algebra.smul_def]
      norm_num]
    exact neg_mem h1
  have he := hx.smul ((2:ℤ)^2)
  have h3 := third he (third (he.smul (3:ℤ)) (third ((he.smul (3:ℤ)).smul (3:ℤ)) h2))
  refine mem_adjoin_of_smul_prime_pow_smul_of_minpoly_isEisensteinAt (B:=pb)
    (Int.prime_iff_natAbs_prime.mpr (by decide : Nat.Prime (2:ℤ).natAbs))
    (integral_b a_relation) hx h3 ?_
  rw [pb_gen,minpoly_b a_relation]
  exact eisenstein_F
theorem maximal_order : IsIntegralClosure (adjoin ℤ ({a}:Set K)) ℤ K := by
  refine ⟨Subtype.val_injective,fun {x} => ⟨fun h => ⟨⟨x,in_adjoin h⟩,rfl⟩,?_⟩⟩
  rintro ⟨y,rfl⟩
  exact (adjoin_le_integralClosure (integral_b a_relation)) y.property
theorem integralCoordinates (x : 𝓞 K) :
    ∃ p q r : ℤ, x=(p:𝓞 K)+q*A+r*A^2 := by
  obtain ⟨p,q,r,he⟩ := adjoinCoordinates a_relation (in_adjoin x.isIntegral_coe)
  refine ⟨p,q,r,RingOfIntegers.coe_injective ?_⟩
  simp only [map_add,map_pow,map_mul,map_intCast]
  exact he
theorem discr_K : NumberField.discr K = -108 := by
  have hi : IsIntegral ℤ pb.gen := integral_b a_relation
  have hmin := minpoly.isIntegrallyClosed_eq_field_fractions' ℚ hi
  apply Int.cast_injective (α:=ℚ)
  rw [NumberField.coe_discr]
  convert (Algebra.discr_eq_discr_of_toMatrix_coeff_isIntegral K
    (b:=integralBasis K) (b':=pb.basis) ?_ ?_).trans discr_power using 1
  · norm_num
  · intro i j
    rw [Basis.toMatrix_apply,pb.basis_eq_pow]
    let y : 𝓞 K := ⟨pb.gen^j.val,hi.pow j.val⟩
    change IsIntegral ℤ ((integralBasis K).repr (algebraMap (𝓞 K) K y) i)
    rw [NumberField.integralBasis_repr_apply]
    exact isIntegral_algebraMap
  · intro i j
    rw [Basis.toMatrix_apply,NumberField.integralBasis_apply]
    have had := in_adjoin (RingOfIntegers.basis K j).isIntegral_coe
    rw [Algebra.adjoin_singleton_eq_range_aeval] at had
    obtain ⟨P,hP⟩ := had
    change aeval pb.gen P = _ at hP
    rw [← hP,aeval_eq_sum_range,map_sum,Finset.sum_apply']
    refine IsIntegral.sum _ fun n _ => ?_
    rw [Algebra.smul_def,IsScalarTower.algebraMap_apply ℤ ℚ K,← Algebra.smul_def,
      map_smul,algebraMap_smul]
    exact (PowerBasis.repr_gen_pow_isIntegral hi hmin _ _).smul _
end FctCube10.PureCubic
end
section
-- C10CubicPID
open NumberField NumberField.InfinitePlace Module Ideal
open scoped nonZeroDivisors Real
namespace FctCube10.PureCubic
noncomputable def e : 𝓞 K := 1-A
theorem e_unit : IsUnit e := by
  refine ⟨Units.mkOfMulEqOne e (-(1+A+A^2)) ?_,rfl⟩
  unfold e
  linear_combination A_relation
theorem norm_A : Algebra.norm ℤ A=2 := by
  simpa [N] using norm_z 0 1 0
theorem principal_of_prime_norm_member {I : Ideal (𝓞 K)} (hI : I.IsPrime) {x : 𝓞 K}
    (hx : x ∈ I) (hn : (Algebra.norm ℤ x).natAbs.Prime) : Submodule.IsPrincipal I := by
  have hnorm : (Ideal.absNorm (Ideal.span {x})).Prime := by
    rw [Ideal.absNorm_span_singleton]; exact hn
  have hp := Ideal.isPrime_of_irreducible_absNorm hnorm.prime.irreducible
  have hne : Ideal.span {x} ≠ ⊥ := by
    intro h
    rw [h,Ideal.absNorm_bot] at hnorm
    exact hnorm.ne_zero rfl
  exact ⟨⟨x,((hp.isMaximal hne).eq_of_le hI.ne_top (I.span_singleton_le_iff_mem.mpr hx)).symm⟩⟩
theorem small_prime_principal {I : Ideal (𝓞 K)} (hI : I.IsPrime) (hI0 : I≠⊥)
    (hn : Ideal.absNorm I≤2) : Submodule.IsPrincipal I := by
  have h0 : Ideal.absNorm I ≠ 0 := by
    rw [Ne,Ideal.absNorm_eq_zero_iff]; exact hI0
  have h1 : Ideal.absNorm I ≠ 1 := by
    rw [Ne,Ideal.absNorm_eq_one_iff]; exact hI.ne_top
  have h := Ideal.absNorm_mem I
  have hs : Ideal.absNorm I=2 := by omega
  rw [hs] at h
  have ha : A^3 ∈ I := by rw [sub_eq_zero.mp A_relation]; simpa using h
  apply principal_of_prime_norm_member hI (hI.mem_of_pow_mem (n:=3) ha)
  rw [norm_A];decide
theorem complex_places : nrComplexPlaces K=1 := by
  have h := NumberField.sign_discr K
  rw [discr_K] at h
  have hc := (card_add_two_mul_card_eq_rank K).trans degree
  have hc' : nrComplexPlaces K = 0 ∨ nrComplexPlaces K = 1 := by omega
  rcases hc' with hh|hh
  · rw [hh,show (-108:ℤ).sign = -1 by decide] at h; norm_num at h
  · exact hh
theorem real_places : nrRealPlaces K=1 := by
  have hc := (card_add_two_mul_card_eq_rank K).trans degree
  rw [complex_places] at hc; omega
theorem minkowski_bound :
    (4/π)^1 * ((Nat.factorial 3:ℝ) / (3:ℝ)^3 * Real.sqrt |((-108:ℤ):ℝ)|) < 3 := by
  have hs : Real.sqrt 108 < 10.5 := by
    rw [Real.sqrt_lt' (by norm_num)]
    norm_num
  norm_num [Nat.factorial]
  rw [div_mul_eq_mul_div,div_lt_iff₀ Real.pi_pos]
  linarith only [Real.pi_gt_d2, hs]
theorem cubic_pid : IsPrincipalIdealRing (𝓞 K) := by
  apply NumberField.RingOfIntegers.isPrincipalIdealRing_of_isPrincipal_of_norm_le_of_isPrime
  intro I hI hN
  apply small_prime_principal hI (nonZeroDivisors.ne_zero I.prop)
  rw [degree,complex_places,discr_K] at hN
  have h : (Ideal.absNorm (I:Ideal (𝓞 K)) : ℝ) < 3 := hN.trans_lt minkowski_bound
  have h' : Ideal.absNorm (I:Ideal (𝓞 K)) < 3 := by exact_mod_cast h
  omega
theorem class_number_one : NumberField.classNumber K = 1 :=
  NumberField.classNumber_eq_one_iff.mpr cubic_pid
end FctCube10.PureCubic
end
section
-- C10CubicUnits
open NumberField NumberField.InfinitePlace Module
namespace FctCube10.PureCubic
theorem unit_rank : NumberField.Units.rank K = 1 := by
  rw [NumberField.Units.rank,card_eq_nrRealPlaces_add_nrComplexPlaces,real_places,complex_places]
noncomputable def idx : Fin (NumberField.Units.rank K) := ⟨0,by rw [unit_rank]; decide⟩
noncomputable def g := NumberField.Units.fundSystem K idx
theorem unit_powers (x : (𝓞 K)ˣ) : ∃ n : ℤ, x = g^n ∨ x = -(g^n) := by
  obtain ⟨⟨z,f⟩,h,_⟩ := NumberField.Units.exist_unique_eq_mul_prod K x
  refine ⟨f idx,?_⟩
  have ho : Odd (finrank ℚ K) := by rw [degree]; exact ⟨1,rfl⟩
  have hp : (∏ i, NumberField.Units.fundSystem K i ^ f i) = g ^ f idx := by
    rw [Finset.prod_eq_single idx]
    · rfl
    · intro i _ hi
      exact (hi (Fin.ext (by have h := i.isLt.trans_eq unit_rank; change i.val=0; omega))).elim
    · simp
  change x = (z : (𝓞 K)ˣ) * ∏ i, NumberField.Units.fundSystem K i ^ f i at h
  rw [hp] at h
  rcases NumberField.Units.torsion_eq_one_or_neg_one_of_odd_finrank ho z with hz|hz
  · left; simpa only [hz,one_mul] using h
  · right; simpa only [hz,neg_one_mul] using h
noncomputable def E : (𝓞 K)ˣ := e_unit.unit
theorem E_eq : (E:𝓞 K)=1-A := rfl
theorem E_not_fifth (v : (𝓞 K)ˣ) : E≠v^5 := by
  let d : 𝓞 K := 3-2*A
  have hn : Algebra.norm ℤ d = 11 := by
    have H := norm_z 3 (-2) 0
    simpa [N,d,sub_eq_add_neg] using H
  let I := Ideal.span {d}
  have hI : Ideal.absNorm I=11 := by rw [show I=Ideal.span {d} by rfl,Ideal.absNorm_span_singleton,hn];decide
  have hI0 : I ≠ ⊥ := by intro h; rw [h,Ideal.absNorm_bot] at hI; contradiction
  have he : Nat.card ((𝓞 K) ⧸ I) = 11 := by
    rw [← hI,Ideal.absNorm_of_ne_bot hI0,Submodule.cardQuot_apply]
  let : Finite ((𝓞 K) ⧸ I) := Nat.finite_of_card_ne_zero (by omega)
  let := Fintype.ofFinite ((𝓞 K) ⧸ I)
  rw [Nat.card_eq_fintype_card] at he
  let f := (ZMod.ringEquivOfPrime ((𝓞 K) ⧸ I) (by decide : Nat.Prime 11) he).symm.toRingHom.comp
    (Ideal.Quotient.mk I)
  have h := congrArg f A_relation
  simp only [map_sub,map_pow,map_ofNat,map_zero] at h
  intro eq
  have heq : (1-A)=(v:𝓞 K)^5 := by rw [← E_eq,eq,Units.val_pow_eq_pow_val]
  have eh := congrArg f heq
  simp only [map_sub,map_one,map_pow] at eh
  exact (show ∀ a x : ZMod 11, a^3-2=0 → 1-a≠x^5 by decide) (f A) (f v) h eh
theorem sq_gen (u : (𝓞 K)ˣ) : ∃ n : ℤ, u^2=g^n := by
  obtain ⟨m,h|h⟩ := unit_powers u
  · exact ⟨m+m,by rw [h,sq,← zpow_add]⟩
  · exact ⟨m+m,by rw [h,neg_sq,sq,← zpow_add]⟩
theorem fifth_of_sq {u : (𝓞 K)ˣ} {k : ℤ} (H : u^2=g^(5*k)) :
    ∃ v : (𝓞 K)ˣ, u=v^5 := by
  refine ⟨(g^k)^3/u,?_⟩
  rw [div_pow,← pow_mul,show 3*5=5*(3:ℕ) by decide,pow_mul]
  have h : (g^k)^5 = u^2 := by rw [H,mul_comm, zpow_mul]; simp
  rw [h,← pow_mul,show 2*3=5+(1:ℕ) by decide,pow_succ',mul_div_cancel_right]
theorem shift_mod_five {n m : ℤ} (hm : ¬ (5:ℤ) ∣ m) :
    ∃ s k : ℤ, -2≤s ∧ s≤2 ∧ n-m*s=5*k := by
  have h : ∀ a b : ZMod 5, b≠0 →
      a-b*(-2)=0 ∨ a-b*(-1)=0 ∨ a-b*0=0 ∨ a-b*1=0 ∨ a-b*2=0 := by decide
  have h0 : (m:ZMod 5)≠0 := by
    rw [Ne,ZMod.intCast_zmod_eq_zero_iff_dvd]; norm_num;exact hm
  have aux (s : ℤ) (hl : -2≤s) (hu : s≤2) (e : (n:ZMod 5)-m*s=0) :
      ∃ s k : ℤ, -2≤s ∧ s≤2 ∧ n-m*s=5*k := by
    have e' : ((n-m*s:ℤ):ZMod 5)=0 := by push_cast; exact e
    obtain ⟨k,hk⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp e'
    exact ⟨s,k,hl,hu,by simpa using hk⟩
  rcases h n m h0 with H|H|H|H|H
  · exact aux (-2) (by decide) (by decide) (by push_cast;exact H)
  · exact aux (-1) (by decide) (by decide) (by push_cast;exact H)
  · exact aux 0 (by decide) (by decide) (by push_cast;exact H)
  · exact aux 1 (by decide) (by decide) (by push_cast;exact H)
  · exact aux 2 (by decide) (by decide) (by push_cast;exact H)
theorem units_fifth (u : (𝓞 K)ˣ) :
    ∃ (s : ℤ) (v : (𝓞 K)ˣ), -2≤s ∧ s≤2 ∧ u=E^s*v^5 := by
  obtain ⟨n,hn⟩ := sq_gen u
  obtain ⟨m,hm⟩ := sq_gen E
  have h5 : ¬ (5:ℤ) ∣ m := by
    rintro ⟨k,hk⟩
    rw [hk] at hm
    obtain ⟨v,hv⟩ := fifth_of_sq hm
    exact E_not_fifth v hv
  obtain ⟨s,k,hl,hu,hk⟩ := shift_mod_five (n:=n) h5
  have hs : (u / E^s)^2=g^(5*k) := by
    rw [div_pow,hn,← hk,zpow_sub,zpow_mul,← hm]
    congr 1
    rw [← zpow_natCast, ← zpow_natCast, ← zpow_mul,← zpow_mul,mul_comm]
  obtain ⟨v,hv⟩ := fifth_of_sq hs
  exact ⟨s,v,hl,hu,by rw [← hv,mul_div_cancel]⟩
end FctCube10.PureCubic
end
section
-- C10CubicCover
open NumberField
namespace FctCube10.PureCubic
noncomputable def eps (s : ℤ) : K := algebraMap (𝓞 K) K ((E^s : (𝓞 K)ˣ):𝓞 K)
theorem eps_ne (s : ℤ) : eps s ≠ 0 :=
  (map_ne_zero_iff _ (RingOfIntegers.coe_injective (K:=K))).mpr (E^s).ne_zero
theorem int_cp {u v z : ℤ} (hc : IsCoprime u v) (hu : u % 2=1) (hz : ¬(3:ℤ)∣z)
    (he : u^3-2*v^3=z^5) : IsCoprime (z^5) (3*u^2) := by
  have h2 : IsCoprime u (2:ℤ) := Int.isCoprime_two_right.mpr ⟨u/2,by omega⟩
  have h := h2.mul_right (hc.pow_right (n:=3))
  rw [show 2*v^3 = -(z^5) + u^2*u by linear_combination -he,
      IsCoprime.add_mul_right_right_iff, IsCoprime.neg_right_iff] at h
  have h3 : IsCoprime (3:ℤ) z :=
    (show Prime (3:ℤ) by exact Int.prime_iff_natAbs_prime.mpr (by decide)).coprime_iff_not_dvd.mpr hz
  exact h3.symm.pow_left.mul_right h.symm.pow_right
theorem extract {u v z : ℤ} (hc : IsCoprime u v) (hu : u % 2=1) (hz : ¬(3:ℤ)∣z)
    (he : u^3-2*v^3=z^5) :
    ∃ (s : ℤ) (α : K), -2≤s ∧ s≤2 ∧ α≠0 ∧ (u:K)-v*a=eps s*α^5 := by
  let : IsPrincipalIdealRing (𝓞 K) := cubic_pid
  let x : 𝓞 K := u-v*A
  let y : 𝓞 K := (u:𝓞 K)^2+u*v*A+(v:𝓞 K)^2*A^2
  have hxy : x*y=(z:𝓞 K)^5 := by
    have e : (u:𝓞 K)^3-2*(v:𝓞 K)^3=(z:𝓞 K)^5 := by exact_mod_cast he
    unfold x y
    linear_combination e - (v:𝓞 K)^3*A_relation
  have hc' := (int_cp hc hu hz he).map (Int.castRingHom (𝓞 K))
  have hcp : IsCoprime x y := by
    change IsCoprime ((z^5:ℤ):𝓞 K) ((3*u^2:ℤ):𝓞 K) at hc'
    push_cast at hc'
    rw [← hxy,show 3*(u:𝓞 K)^2=y+(2*u+v*A)*x by unfold x y;ring] at hc'
    exact hc'.of_mul_left_left.of_add_mul_right_right
  obtain ⟨t,U,hU⟩ := exists_associated_pow_of_mul_eq_pow' hcp hxy
  obtain ⟨s,w,hs,hs',h⟩ := units_fifth U
  have e : (u:𝓞 K)-v*A=((E^s : (𝓞 K)ˣ):𝓞 K)*(t*w)^5 := by
    change x=_
    rw [← hU,h, Units.val_mul, Units.val_pow_eq_pow_val]
    ring
  let α := algebraMap (𝓞 K) K (t*w)
  have e' : (u:K)-v*a=eps s*α^5 := by
    have E' := congrArg (algebraMap (𝓞 K) K) e
    simp only [map_sub,map_mul,map_pow,map_intCast] at E'
    dsimp [eps,α];rw [map_mul]; exact E'
  refine ⟨s, α, hs, hs', ?_, e'⟩
  intro h0
  rw [h0,zero_pow (by decide : 5 ≠ 0),mul_zero] at e'
  have hu0 := coordinates_unique a_relation (p:=u) (q:=-v) (r:=0) (by
    push_cast
    linear_combination e')
  omega
def IsTwist (s : ℤ) (X Y : K) : Prop := Y^2=3*(4*X^5/eps s-(eps s)^2)
theorem curve_cover {u v z : ℤ} (hc : IsCoprime u v) (hu : u % 2=1) (hz : ¬(3:ℤ)∣z)
    (he : u^3-2*v^3=z^5) :
    ∃ (s : ℤ) (X Y : K), -2≤s ∧ s≤2 ∧ IsTwist s X Y ∧
      Y*(u-v*a)=3*eps s*(u+v*a) := by
  obtain ⟨s,α,hl,hr,ha,ee⟩ := extract hc hu hz he
  have e : (u:K)^3-2*(v:K)^3=(z:K)^5 := by exact_mod_cast he
  let b : K := (u:K)^2+u*v*a+(v:K)^2*a^2
  have hB : eps s*α^5*b=(z:K)^5 := by
    rw [← ee]
    unfold b
    linear_combination e - (v:K)^3*a_relation
  have hY : (eps s*α^5)^2 + 3*((u:K)+v*a)^2 = 4*b := by
    rw [← ee];unfold b;ring
  refine ⟨s, (z:K)/α^3, 3*(u+v*a)/α^5,hl,hr,?_,?_⟩
  · unfold IsTwist
    field_simp [eps_ne s,ha]
    linear_combination eps s*α^5*hY+4*hB
  · rw [ee];field_simp [ha]
end FctCube10.PureCubic
end
section
-- C10CubicRows
open NumberField
namespace FctCube10.PureCubic
theorem eps_add (s t : ℤ) : eps (s+t) = eps s * eps t := by
  unfold eps
  rw [zpow_add, Units.val_mul,map_mul]
theorem eps_zero : eps 0=1 := by simp [eps]
theorem eps_one : eps 1=1-a := by
  unfold eps
  rw [zpow_one,E_eq,map_sub,map_one];rfl
theorem eps_minus_one : eps (-1)= -1-a-a^2 := by
  have h := eps_add (-1) 1
  rw [neg_add_cancel,eps_zero] at h
  apply mul_right_cancel₀ (eps_ne 1)
  rw [← h,eps_one]
  linear_combination -a_relation
theorem eps_minus_two : eps (-2)=5+4*a+3*a^2 := by
  rw [show (-2:ℤ) = -1+(-1) by decide,eps_add,eps_minus_one]
  linear_combination (a+2)*a_relation
def Row (Y : K) (d p q r : ℤ) : Prop := d*Y=(p:K)+q*a+r*a^2
def Rows (s : ℤ) (Y : K) : Prop :=
  (s = -2 ∧ (Row Y 1 1 2 1 ∨ Row Y 1 (-1) (-2) (-1))) ∨
  (s = -1 ∧ (Row Y 1 17 13 11 ∨ Row Y 1 (-17) (-13) (-11) ∨
                Row Y 3 1 (-1) 1 ∨ Row Y 3 (-1) 1 (-1))) ∨
  (s = 0 ∧ (Row Y 1 3 0 0 ∨ Row Y 1 (-3) 0 0 ∨
                Row Y 3 13 8 10 ∨ Row Y 3 (-13) (-8) (-10))) ∨
  (s = 1 ∧ (Row Y 1 67 53 40 ∨ Row Y 1 (-67) (-53) (-40) ∨
                Row Y 1 3 3 0 ∨ Row Y 1 (-3) (-3) 0))
def TableComplete : Prop :=
  ∀ (s : ℤ) (X Y : K), -2≤s → s≤2 → IsTwist s X Y → Rows s Y
theorem project {u v : ℤ} {Y T : K} {d p q r : ℤ} (i j k : ℤ)
    (hy : Row Y d p q r) (hT : Row T d i j k)
    (hp : Y*(u-v*a) = T*(u+v*a)) :
    (p-i)*u-2*(r+k)*v=0 ∧ (q-j)*u-(p+i)*v=0 ∧ (r-k)*u-(q+j)*v=0 := by
  apply coordinates_unique a_relation
  unfold Row at hy hT
  push_cast
  linear_combination (d:K)*hp - ((u:K)-v*a)*hy + ((u:K)+v*a)*hT +
    ((r:K)+k)*v*a_relation
set_option maxHeartbeats 1200000 in
theorem rows_ratio {u v s : ℤ} {Y : K} (hy : Rows s Y) (hv : v ≠ 0)
    (hp : Y*(u-v*a) = 3*eps s*(u+v*a)) :
    u = -v ∨ u=2*v ∨ u=0 ∨ 4*u=5*v ∨ u=v := by
  rcases hy with ⟨rfl,h⟩|⟨rfl,h⟩|⟨rfl,h⟩|⟨rfl,h⟩
  · have ht : Row (3*eps (-2)) 1 15 12 9 := by
      unfold Row; rw [eps_minus_two];push_cast;ring
    rcases h with h|h <;> have hh := project _ _ _ h ht hp <;> omega
  · have ht : Row (3*eps (-1)) 1 (-3) (-3) (-3) := by
      unfold Row;rw [eps_minus_one]; push_cast;ring
    have ht' : Row (3*eps (-1)) 3 (-9) (-9) (-9) := by
      unfold Row;rw [eps_minus_one]; push_cast;ring
    rcases h with h|h|h|h
    · have hh := project _ _ _ h ht hp;omega
    · have hh := project _ _ _ h ht hp;omega
    · have hh := project _ _ _ h ht' hp;omega
    · have hh := project _ _ _ h ht' hp;omega
  · have ht : Row (3*eps 0) 1 3 0 0 := by simp [Row,eps_zero]
    have ht' : Row (3*eps 0) 3 9 0 0 := by norm_num [Row,eps_zero]
    rcases h with h|h|h|h
    · have hh := project _ _ _ h ht hp;omega
    · have hh := project _ _ _ h ht hp;omega
    · have hh := project _ _ _ h ht' hp;omega
    · have hh := project _ _ _ h ht' hp;omega
  · have ht : Row (3*eps 1) 1 3 (-3) 0 := by
      unfold Row;rw [eps_one];push_cast;ring
    rcases h with h|h|h|h <;> have hh := project _ _ _ h ht hp <;> omega
theorem finish_even (h : TableComplete) {u v z : ℤ} (hv : v ≠ 0) (hc : IsCoprime u v)
    (hu : u % 2=1) (hz : ¬(3:ℤ)∣z) (he : u^3-2*v^3=z^5) :
    u=v ∧ (z=1 ∨ z= -1) := by
  obtain ⟨s,X,Y,hl,hr,hC,hP⟩ := curve_cover hc hu hz he
  have hr' := rows_ratio (h s X Y hl hr hC) hv hP
  have H : ¬(3:ℤ)∣u+v := by
    intro huv
    apply hz
    have pp : Prime (3:ℤ) := Int.prime_iff_natAbs_prime.mpr (by decide)
    apply pp.dvd_of_dvd_pow (n:=5)
    rw [← he,show u^3-2*v^3=(u+v)*(u^2-u*v+v^2) - 3*v^3 by ring]
    exact dvd_sub (dvd_mul_of_dvd_left huv _) (dvd_mul_right _ _)
  have h' : u=v := by omega
  subst u
  have hunit : IsUnit v := hc.isUnit_of_dvd' (dvd_refl _) (dvd_refl _)
  have hn : z = -v := by
    apply (show Odd (5:ℕ) by decide).pow_injective
    change z^5=(-v)^5
    rcases Int.isUnit_iff.mp hunit with hh|hh <;> rw [← he,hh] <;> norm_num
  exact ⟨rfl,by rcases Int.isUnit_iff.mp hunit with hh|hh <;> omega⟩
end FctCube10.PureCubic
end
section
-- C10CubicMod
open NumberField
namespace FctCube10.PureCubic
theorem integral_lift {u v s : ℤ} {α : K} (hs : -2≤s)
    (ee : (u:K)-v*a=eps s*α^5) :
    ∃ (k : ℕ) (t : 𝓞 K), s+5=(k:ℤ) ∧
    (u:𝓞 K)-v*A = (1-A)^k * t^5 := by
  let x : 𝓞 K := u-v*A
  let β := eps (-1)*α
  have H : α^5 = algebraMap (𝓞 K) K (x*((E^(-s) : (𝓞 K)ˣ):𝓞 K)) := by
    rw [map_mul]
    have hx : algebraMap (𝓞 K) K x = (u:K)-v*a := by unfold x; rw [map_sub,map_mul,map_intCast,map_intCast];rfl
    rw [hx,ee]
    change α^5 = eps s*α^5*eps (-s)
    rw [mul_right_comm,← eps_add,add_neg_cancel,eps_zero,one_mul]
  have hi : IsIntegral ℤ α := by
    apply IsIntegral.of_pow (n:=5) (by decide)
    rw [H]
    exact RingOfIntegers.isIntegral_coe _
  let t : 𝓞 K := (↑(E^(-1:ℤ) : (𝓞 K)ˣ) : 𝓞 K) * ⟨α,hi⟩
  let k := (s+5).toNat
  have hk : s+5=(k:ℤ) := by unfold k;omega
  refine ⟨k,t,hk,?_⟩
  apply RingOfIntegers.coe_injective
  have ht : algebraMap (𝓞 K) K t = β := by rfl
  have e : algebraMap (𝓞 K) K ((1-A)^k) = eps (s+5) := by
    rw [← E_eq, ← Units.val_pow_eq_pow_val, eps,hk,zpow_natCast]
  change algebraMap (𝓞 K) K _=_
  rw [map_mul,e,map_pow,ht]
  rw [map_sub,map_mul,map_intCast,map_intCast]
  change (u:K)-v*a = eps (s+5) * β^5
  have hr : eps (s+5)*eps (-1)^5=eps s := by
    rw [show (5:ℕ)=1+1+1+1+1 by decide]
    simp only [pow_succ,pow_zero,one_mul,← eps_add]
    congr 1;omega
  unfold β
  rw [mul_pow,← mul_assoc,hr,ee]
theorem specialise {R : Type*} [CommRing R] {t : R} (ht : t^3=2) :
    ∃ φ : (𝓞 K) →+* R, φ A=t := by
  choose i j k h using integralCoordinates
  let f : (𝓞 K) → R := fun x => (i x:R) + (j x:R)*t + (k x:R)*t^2
  have spec (x : 𝓞 K) (p q r : ℤ) (he : x=(p:𝓞 K)+q*A+r*A^2) :
      f x = (p:R)+q*t+r*t^2 := by
    have hh := coordinates_unique A_relation (p:=i x-p) (q:=j x-q) (r:=k x-r)
      (by push_cast;linear_combination he - h x)
    unfold f;rw [sub_eq_zero.mp hh.1,sub_eq_zero.mp hh.2.1,sub_eq_zero.mp hh.2.2]
  have h0 : f 0=0 := by simpa using spec 0 0 0 0 (by simp)
  have h1 : f 1=1 := by simpa using spec 1 1 0 0 (by simp)
  have hm (x y : 𝓞 K) : f (x*y)=f x*f y := by
    have he : x*y= ((i x*i y+2*(j x*k y+k x*j y):ℤ):𝓞 K)
         + ((i x*j y+j x*i y+2*k x*k y:ℤ):𝓞 K)*A
         + ((i x*k y+j x*j y+k x*i y:ℤ):𝓞 K)*A^2 := by
      conv_lhs => rw [h x,h y]
      push_cast
      linear_combination ((j x:𝓞 K)*k y+k x*j y+A*k x*k y)*A_relation
    rw [spec _ _ _ _ he];unfold f;push_cast
    linear_combination -((j x:R)*k y+k x*j y+t*k x*k y)*ht
  have ha (x y : 𝓞 K) : f (x+y)=f x+f y := by
    have he : x+y= ((i x+i y:ℤ):𝓞 K) + ((j x+j y:ℤ):𝓞 K)*A
         + ((k x+k y:ℤ):𝓞 K)*A^2 := by
      push_cast;linear_combination h x + h y
    rw [spec _ _ _ _ he];unfold f;push_cast;ring
  refine ⟨{toFun:=f, map_one':=h1, map_zero':=h0, map_add':=ha, map_mul':=hm},?_⟩
  change f A=t
  simpa using spec A 0 1 0 (by simp)
def Res31 (u v : ZMod 31) (k : ℕ) (t : ZMod 31) : Prop :=
    u-v*t=0 ∨ (u-v*t)^6=((1-t)^k)^6
instance (u v : ZMod 31) (k : ℕ) (t : ZMod 31) : Decidable (Res31 u v k t) := by
  unfold Res31; infer_instance
theorem res31_of_lift {u v : ℤ} {k : ℕ} {b : 𝓞 K}
    (he : (u:𝓞 K)-v*A=(1-A)^k*b^5) {t : ZMod 31} (ht : t^3=2) :
    Res31 u v k t := by
  obtain ⟨φ,hφ⟩ := specialise ht
  have hh := congrArg φ he
  simp only [map_sub,map_mul,map_pow,map_intCast,map_one,hφ] at hh
  unfold Res31
  rw [hh]
  by_cases h : φ b=0
  · left;simp [h]
  right
  have : Fact (Nat.Prime 31) := ⟨by decide⟩
  have ht' : φ b^30=1 := by exact ZMod.pow_card_sub_one_eq_one h
  rw [mul_pow,← pow_mul (φ b),show 5*6=(30:ℕ) by decide,ht',mul_one]
end FctCube10.PureCubic
end
section
-- C10EvenFiveDisks
open NumberField
namespace FctCube10.PureCubic.Five
set_option maxHeartbeats 3000000 in
set_option maxRecDepth 10000 in
abbrev Tr (R : Type) := R × R × R
set_option maxHeartbeats 3000000 in
set_option maxRecDepth 10000 in
def mul {R : Type} [CommRing R] (x y : Tr R) : Tr R :=
   (x.1*y.1 + 2*(x.2.1*y.2.2+x.2.2*y.2.1),
    x.1*y.2.1 + x.2.1*y.1 + 2*x.2.2*y.2.2,
    x.1*y.2.2 + x.2.1*y.2.1 + x.2.2*y.1)
set_option maxHeartbeats 3000000 in
set_option maxRecDepth 10000 in
def fifth {R : Type} [CommRing R] (x : Tr R) : Tr R :=
   let y := mul x x
   mul (mul y y) x
set_option maxHeartbeats 3000000 in
set_option maxRecDepth 10000 in
def em {R : Type} [CommRing R] : ℕ → Tr R
  | 0 => (1,0,0)
  | n+1 => mul (em n) (1,-1,0)
set_option maxHeartbeats 3000000 in
set_option maxRecDepth 10000 in
noncomputable def ev (x : Tr ℤ) : 𝓞 K := x.1 + x.2.1*A + x.2.2*A^2
set_option maxHeartbeats 3000000 in
set_option maxRecDepth 10000 in
def red (x : Tr ℤ) : Tr (ZMod 25) := (x.1,x.2.1,x.2.2)
set_option maxHeartbeats 3000000 in
set_option maxRecDepth 10000 in
theorem ev_mul (x y : Tr ℤ) : ev (mul x y) = ev x * ev y := by
  unfold ev mul
  dsimp
  push_cast
  linear_combination -((x.2.1:𝓞 K)*y.2.2+x.2.2*y.2.1+A*x.2.2*y.2.2)*A_relation
set_option maxHeartbeats 3000000 in
set_option maxRecDepth 10000 in
theorem ev_em (k : ℕ) : ev (em k) = (1-A)^k := by
  induction k with
  | zero => simp [ev,em]
  | succ k ih =>
    rw [em,ev_mul,ih,pow_succ]
    have ht : ev (1,-1,0) = 1-A := by unfold ev;dsimp;push_cast;ring
    rw [ht]
set_option maxHeartbeats 3000000 in
set_option maxRecDepth 10000 in
theorem red_mul (x y : Tr ℤ) : red (mul x y) = mul (red x) (red y) := by
  simp [red,mul]
set_option maxHeartbeats 3000000 in
set_option maxRecDepth 10000 in
theorem red_em (k : ℕ) : red (em k) = em k := by
  induction k with
  | zero => simp [red,em]
  | succ k ih => rw [em,red_mul,ih,em];simp [red]
set_option maxHeartbeats 3000000 in
set_option maxRecDepth 10000 in
def digit (i : ℤ) : Fin 5 := ⟨(i % 5).toNat,by omega⟩
set_option maxHeartbeats 3000000 in
set_option maxRecDepth 10000 in
theorem shifted (i : ℤ) :
    (i:𝓞 K) = ((digit i).val:𝓞 K)+5*((i/5:ℤ):𝓞 K) := by
  have h : i=((digit i).val:ℤ)+5*(i/5) := by unfold digit; dsimp;omega
  exact_mod_cast h
set_option maxHeartbeats 3000000 in
set_option maxRecDepth 10000 in
theorem fifth_shift {R : Type*} [CommRing R] (x y : R) :
    ∃ d : R, (x+5*y)^5=x^5+25*d := by
  exact ⟨x^4*y+10*x^3*y^2+50*x^2*y^3+125*x*y^4+125*y^5,by ring⟩
set_option maxHeartbeats 3000000 in
set_option maxRecDepth 10000 in
theorem lift_res {u v : ℤ} {k : ℕ} {b : 𝓞 K} (h : (u:𝓞 K)-v*A=(1-A)^k*b^5) :
    ∃ i j l : Fin 5, ((u:ZMod 25),-(v:ZMod 25),(0:ZMod 25)) =
      mul (em k) (fifth ((i.val:ZMod 25),(j.val:ZMod 25),(l.val:ZMod 25))) := by
  obtain ⟨p,q,r,hb⟩ := integralCoordinates b
  let x : Tr ℤ := ((digit p).val,(digit q).val,(digit r).val)
  let y : Tr ℤ := (p/5,q/5,r/5)
  have hb' : b = ev x + 5*ev y := by
    rw [hb,shifted p,shifted q,shifted r]
    unfold ev x y;dsimp;push_cast;ring
  rw [hb'] at h
  obtain ⟨d,hd⟩ := fifth_shift (ev x) (ev y)
  rw [hd] at h
  obtain ⟨i,j,l,hc⟩ := integralCoordinates ((1-A)^k*d)
  let t : Tr ℤ := mul (em k) (fifth x)
  have ht : ev t = (1-A)^k * (ev x)^5 := by
    unfold t fifth
    dsimp
    rw [ev_mul,ev_em,ev_mul,ev_mul,ev_mul]
    ring
  have hres := coordinates_unique A_relation (p:=u-t.1-25*i) (q:= -v-t.2.1-25*j) (r:= -t.2.2-25*l)
    (by unfold ev at ht h;push_cast;linear_combination h - ht + 25*hc)
  have hx : red t = ((u:ZMod 25),-(v:ZMod 25),(0:ZMod 25)) := by
    rcases hres with ⟨hp,hq,hr⟩
    have h1 : t.1=u-25*i := by omega
    have h2 : t.2.1= -v-25*j := by omega
    have h3 : t.2.2= -25*l := by omega
    have h25 : (25:ZMod 25)=0 := by decide
    simp [red,h1,h2,h3,h25]
  refine ⟨digit p,digit q,digit r,?_⟩
  rw [← hx]
  unfold t fifth
  simp only [red_mul,red_em]
  simp [red,x]
set_option maxHeartbeats 3000000 in
set_option maxRecDepth 10000 in
def disk (s : ℤ) (u v : ZMod 25) : Prop :=
   (s=(-2) ∧ (u=10*v ∨ u= -v)) ∨
   (s=(-1) ∧ (u=2*v ∨ u=5*v)) ∨
   (s=0 ∧ (u=0 ∨ u=3*v ∨ v=0)) ∨
   (s=1 ∧ (u=v ∨ 4*u=5*v)) ∨
   (s=2 ∧ u=15*v)
set_option maxHeartbeats 3000000 in
set_option maxRecDepth 10000 in
instance (s : ℤ) (u v : ZMod 25) : Decidable (disk s u v) := by
  unfold disk;infer_instance
set_option maxHeartbeats 3000000 in
set_option maxRecDepth 10000 in
def test (s : ℤ) (k : ℕ) (i j l : Fin 5) : Prop :=
  let t : Tr (ZMod 25) := mul (em k) (fifth ((i.val:ZMod 25),(j.val:ZMod 25),(l.val:ZMod 25)))
  t.2.2=0 → disk s t.1 (-t.2.1)
set_option maxHeartbeats 3000000 in
set_option maxRecDepth 10000 in
instance (s : ℤ) (k : ℕ) (i j l : Fin 5) : Decidable (test s k i j l) := by
  unfold test; dsimp;infer_instance
set_option maxHeartbeats 3000000 in
set_option maxRecDepth 10000 in
theorem disk3 : ∀ i j l : Fin 5, test (-2) 3 i j l := by decide +kernel
set_option maxHeartbeats 3000000 in
set_option maxRecDepth 10000 in
theorem disk4 : ∀ i j l : Fin 5, test (-1) 4 i j l := by decide +kernel
set_option maxHeartbeats 3000000 in
set_option maxRecDepth 10000 in
theorem disk5 : ∀ i j l : Fin 5, test 0 5 i j l := by decide +kernel
set_option maxHeartbeats 3000000 in
set_option maxRecDepth 10000 in
theorem disk6 : ∀ i j l : Fin 5, test 1 6 i j l := by decide +kernel
set_option maxHeartbeats 3000000 in
set_option maxRecDepth 10000 in
theorem disk7 : ∀ i j l : Fin 5, test 2 7 i j l := by decide +kernel
set_option maxHeartbeats 3000000 in
set_option maxRecDepth 10000 in
theorem disks_of_extract {u v s : ℤ} {α : K} (hl : -2≤s) (hr : s≤2)
    (he : (u:K)-v*a=eps s*α^5) : disk s u v := by
  obtain ⟨k,b,hk,hb⟩ := integral_lift hl he
  obtain ⟨i,j,l,h⟩ := lift_res hb
  have ht : test s k i j l := by
    interval_cases s
    · have : k=3 := by omega
      rw [this];exact disk3 _ _ _
    · have : k=4 := by omega
      rw [this];exact disk4 _ _ _
    · have : k=5 := by omega
      rw [this];exact disk5 _ _ _
    · have : k=6 := by omega
      rw [this];exact disk6 _ _ _
    · have : k=7 := by omega
      rw [this];exact disk7 _ _ _
  unfold test at ht
  rw [← h] at ht
  simpa using ht
set_option maxHeartbeats 3000000 in
set_option maxRecDepth 10000 in
theorem disks_with_projection {u v z : ℤ} (hc : IsCoprime u v) (hu : u % 2=1)
    (hz : ¬(3:ℤ)∣z) (he : u^3-2*v^3=z^5) :
    ∃ (s : ℤ) (X Y : K), disk s u v ∧ IsTwist s X Y ∧
      Y*(u-v*a)=3*eps s*(u+v*a) := by
  obtain ⟨s,α,hl,hr,ha,ee⟩ := extract hc hu hz he
  have e : (u:K)^3-2*(v:K)^3=(z:K)^5 := by exact_mod_cast he
  let b : K := (u:K)^2+u*v*a+(v:K)^2*a^2
  have hB : eps s*α^5*b=(z:K)^5 := by
    rw [← ee]
    unfold b
    linear_combination e - (v:K)^3*a_relation
  have hY : (eps s*α^5)^2 + 3*((u:K)+v*a)^2 = 4*b := by
    rw [← ee];unfold b;ring
  refine ⟨s, (z:K)/α^3, 3*(u+v*a)/α^5,disks_of_extract hl hr ee,?_,?_⟩
  · unfold IsTwist
    field_simp [eps_ne s,ha]
    linear_combination eps s*α^5*hY+4*hB
  · rw [ee];field_simp [ha]
end FctCube10.PureCubic.Five
end
