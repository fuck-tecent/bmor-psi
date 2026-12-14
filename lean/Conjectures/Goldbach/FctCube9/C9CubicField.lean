import Mathlib.NumberTheory.NumberField.Basic
import Mathlib.RingTheory.AdjoinRoot
import Mathlib.RingTheory.Polynomial.Eisenstein.Basic
import Mathlib.RingTheory.Polynomial.GaussLemma
import Mathlib.FieldTheory.Minpoly.IsIntegrallyClosed
import Mathlib.RingTheory.Adjoin.PowerBasis
import Mathlib.Tactic

open Polynomial Algebra NumberField Module
namespace FctCube9.PureCubic

noncomputable def F : ℤ[X] := X^3+C 3*X^2-C 6
theorem monic_F : F.Monic := by unfold F; monicity!
theorem degree_F : F.natDegree=3 := by unfold F; compute_degree!
theorem eisenstein_F : F.IsEisensteinAt (Ideal.span {(3:ℤ)}) := by
  constructor
  · rw [monic_F.leadingCoeff, Ideal.mem_span_singleton]; decide
  · intro n hn
    rw [degree_F] at hn
    rw [Ideal.mem_span_singleton]
    interval_cases n <;> norm_num [F,coeff_X_pow,coeff_C_mul_X_pow]
  · rw [Ideal.span_singleton_pow,Ideal.mem_span_singleton]
    norm_num [F,coeff_X_pow,coeff_C_mul_X_pow]

theorem irreducible_F : Irreducible F :=
  eisenstein_F.irreducible ((Ideal.span_singleton_prime (by decide : (3:ℤ) ≠ 0)).mpr
    (Int.prime_iff_natAbs_prime.mpr (by decide))) monic_F.isPrimitive (by rw [degree_F]; decide)

variable {O : Type*} [CommRing O]

theorem aeval_F {b : O} (hb : b^3+3*b^2-6=0) : aeval b F = 0 := by
  rw [F,map_sub,map_add,map_mul,map_pow,map_pow,aeval_C,aeval_C,aeval_X,map_ofNat,map_ofNat]; exact hb

theorem integral_b {b : O} (hb : b^3+3*b^2-6=0) : IsIntegral ℤ b :=
  ⟨F,monic_F,aeval_F hb⟩

theorem adjoinCoordinates {b x : O} (hb : b^3+3*b^2-6=0) (hx : x ∈ adjoin ℤ ({b}:Set O)) :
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
    refine ⟨p*i+6*(q*k+r*j)-18*r*k,p*j+q*i+6*r*k,p*k+q*j+r*i-3*(q*k+r*j)+9*r*k,?_⟩
    push_cast
    linear_combination ((q:O)*k+r*j+(b-3)*r*k)*hb

variable [IsDomain O] [CharZero O]

theorem minpoly_b {b : O} (hb : b^3+3*b^2-6=0) : minpoly ℤ b = F := by
  have hi := integral_b hb
  have hd : minpoly ℤ b ∣ F := minpoly.isIntegrallyClosed_dvd hi (aeval_F hb)
  have hd' : F ∣ minpoly ℤ b := (minpoly.irreducible hi).dvd_symm irreducible_F hd
  exact (minpoly.IsIntegrallyClosed.unique_of_degree_le_degree_minpoly monic_F (aeval_F hb)
    (degree_le_of_dvd hd' (minpoly.ne_zero hi))).symm

theorem coordinates_unique {b : O} (hb : b^3+3*b^2-6=0) {p q r : ℤ}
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
theorem a_relation : a^3+3*a^2-6=0 := by
  have h : AdjoinRoot.mk FQ FQ=0 := AdjoinRoot.mk_self
  have e : FQ=X^3+3*X^2-6 := by simp [FQ,F]
  conv at h => enter [1,2]; rw [e]
  simp only [map_add,map_sub,map_mul,map_pow,AdjoinRoot.mk_X,map_ofNat] at h
  exact h
theorem degree : finrank ℚ K=3 := by
  rw [(AdjoinRoot.powerBasis irr_FQ.ne_zero).finrank]
  change FQ.natDegree=3
  rw [FQ,monic_F.natDegree_map,degree_F]
noncomputable def A : 𝓞 K := ⟨a,integral_b a_relation⟩
theorem A_relation : A^3+3*A^2-6=0 := by
  apply RingOfIntegers.coe_injective
  simpa only [map_sub,map_add,map_mul,map_pow,map_ofNat,map_zero] using
    (show (algebraMap (𝓞 K) K A)^3 + 3 * (algebraMap (𝓞 K) K A)^2-6=0 from a_relation)



end FctCube9.PureCubic
