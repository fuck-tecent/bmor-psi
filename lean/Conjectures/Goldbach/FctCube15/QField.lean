import Mathlib

open Polynomial Algebra NumberField Module

namespace FctCube15.Quintic

noncomputable def F : ℤ[X] := X^5-C 2

theorem monic_F : F.Monic := by unfold F; monicity!
theorem degree_F : F.natDegree=5 := by unfold F; compute_degree!

theorem eisenstein_F : F.IsEisensteinAt (Ideal.span {(2:ℤ)}) := by
  constructor
  · rw [monic_F.leadingCoeff, Ideal.mem_span_singleton]; decide
  · intro n hn
    rw [degree_F] at hn
    rw [Ideal.mem_span_singleton]
    interval_cases n <;> norm_num [F,coeff_X_pow]
  · rw [Ideal.span_singleton_pow,Ideal.mem_span_singleton]
    norm_num [F,coeff_X_pow]

theorem irreducible_F : Irreducible F :=
  eisenstein_F.irreducible ((Ideal.span_singleton_prime (by decide : (2:ℤ) ≠ 0)).mpr
    Int.prime_two) monic_F.isPrimitive (by rw [degree_F]; decide)

variable {O : Type*} [CommRing O]

theorem eval_F {b : O} (hb : b^5 = 2) : aeval b F = 0 := by
  rw [F,map_sub,map_pow,aeval_X,aeval_C,map_ofNat,hb,sub_self]

theorem integral_b {b : O} (hb : b^5 = 2) : IsIntegral ℤ b :=
  ⟨F,monic_F,eval_F hb⟩

theorem adjoinCoordinates {b x : O} (hb : b^5 = 2) (hx : x ∈ adjoin ℤ ({b}:Set O)) :
    ∃ p q r s t : ℤ, x=(p:O)+q*b+r*b^2+s*b^3+t*b^4 := by
  induction hx using Algebra.adjoin_induction with
  | mem y hy =>
    obtain rfl := Set.mem_singleton_iff.mp hy
    exact ⟨0,1,0,0,0,by simp⟩
  | algebraMap a => exact ⟨a,0,0,0,0,by simp⟩
  | add x y _ _ h1 h2 =>
    obtain ⟨p,q,r,s,t,rfl⟩ := h1
    obtain ⟨i,j,k,l,m,rfl⟩ := h2
    exact ⟨p+i,q+j,r+k,s+l,t+m,by push_cast; ring⟩
  | mul x y _ _ h1 h2 =>
    obtain ⟨p,q,r,s,t,rfl⟩ := h1
    obtain ⟨i,j,k,l,m,rfl⟩ := h2
    refine ⟨p*i+2*(q*m+r*l+s*k+t*j),p*j+q*i+2*(r*m+s*l+t*k),
      p*k+q*j+r*i+2*(s*m+t*l),p*l+q*k+r*j+s*i+2*t*m,p*m+q*l+r*k+s*j+t*i,?_⟩
    push_cast
    linear_combination ((q:O)*m+r*l+s*k+t*j+((r:O)*m+s*l+t*k)*b+
      ((s:O)*m+t*l)*b^2+t*m*b^3)*hb

variable [IsDomain O] [CharZero O]

theorem minimum {b : O} {f : ℤ[X]} (hm : f.Monic) (hi : Irreducible f)
    (he : aeval b f = 0) : minpoly ℤ b = f := by
  have hb : IsIntegral ℤ b := ⟨f,hm,he⟩
  have hd : minpoly ℤ b ∣ f := minpoly.isIntegrallyClosed_dvd hb he
  have hd' : f ∣ minpoly ℤ b := (minpoly.irreducible hb).dvd_symm hi hd
  exact (minpoly.IsIntegrallyClosed.unique_of_degree_le_degree_minpoly hm he
    (degree_le_of_dvd hd' (minpoly.ne_zero hb))).symm

theorem minpoly_b {b : O} (hb : b^5=2) : minpoly ℤ b = F :=
  minimum monic_F irreducible_F (eval_F hb)

theorem coordinates_unique {b : O} (hb : b^5=2) {p q r s t : ℤ}
    (h : (p:O)+q*b+r*b^2+s*b^3+t*b^4=0) : p=0 ∧ q=0 ∧ r=0 ∧ s=0 ∧ t=0 := by
  let P : ℤ[X] := C p+C q*X^1+C r*X^2+C s*X^3+C t*X^4
  have hP : aeval b P = 0 := by simpa [P] using h
  have h0 : P=0 := by
    by_contra hn
    have hd := minpoly.IsIntegrallyClosed.degree_le_of_ne_zero hn hP
    rw [minpoly_b hb,degree_eq_natDegree monic_F.ne_zero,degree_F] at hd
    have hu : P.degree ≤ 4 := by unfold P; compute_degree!
    exact (show ¬ ((5:ℕ):WithBot ℕ) ≤ 4 by decide) (hd.trans hu)
  have hcoeff (i : ℕ) := congrArg (fun Q : ℤ[X] => Q.coeff i) h0
  have t0 := hcoeff 0
  have t1 := hcoeff 1
  have t2 := hcoeff 2
  have t3 := hcoeff 3
  have t4 := hcoeff 4
  simp only [P,coeff_add,coeff_C_mul_X_pow,coeff_C,coeff_zero] at t0 t1 t2 t3 t4
  norm_num at t0 t1 t2 t3 t4
  exact ⟨t0,t1,t2,t3,t4⟩

noncomputable def FQ : ℚ[X] := F.map (Int.castRingHom ℚ)
theorem irr_FQ : Irreducible FQ :=
  (Polynomial.IsPrimitive.Int.irreducible_iff_irreducible_map_cast monic_F.isPrimitive).mp irreducible_F
instance : Fact (Irreducible FQ) := ⟨irr_FQ⟩
abbrev K := AdjoinRoot FQ
noncomputable def a : K := AdjoinRoot.root FQ
theorem a_relation : a^5=2 := by
  have h : AdjoinRoot.mk FQ FQ=0 := AdjoinRoot.mk_self
  have e : FQ=X^5-2 := by simp [FQ,F]
  conv at h => enter [1,2]; rw [e]
  simp only [map_sub,map_pow,AdjoinRoot.mk_X,map_ofNat] at h
  exact sub_eq_zero.mp h

noncomputable def pb : PowerBasis ℚ K := AdjoinRoot.powerBasis irr_FQ.ne_zero
theorem pb_gen : pb.gen = a := rfl
theorem degree : finrank ℚ K=5 := by
  rw [pb.finrank]
  change FQ.natDegree=5
  rw [FQ,monic_F.natDegree_map,degree_F]
theorem dim : pb.dim = 5 := pb.finrank.symm.trans degree
noncomputable def A : 𝓞 K := ⟨a,integral_b a_relation⟩
theorem A_relation : A^5=2 := by
  apply RingOfIntegers.coe_injective
  rw [map_pow,map_ofNat]
  exact a_relation

end FctCube15.Quintic
