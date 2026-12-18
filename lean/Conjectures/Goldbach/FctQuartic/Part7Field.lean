import Mathlib
-- Adapted from the earlier fct_quartic team workspace, retaining the small exponent proofs.

namespace FctQuarticProof

-- Pure quintic arithmetic from Conjectures.Goldbach.FctCube15 by bangbangcow
-- at 7d4325b10. Included here to keep the community dependency count below 32.

-- QField
section
open Polynomial Algebra NumberField Module

namespace DyadicFive.Field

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

end DyadicFive.Field
end

-- QMaximal
section
open Polynomial Algebra NumberField Module

namespace DyadicFive.Field

theorem minpoly_a : minpoly ℚ a = X^5-C (2:ℚ) := by
  rw [minpoly.isIntegrallyClosed_eq_field_fractions' ℚ (integral_b a_relation), minpoly_b a_relation]
  norm_num [F, map_ofNat]

theorem norm_a : Algebra.norm ℚ a = 2 := by
  have h := Algebra.PowerBasis.norm_gen_eq_coeff_zero_minpoly pb
  rw [pb_gen,dim,minpoly_a] at h
  norm_num [coeff_X_pow] at h
  exact h

theorem discr_power : Algebra.discr ℚ pb.basis = 50000 := by
  have hh : aeval a (minpoly ℚ a).derivative = (5:K)*a^4 := by
    rw [minpoly_a,derivative_sub,derivative_X_pow,derivative_C]
    norm_num
  have hn : Algebra.norm ℚ (5:K) = 5^5 := by
    simpa [degree] using (Algebra.norm_natCast (S:=K) ℚ 5)
  rw [Algebra.discr_powerBasis_eq_norm,degree,pb_gen,hh,map_mul,map_pow,hn,norm_a]
  norm_num

noncomputable def shift : ℤ[X] := X^5+C 10*X^4+C 40*X^3+C 80*X^2+C 80*X^1+C 30
theorem monic_shift : shift.Monic := by unfold shift; monicity!
theorem degree_shift : shift.natDegree = 5 := by unfold shift; compute_degree!
theorem eisenstein_shift : shift.IsEisensteinAt (Ideal.span {(5:ℤ)}) := by
  constructor
  · rw [monic_shift.leadingCoeff, Ideal.mem_span_singleton]; decide
  · intro n hn
    rw [degree_shift] at hn
    rw [Ideal.mem_span_singleton]
    interval_cases n <;> norm_num [shift,coeff_X,coeff_X_pow,coeff_C_mul_X_pow]
  · rw [Ideal.span_singleton_pow,Ideal.mem_span_singleton]
    norm_num [shift,coeff_X_pow,coeff_C_mul_X_pow]

theorem p5 : Prime (5:ℤ) := Int.prime_iff_natAbs_prime.mpr (by decide)

theorem shift_min : minpoly ℤ (a-2) = shift := by
  apply minimum monic_shift (eisenstein_shift.irreducible
    ((Ideal.span_singleton_prime (by decide : (5:ℤ) ≠ 0)).mpr p5)
    monic_shift.isPrimitive (by rw [degree_shift]; decide))
  unfold shift
  simp only [map_add,map_mul,map_pow,aeval_X,map_ofNat]
  linear_combination a_relation

theorem shift_adjoin (R : Type*) [CommRing R] [Algebra R K] :
    adjoin R ({a-2}:Set K) = adjoin R ({a}:Set K) := by
  have h2 (x : K) : (2:K) ∈ adjoin R ({x}:Set K) := by
    simp
  apply le_antisymm
  · exact adjoin_singleton_le (sub_mem (subset_adjoin (Set.mem_singleton _)) (h2 _))
  · apply adjoin_singleton_le
    simpa using add_mem (subset_adjoin (R:=R) (Set.mem_singleton (a-2))) (h2 _)

set_option maxHeartbeats 950000 in
theorem in_adjoin {x : K} (hx : IsIntegral ℤ x) : x ∈ adjoin ℤ ({a}:Set K) := by
  have hi : IsIntegral ℤ pb.gen := integral_b a_relation
  have h := Algebra.discr_mul_isIntegral_mem_adjoin ℚ (B:=pb) hi hx
  rw [discr_power,pb_gen] at h
  have h2 : (2:ℤ)^4 • ((5:ℤ)^5 • x) ∈ adjoin ℤ ({a}:Set K) := by
    rw [← mul_smul, zsmul_eq_mul]
    rw [Algebra.smul_def] at h
    norm_num at h ⊢
    exact h
  have h5 := mem_adjoin_of_smul_prime_pow_smul_of_minpoly_isEisensteinAt (B:=pb)
    Int.prime_two hi (hx.smul ((5:ℤ)^5)) h2 (by erw [pb_gen,minpoly_b a_relation]; exact eisenstein_F)
  have htop : adjoin ℚ ({a-2}:Set K) = ⊤ := (shift_adjoin ℚ).trans pb.adjoin_gen_eq_top
  let pb' := PowerBasis.ofAdjoinEqTop (IsIntegral.of_finite ℚ (a-2)) htop
  rw [pb_gen] at h5
  rw [← shift_adjoin ℤ] at h5 ⊢
  exact mem_adjoin_of_smul_prime_pow_smul_of_minpoly_isEisensteinAt (B:=pb') p5
    ((integral_b a_relation).sub (show IsIntegral ℤ (2:K) by simpa only [one_add_one_eq_two] using (isIntegral_one.add isIntegral_one : IsIntegral ℤ ((1:K)+1)))) hx h5
    (by change (minpoly ℤ (a-2)).IsEisensteinAt _; erw [shift_min]; exact eisenstein_shift)

theorem integralCoordinates (x : 𝓞 K) :
    ∃ p q r s t : ℤ, x=(p:𝓞 K)+q*A+r*A^2+s*A^3+t*A^4 := by
  obtain ⟨p,q,r,s,t,he⟩ := adjoinCoordinates a_relation (in_adjoin x.isIntegral_coe)
  refine ⟨p,q,r,s,t,RingOfIntegers.coe_injective ?_⟩
  simp only [map_add,map_pow,map_mul,map_intCast]
  exact he

theorem discr_K : NumberField.discr K = 50000 := by
  have hi : IsIntegral ℤ pb.gen := integral_b a_relation
  have hmin := minpoly.isIntegrallyClosed_eq_field_fractions' ℚ hi
  apply Int.cast_injective (α:=ℚ)
  rw [NumberField.coe_discr]
  convert (Algebra.discr_eq_discr_of_toMatrix_coeff_isIntegral K
    (b:=integralBasis K) (b':=pb.basis) ?_ ?_).trans discr_power using 1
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

end DyadicFive.Field
end

-- QNorm
section
open NumberField Algebra Polynomial Module
open scoped nonZeroDivisors

namespace DyadicFive.Field

theorem norm_simple (n k : ℕ) (c : ℤ) (hk : n*k=6) :
    Algebra.norm ℤ (A^n - (c:𝓞 K)) = 2^n - c^5 := by
  let y : K := a^n - (c:K)
  have htop : adjoin ℚ ({y}:Set K) = ⊤ := by
    apply top_unique
    rw [← pb.adjoin_gen_eq_top,pb_gen]
    apply adjoin_singleton_le
    let S := adjoin ℚ ({y}:Set K)
    have h : a^n ∈ S := by
      have h' := add_mem (show y ∈ S from subset_adjoin (Set.mem_singleton _)) (intCast_mem S c)
      simpa [y] using h'
    have h' := S.smul_mem (pow_mem h k) (1/2:ℚ)
    rw [← pow_mul,hk,show (6:ℕ)=5+1 by decide,pow_succ,a_relation,Algebra.smul_def] at h'
    norm_num at h'
    convert h' using 1
    ring
  let b := PowerBasis.ofAdjoinEqTop (IsIntegral.of_finite ℚ y) htop
  have hd : b.dim = 5 := b.finrank.symm.trans degree
  let f : ℚ[X] := (X+C (c:ℚ))^5-C (2^n)
  have hm : f.Monic := by unfold f; monicity!
  have he : aeval b.gen f = 0 := by
    change aeval (a^n - (c:K)) f = 0
    rw [show f=(X+C (c:ℚ))^5-C (2^n) by rfl,map_sub,map_pow,map_add,aeval_C,aeval_C,
      aeval_X,map_intCast,map_pow,map_ofNat,sub_add_cancel,← pow_mul,mul_comm,
      pow_mul,a_relation,sub_self]
  have hmin : f = minpoly ℚ b.gen := by
    apply eq_of_monic_of_dvd_of_natDegree_le (minpoly.monic (IsIntegral.of_finite ℚ b.gen)) hm
      (minpoly.dvd ℚ b.gen he)
    rw [b.natDegree_minpoly,hd]
    unfold f
    compute_degree!
  have hn := Algebra.PowerBasis.norm_gen_eq_coeff_zero_minpoly b
  rw [hd,← hmin,coeff_zero_eq_eval_zero] at hn
  simp only [f,eval_sub,eval_pow,eval_add,eval_X,eval_C,zero_add] at hn
  apply (IsFractionRing.injective ℤ ℚ)
  rw [← Algebra.norm_localization (Rₘ:=ℚ) (Sₘ:=K) ℤ (nonZeroDivisors ℤ)]
  simp only [map_sub,map_pow,map_intCast,map_ofNat]
  change Algebra.norm ℚ b.gen = _
  rw [hn]
  norm_num

theorem norm_two : Algebra.norm ℤ A = 2 := by
  simpa using norm_simple 1 6 0 (by decide)
theorem norm_three : Algebra.norm ℤ (A^2-1) = 3 := by
  simpa using norm_simple 2 3 1 (by decide)
theorem norm_five : Algebra.norm ℤ (A^2+1) = 5 := by
  simpa using norm_simple 2 3 (-1) (by decide)
theorem norm_seven : Algebra.norm ℤ (A^3-1) = 7 := by
  simpa using norm_simple 3 2 1 (by decide)
theorem norm_thirteen : Algebra.norm ℤ (A^4-A^2+1) = 13 := by
  have h : Algebra.norm ℤ (A^6+1) = 65 := by simpa using norm_simple 6 1 (-1) (by decide)
  rw [show A^6+1=(A^4-A^2+1)*(A^2+1) by ring,map_mul,norm_five] at h
  omega

end DyadicFive.Field
end

-- QPID
section
open NumberField NumberField.InfinitePlace Module Ideal
open scoped nonZeroDivisors Real

namespace DyadicFive.Field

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

private theorem principal_prime_degree {I : Ideal (𝓞 K)} (hI : I.IsPrime) (hI0 : I≠⊥)
    (p : ℕ) (hp : p.Prime) (hn : I.absNorm=p) (hp' : p ≤ 15) :
    Submodule.IsPrincipal I := by
  have he : Nat.card ((𝓞 K) ⧸ I) = p := by
    rw [← hn,Ideal.absNorm_of_ne_bot hI0,Submodule.cardQuot_apply]
  let : Finite ((𝓞 K) ⧸ I) := Nat.finite_of_card_ne_zero (he ▸ hp.ne_zero)
  let := Fintype.ofFinite ((𝓞 K) ⧸ I)
  rw [Nat.card_eq_fintype_card] at he
  let e := (ZMod.ringEquivOfPrime ((𝓞 K) ⧸ I) hp he).symm
  let f := e.toRingHom.comp (Ideal.Quotient.mk I)
  have h := congrArg f A_relation
  simp only [map_pow,map_ofNat] at h
  have hmem (x : 𝓞 K) (hx : f x = 0) : x ∈ I := by
    apply Ideal.Quotient.eq_zero_iff_mem.mp
    apply e.injective
    rw [map_zero]
    exact hx
  have hps : p=2 ∨ p=3 ∨ p=5 ∨ p=7 ∨ p=11 ∨ p=13 := by
    exact (show ∀ q:Fin 16, q.val.Prime → q.val=2 ∨ q.val=3 ∨ q.val=5 ∨ q.val=7 ∨ q.val=11 ∨ q.val=13 by decide) ⟨p,by omega⟩ hp
  rcases hps with rfl|rfl|rfl|rfl|rfl|rfl
  · apply principal_of_prime_norm_member hI (x:=A) (hmem _ ?_) (by rw [norm_two]; decide)
    exact (show ∀ z : ZMod 2, z^5=2 → z=0 by decide) (f A) h
  · apply principal_of_prime_norm_member hI (x:=A^2-1) (hmem _ ?_) (by rw [norm_three]; decide)
    rw [map_sub,map_pow,map_one]
    exact (show ∀ z : ZMod 3, z^5=2 → z^2-1=0 by decide) (f A) h
  · apply principal_of_prime_norm_member hI (x:=A^2+1) (hmem _ ?_) (by rw [norm_five]; decide)
    rw [map_add,map_pow,map_one]
    exact (show ∀ z : ZMod 5, z^5=2 → z^2+1=0 by decide) (f A) h
  · apply principal_of_prime_norm_member hI (x:=A^3-1) (hmem _ ?_) (by rw [norm_seven]; decide)
    rw [map_sub,map_pow,map_one]
    exact (show ∀ z : ZMod 7, z^5=2 → z^3-1=0 by decide) (f A) h
  · exact ((show ∀ z : ZMod 11, z^5≠2 by decide) (f A) h).elim
  · apply principal_of_prime_norm_member hI (x:=A^4-A^2+1) (hmem _ ?_) (by rw [norm_thirteen]; decide)
    rw [map_add,map_sub,map_pow,map_pow,map_one]
    exact (show ∀ z : ZMod 13, z^5=2 → z^4-z^2+1=0 by decide) (f A) h

private theorem norm_nine {I : Ideal (𝓞 K)} (hI : I.IsPrime) (hI0 : I≠⊥)
    (hn : I.absNorm=9) (h3 : (3:𝓞 K) ∈ I) : Submodule.IsPrincipal I := by
  have he : Nat.card ((𝓞 K) ⧸ I) = 9 := by
    rw [← hn,Ideal.absNorm_of_ne_bot hI0,Submodule.cardQuot_apply]
  let : Finite ((𝓞 K) ⧸ I) := Nat.finite_of_card_ne_zero (by omega)
  let := Fintype.ofFinite ((𝓞 K) ⧸ I)
  rw [Nat.card_eq_fintype_card] at he
  have : I.IsMaximal := hI.isMaximal hI0
  let := Ideal.Quotient.field I
  let f := Ideal.Quotient.mk I
  have hz : (3:((𝓞 K) ⧸ I))=0 := by
    simpa only [map_ofNat] using (show f 3=0 from Ideal.Quotient.eq_zero_iff_mem.mpr h3)
  have h := congrArg f A_relation
  simp only [map_pow,map_ofNat] at h
  have h9 := FiniteField.pow_card (f A)
  rw [he] at h9
  apply principal_of_prime_norm_member hI (x:=A^2-1) _ (by rw [norm_three]; decide)
  apply Ideal.Quotient.eq_zero_iff_mem.mp
  change f (A^2-1)=0
  rw [map_sub,map_pow,map_one]
  linear_combination ((f A)^5+2)*h - f A*h9 + hz

theorem small_prime_principal {I : Ideal (𝓞 K)} (hI : I.IsPrime) (hI0 : I≠⊥)
    (hn : I.absNorm≤15) : Submodule.IsPrincipal I := by
  have : I.IsMaximal := hI.isMaximal hI0
  obtain ⟨p,n,hnp,hpI,hp,hpn⟩ := Ideal.exists_prime_and_absNorm_eq_pow I
  by_cases h2 : p=2
  · subst p
    apply principal_of_prime_norm_member hI (x:=A) _ (by rw [norm_two]; decide)
    apply hI.mem_of_pow_mem (n:=5)
    rw [A_relation]
    simpa using hpI
  by_cases h1 : n=1
  · rw [h1,pow_one] at hpn
    exact principal_prime_degree hI hI0 p hp hpn (by omega)
  have hp3 : 3 ≤ p := by have := hp.two_le; omega
  have hn2 : n=2 := by
    by_contra h
    have hh := (Nat.pow_le_pow_left hp3 3).trans (Nat.pow_le_pow_right hp.pos (show 3≤n by omega))
    omega
  subst n
  have hp3' : p=3 := by
    by_contra h
    have hh := Nat.pow_le_pow_left (show 4 ≤ p by omega) 2
    omega
  subst p
  exact norm_nine hI hI0 hpn (by simpa using hpI)

theorem real_places : nrRealPlaces K=1 := by
  classical
  have hlo : 0 < nrRealPlaces K := nrRealPlaces_pos_of_odd_finrank (by rw [degree]; decide)
  have hhi : nrRealPlaces K ≤ 1 := by
    apply Fintype.card_le_one_iff_subsingleton.mpr
    constructor
    intro v w
    have he : embedding_of_isReal v.prop = embedding_of_isReal w.prop := by
      apply AdjoinRoot.ringHom_ext (RingHom.ext_rat _ _)
      change embedding_of_isReal v.prop a = embedding_of_isReal w.prop a
      apply (show Odd (5:ℕ) by decide).pow_injective
      dsimp only
      rw [← map_pow,← map_pow,a_relation,map_ofNat,map_ofNat]
    apply Subtype.ext
    apply embedding_injective K
    apply DFunLike.ext
    intro x
    rw [← embedding_of_isReal_apply v.prop,← embedding_of_isReal_apply w.prop,he]
  omega

theorem complex_places : nrComplexPlaces K=2 := by
  have hc := (card_add_two_mul_card_eq_rank K).trans degree
  rw [real_places] at hc
  omega

theorem minkowski_bound :
    (4/π)^2 * ((Nat.factorial 5:ℝ) / (5:ℝ)^5 * Real.sqrt |((50000:ℤ):ℝ)|) < 16 := by
  have hs : Real.sqrt 50000 < 224 := (Real.sqrt_lt' (by norm_num)).mpr (by norm_num)
  norm_num [Nat.factorial]
  rw [div_pow, div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]
  nlinarith only [hs, Real.pi_gt_three]

theorem quintic_pid : IsPrincipalIdealRing (𝓞 K) := by
  apply NumberField.RingOfIntegers.isPrincipalIdealRing_of_isPrincipal_of_norm_le_of_isPrime
  intro I hI hN
  apply small_prime_principal hI (nonZeroDivisors.ne_zero I.prop)
  rw [degree,complex_places,discr_K] at hN
  have h : (Ideal.absNorm (I:Ideal (𝓞 K)) : ℝ) < 16 := hN.trans_lt minkowski_bound
  have h' : Ideal.absNorm (I:Ideal (𝓞 K)) < 16 := by exact_mod_cast h
  omega

end DyadicFive.Field
end

-- QUnits
section
open NumberField NumberField.InfinitePlace Module

namespace DyadicFive.Field

noncomputable def e : 𝓞 K := A-1
noncomputable def f : 𝓞 K := A^2+A^3-1

noncomputable def E : (𝓞 K)ˣ := Units.mkOfMulEqOne e (A^4+A^3+A^2+A+1) (by
  unfold e
  linear_combination A_relation)
noncomputable def U : (𝓞 K)ˣ := Units.mkOfMulEqOne f (A^4-A^3+A^2-1) (by
  unfold f
  linear_combination A^2*A_relation)

theorem e_unit : IsUnit e := ⟨E,rfl⟩
theorem f_unit : IsUnit f := ⟨U,rfl⟩

theorem sq_parity {p q r s t : ℤ} (x : 𝓞 K)
    (h : (p:𝓞 K)+q*A+r*A^2+s*A^3+t*A^4=x^2) : 2∣q ∧ 2∣s := by
  obtain ⟨i,j,k,l,m,rfl⟩ := integralCoordinates x
  have h' := coordinates_unique A_relation
    (p:=p-(i^2+4*j*m+4*k*l)) (q:=q-2*(i*j+2*k*m+l^2))
    (r:=r-(2*i*k+j^2+4*l*m)) (s:=s-2*(i*l+j*k+m^2)) (t:=t-(2*i*m+2*j*l+k^2))
    (by
      push_cast
      linear_combination h + ((m:𝓞 K)^2*A^3+(2*k*m+l^2:𝓞 K)*A+
        (2*j*m+2*k*l:𝓞 K)+2*l*m*A^2)*A_relation)
  omega

private def SignedSq (z : 𝓞 K) := ∃ x : 𝓞 K, z=x^2 ∨ z= -(x^2)

private theorem non_square {p q r s t : ℤ} {z : 𝓞 K}
    (hz : z=(p:𝓞 K)+q*A+r*A^2+s*A^3+t*A^4) (ho : ¬2∣q ∨ ¬2∣s) : ¬SignedSq z := by
  rintro ⟨x,h|h⟩
  · have hs := sq_parity x (hz.symm.trans h)
    omega
  · have hs := sq_parity (p:= -p) (q:= -q) (r:= -r) (s:= -s) (t:= -t) x (by
      push_cast
      linear_combination hz-h)
    omega

private theorem independent :
    ¬SignedSq e ∧ ¬SignedSq f ∧ ¬SignedSq (e*f) := by
  refine ⟨non_square (p:= -1) (q:=1) (r:=0) (s:=0) (t:=0) ?_ (by decide),
    non_square (p:= -1) (q:=0) (r:=1) (s:=1) (t:=0) ?_ (by decide),
    non_square (p:=1) (q:= -1) (r:= -1) (s:=0) (t:=1) ?_ (by decide)⟩ <;>
    simp only [e,f,Int.cast_neg,Int.cast_one,Int.cast_zero] <;> ring

theorem unit_rank : NumberField.Units.rank K = 2 := by
  rw [NumberField.Units.rank,card_eq_nrRealPlaces_add_nrComplexPlaces,real_places,complex_places]

private noncomputable def i₀ : Fin (NumberField.Units.rank K) := ⟨0,by rw [unit_rank]; decide⟩
private noncomputable def i₁ : Fin (NumberField.Units.rank K) := ⟨1,by rw [unit_rank]; decide⟩
private noncomputable def g := NumberField.Units.fundSystem K i₀
private noncomputable def h := NumberField.Units.fundSystem K i₁

private theorem unit_powers (x : (𝓞 K)ˣ) :
    ∃ a : ℤ × ℤ, x = g^a.1*h^a.2 ∨ x = -(g^a.1*h^a.2) := by
  obtain ⟨⟨z,c⟩,he,_⟩ := NumberField.Units.exist_unique_eq_mul_prod K x
  have hset : (Finset.univ : Finset (Fin (NumberField.Units.rank K))) = {i₀,i₁} := by
    ext i
    have hi : i.val < 2 := i.isLt.trans_eq unit_rank
    simp only [Finset.mem_univ,Finset.mem_insert,Finset.mem_singleton,Fin.ext_iff,true_iff]
    change i.val=0 ∨ i.val=1
    omega
  change x = (z : (𝓞 K)ˣ) * ∏ i, NumberField.Units.fundSystem K i ^ c i at he
  rw [hset,Finset.prod_insert (by simp [i₀,i₁]),Finset.prod_singleton] at he
  refine ⟨(c i₀,c i₁),?_⟩
  have ho : Odd (finrank ℚ K) := by rw [degree]; decide
  rcases NumberField.Units.torsion_eq_one_or_neg_one_of_odd_finrank ho z with hz|hz
  · left; simpa only [g,h,hz,one_mul] using he
  · right; simpa only [g,h,hz,neg_one_mul] using he

private noncomputable def expPair (x : (𝓞 K)ˣ) := (unit_powers x).choose
private noncomputable def tag (x : (𝓞 K)ˣ) : Fin 4 :=
  let a := expPair x
  ⟨(2*(a.1 % 2)+a.2 % 2).toNat, by omega⟩

private theorem same_tag {x y : (𝓞 K)ˣ} (he : tag x = tag y) :
    ∃ z : 𝓞 K, (x:𝓞 K) = y*z^2 ∨ (x:𝓞 K) = -(y*z^2) := by
  let a := expPair x
  let b := expPair y
  let i := (a.1-b.1)/2
  let j := (a.2-b.2)/2
  have hp : (2*(a.1 % 2)+a.2 % 2).toNat = (2*(b.1 % 2)+b.2 % 2).toNat := congrArg Fin.val he
  have hz : g^a.1*h^a.2 = g^b.1*h^b.2*(g^i*h^j)^2 := by
    rw [mul_pow, mul_mul_mul_comm, sq, sq, ← zpow_add, ← zpow_add, ← zpow_add, ← zpow_add,
      show b.1+(i+i)=a.1 by unfold i; omega, show b.2+(j+j)=a.2 by unfold j; omega]
  have hx : x=g^a.1*h^a.2 ∨ x= -(g^a.1*h^a.2) := (unit_powers x).choose_spec
  have hy : y=g^b.1*h^b.2 ∨ y= -(g^b.1*h^b.2) := (unit_powers y).choose_spec
  rw [hz] at hx
  refine ⟨↑(g^i*h^j),?_⟩
  rcases hx with hx|hx <;> rcases hy with hy|hy <;> simp [hx,hy]

private theorem key_one {x : (𝓞 K)ˣ} (he : tag x = tag 1) : SignedSq (x:𝓞 K) := by
  obtain ⟨z,hz⟩ := same_tag he
  exact ⟨z, by simpa using hz⟩

private theorem key_prod {x y : (𝓞 K)ˣ} (he : tag x = tag y) :
    SignedSq ((x:𝓞 K)*(y:𝓞 K)) := by
  obtain ⟨z,hz⟩ := same_tag he
  refine ⟨(y:𝓞 K)*z,?_⟩
  rcases hz with hz|hz
  · left; rw [hz]; ring
  · right; rw [hz]; ring

private theorem key_cancel {x y : (𝓞 K)ˣ} (he : tag (x*y) = tag y) : SignedSq (x:𝓞 K) := by
  obtain ⟨z,hz⟩ := same_tag he
  rw [Units.val_mul,mul_comm] at hz
  have hy : (y:𝓞 K) ≠ 0 := y.ne_zero
  refine ⟨z,?_⟩
  rcases hz with hz|hz
  · exact .inl (mul_left_cancel₀ hy hz)
  · rw [← mul_neg] at hz
    exact .inr (mul_left_cancel₀ hy hz)

private theorem tag_cases (x : (𝓞 K)ˣ) :
    tag x=tag 1 ∨ tag x=tag E ∨ tag x=tag U ∨ tag x=tag (E*U) := by
  obtain ⟨he,hf,hef⟩ := independent
  have he1 : tag E ≠ tag 1 := fun h => he (key_one h)
  have hf1 : tag U ≠ tag 1 := fun h => hf (key_one h)
  have hef1 : tag (E*U) ≠ tag 1 := fun h => hef (key_one h)
  have hef2 : tag E ≠ tag U := fun h => hef (key_prod h)
  have hef3 : tag (E*U) ≠ tag U := fun h => he (key_cancel h)
  have hef4 : tag (E*U) ≠ tag E := fun h => hf (key_cancel (by rw [mul_comm]; exact h))
  have hcard : ({tag 1,tag E,tag U,tag (E*U)} : Finset (Fin 4)) = Finset.univ := by
    apply Finset.eq_univ_of_card
    simp [Finset.card_insert_of_notMem,Ne.symm he1,Ne.symm hf1,Ne.symm hef1,hef2,
      Ne.symm hef3,Ne.symm hef4]
  simpa only [Finset.mem_insert,Finset.mem_singleton] using
    (show tag x ∈ ({tag 1,tag E,tag U,tag (E*U)} : Finset (Fin 4)) by rw [hcard]; simp)

theorem unit_cases (x : 𝓞 K) (hu : IsUnit x) :
    ∃ z : 𝓞 K, x=z^2 ∨ x= -(z^2) ∨ x=e*z^2 ∨ x= -(e*z^2) ∨ x=f*z^2 ∨
      x= -(f*z^2) ∨ x=(e*f)*z^2 ∨ x= -((e*f)*z^2) := by
  obtain ⟨u,rfl⟩ := hu
  rcases tag_cases u with h|h|h|h
  · obtain ⟨z,hz⟩ := key_one h
    exact ⟨z, by tauto⟩
  · obtain ⟨z,hz⟩ := same_tag h
    change (u:𝓞 K) = e*z^2 ∨ (u:𝓞 K) = -(e*z^2) at hz
    exact ⟨z, by tauto⟩
  · obtain ⟨z,hz⟩ := same_tag h
    change (u:𝓞 K) = f*z^2 ∨ (u:𝓞 K) = -(f*z^2) at hz
    exact ⟨z, by tauto⟩
  · obtain ⟨z,hz⟩ := same_tag h
    change (u:𝓞 K) = (e*f)*z^2 ∨ (u:𝓞 K) = -((e*f)*z^2) at hz
    exact ⟨z, by tauto⟩

end DyadicFive.Field
end
end FctQuarticProof
