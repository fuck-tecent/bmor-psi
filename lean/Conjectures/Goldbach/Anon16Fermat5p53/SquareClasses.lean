import Conjectures.Goldbach.Anon16Fermat5p53.DyadicUnits
import Conjectures.Goldbach.Anon16Fermat5p11.Part016

/- Adapted from quietsmile, Anon16Fermat5p43 (77218fb19). -/
/- Adapted from Anon16Fermat5p29 Parts 7Class and 8Halving.
   Here 5 has order 52 modulo 53, so there is just one nonlinear factor. -/
namespace Fermat553.Cert
open NumberField Polynomial
variable {K : Type*} [Field K] [NumberField K]

theorem pb_minpoly (pb : PowerBasis ℚ K) (hd : pb.dim = 53)
    (hx : pb.gen^53 = 2) : minpoly ℚ pb.gen = X^53 - C 2 := by
  symm
  apply Polynomial.eq_of_monic_of_dvd_of_natDegree_le
    (minpoly.monic pb.isIntegral_gen) (monic_X_pow_sub_C _ (by decide))
  · apply minpoly.dvd
    rw [map_sub,map_pow,aeval_X,hx,aeval_C,map_ofNat,sub_self]
  · rw [natDegree_X_pow_sub_C,pb.natDegree_minpoly,hd]

end Fermat553.Cert
section
namespace Fermat553.Cert
open NumberField Polynomial

noncomputable def binomial : ℚ[X] := X^53 - C 2

theorem integral_generator {R : Type*} [CommRing R] {x : R} (hx : x^53=2) :
    IsIntegral ℤ x := by
  refine IsIntegral.of_pow (n:=53) (by decide) ?_
  rw [hx]
  exact isIntegral_natCast 2

theorem binomial_irred : Irreducible binomial := by
  apply irreducible_X_pow_sub_C_of_prime (show Nat.Prime 53 by decide)
  intro r hr
  obtain ⟨a,ha⟩ := IsIntegrallyClosed.isIntegral_iff.mp (integral_generator hr)
  rw [←ha,←map_pow] at hr
  have ht : a^53 = 2 := by
    apply (IsFractionRing.injective ℤ ℚ)
    rw [map_ofNat,hr]
  have hab : a.natAbs^53 = 2 := by
    rw [←Int.natAbs_pow,ht]; rfl
  rcases le_or_gt a.natAbs 1 with h|h
  · have hh := Nat.pow_le_pow_left h 53
    rw [hab] at hh
    exact (by decide : ¬ (2:ℕ) ≤ 1^53) hh
  · have hh := Nat.pow_le_pow_left (show 2 ≤ a.natAbs from h) 53
    omega

instance instBinomial : Fact (Irreducible binomial) := ⟨binomial_irred⟩

noncomputable def genBasis := AdjoinRoot.powerBasis binomial_irred.ne_zero

theorem genBasis_dim : genBasis.dim = 53 := by
  rw [genBasis, AdjoinRoot.powerBasis_dim, binomial, natDegree_X_pow_sub_C]

theorem root_pow : (AdjoinRoot.root binomial)^53 = 2 := by
  have he : aeval (AdjoinRoot.root binomial) (X^53 - C (2:ℚ)) = 0 :=
    (AdjoinRoot.aeval_eq binomial).trans AdjoinRoot.mk_self
  rw [map_sub,map_pow,aeval_X,aeval_C,map_ofNat] at he
  exact sub_eq_zero.mp he

noncomputable def theta : 𝓞 (AdjoinRoot binomial) :=
  ⟨AdjoinRoot.root binomial,integral_generator root_pow⟩

theorem theta_pow : theta^53 = 2 := by
  apply RingOfIntegers.ext
  rw [RingOfIntegers.coe_eq_algebraMap, RingOfIntegers.coe_eq_algebraMap, map_pow, map_ofNat]
  exact root_pow

theorem genBasis_gen : genBasis.gen = (theta:AdjoinRoot binomial) := by
  exact AdjoinRoot.powerBasis_gen binomial_irred.ne_zero

end Fermat553.Cert

end
namespace Fermat553.Cert
open NumberField Polynomial
variable {K : Type*} [Field K] [NumberField K]

theorem has_power_basis (hd : Module.finrank ℚ K = 53) {x : K} (hx : x^53=2) :
    ∃ pb : PowerBasis ℚ K, pb.dim = 53 ∧ pb.gen = x := by
  have hr : genBasis.gen ^ 53 = 2 := by
    rw [genBasis,AdjoinRoot.powerBasis_gen,root_pow]
  have hh : aeval x (minpoly ℚ genBasis.gen) = 0 := by
    rw [pb_minpoly genBasis genBasis_dim hr,map_sub,map_pow,aeval_X,hx,aeval_C,
      map_ofNat,sub_self]
  let f := genBasis.lift x hh
  have hfd : Module.finrank ℚ (AdjoinRoot binomial) = Module.finrank ℚ K := by
    rw [genBasis.finrank,genBasis_dim,hd]
  have hi : Function.Injective f := f.toRingHom.injective
  have hs : Function.Surjective f :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hfd
      (f:=f.toLinearMap)).mp hi
  let e := AlgEquiv.ofBijective f ⟨hi,hs⟩
  refine ⟨genBasis.map e, (genBasis.map_dim e).trans genBasis_dim, ?_⟩
  rw [PowerBasis.map_gen]
  change f genBasis.gen = x
  exact genBasis.lift_gen x hh

end Fermat553.Cert
/- Adapt the fractional ideal argument and residue-degree test of
   bangbangcow's Anon16Fermat5p11 Parts 016 and 090. -/
namespace Fermat553.Cert
open NumberField IsDedekindDomain FractionalIdeal
open scoped nonZeroDivisors

variable {K : Type*} [Field K] [NumberField K] {b : 𝓞 K}

theorem unit_square (hodd : ∀ c : ClassGroup (𝓞 K), c^2 = 1 → c = 1)
    {z : K} (hz : z ≠ 0) (he : ∀ w : HeightOneSpectrum (𝓞 K), IsSquare (w.valuation K z)) :
    ∃ (u : (𝓞 K)ˣ) (x : K), z=(u.val:K)*x^2 := by
  obtain ⟨J,hJ⟩ := F511Field.ideal_square
    (R:=𝓞 K) (K:=K) (spanSingleton_ne_zero_iff.mpr hz) (by
      intro v
      obtain ⟨a,ha⟩ := he v
      have ha0 : a ≠ 0 := by
        intro h
        rw [h,mul_zero] at ha
        exact ((v.valuation K).ne_zero_iff.mpr hz) ha
      induction a using WithZero.expRecOn with
      | zero => contradiction
      | exp a =>
        rw [F511Field.principal_value v hz, ← WithZero.exp_add, WithZero.exp_inj] at ha
        exact ⟨-a, by omega⟩)
  have hp : (J : Submodule (𝓞 K) K).IsPrincipal := by
    obtain (rfl | ⟨u, rfl⟩) := GroupWithZero.eq_zero_or_unit J
    · exact False.elim ((spanSingleton_ne_zero_iff.mpr hz : spanSingleton (𝓞 K)⁰ z ≠ 0)
        (hJ.symm.trans (zero_pow (by decide))))
    rw [← ClassGroup.mk_eq_one_iff]
    apply hodd
    rw [← map_pow, ClassGroup.mk_eq_one_iff]
    change (((u : FractionalIdeal (𝓞 K)⁰ K)^2 : FractionalIdeal (𝓞 K)⁰ K) :
      Submodule (𝓞 K) K).IsPrincipal
    rw [hJ]
    exact (FractionalIdeal.isPrincipal_iff _).mpr ⟨_,rfl⟩
  obtain ⟨y,hy⟩ := (FractionalIdeal.isPrincipal_iff J).mp hp
  rw [hy,←map_pow,spanSingleton_eq_spanSingleton] at hJ
  obtain ⟨u,hu⟩ := hJ
  exact ⟨u,y,by rw [←hu, Units.smul_def, Algebra.smul_def]⟩

open Polynomial in
theorem norm_linear (hd : Module.finrank ℚ K = 53) (hb : b^53 = 2) :
    Algebra.norm ℤ (1+b^2) = 5 := by
  have ht : (b:K)^53 = 2 := by rw [RingOfIntegers.coe_eq_algebraMap,←map_pow,hb,map_ofNat]
  obtain ⟨pb,_,hpg⟩ := has_power_basis hd ht
  let x : K := 1+(b:K)^2
  have hx : (x-1)^53 = 4 := by
    rw [show x-1 = (b:K)^2 by unfold x; ring, ←pow_mul, Nat.mul_comm, pow_mul, ht]
    norm_num
  have ht' : Algebra.adjoin ℚ ({x} : Set K) = ⊤ := by
    apply PowerBasis.adjoin_eq_top_of_gen_mem_adjoin (B:=pb)
    have he : pb.gen = algebraMap ℚ K (1/2) * (x-1)^27 := by
      rw [hpg, show x-1 = (b:K)^2 by unfold x; ring, ←pow_mul, show 2*27 = 53+1 by decide,
        pow_succ,ht,map_div₀,map_one,map_ofNat]
      ring
    rw [he]
    exact Subalgebra.mul_mem _ (Subalgebra.algebraMap_mem _ _) (Subalgebra.pow_mem _
      (Subalgebra.sub_mem _ (Algebra.subset_adjoin (Set.mem_singleton x)) (Subalgebra.one_mem _)) _)
  let px := PowerBasis.ofAdjoinEqTop' (IsIntegral.of_finite ℚ x) ht'
  have pg : px.gen = x := PowerBasis.ofAdjoinEqTop'_gen _ _
  have pd := px.finrank.symm.trans hd
  have hh : minpoly ℚ px.gen = (X-C 1)^53-C 4 := by
    symm
    apply Polynomial.eq_of_monic_of_dvd_of_natDegree_le (minpoly.monic px.isIntegral_gen)
      (((monic_X_sub_C (1:ℚ)).pow 53).sub_of_left ?_)
    · apply minpoly.dvd
      rw [map_sub,map_pow,map_sub,aeval_X,aeval_C,pg,map_one,hx,aeval_C,map_ofNat,sub_self]
    · rw [px.natDegree_minpoly,pd]
      apply (natDegree_sub_le _ _).trans
      rw [natDegree_pow,natDegree_X_sub_C,natDegree_C];decide
    · rw [degree_pow,degree_X_sub_C,degree_C (by norm_num)];decide
  have hn : Algebra.norm ℚ x = 5 := by
    rw [←pg,Algebra.PowerBasis.norm_gen_eq_coeff_zero_minpoly,hh,pd,coeff_zero_eq_eval_zero,eval_sub,eval_pow,eval_sub,eval_X,eval_C,eval_C]
    norm_num
  apply Int.cast_injective (α := ℚ)
  rw [Algebra.coe_norm_int,RingOfIntegers.coe_eq_algebraMap,map_add,map_one,map_pow,Int.cast_ofNat]
  exact hn

theorem prime_linear (hd : Module.finrank ℚ K = 53) (hb : b^53=2) :
    Prime (1+b^2) := by
  apply Ideal.prime_of_irreducible_absNorm_span
  rw [Ideal.absNorm_span_singleton, norm_linear hd hb]
  exact (by decide : Nat.Prime 5).prime.irreducible

end Fermat553.Cert
namespace Fermat553.UnitCert
open Fermat553.C53 NumberField

variable {K : Type*} [Field K] [NumberField K] {b : 𝓞 K}

theorem prime_root (hd : Module.finrank ℚ K = 53) (he : b^53=2) : Prime b := by
  have hn : Algebra.norm ℤ b = 2 := by
    apply (Odd.strictMono_pow (R := ℤ) (by decide : Odd (53:ℕ))).injective
    change (Algebra.norm ℤ b)^53 = (2:ℤ)^53
    rw [←map_pow,he]
    simpa only [Nat.cast_ofNat,RingOfIntegers.rank,hd] using
      (Algebra.norm_natCast ℤ (S := 𝓞 K) 2)
  apply Ideal.prime_of_irreducible_absNorm_span
  rw [Ideal.absNorm_span_singleton,hn]
  exact Nat.prime_two.prime.irreducible


end Fermat553.UnitCert
namespace Fermat553.UnitCert
open NumberField Fermat553.C53 Fermat553.Cert
variable {K : Type*} [Field K] [NumberField K] {b : 𝓞 K}

def other (b : 𝓞 K) := ∑ i ∈ Finset.range 53, (-(b^2))^i

omit [NumberField K] in
theorem five_split (hb : b^53=2) : (1+b^2)*other b = 5 := by
  unfold other
  rw [mul_comm, ← sub_neg_eq_add, geom_sum_mul_neg, Odd.neg_pow (by decide : Odd 53),
      ← pow_mul, Nat.mul_comm 2 53, pow_mul, hb]
  norm_num

private theorem pow_small (d : ℕ) (hp : 0 < d) (h : 53 ∣ 5^d-1) : 52 ≤ d := by
  by_contra! hd
  have : ∀ i : Fin 52, 0 < i.val → ¬ 53 ∣ 5^i.val-1 := by decide
  exact this ⟨d,hd⟩ hp h

private theorem high_degree (hb : b^53=2) {z : 𝓞 K} (hu : ¬IsUnit z)
    (hz : z ∣ ∑ i ∈ Finset.range 53, (-(b^2))^i) :
    5^52 ≤ (Algebra.norm ℤ z).natAbs ∧
      ((Algebra.norm ℤ z).natAbs = 5^52 → Prime z) := by
  classical
  let I := Ideal.span {z}
  have hi : I ≠ ⊤ := by
    exact fun h => hu (Ideal.span_singleton_eq_top.mp h)
  obtain ⟨P,hP,hIP⟩ := Ideal.exists_le_maximal I hi
  have hzP : z ∈ P := (Ideal.span_singleton_le_iff_mem P).mp hIP
  have hsum := Ideal.mem_of_dvd P hz hzP
  have hp5 : (5:𝓞 K) ∈ P := by
    have h := P.mul_mem_left (1+b^2) hsum
    rw [mul_comm, ← sub_neg_eq_add, geom_sum_mul_neg, Odd.neg_pow (by decide : Odd 53),
      ← pow_mul, Nat.mul_comm 2 53, pow_mul, hb] at h
    norm_num at h
    exact h
  have hnP : P ≠ ⊥ := fun h => (by norm_num : (5:𝓞 K) ≠ 0)
    (Ideal.mem_bot.mp (h ▸ hp5))
  let : Field (𝓞 K ⧸ P) := Ideal.Quotient.field P
  let : Finite (𝓞 K ⧸ P) := Ring.HasFiniteQuotients.finiteQuotient hnP
  let : Fintype (𝓞 K ⧸ P) := Fintype.ofFinite _
  have h5 : (5 : 𝓞 K ⧸ P)=0 := by
    rw [←map_ofNat (Ideal.Quotient.mk P) 5]
    exact Ideal.Quotient.eq_zero_iff_mem.mpr hp5
  let : CharP (𝓞 K ⧸ P) 5 :=
    (CharP.charP_iff_prime_eq_zero (by decide : Nat.Prime 5)).mpr (by simpa using h5)
  let x := -(Ideal.Quotient.mk P b)^2
  have hx : x^53 = 1 := by
    unfold x
    rw [Odd.neg_pow (by decide : Odd 53),←pow_mul,Nat.mul_comm 2 53,pow_mul,←map_pow,hb,map_ofNat]
    linear_combination -h5
  have hxne : x ≠ 1 := by
    intro he
    have hm := Ideal.Quotient.eq_zero_iff_mem.mpr hsum
    simp only [map_sum,map_pow,map_neg] at hm
    change (∑ i ∈ Finset.range 53, x^i) = 0 at hm
    rw [he] at hm
    norm_num at hm
    apply one_ne_zero (α:=𝓞 K ⧸ P)
    linear_combination 2*hm-21*h5
  have h53 : 53 ∣ Fintype.card (𝓞 K ⧸ P)-1 := by
    let : Fact (Nat.Prime 53) := ⟨by decide⟩
    have ho : orderOf x = 53 := orderOf_eq_prime hx hxne
    rw [←ho, orderOf_dvd_iff_pow_eq_one]
    apply FiniteField.pow_card_sub_one_eq_one
    intro h
    rw [h,zero_pow (by decide : 53 ≠ 0)] at hx
    exact zero_ne_one hx
  have hq : P.absNorm = Fintype.card (𝓞 K ⧸ P) := by
    rw [Ideal.absNorm_apply, Submodule.cardQuot_apply, Nat.card_eq_fintype_card]
  obtain ⟨d,_,hd⟩ := FiniteField.card (𝓞 K ⧸ P) 5
  rw [hd] at h53 hq
  have hl : 5^52 ≤ P.absNorm := by
    rw [hq]
    exact Nat.pow_le_pow_right (by decide) (pow_small d d.pos h53)
  have hn : z ≠ 0 := by
    intro h
    rw [h,zero_dvd_iff] at hz
    have he := congrArg (fun y => y*(1+b^2)) hz
    rw [← sub_neg_eq_add, geom_sum_mul_neg, Odd.neg_pow (by decide : Odd 53),
      ← pow_mul, Nat.mul_comm 2 53, pow_mul, hb] at he
    norm_num at he
  have hnorm : I.absNorm = (Algebra.norm ℤ z).natAbs := Ideal.absNorm_span_singleton z
  have hp : 0 < I.absNorm := by
    rw [hnorm]
    exact Int.natAbs_pos.mpr (Algebra.norm_ne_zero_iff.mpr hn)
  have hPi : P ∣ I := Ideal.dvd_iff_le.mpr hIP
  have hh := Nat.le_of_dvd hp (map_dvd Ideal.absNorm hPi)
  refine ⟨hnorm ▸ hl.trans hh,fun he => ?_⟩
  have hN : I.absNorm = P.absNorm := le_antisymm (by rw [hnorm,he]; exact hl) hh
  have heq : I = P := by
    obtain ⟨J,hJ⟩ := hPi
    rw [hJ,map_mul] at hN
    have ht : J.absNorm = 1 := Nat.eq_of_mul_eq_mul_left (by omega : 0 < P.absNorm)
      (hN.trans (mul_one _).symm)
    rw [hJ,Ideal.absNorm_eq_one_iff.mp ht,Ideal.mul_top]
  apply (Ideal.span_singleton_prime hn).mp
  change I.IsPrime
  rw [heq]
  infer_instance

theorem high_prime (hd : Module.finrank ℚ K = 53) (hb : b^53=2) :
    Prime (other b) ∧ (Algebra.norm ℤ (other b)).natAbs = 5^52 := by
  have hn := congrArg (Algebra.norm ℤ) (five_split hb)
  rw [map_mul,norm_linear hd hb] at hn
  have h5 : Algebra.norm ℤ (5:𝓞 K) = 5^53 := by
    simpa only [Nat.cast_ofNat,RingOfIntegers.rank,hd] using
      (Algebra.norm_natCast ℤ (S := 𝓞 K) 5)
  rw [h5] at hn
  have he : Algebra.norm ℤ (other b) = 5^52 := by
    apply mul_left_cancel₀ (by decide : (5:ℤ) ≠ 0)
    rw [hn]
    norm_num
  have ha : (Algebra.norm ℤ (other b)).natAbs = 5^52 := by rw [he,Int.natAbs_pow];rfl
  have hu : ¬ IsUnit (other b) := by
    intro h
    have ht := h.map (Algebra.norm ℤ)
    rw [he,Int.isUnit_iff] at ht
    norm_num at ht
  exact ⟨(high_degree hb hu (dvd_refl _)).2 ha,ha⟩

end Fermat553.UnitCert
namespace Fermat553.Cert
open NumberField IsDedekindDomain Fermat553.UnitCert Fermat553.C53
open scoped nonZeroDivisors
variable {K : Type*} [Field K] [NumberField K] {b : 𝓞 K}

theorem detect (hd : Module.finrank ℚ K = 53) (hb : b^53=2)
    {P : Ideal (𝓞 K)} (hm : P.IsMaximal) (hp : (5:𝓞 K) ∈ P)
    {y : 𝓞 K} (hy : ¬ (1+b^2) ∣ y) (he : ¬ other b ∣ y) : y ∉ P := by
  have ht {p : 𝓞 K} (hpr : Prime p) (h₁ : p ∈ P) (h₂ : ¬ p ∣ y) : y ∉ P := by
    have h := (Ideal.span_singleton_prime hpr.ne_zero).mpr hpr
    have hk := (h.isMaximal (by simpa using hpr.ne_zero)).eq_of_le hm.ne_top
      ((Ideal.span_singleton_le_iff_mem _).mpr h₁)
    rwa [←hk,Ideal.mem_span_singleton]
  rw [←five_split hb] at hp
  obtain ⟨hE,_⟩ := high_prime hd hb
  exact (hm.isPrime.mem_or_mem hp).elim (fun h => ht (prime_linear hd hb) h hy)
    (fun h => ht hE h he)

theorem norm_free (hd : Module.finrank ℚ K = 53) (hb : b^53=2)
    {y : 𝓞 K} (hy : ¬ (1+b^2) ∣ y) (he : ¬ other b ∣ y) :
    ¬5 ∣ (Algebra.norm ℤ y).natAbs := by
  rw [←Ideal.absNorm_span_singleton]
  intro h
  obtain ⟨P,hm,hP,hdiv⟩ := Ideal.exists_isMaximal_dvd_of_dvd_absNorm'
    (by decide : Nat.Prime 5) _ h
  have h5 : (5:𝓞 K) ∈ P := by
    have hi : (5:ℤ) ∈ P.under ℤ := hP ▸ Ideal.subset_span (Set.mem_singleton _)
    simpa using (Ideal.mem_under ℤ P).mp hi
  exact detect hd hb hm h5 hy he ((Ideal.span_singleton_le_iff_mem P).mp
    (Ideal.dvd_iff_le.mp hdiv))

theorem even_linear (hd : Module.finrank ℚ K = 53) (hb : b^53=2)
    {y : 𝓞 K} (hy : ¬ (1+b^2) ∣ y) (he : ¬ other b ∣ y) {i j : ℕ}
    (hn : IsSquare (Algebra.norm ℤ ((1+b^2)^i*(other b)^j*y))) : Even i := by
  obtain ⟨m,hm⟩ := hn
  have hs : IsSquare (Algebra.norm ℤ ((1+b^2)^i*(other b)^j*y)).natAbs :=
    ⟨m.natAbs,by rw [hm,Int.natAbs_mul]⟩
  obtain ⟨_,nE⟩ := high_prime hd hb
  simp only [map_mul,map_pow,Int.natAbs_mul,Int.natAbs_pow,norm_linear hd hb,nE,
    show (5:ℤ).natAbs=5 by decide,←pow_mul,←pow_add] at hs
  have ht := Nat.isSquare_iff_even_factorization.mp hs 5 (by decide)
  have h5 := norm_free hd hb hy he
  have h0 : (Algebra.norm ℤ y).natAbs ≠ 0 := by intro h;exact h5 (h ▸ dvd_zero _)
  rw [Nat.factorization_mul (by positivity) h0,Finsupp.add_apply,
    Nat.factorization_pow_self (by decide : Nat.Prime 5), Nat.factorization_eq_zero_of_not_dvd h5] at ht
  rw [even_iff_two_dvd] at ht ⊢
  omega


omit [NumberField K] in
theorem clear_high (hb : b^53=2) (hp : Prime (1+b^2)) (i j : ℕ) :
    ∃ (c : 𝓞 K) (x : K), (c=1 ∨ c=delta b) ∧
      (((1+b^2 : 𝓞 K):K)^(i+i)*((other b : 𝓞 K):K)^j)=(c:K)*x^2 := by
  let d := 1+b^2
  have hd : (d:K) ≠ 0 := by
    have h : d ≠ 0 := hp.ne_zero
    simpa using h
  have he : delta b = d^2*other b := by unfold delta d; rw [←five_split hb];ring
  have hh : ∃ m, j=m*2 ∨ j=m*2+1 := ⟨j/2,by omega⟩
  obtain ⟨m,hm⟩ := hh
  rcases hm with rfl|rfl
  · refine ⟨1,(d:K)^i*(other b:K)^m,Or.inl rfl,?_⟩
    rw [show ((1:𝓞 K):K) = 1 from map_one (algebraMap (𝓞 K) K),one_mul,← two_mul, mul_comm 2 i, pow_mul, mul_pow, pow_mul]
  · refine ⟨delta b,(d:K)^i*(other b:K)^m/(d:K),Or.inr rfl,?_⟩
    rw [he]
    change (d:K)^(i+i)*(other b:K)^(m*2+1) =
      (algebraMap (𝓞 K) K (d^2 * other b))*_
    rw [map_mul,map_pow,← RingOfIntegers.coe_eq_algebraMap,← RingOfIntegers.coe_eq_algebraMap]
    field_simp
    ring

theorem integral_class (hodd : ∀ c : ClassGroup (𝓞 K), c^2 = 1 → c = 1)
    (hd : Module.finrank ℚ K = 53) (hb : b^53=2)
    {z : 𝓞 K} (hz : z ≠ 0)
    (he : ∀ w : HeightOneSpectrum (𝓞 K), (5:𝓞 K) ∉ w.asIdeal → IsSquare (w.valuation K (z:K)))
    (hn : IsSquare (Algebra.norm ℤ z)) :
    ∃ (u : (𝓞 K)ˣ) (x : K) (c : 𝓞 K), (c=1 ∨ c=delta b) ∧ z=(u.val:K)*(c:K)*x^2 := by
  have hp := prime_linear hd hb
  obtain ⟨r,hr,hrd⟩ := (FiniteMultiplicity.of_prime_left hp hz).exists_eq_pow_mul_and_not_dvd
  have hr0 : r ≠ 0 := by rintro rfl; exact hrd (dvd_zero _)
  obtain ⟨hE,_⟩ := high_prime hd hb
  obtain ⟨y,hy,hye⟩ :=
    (FiniteMultiplicity.of_prime_left hE hr0).exists_eq_pow_mul_and_not_dvd
  have hyd : ¬(1+b^2) ∣ y := by
    intro h; apply hrd; rw [hy]; exact dvd_mul_of_dvd_right h _
  have hy0 : (y:K) ≠ 0 := by
    have h : y ≠ 0 := by rintro rfl; exact hye (dvd_zero _)
    simpa using h
  rw [hr,hy,←mul_assoc] at hn
  obtain ⟨m,hm⟩ := even_linear hd hb hyd hye hn
  have hval : ∀ w : HeightOneSpectrum (𝓞 K), IsSquare (w.valuation K (y:K)) := by
    intro w
    by_cases hw : (5:𝓞 K) ∈ w.asIdeal
    · rw [RingOfIntegers.coe_eq_algebraMap, (w.valuation_eq_one_iff_notMem (K:=K)).mpr
        (detect hd hb w.isMaximal hw hyd hye)]
      exact ⟨1, by simp⟩
    have hnot {a : 𝓞 K} (h : a ∣ 5) : w.valuation K (algebraMap (𝓞 K) K a) = 1 :=
      w.valuation_eq_one_iff_notMem.mpr (fun h' => hw (w.asIdeal.mem_of_dvd h h'))
    have h1 := hnot (show 1+b^2 ∣ 5 from by rw [←five_split hb]; exact dvd_mul_right _ _)
    have h2 := hnot (show other b ∣ 5 from by rw [←five_split hb]; exact dvd_mul_left _ _)
    have h := he w hw
    rw [hr,hy,RingOfIntegers.coe_eq_algebraMap] at h
    simp only [map_mul,map_pow,h1,h2,one_pow,one_mul] at h
    exact h
  obtain ⟨u,x,hx⟩ := unit_square hodd hy0 hval
  obtain ⟨c,t,hc,ht⟩ := clear_high hb hp m (multiplicity (other b) r)
  refine ⟨u,t*x,c,hc,?_⟩
  rw [hr,hy,hm,←mul_assoc,RingOfIntegers.coe_eq_algebraMap,map_mul,map_mul,map_pow,map_pow]
  simp only [RingOfIntegers.coe_eq_algebraMap] at ht hx
  rw [ht,hx]
  ring

theorem factor_class (hodd : ∀ c : ClassGroup (𝓞 K), c^2 = 1 → c = 1)
    (hd : Module.finrank ℚ K = 53) (hb : b^53=2)
    {z : K} (hz : z ≠ 0)
    (he : ∀ w : HeightOneSpectrum (𝓞 K), (5:𝓞 K) ∉ w.asIdeal → IsSquare (w.valuation K z))
    (hn : IsSquare (Algebra.norm ℚ z)) :
    ∃ (u : (𝓞 K)ˣ) (x : K) (c : 𝓞 K), (c=1 ∨ c=delta b) ∧ z=(u.val:K)*(c:K)*x^2 := by
  obtain ⟨a,d,hdn,had⟩ := IsFractionRing.div_surjective (𝓞 K) z
  have hd' : d ≠ 0 := mem_nonZeroDivisors_iff_ne_zero.mp hdn
  have hdk : (d:K) ≠ 0 := by simpa using hd'
  have ha : ((a*d:𝓞 K):K) = z*(d:K)^2 := by
    rw [←had,RingOfIntegers.coe_eq_algebraMap,map_mul]
    change (a:K)*(d:K)=(a:K)/(d:K)*(d:K)^2
    field_simp
  have hne : a*d ≠ 0 := fun e => (mul_ne_zero hz (pow_ne_zero _ hdk)) (by rw [←ha,e];simp)
  have hm : IsSquare (Algebra.norm ℤ (a*d)) := by
    apply Rat.isSquare_intCast_iff.mp
    rw [Algebra.coe_norm_int,ha,map_mul,map_pow]
    exact hn.mul (IsSquare.sq _)
  obtain ⟨u,x,c,hc,hx⟩ := integral_class hodd hd hb hne (by
    intro w hw
    rw [ha,map_mul,map_pow]
    exact (he w hw).mul (IsSquare.sq _)) hm
  refine ⟨u,x/(d:K),c,hc,?_⟩
  rw [div_pow,←mul_div_assoc,eq_div_iff (pow_ne_zero _ hdk),←ha,hx]

end Fermat553.Cert
namespace Fermat553.C53
open NumberField Fermat553.UnitCert
variable {K : Type*} [Field K] [NumberField K] {b : 𝓞 K}

theorem global_bad (hd : Module.finrank ℚ K = 53) (hb : b^53=2) {z : K}
    (hn : ¬ IsSquare z)
    (hc : ∃ (u : (𝓞 K)ˣ) (x : K) (c : 𝓞 K),
      (c=1 ∨ c=delta b) ∧ z=(u.val:K)*(c:K)*x^2) :
    ∃ (c : 𝓞 K) (r : ℕ), Gap b r c ∧ ¬ b ∣ c ∧ r ≤ 40 ∧
      (∀ m : Bool, ∃ j, j ≤ 31 ∧ Gap b j (c*probe b m)) ∧
      ∃ x : K, z=(c:K)*x^2 := by
  have hp := prime_root hd hb
  have h5 : ¬ b ∣ (5:𝓞 K) := by
    intro hdv
    have ht : b ∣ (2:𝓞 K) := hb ▸ dvd_pow_self _ (by decide : 53 ≠ 0)
    apply hp.not_isUnit
    apply isUnit_of_dvd_one
    rw [show (1 : 𝓞 K) = 5-2*2 by ring]
    exact dvd_sub hdv (dvd_mul_of_dvd_left ht _)
  have hd' : ¬ b ∣ delta b := by
    rw [delta,sq]
    exact fun h => (hp.dvd_or_dvd h).elim h5 (tail_not_dvd hp b)
  obtain ⟨u,x,c,hc,hz⟩ := hc
  have hu := unit_not_dvd hp u
  have hs : ¬ b ∣ c := by
    rcases hc with rfl|rfl
    · exact hp.not_dvd_one
    · exact hd'
  have hu' : ¬ b ∣ u.val*c := fun h => (hp.dvd_or_dvd h).elim hu hs
  have key : ∀ m : Bool, ∃ j, j ≤ 31 ∧ Gap b j (u.val*c*probe b m) := by
    intro m
    obtain ⟨i,hi,hi',v,hv⟩ := adjust hp hb m
    have hnv : ¬ b ∣ v.val*probe b m :=
      fun h => (hp.dvd_or_dvd h).elim (unit_not_dvd hp v) (probe_odd hp hb m)
    have hv' : Gap b i (v.val*probe b m*c) := by
      rcases hc with rfl|rfl
      · rwa [mul_one]
      · exact hv.mul_of_lt (delta_gap hp hb) hp hd' (by omega)
    have heq : u.val*c*probe b m = (u/v).val*(v.val*probe b m*c) := by
      have hh : (u/v).val*v.val = u.val := congrArg Units.val (div_mul_cancel u v)
      rw [←mul_assoc,←mul_assoc,hh,mul_right_comm]
    rw [heq]
    rcases Fermat553.UnitCert.Dyadic.unit_square_or_gap hd hb (u/v) with ⟨w,hw⟩|⟨j,hj,hg⟩
    · rw [hw,Units.val_pow_eq_pow_val,mul_comm]
      exact ⟨i,hi',hv'.mul_square hp (unit_not_dvd hp w)⟩
    · unfold Fermat553.UnitCert.Dyadic.Pivot at hj
      exact ⟨j,by omega,hg.mul_of_lt hv' hp
        (fun h => (hp.dvd_or_dvd h).elim hnv hs) (by omega)⟩
  have hw : z = ((u.val*c:𝓞 K):K)*x^2 := by
    rw [hz];simp only [RingOfIntegers.coe_eq_algebraMap,map_mul]
  rcases Fermat553.UnitCert.Dyadic.unit_square_or_gap hd hb u with ⟨v,rfl⟩|⟨r,hr,hg⟩
  · rcases hc with rfl|rfl
    · exfalso;apply hn
      refine ⟨(v.val:K)*x,?_⟩
      rw [hz,Units.val_pow_eq_pow_val]
      simp only [RingOfIntegers.coe_eq_algebraMap,map_pow,map_one];ring
    · refine ⟨_,40,?_,hu',le_rfl,key,x,hw⟩
      rw [Units.val_pow_eq_pow_val,mul_comm]
      exact (delta_gap hp hb).mul_square hp (unit_not_dvd hp v)
  · unfold Fermat553.UnitCert.Dyadic.Pivot at hr
    refine ⟨_,r,?_,hu',by omega,key,x,hw⟩
    rcases hc with rfl|rfl
    · rwa [mul_one]
    · exact hg.mul_of_lt (delta_gap hp hb) hp hd' (by omega)
end Fermat553.C53
