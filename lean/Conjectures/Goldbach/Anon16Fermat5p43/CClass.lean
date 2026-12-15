import Conjectures.Goldbach.Anon16Fermat5p43.Halving
import Conjectures.Goldbach.Anon16Fermat5p11.Part016

/- Adapted from Anon16Fermat5p29 Parts 7Class and 8Halving.
   Here 5 has order 42 modulo 43, so there is just one nonlinear factor. -/
namespace Fermat543.Cert
open NumberField Polynomial
variable {K : Type*} [Field K] [NumberField K]

theorem pb_minpoly (pb : PowerBasis ℚ K) (hd : pb.dim = 43)
    (hx : pb.gen^43 = 2) : minpoly ℚ pb.gen = X^43 - C 2 := by
  symm
  apply Polynomial.eq_of_monic_of_dvd_of_natDegree_le
    (minpoly.monic pb.isIntegral_gen) (monic_X_pow_sub_C _ (by decide))
  · apply minpoly.dvd
    rw [map_sub,map_pow,aeval_X,hx,aeval_C,map_ofNat,sub_self]
  · rw [natDegree_X_pow_sub_C,pb.natDegree_minpoly,hd]

end Fermat543.Cert
section
namespace Fermat543.Cert
open NumberField Polynomial

noncomputable def binomial : ℚ[X] := X^43 - C 2

theorem integral_generator {R : Type*} [CommRing R] {x : R} (hx : x^43=2) :
    IsIntegral ℤ x := by
  refine IsIntegral.of_pow (n:=43) (by decide) ?_
  rw [hx]
  exact isIntegral_natCast 2

theorem binomial_irred : Irreducible binomial := by
  apply irreducible_X_pow_sub_C_of_prime (show Nat.Prime 43 by decide)
  intro r hr
  obtain ⟨a,ha⟩ := IsIntegrallyClosed.isIntegral_iff.mp (integral_generator hr)
  rw [←ha,←map_pow] at hr
  have ht : a^43 = 2 := by
    apply (IsFractionRing.injective ℤ ℚ)
    rw [map_ofNat,hr]
  have hab : a.natAbs^43 = 2 := by
    rw [←Int.natAbs_pow,ht]; rfl
  rcases le_or_gt a.natAbs 1 with h|h
  · have hh := Nat.pow_le_pow_left h 43
    rw [hab] at hh
    exact (by decide : ¬ (2:ℕ) ≤ 1^43) hh
  · have hh := Nat.pow_le_pow_left (show 2 ≤ a.natAbs from h) 43
    omega

instance instBinomial : Fact (Irreducible binomial) := ⟨binomial_irred⟩

noncomputable def genBasis := AdjoinRoot.powerBasis binomial_irred.ne_zero

theorem genBasis_dim : genBasis.dim = 43 := by
  rw [genBasis, AdjoinRoot.powerBasis_dim, binomial, natDegree_X_pow_sub_C]

theorem root_pow : (AdjoinRoot.root binomial)^43 = 2 := by
  have he : aeval (AdjoinRoot.root binomial) (X^43 - C (2:ℚ)) = 0 :=
    (AdjoinRoot.aeval_eq binomial).trans AdjoinRoot.mk_self
  rw [map_sub,map_pow,aeval_X,aeval_C,map_ofNat] at he
  exact sub_eq_zero.mp he

noncomputable def theta : 𝓞 (AdjoinRoot binomial) :=
  ⟨AdjoinRoot.root binomial,integral_generator root_pow⟩

theorem theta_pow : theta^43 = 2 := by
  apply RingOfIntegers.ext
  rw [RingOfIntegers.coe_eq_algebraMap, RingOfIntegers.coe_eq_algebraMap, map_pow, map_ofNat]
  exact root_pow

theorem genBasis_gen : genBasis.gen = (theta:AdjoinRoot binomial) := by
  exact AdjoinRoot.powerBasis_gen binomial_irred.ne_zero

end Fermat543.Cert

end
namespace Fermat543.Cert
open NumberField Polynomial
variable {K : Type*} [Field K] [NumberField K]

theorem has_power_basis (hd : Module.finrank ℚ K = 43) {x : K} (hx : x^43=2) :
    ∃ pb : PowerBasis ℚ K, pb.dim = 43 ∧ pb.gen = x := by
  have hr : genBasis.gen ^ 43 = 2 := by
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

end Fermat543.Cert
/- Adapt the fractional ideal argument and residue-degree test of
   bangbangcow's Anon16Fermat5p11 Parts 016 and 090. -/
namespace Fermat543.Cert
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
theorem norm_linear (hd : Module.finrank ℚ K = 43) (hb : b^43 = 2) :
    Algebra.norm ℤ (1+b^2) = 5 := by
  have ht : (b:K)^43 = 2 := by rw [RingOfIntegers.coe_eq_algebraMap,←map_pow,hb,map_ofNat]
  obtain ⟨pb,_,hpg⟩ := has_power_basis hd ht
  let x : K := 1+(b:K)^2
  have hx : (x-1)^43 = 4 := by
    rw [show x-1 = (b:K)^2 by unfold x; ring, ←pow_mul, Nat.mul_comm, pow_mul, ht]
    norm_num
  have ht' : Algebra.adjoin ℚ ({x} : Set K) = ⊤ := by
    apply PowerBasis.adjoin_eq_top_of_gen_mem_adjoin (B:=pb)
    have he : pb.gen = algebraMap ℚ K (1/2) * (x-1)^22 := by
      rw [hpg, show x-1 = (b:K)^2 by unfold x; ring, ←pow_mul, show 2*22 = 43+1 by decide,
        pow_succ,ht,map_div₀,map_one,map_ofNat]
      ring
    rw [he]
    exact Subalgebra.mul_mem _ (Subalgebra.algebraMap_mem _ _) (Subalgebra.pow_mem _
      (Subalgebra.sub_mem _ (Algebra.subset_adjoin (Set.mem_singleton x)) (Subalgebra.one_mem _)) _)
  let px := PowerBasis.ofAdjoinEqTop' (IsIntegral.of_finite ℚ x) ht'
  have pg : px.gen = x := PowerBasis.ofAdjoinEqTop'_gen _ _
  have pd := px.finrank.symm.trans hd
  have hh : minpoly ℚ px.gen = (X-C 1)^43-C 4 := by
    symm
    apply Polynomial.eq_of_monic_of_dvd_of_natDegree_le (minpoly.monic px.isIntegral_gen)
      (((monic_X_sub_C (1:ℚ)).pow 43).sub_of_left ?_)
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

theorem prime_linear (hd : Module.finrank ℚ K = 43) (hb : b^43=2) :
    Prime (1+b^2) := by
  apply Ideal.prime_of_irreducible_absNorm_span
  rw [Ideal.absNorm_span_singleton, norm_linear hd hb]
  exact (by decide : Nat.Prime 5).prime.irreducible

end Fermat543.Cert
namespace Fermat543.UnitCert
open NumberField NumberField.InfinitePlace Fermat543.Cert
variable {K : Type*} [Field K] [NumberField K]

theorem unit_rank (hd : Module.finrank ℚ K = 43)
    {x : K} (hx : x^43=2) : NumberField.Units.rank K = 21 := by
  classical
  obtain ⟨pb,_,hgen⟩ := has_power_basis hd hx
  have hone : nrRealPlaces K ≤ 1 := by
    rw [←card_real_embeddings,Fintype.card_le_one_iff_subsingleton]
    constructor
    intro f g
    apply Subtype.ext
    have he : f.2.embedding x = g.2.embedding x := by
      apply (Odd.strictMono_pow (R := ℝ) (by decide : Odd (43:ℕ))).injective
      change f.2.embedding x ^ 43 = g.2.embedding x ^ 43
      rw [← map_pow,← map_pow,hx,map_ofNat,map_ofNat]
    have hc : f.val.toRatAlgHom = g.val.toRatAlgHom := by
      apply pb.algHom_ext
      change f.val pb.gen = g.val pb.gen
      rw [hgen,←f.2.coe_embedding_apply,←g.2.coe_embedding_apply,he]
    exact congrArg AlgHom.toRingHom hc
  have hs := card_add_two_mul_card_eq_rank K
  rw [NumberField.Units.rank,card_eq_nrRealPlaces_add_nrComplexPlaces]
  omega

variable (K) in
abbrev Bucket := NumberField.Units.torsion K × (Fin (NumberField.Units.rank K) → Bool)

noncomputable local instance : Fintype (NumberField.Units.torsion K) := Fintype.ofFinite _

theorem bucket_card (hd : Module.finrank ℚ K = 43)
    (hr : NumberField.Units.rank K = 21) : Fintype.card (Bucket K) = 4194304 := by
  classical
  have ht : Fintype.card (NumberField.Units.torsion K) = 2 := by
    rw [← Nat.card_eq_fintype_card]
    exact NumberField.Units.torsionOrder_eq_two_of_odd_finrank (by rw [hd];decide)
  rw [Fintype.card_prod,ht,Fintype.card_fun,Fintype.card_bool,Fintype.card_fin,hr]
  decide

noncomputable def bucketRep (c : Bucket K) : (𝓞 K)ˣ :=
  c.1.val * ∏ i, if c.2 i then NumberField.Units.fundSystem K i else 1

theorem zpow_parity {G : Type*} [CommGroup G] (a : G) (n : ℤ) :
    a^n = (if decide (n % 2 = 1) then a else 1) * (a^(n / 2))^2 := by
  have h : a^n = a^(n % 2) * (a^(n / 2))^2 := by
    rw [←zpow_natCast,←zpow_mul,←zpow_add]
    congr 1
    norm_num
    omega
  rw [h]
  split
  · rename_i hh
    rw [of_decide_eq_true hh,zpow_one]
  · rename_i hh
    have hh' : n % 2 ≠ 1 := by simpa using hh
    rw [show n % 2 = 0 by omega,zpow_zero]

theorem bucket_exists (u : (𝓞 K)ˣ) : ∃ c : Bucket K, ∃ v : (𝓞 K)ˣ, u = bucketRep c * v^2 := by
  obtain ⟨⟨ζ,e⟩,hu,_⟩ := NumberField.Units.exist_unique_eq_mul_prod K u
  refine ⟨(ζ,fun i => decide (e i % 2 = 1)),∏ i, NumberField.Units.fundSystem K i ^ (e i / 2),?_⟩
  change u = ζ.val * ∏ i, NumberField.Units.fundSystem K i ^ (e i) at hu
  rw [hu,bucketRep,mul_assoc,←Finset.prod_pow,←Finset.prod_mul_distrib]
  exact congrArg (ζ.val * ·) (Finset.prod_congr rfl (fun i _ => zpow_parity _ _))

theorem cover (hd : Module.finrank ℚ K = 43) (hr : NumberField.Units.rank K = 21)
    {I : Type*} [Fintype I] (hc : Fintype.card I = 4194304) (f : I → (𝓞 K)ˣ)
    (hinj : ∀ i j, i ≠ j → ∀ v : (𝓞 K)ˣ, f i * f j ≠ v^2)
    (u : (𝓞 K)ˣ) : ∃ i, ∃ v : (𝓞 K)ˣ, u = f i * v^2 := by
  classical
  choose t v hv using fun i => bucket_exists (f i)
  have hi : Function.Injective t := by
    intro i j he
    by_contra hh
    apply hinj i j hh (bucketRep (t j)*v i*v j)
    rw [hv i,hv j,he]
    simp only [sq]
    ac_rfl
  have hs := ((Fintype.bijective_iff_injective_and_card t).mpr
    ⟨hi,hc.trans (bucket_card hd hr).symm⟩).2
  obtain ⟨c,w,hw⟩ := bucket_exists u
  obtain ⟨i,hi'⟩ := hs c
  refine ⟨i,w/(v i),?_⟩
  rw [hw,hv i,hi',div_pow]
  simp [mul_assoc]

end Fermat543.UnitCert
namespace Fermat543.UnitCert
open Fermat543.C43 NumberField

variable {K : Type*} [Field K] [NumberField K] {b : 𝓞 K}

theorem prime_root (hd : Module.finrank ℚ K = 43) (he : b^43=2) : Prime b := by
  have hn : Algebra.norm ℤ b = 2 := by
    apply (Odd.strictMono_pow (R := ℤ) (by decide : Odd (43:ℕ))).injective
    change (Algebra.norm ℤ b)^43 = (2:ℤ)^43
    rw [←map_pow,he]
    simpa only [Nat.cast_ofNat,RingOfIntegers.rank,hd] using
      (Algebra.norm_natCast ℤ (S := 𝓞 K) 2)
  apply Ideal.prime_of_irreducible_absNorm_span
  rw [Ideal.absNorm_span_singleton,hn]
  exact Nat.prime_two.prime.irreducible


end Fermat543.UnitCert
namespace Fermat543.UnitCert
open NumberField Fermat543.C43 Fermat543.Cert
variable {K : Type*} [Field K] [NumberField K] {b : 𝓞 K}

def other (b : 𝓞 K) := ∑ i ∈ Finset.range 43, (-(b^2))^i

theorem five_split (hb : b^43=2) : (1+b^2)*other b = 5 := by
  unfold other
  rw [mul_comm, ← sub_neg_eq_add, geom_sum_mul_neg, Odd.neg_pow (by decide : Odd 43),
      ← pow_mul, Nat.mul_comm 2 43, pow_mul, hb]
  norm_num

private theorem pow_small (d : ℕ) (hp : 0 < d) (h : 43 ∣ 5^d-1) : 42 ≤ d := by
  by_contra! hd
  have : ∀ i : Fin 42, 0 < i.val → ¬ 43 ∣ 5^i.val-1 := by decide
  exact this ⟨d,hd⟩ hp h

private theorem high_degree (hb : b^43=2) {z : 𝓞 K} (hu : ¬IsUnit z)
    (hz : z ∣ ∑ i ∈ Finset.range 43, (-(b^2))^i) :
    5^42 ≤ (Algebra.norm ℤ z).natAbs ∧
      ((Algebra.norm ℤ z).natAbs = 5^42 → Prime z) := by
  classical
  let I := Ideal.span {z}
  have hi : I ≠ ⊤ := by
    exact fun h => hu (Ideal.span_singleton_eq_top.mp h)
  obtain ⟨P,hP,hIP⟩ := Ideal.exists_le_maximal I hi
  have hzP : z ∈ P := (Ideal.span_singleton_le_iff_mem P).mp hIP
  have hsum := Ideal.mem_of_dvd P hz hzP
  have hp5 : (5:𝓞 K) ∈ P := by
    have h := P.mul_mem_left (1+b^2) hsum
    rw [mul_comm, ← sub_neg_eq_add, geom_sum_mul_neg, Odd.neg_pow (by decide : Odd 43),
      ← pow_mul, Nat.mul_comm 2 43, pow_mul, hb] at h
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
  have hx : x^43 = 1 := by
    unfold x
    rw [Odd.neg_pow (by decide : Odd 43),←pow_mul,Nat.mul_comm 2 43,pow_mul,←map_pow,hb,map_ofNat]
    linear_combination -h5
  have hxne : x ≠ 1 := by
    intro he
    have hm := Ideal.Quotient.eq_zero_iff_mem.mpr hsum
    simp only [map_sum,map_pow,map_neg] at hm
    change (∑ i ∈ Finset.range 43, x^i) = 0 at hm
    rw [he] at hm
    norm_num at hm
    apply one_ne_zero (α:=𝓞 K ⧸ P)
    linear_combination 2*hm-17*h5
  have h43 : 43 ∣ Fintype.card (𝓞 K ⧸ P)-1 := by
    let : Fact (Nat.Prime 43) := ⟨by decide⟩
    have ho : orderOf x = 43 := orderOf_eq_prime hx hxne
    rw [←ho, orderOf_dvd_iff_pow_eq_one]
    apply FiniteField.pow_card_sub_one_eq_one
    intro h
    rw [h,zero_pow (by decide : 43 ≠ 0)] at hx
    exact zero_ne_one hx
  have hq : P.absNorm = Fintype.card (𝓞 K ⧸ P) := by
    rw [Ideal.absNorm_apply, Submodule.cardQuot_apply, Nat.card_eq_fintype_card]
  obtain ⟨d,_,hd⟩ := FiniteField.card (𝓞 K ⧸ P) 5
  rw [hd] at h43 hq
  have hl : 5^42 ≤ P.absNorm := by
    rw [hq]
    exact Nat.pow_le_pow_right (by decide) (pow_small d d.pos h43)
  have hn : z ≠ 0 := by
    intro h
    rw [h,zero_dvd_iff] at hz
    have he := congrArg (fun y => y*(1+b^2)) hz
    rw [← sub_neg_eq_add, geom_sum_mul_neg, Odd.neg_pow (by decide : Odd 43),
      ← pow_mul, Nat.mul_comm 2 43, pow_mul, hb] at he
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

theorem high_prime (hd : Module.finrank ℚ K = 43) (hb : b^43=2) :
    Prime (other b) ∧ (Algebra.norm ℤ (other b)).natAbs = 5^42 := by
  have hn := congrArg (Algebra.norm ℤ) (five_split hb)
  rw [map_mul,norm_linear hd hb] at hn
  have h5 : Algebra.norm ℤ (5:𝓞 K) = 5^43 := by
    simpa only [Nat.cast_ofNat,RingOfIntegers.rank,hd] using
      (Algebra.norm_natCast ℤ (S := 𝓞 K) 5)
  rw [h5] at hn
  have he : Algebra.norm ℤ (other b) = 5^42 := by
    apply mul_left_cancel₀ (by decide : (5:ℤ) ≠ 0)
    rw [hn]
    norm_num
  have ha : (Algebra.norm ℤ (other b)).natAbs = 5^42 := by rw [he,Int.natAbs_pow];rfl
  have hu : ¬ IsUnit (other b) := by
    intro h
    have ht := h.map (Algebra.norm ℤ)
    rw [he,Int.isUnit_iff] at ht
    norm_num at ht
  exact ⟨(high_degree hb hu (dvd_refl _)).2 ha,ha⟩

end Fermat543.UnitCert
