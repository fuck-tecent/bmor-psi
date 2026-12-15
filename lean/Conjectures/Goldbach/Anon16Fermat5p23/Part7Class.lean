import Conjectures.Goldbach.Anon16Fermat5p23.Part2Reduction
import Conjectures.Goldbach.Anon16Fermat5p23.Part7Rows
import Conjectures.Goldbach.Anon16Fermat5p11.Part033
import Conjectures.Goldbach.Anon16Fermat5p11.Part016
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.LinearCombination
/- The discriminant and Minkowski estimates are adapted from
   bangbangcow's Anon16Fermat5p11 Parts 012, 033 and 055. -/
section
namespace Fermat523.Cert
open NumberField Polynomial
variable {K : Type*} [Field K] [NumberField K]

theorem pb_minpoly (pb : PowerBasis ℚ K) (hd : pb.dim = 23)
    (hx : pb.gen^23 = 2) : minpoly ℚ pb.gen = X^23 - C 2 := by
  symm
  apply Polynomial.eq_of_monic_of_dvd_of_natDegree_le
    (minpoly.monic pb.isIntegral_gen) (monic_X_pow_sub_C _ (by decide))
  · apply minpoly.dvd
    rw [map_sub,map_pow,aeval_X,hx,aeval_C,map_ofNat,sub_self]
  · rw [natDegree_X_pow_sub_C,pb.natDegree_minpoly,hd]

theorem pb_discr (pb : PowerBasis ℚ K) (hd : pb.dim = 23)
    (hx : pb.gen^23 = 2) : Algebra.discr ℚ pb.basis = -(23^23*2^22) := by
  have hm := pb_minpoly pb hd hx
  have hg : Algebra.norm ℚ pb.gen = 2 := by
    rw [Algebra.PowerBasis.norm_gen_eq_coeff_zero_minpoly, hm,hd,
      coeff_sub,coeff_X_pow,coeff_C_zero]
    norm_num
  rw [Algebra.discr_powerBasis_eq_norm,hm,derivative_sub,derivative_C,
    sub_zero,derivative_X_pow,map_mul,aeval_C,map_natCast,map_pow,aeval_X,
    map_mul,Algebra.norm_natCast,map_pow,hg,pb.finrank,hd]
  norm_num

theorem field_discr_bound (pb : PowerBasis ℚ K) (hd : pb.dim = 23)
    (b : 𝓞 K) (hgen : pb.gen = (b:K)) (hb : b^23=2) :
    |discr K| ≤ 23^23 * 2^22 := by
  have hx : pb.gen^23 = 2 := by
    rw [hgen,RingOfIntegers.coe_eq_algebraMap, ←map_pow,hb,map_ofNat]
  let w : Fin pb.dim → 𝓞 K := fun i => b^i.val
  have hw : (fun i => (w i:K)) = pb.basis := by
    funext i
    rw [pb.basis_eq_pow,hgen]
    simp only [w, RingOfIntegers.coe_eq_algebraMap,map_pow]
  let E := Module.finBasisOfFinrankEq ℤ (𝓞 K) ((RingOfIntegers.rank K).trans pb.finrank)
  have hk : Algebra.discr ℤ w = -(23^23*2^22) := by
    apply Int.cast_injective (α := ℚ)
    rw [Fermat511.NormCert.discr_of_int,hw,pb_discr pb hd hx]
    norm_num
  have h := Algebra.discr_of_matrix_vecMul E (E.toMatrix w)
  rw [E.toMatrix_map_vecMul,discr_eq_discr K E,hk] at h
  apply Int.le_of_dvd (by norm_num)
  rw [abs_dvd,←dvd_neg,h]
  exact dvd_mul_left _ _

end Fermat523.Cert

end

section
namespace Fermat523.Cert
open NumberField Polynomial

noncomputable def binomial : ℚ[X] := X^23 - C 2

theorem integral_generator {R : Type*} [CommRing R] {x : R} (hx : x^23=2) :
    IsIntegral ℤ x := by
  refine IsIntegral.of_pow (n:=23) (by decide) ?_
  rw [hx]
  exact isIntegral_natCast 2

theorem binomial_irred : Irreducible binomial := by
  apply irreducible_X_pow_sub_C_of_prime (show Nat.Prime 23 by decide)
  intro r hr
  obtain ⟨a,ha⟩ := IsIntegrallyClosed.isIntegral_iff.mp (integral_generator hr)
  rw [←ha,←map_pow] at hr
  have ht : a^23 = 2 := by
    apply (IsFractionRing.injective ℤ ℚ)
    rw [map_ofNat,hr]
  have hab : a.natAbs^23 = 2 := by
    rw [←Int.natAbs_pow,ht]; rfl
  rcases le_or_gt a.natAbs 1 with h|h
  · have hh := Nat.pow_le_pow_left h 23
    rw [hab] at hh
    exact (by decide : ¬ (2:ℕ) ≤ 1^23) hh
  · have hh := Nat.pow_le_pow_left (show 2 ≤ a.natAbs from h) 23
    omega

instance instBinomial : Fact (Irreducible binomial) := ⟨binomial_irred⟩

noncomputable def genBasis := AdjoinRoot.powerBasis binomial_irred.ne_zero

theorem genBasis_dim : genBasis.dim = 23 := by
  rw [genBasis, AdjoinRoot.powerBasis_dim, binomial, natDegree_X_pow_sub_C]

theorem root_pow : (AdjoinRoot.root binomial)^23 = 2 := by
  have he : aeval (AdjoinRoot.root binomial) (X^23 - C (2:ℚ)) = 0 :=
    (AdjoinRoot.aeval_eq binomial).trans AdjoinRoot.mk_self
  rw [map_sub,map_pow,aeval_X,aeval_C,map_ofNat] at he
  exact sub_eq_zero.mp he

noncomputable def theta : 𝓞 (AdjoinRoot binomial) :=
  ⟨AdjoinRoot.root binomial,integral_generator root_pow⟩

theorem theta_pow : theta^23 = 2 := by
  apply RingOfIntegers.ext
  rw [RingOfIntegers.coe_eq_algebraMap, RingOfIntegers.coe_eq_algebraMap, map_pow, map_ofNat]
  exact root_pow

theorem genBasis_gen : genBasis.gen = (theta:AdjoinRoot binomial) := by
  exact AdjoinRoot.powerBasis_gen binomial_irred.ne_zero

theorem root_discr_bound :
    |discr (AdjoinRoot binomial)| ≤ 23^23 * 2^22 :=
  field_discr_bound genBasis genBasis_dim theta genBasis_gen theta_pow

end Fermat523.Cert

end
namespace Fermat523.Cert
open NumberField Polynomial
variable {K : Type*} [Field K] [NumberField K]

theorem has_power_basis (hd : Module.finrank ℚ K = 23) {x : K} (hx : x^23=2) :
    ∃ pb : PowerBasis ℚ K, pb.dim = 23 ∧ pb.gen = x := by
  have hr : genBasis.gen ^ 23 = 2 := by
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

end Fermat523.Cert
namespace Fermat523.Cert
open NumberField NumberField.InfinitePlace Module Ideal
open scoped nonZeroDivisors Real
variable {K : Type*} [Field K] [NumberField K]
theorem bound_twenty_three (hd : finrank ℚ K = 23) (hD : |discr K| ≤ 23^23 * 2^22) :
    (4 / π) ^ nrComplexPlaces K *
      (((finrank ℚ K).factorial : ℝ) / (finrank ℚ K) ^ (finrank ℚ K) * Real.sqrt |(discr K : ℝ)|) < 165183084499 := by
  have hc : nrComplexPlaces K ≤ 11 := by
    have h := card_add_two_mul_card_eq_rank K
    omega
  have hp : (4 / π) ^ nrComplexPlaces K ≤ (4 / (3.14159265358979323846 : ℝ)) ^ 11 := by
    apply le_trans _ (pow_le_pow_right₀ (by norm_num : 1 ≤ 4 / (3.14159265358979323846 : ℝ)) hc)
    apply pow_le_pow_left₀ (by positivity)
    exact div_le_div_of_nonneg_left (by norm_num) (by norm_num) Real.pi_gt_d20.le
  have hs : Real.sqrt |(discr K : ℝ)| ≤ 9358366868937875575 := by
    apply (Real.sqrt_le_iff).mpr
    refine ⟨by norm_num, ?_⟩
    have hl : |(discr K : ℝ)| ≤ 23^23*2^22 := by exact_mod_cast hD
    exact hl.trans (by norm_num)
  rw [hd]
  refine lt_of_le_of_lt (mul_le_mul hp (mul_le_mul_of_nonneg_left hs (by positivity))
    (by positivity) (by positivity)) ?_
  norm_num [Nat.factorial]

variable {E : Type*} [Field E] [NumberField E] {b : 𝓞 E}

theorem discr_bound (hd : finrank ℚ E = 23) (hb : b^23 = 2) :
    |discr E| ≤ 23^23 * 2^22 := by
  have hp : (b : E)^23 = 2 := by
    rw [RingOfIntegers.coe_eq_algebraMap, ←map_pow, hb, map_ofNat]
  obtain ⟨pb,hpd,hpg⟩ := has_power_basis hd hp
  exact field_discr_bound pb hpd b hpg hb

set_option maxRecDepth 6000 in
set_option maxHeartbeats 1500000 in
open Fermat523.D23.Certificate in
theorem no_two_of_remaining (hd : finrank ℚ E = 23) (hb : b^23 = 2)
    (hrem : Remaining E 0 165183084498)
    (c : ClassGroup (𝓞 E)) (hs : c^2 = 1) : c = 1 := by
  by_contra hc
  have hbnd (g : ClassGroup (𝓞 E)) :
      ∃ I : (Ideal (𝓞 E))⁰, ClassGroup.mk0 I = g ∧
        absNorm (I : Ideal (𝓞 E)) ≤ 165183084498 := by
    obtain ⟨I,rfl,hI⟩ := NumberField.exists_ideal_in_class_of_norm_le g
    have hlt : ((I : Ideal (𝓞 E)).absNorm : ℝ) < 165183084499 :=
      hI.trans_lt (bound_twenty_three hd (discr_bound hd hb))
    have hn : (I : Ideal (𝓞 E)).absNorm < 165183084499 := by exact_mod_cast hlt
    exact ⟨I,rfl,Nat.le_of_lt_succ hn⟩
  obtain ⟨P,h,hn⟩ := obstruction_exists hbnd hs hc
  have hP := Ideal.isPrime_of_prime h.prime
  have h2 : (2 : 𝓞 E) ∉ (P : Ideal (𝓞 E)) := by
    intro hm
    apply h.not_total hd (by decide : Nat.Prime 2)
    rw [Nat.cast_ofNat,← hb]
    exact Ideal.pow_mem_pow (hP.mem_of_pow_mem 23 (by rw [hb];exact hm)) 23
  have h23 : (23 : 𝓞 E) ∉ (P : Ideal (𝓞 E)) := fun hm =>
    h.not_total hd (by decide : Nat.Prime 23)
      (by rw [Nat.cast_ofNat]; exact F523Good.prime_mem_power hP hb hm)
  have hx : b^23 = (radicand 0 : 𝓞 E) := by simp [hb,radicand]
  refine h.exclude hd hx h23 (by simpa [radicand] using h2) ?_ (by decide) hn (by decide) hrem
  intro p hp hle hp2 hp23 _
  have ht : ∀ q : Fin 138, q.val.Prime → q.val ≠ 2 → q.val ≠ 23 →
      q.val ∈ CRows.primes ∨ q.val = 47 := by decide +kernel
  exact (ht ⟨p,by omega⟩ hp hp2 hp23).imp_left (CRows.all_checked p)

end Fermat523.Cert

/- Adapt the fractional ideal argument and residue-degree test of
   bangbangcow's Anon16Fermat5p11 Parts 016 and 090. -/
namespace Fermat523.Cert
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
theorem norm_linear (hd : Module.finrank ℚ K = 23) (hb : b^23 = 2) :
    Algebra.norm ℤ (1+b^2) = 5 := by
  have ht : (b:K)^23 = 2 := by rw [RingOfIntegers.coe_eq_algebraMap,←map_pow,hb,map_ofNat]
  obtain ⟨pb,_,hpg⟩ := has_power_basis hd ht
  let x : K := 1+(b:K)^2
  have hx : (x-1)^23 = 4 := by
    rw [show x-1 = (b:K)^2 by unfold x; ring, ←pow_mul, Nat.mul_comm, pow_mul, ht]
    norm_num
  have ht' : Algebra.adjoin ℚ ({x} : Set K) = ⊤ := by
    apply PowerBasis.adjoin_eq_top_of_gen_mem_adjoin (B:=pb)
    have he : pb.gen = algebraMap ℚ K (1/2) * (x-1)^12 := by
      rw [hpg, show x-1 = (b:K)^2 by unfold x; ring, ←pow_mul, show 2*12 = 23+1 by decide,
        pow_succ,ht,map_div₀,map_one,map_ofNat]
      ring
    rw [he]
    exact Subalgebra.mul_mem _ (Subalgebra.algebraMap_mem _ _) (Subalgebra.pow_mem _
      (Subalgebra.sub_mem _ (Algebra.subset_adjoin (Set.mem_singleton x)) (Subalgebra.one_mem _)) _)
  let px := PowerBasis.ofAdjoinEqTop' (IsIntegral.of_finite ℚ x) ht'
  have pg : px.gen = x := PowerBasis.ofAdjoinEqTop'_gen _ _
  have pd := px.finrank.symm.trans hd
  have hh : minpoly ℚ px.gen = (X-C 1)^23-C 4 := by
    symm
    apply Polynomial.eq_of_monic_of_dvd_of_natDegree_le (minpoly.monic px.isIntegral_gen)
      (((monic_X_sub_C (1:ℚ)).pow 23).sub_of_left ?_)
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

noncomputable def high (b : 𝓞 K) : 𝓞 K :=
  ∑ i ∈ Finset.range 23, (-(b^2))^i

omit [NumberField K] in
theorem five_split (hb : b^23=2) : (1+b^2) * high b = 5 := by
  rw [high, mul_comm, ← sub_neg_eq_add, geom_sum_mul_neg, Odd.neg_pow (by decide : Odd 23),
    ← pow_mul, Nat.mul_comm 2 23, pow_mul, hb]
  norm_num

theorem norm_high (hd : Module.finrank ℚ K = 23) (hb : b^23=2) :
    (Algebra.norm ℤ (high b)).natAbs = 5^22 := by
  have hm := congrArg (Algebra.norm ℤ) (five_split hb)
  rw [map_mul,norm_linear hd hb] at hm
  have h5 : Algebra.norm ℤ (5 : 𝓞 K) = 5^23 := by
    simpa only [Nat.cast_ofNat,RingOfIntegers.rank,hd] using
      (Algebra.norm_natCast ℤ (S := 𝓞 K) 5)
  rw [h5] at hm
  have hn : Algebra.norm ℤ (high b) = 5^22 := by omega
  rw [hn]
  decide

theorem five_power_small (d : ℕ) (hp : 0 < d) (hd : d ≤ 22)
    (h : 23 ∣ 5^d-1) : d = 22 := by
  have : ∀ i : Fin 23, 0 < i.val → 23 ∣ 5^i.val-1 → i.val=22 := by decide
  exact this ⟨d,by omega⟩ hp h

theorem prime_high (hd : Module.finrank ℚ K = 23) (hb : b^23=2) : Prime (high b) := by
  classical
  let z := high b
  let I := Ideal.span {z}
  have hi : I.absNorm=5^22 := (Ideal.absNorm_span_singleton z).trans (norm_high hd hb)
  obtain ⟨P,hP,hu,hPi⟩ := Ideal.exists_isMaximal_dvd_of_dvd_absNorm'
    (by decide : Nat.Prime 5) I (by rw [hi];decide)
  have hp5 : (5:𝓞 K) ∈ P := by
    have hm : (5:ℤ) ∈ P.under ℤ := by
      rw [hu]
      exact Ideal.subset_span (by simp)
    rw [Ideal.mem_under,map_ofNat] at hm
    exact hm
  have hnP : P ≠ ⊥ := fun h => (by norm_num : (5:𝓞 K) ≠ 0)
    (Ideal.mem_bot.mp (h ▸ hp5))
  have hzP : z ∈ P := (Ideal.span_singleton_le_iff_mem P).mp (Ideal.dvd_iff_le.mp hPi)
  let : Field (𝓞 K ⧸ P) := Ideal.Quotient.field P
  let : Finite (𝓞 K ⧸ P) := Ring.HasFiniteQuotients.finiteQuotient hnP
  let : Fintype (𝓞 K ⧸ P) := Fintype.ofFinite _
  have h5 : (5 : 𝓞 K ⧸ P)=0 := by
    rw [←map_ofNat (Ideal.Quotient.mk P) 5]
    exact Ideal.Quotient.eq_zero_iff_mem.mpr hp5
  let : CharP (𝓞 K ⧸ P) 5 :=
    (CharP.charP_iff_prime_eq_zero (by decide : Nat.Prime 5)).mpr (by simpa using h5)

  let x := -(Ideal.Quotient.mk P b)^2
  have hx : x^23 = 1 := by
    unfold x
    rw [Odd.neg_pow (by decide : Odd 23),←pow_mul,Nat.mul_comm 2 23,pow_mul,←map_pow,hb,map_ofNat]
    linear_combination -h5
  have hxne : x ≠ 1 := by
    intro he
    have hm : Ideal.Quotient.mk P (high b) = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr hzP
    simp only [high,map_sum,map_pow,map_neg] at hm
    change (∑ i ∈ Finset.range 23, x^i) = 0 at hm
    rw [he] at hm
    norm_num at hm
    apply one_ne_zero (α:=𝓞 K ⧸ P)
    linear_combination 2*hm-9*h5
  have h23 : 23 ∣ Fintype.card (𝓞 K ⧸ P)-1 := by
    let : Fact (Nat.Prime 23) := ⟨by decide⟩
    have ho : orderOf x = 23 := orderOf_eq_prime hx hxne
    rw [←ho, orderOf_dvd_iff_pow_eq_one]
    apply FiniteField.pow_card_sub_one_eq_one
    intro h
    rw [h,zero_pow (by decide : 23 ≠ 0)] at hx
    exact zero_ne_one hx
  have hq : P.absNorm = Fintype.card (𝓞 K ⧸ P) := by
    rw [Ideal.absNorm_apply, Submodule.cardQuot_apply, Nat.card_eq_fintype_card]
  obtain ⟨d,_,hd⟩ := FiniteField.card (𝓞 K ⧸ P) 5
  have hdvd := map_dvd Ideal.absNorm hPi
  rw [hq,hd,hi] at hdvd
  rw [hd] at h23
  have hd5 := five_power_small d d.pos ((Nat.pow_dvd_pow_iff_le_right (by decide : 1<5)).mp hdvd) h23
  rw [hd,hd5] at hq
  have heq : I = P := by
    obtain ⟨J,hJ⟩ := hPi
    rw [hJ,map_mul,hq] at hi
    have ht : J.absNorm = 1 := by omega
    rw [hJ,Ideal.absNorm_eq_one_iff.mp ht,Ideal.mul_top]
  have hz : z ≠ 0 := by
    intro h
    apply hnP
    rw [←heq]
    simp [I,h]
  apply (Ideal.span_singleton_prime hz).mp
  change I.IsPrime
  rw [heq]
  infer_instance

theorem prime_linear (hd : Module.finrank ℚ K = 23) (hb : b^23=2) :
    Prime (1+b^2) := by
  apply Ideal.prime_of_irreducible_absNorm_span
  rw [Ideal.absNorm_span_singleton, norm_linear hd hb]
  exact (by decide : Nat.Prime 5).prime.irreducible

theorem detect (hd : Module.finrank ℚ K = 23) (hb : b^23=2)
    {P : Ideal (𝓞 K)} (hm : P.IsMaximal) (hp : (5:𝓞 K) ∈ P)
    {y : 𝓞 K} (hy : ¬ (1+b^2) ∣ y) (he : ¬ high b ∣ y) : y ∉ P := by
  have ht {p : 𝓞 K} (hpr : Prime p) (h₁ : p ∈ P) (h₂ : ¬ p ∣ y) : y ∉ P := by
    have h := (Ideal.span_singleton_prime hpr.ne_zero).mpr hpr
    have hk := (h.isMaximal (by simpa using hpr.ne_zero)).eq_of_le hm.ne_top
      ((Ideal.span_singleton_le_iff_mem _).mpr h₁)
    rwa [←hk,Ideal.mem_span_singleton]
  rw [←five_split hb] at hp
  exact (hm.isPrime.mem_or_mem hp).elim (fun h => ht (prime_linear hd hb) h hy)
    (fun h => ht (prime_high hd hb) h he)

theorem norm_free (hd : Module.finrank ℚ K = 23) (hb : b^23=2)
    {y : 𝓞 K} (hy : ¬ (1+b^2) ∣ y) (he : ¬ high b ∣ y) :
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

theorem even_linear (hd : Module.finrank ℚ K = 23) (hb : b^23=2)
    {y : 𝓞 K} (hy : ¬ (1+b^2) ∣ y) (he : ¬ high b ∣ y) {i j : ℕ}
    (hn : IsSquare (Algebra.norm ℤ ((1+b^2)^i*(high b)^j*y))) : Even i := by
  obtain ⟨m,hm⟩ := hn
  have hs : IsSquare (Algebra.norm ℤ ((1+b^2)^i*(high b)^j*y)).natAbs :=
    ⟨m.natAbs,by rw [hm,Int.natAbs_mul]⟩
  simp only [map_mul,map_pow,Int.natAbs_mul,Int.natAbs_pow,norm_linear hd hb,norm_high hd hb,
    show (5:ℤ).natAbs=5 by decide,←pow_mul,←pow_add] at hs
  have hf := Nat.isSquare_iff_even_factorization.mp hs 5 (by decide)
  have h5 := norm_free hd hb hy he
  have h0 : (Algebra.norm ℤ y).natAbs ≠ 0 := by intro h;exact h5 (h ▸ dvd_zero _)
  rw [Nat.factorization_mul (by positivity) h0,Finsupp.add_apply,
    Nat.factorization_pow_self (by decide : Nat.Prime 5), Nat.factorization_eq_zero_of_not_dvd h5] at hf
  rw [even_iff_two_dvd] at hf ⊢
  omega

omit [NumberField K] in
theorem clear_high (hb : b^23=2) (hp : Prime (1+b^2)) (i j : ℕ) :
    ∃ (c : 𝓞 K) (x : K), (c=1 ∨ c=5*(1+b^2)) ∧
      ((1+(b:K)^2)^(i+i)*(high b:K)^j)=(c:K)*x^2 := by
  let d := 1+(b:K)^2
  have hd : d = ((1+b^2 : 𝓞 K) : K) := by
    rw [RingOfIntegers.coe_eq_algebraMap,map_add,map_one,map_pow]
  have hd0 : d ≠ 0 := by rw [hd]; exact fun he => hp.ne_zero (Subtype.ext he)
  have h5 : d*(high b:K) = 5 := by
    rw [hd,RingOfIntegers.coe_eq_algebraMap,RingOfIntegers.coe_eq_algebraMap,←map_mul,
      five_split hb,map_ofNat]
  rcases (show j = j/2+j/2 ∨ j = j/2+j/2+1 by omega) with hj|hj
  · refine ⟨1, d^i * (high b:K)^(j/2),Or.inl rfl,?_⟩
    rw [RingOfIntegers.coe_eq_algebraMap (x:=(1:𝓞 K)),map_one,one_mul]
    change d^(i+i)*(high b:K)^j=_
    conv_lhs => rw [hj,pow_add,pow_add]
    ring
  · refine ⟨5*(1+b^2), d^i * (high b:K)^(j/2)/d,Or.inr rfl,?_⟩
    rw [RingOfIntegers.coe_eq_algebraMap (x:=(5*(1+b^2):𝓞 K)),map_mul,map_ofNat]
    change d^(i+i)*(high b:K)^j = 5 * ((1+b^2:𝓞 K):K) * _
    rw [←hd,←h5]
    conv_lhs => rw [hj,pow_succ (high b:K),pow_add,pow_add]
    field_simp

theorem integral_class (hodd : ∀ c : ClassGroup (𝓞 K), c^2 = 1 → c = 1)
    (hd : Module.finrank ℚ K = 23) (hb : b^23=2)
    {z : 𝓞 K} (hz : z ≠ 0)
    (he : ∀ w : HeightOneSpectrum (𝓞 K), (5:𝓞 K) ∉ w.asIdeal → IsSquare (w.valuation K (z:K)))
    (hn : IsSquare (Algebra.norm ℤ z)) :
    ∃ (u : (𝓞 K)ˣ) (x : K) (c : 𝓞 K), (c=1 ∨ c=5*(1+b^2)) ∧ z=(u.val:K)*(c:K)*x^2 := by
  have hp := prime_linear hd hb
  obtain ⟨r,hr,hrd⟩ := (FiniteMultiplicity.of_prime_left hp hz).exists_eq_pow_mul_and_not_dvd
  have hr0 : r ≠ 0 := by rintro rfl; exact hrd (dvd_zero _)
  obtain ⟨y,hy,hye⟩ :=
    (FiniteMultiplicity.of_prime_left (prime_high hd hb) hr0).exists_eq_pow_mul_and_not_dvd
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
    have h1 := hnot (show 1+b^2 ∣ 5 from ⟨high b,(five_split hb).symm⟩)
    have h2 := hnot (show high b ∣ 5 from ⟨1+b^2,by rw [mul_comm,five_split hb]⟩)
    have h := he w hw
    rw [hr,hy,RingOfIntegers.coe_eq_algebraMap,map_mul,map_pow,map_mul,map_pow,map_mul,
      map_pow,map_mul,map_pow,h1,h2,one_pow,one_pow,one_mul,one_mul] at h
    exact h
  obtain ⟨u,x,hx⟩ := unit_square hodd hy0 hval
  obtain ⟨c,t,hc,ht⟩ := clear_high hb hp m (multiplicity (high b) r)
  refine ⟨u,t*x,c,hc,?_⟩
  rw [hr,hy,hm,←mul_assoc,RingOfIntegers.coe_eq_algebraMap,map_mul,map_mul,map_pow,map_pow,
    map_add,map_one,map_pow]
  simp only [RingOfIntegers.coe_eq_algebraMap] at ht hx
  rw [ht,hx]
  ring

theorem factor_class (hodd : ∀ c : ClassGroup (𝓞 K), c^2 = 1 → c = 1)
    (hd : Module.finrank ℚ K = 23) (hb : b^23=2)
    {z : K} (hz : z ≠ 0)
    (he : ∀ w : HeightOneSpectrum (𝓞 K), (5:𝓞 K) ∉ w.asIdeal → IsSquare (w.valuation K z))
    (hn : IsSquare (Algebra.norm ℚ z)) :
    ∃ (u : (𝓞 K)ˣ) (x : K) (c : 𝓞 K), (c=1 ∨ c=5*(1+b^2)) ∧ z=(u.val:K)*(c:K)*x^2 := by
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

end Fermat523.Cert
