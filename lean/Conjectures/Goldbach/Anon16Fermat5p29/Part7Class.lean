import Conjectures.Goldbach.Anon16Fermat5p29.Part2Detect
import Conjectures.Goldbach.Anon16Fermat5p29.Part7Generation

import Mathlib
import Conjectures.Goldbach.Anon16Fermat5p11.Part033
import Conjectures.Goldbach.Anon16Fermat5p11.Part016
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.LinearCombination
/- The discriminant and Minkowski estimates are adapted from
   bangbangcow's Anon16Fermat5p11 Parts 012, 033 and 055. -/
section
namespace Fermat529.Cert
open NumberField Polynomial
variable {K : Type*} [Field K] [NumberField K]

theorem pb_minpoly (pb : PowerBasis ℚ K) (hd : pb.dim = 29)
    (hx : pb.gen^29 = 2) : minpoly ℚ pb.gen = X^29 - C 2 := by
  symm
  apply Polynomial.eq_of_monic_of_dvd_of_natDegree_le
    (minpoly.monic pb.isIntegral_gen) (monic_X_pow_sub_C _ (by decide))
  · apply minpoly.dvd
    rw [map_sub,map_pow,aeval_X,hx,aeval_C,map_ofNat,sub_self]
  · rw [natDegree_X_pow_sub_C,pb.natDegree_minpoly,hd]

theorem pb_discr (pb : PowerBasis ℚ K) (hd : pb.dim = 29)
    (hx : pb.gen^29 = 2) : Algebra.discr ℚ pb.basis = (29^29*2^28) := by
  have hm := pb_minpoly pb hd hx
  have hg : Algebra.norm ℚ pb.gen = 2 := by
    rw [Algebra.PowerBasis.norm_gen_eq_coeff_zero_minpoly, hm,hd,
      coeff_sub,coeff_X_pow,coeff_C_zero]
    norm_num
  rw [Algebra.discr_powerBasis_eq_norm,hm,derivative_sub,derivative_C,
    sub_zero,derivative_X_pow,map_mul,aeval_C,map_natCast,map_pow,aeval_X,
    map_mul,Algebra.norm_natCast,map_pow,hg,pb.finrank,hd]
  norm_num

theorem field_discr_bound (pb : PowerBasis ℚ K) (hd : pb.dim = 29)
    (b : 𝓞 K) (hgen : pb.gen = (b:K)) (hb : b^29=2) :
    |discr K| ≤ 29^29 * 2^28 := by
  have hx : pb.gen^29 = 2 := by
    rw [hgen,RingOfIntegers.coe_eq_algebraMap, ←map_pow,hb,map_ofNat]
  let w : Fin pb.dim → 𝓞 K := fun i => b^i.val
  have hw : (fun i => (w i:K)) = pb.basis := by
    funext i
    rw [pb.basis_eq_pow,hgen]
    simp only [w, RingOfIntegers.coe_eq_algebraMap,map_pow]
  let E := Module.finBasisOfFinrankEq ℤ (𝓞 K) ((RingOfIntegers.rank K).trans pb.finrank)
  have hk : Algebra.discr ℤ w = (29^29*2^28) := by
    apply Int.cast_injective (α := ℚ)
    rw [Fermat511.NormCert.discr_of_int,hw,pb_discr pb hd hx]
    norm_num
  have h := Algebra.discr_of_matrix_vecMul E (E.toMatrix w)
  rw [E.toMatrix_map_vecMul,discr_eq_discr K E,hk] at h
  apply Int.le_of_dvd (by norm_num)
  rw [abs_dvd,h]
  exact dvd_mul_left _ _

end Fermat529.Cert

end

section
namespace Fermat529.Cert
open NumberField Polynomial

noncomputable def binomial : ℚ[X] := X^29 - C 2

theorem integral_generator {R : Type*} [CommRing R] {x : R} (hx : x^29=2) :
    IsIntegral ℤ x := by
  refine IsIntegral.of_pow (n:=29) (by decide) ?_
  rw [hx]
  exact isIntegral_natCast 2

theorem binomial_irred : Irreducible binomial := by
  apply irreducible_X_pow_sub_C_of_prime (show Nat.Prime 29 by decide)
  intro r hr
  obtain ⟨a,ha⟩ := IsIntegrallyClosed.isIntegral_iff.mp (integral_generator hr)
  rw [←ha,←map_pow] at hr
  have ht : a^29 = 2 := by
    apply (IsFractionRing.injective ℤ ℚ)
    rw [map_ofNat,hr]
  have hab : a.natAbs^29 = 2 := by
    rw [←Int.natAbs_pow,ht]; rfl
  rcases le_or_gt a.natAbs 1 with h|h
  · have hh := Nat.pow_le_pow_left h 29
    rw [hab] at hh
    exact (by decide : ¬ (2:ℕ) ≤ 1^29) hh
  · have hh := Nat.pow_le_pow_left (show 2 ≤ a.natAbs from h) 29
    omega

instance instBinomial : Fact (Irreducible binomial) := ⟨binomial_irred⟩

noncomputable def genBasis := AdjoinRoot.powerBasis binomial_irred.ne_zero

theorem genBasis_dim : genBasis.dim = 29 := by
  rw [genBasis, AdjoinRoot.powerBasis_dim, binomial, natDegree_X_pow_sub_C]

theorem root_pow : (AdjoinRoot.root binomial)^29 = 2 := by
  have he : aeval (AdjoinRoot.root binomial) (X^29 - C (2:ℚ)) = 0 :=
    (AdjoinRoot.aeval_eq binomial).trans AdjoinRoot.mk_self
  rw [map_sub,map_pow,aeval_X,aeval_C,map_ofNat] at he
  exact sub_eq_zero.mp he

noncomputable def theta : 𝓞 (AdjoinRoot binomial) :=
  ⟨AdjoinRoot.root binomial,integral_generator root_pow⟩

theorem theta_pow : theta^29 = 2 := by
  apply RingOfIntegers.ext
  rw [RingOfIntegers.coe_eq_algebraMap, RingOfIntegers.coe_eq_algebraMap, map_pow, map_ofNat]
  exact root_pow

theorem genBasis_gen : genBasis.gen = (theta:AdjoinRoot binomial) := by
  exact AdjoinRoot.powerBasis_gen binomial_irred.ne_zero

theorem root_discr_bound :
    |discr (AdjoinRoot binomial)| ≤ 29^29 * 2^28 :=
  field_discr_bound genBasis genBasis_dim theta genBasis_gen theta_pow

end Fermat529.Cert

end
namespace Fermat529.Cert
open NumberField Polynomial
variable {K : Type*} [Field K] [NumberField K]

theorem has_power_basis (hd : Module.finrank ℚ K = 29) {x : K} (hx : x^29=2) :
    ∃ pb : PowerBasis ℚ K, pb.dim = 29 ∧ pb.gen = x := by
  have hr : genBasis.gen ^ 29 = 2 := by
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

end Fermat529.Cert
namespace Fermat529.Cert
open NumberField NumberField.InfinitePlace Module Ideal
open scoped nonZeroDivisors Real
variable {K : Type*} [Field K] [NumberField K]
theorem bound_twenty_nine (hd : finrank ℚ K = 29) (hD : |discr K| ≤ 29^29 * 2^28) :
    (4 / π) ^ nrComplexPlaces K *
      (((finrank ℚ K).factorial : ℝ) / (finrank ℚ K) ^ (finrank ℚ K) * Real.sqrt |(discr K : ℝ)|) < 2660292872242387 := by
  have hc : nrComplexPlaces K ≤ 14 := by
    have h := card_add_two_mul_card_eq_rank K
    omega
  have hp : (4 / π) ^ nrComplexPlaces K ≤ (4 / (3.14159265358979323846 : ℝ)) ^ 14 := by
    apply le_trans _ (pow_le_pow_right₀ (by norm_num : 1 ≤ 4 / (3.14159265358979323846 : ℝ)) hc)
    apply pow_le_pow_left₀ (by positivity)
    exact div_le_div_of_nonneg_left (by norm_num) (by norm_num) Real.pi_gt_d20.le
  have hs : Real.sqrt |(discr K : ℝ)| ≤ 26253723609970368399836690 := by
    apply (Real.sqrt_le_iff).mpr
    refine ⟨by norm_num, ?_⟩
    have hl : |(discr K : ℝ)| ≤ 29^29*2^28 := by exact_mod_cast hD
    exact hl.trans (by norm_num)
  rw [hd]
  refine lt_of_le_of_lt (mul_le_mul hp (mul_le_mul_of_nonneg_left hs (by positivity))
    (by positivity) (by positivity)) ?_
  norm_num [Nat.factorial]

variable {E : Type*} [Field E] [NumberField E] {b : 𝓞 E}

theorem discr_bound (hd : finrank ℚ E = 29) (hb : b^29 = 2) :
    |discr E| ≤ 29^29 * 2^28 := by
  have hp : (b : E)^29 = 2 := by
    rw [RingOfIntegers.coe_eq_algebraMap, ←map_pow, hb, map_ofNat]
  obtain ⟨pb,hpd,hpg⟩ := has_power_basis hd hp
  exact field_discr_bound pb hpd b hpg hb


open Fermat529.Certificate

/-- The classes left after the high residue degree calculation. -/
def generatorClasses (b : 𝓞 E) : Set (ClassGroup (𝓞 E)) :=
  {g | ∃ I : (Ideal (𝓞 E))⁰, ClassGroup.mk0 I = g ∧
    (absNorm (I:Ideal (𝓞 E)) ≤ 500000 ∨ LowPrime b I)}

theorem class_representative (hd : Module.finrank ℚ E = 29) (hb : b^29 = 2)
    (g : ClassGroup (𝓞 E)) :
    ∃ I : (Ideal (𝓞 E))⁰, ClassGroup.mk0 I = g ∧
      absNorm (I : Ideal (𝓞 E)) ≤ 2660292872242386 := by
  obtain ⟨I,rfl,hI⟩ := NumberField.exists_ideal_in_class_of_norm_le g
  have hlt : ((I : Ideal (𝓞 E)).absNorm : ℝ) < 2660292872242387 :=
    hI.trans_lt (bound_twenty_nine hd (discr_bound hd hb))
  have hn : (I : Ideal (𝓞 E)).absNorm < 2660292872242387 := by exact_mod_cast hlt
  exact ⟨I,rfl,Nat.le_of_lt_succ hn⟩

/-- Every ideal class is generated by ideals of norm at most 500000
    and the explicitly enumerated types of linear and quadratic ideals. -/
theorem generators (hd : Module.finrank ℚ E = 29) (hb : b^29 = 2) :
    Subgroup.closure (generatorClasses b) = ⊤ := by
  apply top_unique
  intro g _
  obtain ⟨I,rfl,hI⟩ := class_representative hd hb g
  apply High.contains_bounded hd hb _ _ I hI
  · exact fun J hJ => Subgroup.subset_closure ⟨J,rfl,Or.inl hJ⟩
  · exact fun J hJ => Subgroup.subset_closure ⟨J,rfl,Or.inr hJ⟩

/-- It suffices to generate the two remaining types modulo squares from
    classes of smaller norm. -/
theorem generation_bound_of_low (hd : Module.finrank ℚ E = 29) (hb : b^29 = 2)
    (hgen : ∀ P : (Ideal (𝓞 E))⁰, LowPrime b P →
      ClassGroup.mk0 P ∈ Subgroup.square (ClassGroup (𝓞 E)) ⊔
        Subgroup.closure {g | ∃ J : (Ideal (𝓞 E))⁰, ClassGroup.mk0 J = g ∧
          absNorm (J:Ideal (𝓞 E)) < absNorm (P:Ideal (𝓞 E))})
    (P : (Ideal (𝓞 E))⁰) (h : Obstruction P) (hc : Candidate 0 P)
    (hn : absNorm (P : Ideal (𝓞 E)) ≤ 2660292872242386) :
    absNorm (P : Ideal (𝓞 E)) ≤ 500000 := by
  by_contra! hl
  let A := {g | ∃ J : (Ideal (𝓞 E))⁰, ClassGroup.mk0 J = g ∧
    absNorm (J:Ideal (𝓞 E)) < absNorm (P:Ideal (𝓞 E))}
  let S := Subgroup.square (ClassGroup (𝓞 E))
  have hA : Subgroup.closure A ≤ S := by
    apply (Subgroup.closure_le S).mpr
    rintro g ⟨J,rfl,hJ⟩
    exact h.least J hJ
  have hS : S ⊔ Subgroup.closure A ≤ S := sup_le le_rfl hA
  exact h.bad (hS (hgen P (low_of_large hd hb P h hc hn hl)))

theorem generation_bound {E : Type} [Field E] [NumberField E] {b : 𝓞 E}
    (hd : Module.finrank ℚ E = 29) (hb : b^29 = 2)
    (P : (Ideal (𝓞 E))⁰) (h : Obstruction P) (_hc : Candidate 0 P)
    (_hn : absNorm (P : Ideal (𝓞 E)) ≤ 2660292872242386) :
    absNorm (P : Ideal (𝓞 E)) ≤ 500000 :=
  HalfPlane.least_bound ((discr_bound hd hb).trans (by norm_num)) h

set_option maxRecDepth 6000 in
set_option maxHeartbeats 1600000 in
theorem no_two_of_bounds (hd : Module.finrank ℚ E = 29) (hb : b^29 = 2)
    (hgen : ∀ P : (Ideal (𝓞 E))⁰, Obstruction P → Candidate 0 P →
      absNorm (P : Ideal (𝓞 E)) ≤ 2660292872242386 → absNorm (P : Ideal (𝓞 E)) ≤ 500000)
    (hsmall : ∀ P : (Ideal (𝓞 E))⁰, Candidate 0 P →
      absNorm (P : Ideal (𝓞 E)) ≤ 500000 → Relation P)
    (c : ClassGroup (𝓞 E)) (hs : c^2 = 1) : c = 1 := by
  by_contra hc
  obtain ⟨P,h,hn⟩ := obstruction_exists (class_representative hd hb) hs hc
  have hP := Ideal.isPrime_of_prime h.prime

  have ht : (29:𝓞 E) ∉ (P:Ideal (𝓞 E)) := fun hm =>
    h.not_total hd (by decide : Nat.Prime 29)
      (by rw [Nat.cast_ofNat];exact F529Good.prime_mem_power hP hb hm)
  have hr : (radicand 0:𝓞 E) ∉ (P:Ideal (𝓞 E)) := by
    simp only [radicand,pow_zero,mul_one,Int.cast_ofNat]
    intro hm
    apply h.not_total hd (by decide : Nat.Prime 2)
    rw [Nat.cast_ofNat,←hb]
    exact Ideal.pow_mem_pow (hP.mem_of_pow_mem 29 (by rw [hb];exact hm)) 29
  have hcand := h.candidate hd (b:=b) (by simpa [radicand] using hb) ht hr
  exact h.excludes (hsmall P hcand (hgen P h hcand hn))

end Fermat529.Cert

/- Adapt the fractional ideal argument and residue-degree test of
   bangbangcow's Anon16Fermat5p11 Parts 016 and 090. -/
namespace Fermat529.Cert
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
theorem norm_linear (hd : Module.finrank ℚ K = 29) (hb : b^29 = 2) :
    Algebra.norm ℤ (1+b^2) = 5 := by
  have ht : (b:K)^29 = 2 := by rw [RingOfIntegers.coe_eq_algebraMap,←map_pow,hb,map_ofNat]
  obtain ⟨pb,_,hpg⟩ := has_power_basis hd ht
  let x : K := 1+(b:K)^2
  have hx : (x-1)^29 = 4 := by
    rw [show x-1 = (b:K)^2 by unfold x; ring, ←pow_mul, Nat.mul_comm, pow_mul, ht]
    norm_num
  have ht' : Algebra.adjoin ℚ ({x} : Set K) = ⊤ := by
    apply PowerBasis.adjoin_eq_top_of_gen_mem_adjoin (B:=pb)
    have he : pb.gen = algebraMap ℚ K (1/2) * (x-1)^15 := by
      rw [hpg, show x-1 = (b:K)^2 by unfold x; ring, ←pow_mul, show 2*15 = 29+1 by decide,
        pow_succ,ht,map_div₀,map_one,map_ofNat]
      ring
    rw [he]
    exact Subalgebra.mul_mem _ (Subalgebra.algebraMap_mem _ _) (Subalgebra.pow_mem _
      (Subalgebra.sub_mem _ (Algebra.subset_adjoin (Set.mem_singleton x)) (Subalgebra.one_mem _)) _)
  let px := PowerBasis.ofAdjoinEqTop' (IsIntegral.of_finite ℚ x) ht'
  have pg : px.gen = x := PowerBasis.ofAdjoinEqTop'_gen _ _
  have pd := px.finrank.symm.trans hd
  have hh : minpoly ℚ px.gen = (X-C 1)^29-C 4 := by
    symm
    apply Polynomial.eq_of_monic_of_dvd_of_natDegree_le (minpoly.monic px.isIntegral_gen)
      (((monic_X_sub_C (1:ℚ)).pow 29).sub_of_left ?_)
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

theorem prime_linear (hd : Module.finrank ℚ K = 29) (hb : b^29=2) :
    Prime (1+b^2) := by
  apply Ideal.prime_of_irreducible_absNorm_span
  rw [Ideal.absNorm_span_singleton, norm_linear hd hb]
  exact (by decide : Nat.Prime 5).prime.irreducible

end Fermat529.Cert
