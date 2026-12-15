import Conjectures.Goldbach.Anon16Fermat5p31.Part2Detect
import Conjectures.Goldbach.Anon16Fermat5p31.Part1Parity

import Mathlib
import Conjectures.Goldbach.Anon16Fermat5p11.Part033
import Conjectures.Goldbach.Anon16Fermat5p11.Part016
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.LinearCombination
/- The discriminant and Minkowski estimates are adapted from
   bangbangcow's Anon16Fermat5p11 Parts 012, 033 and 055. -/
section
namespace Fermat531.Cert
open NumberField Polynomial
variable {K : Type*} [Field K] [NumberField K]

theorem pb_minpoly (pb : PowerBasis ℚ K) (hd : pb.dim = 31)
    (hx : pb.gen^31 = 2) : minpoly ℚ pb.gen = X^31 - C 2 := by
  symm
  apply Polynomial.eq_of_monic_of_dvd_of_natDegree_le
    (minpoly.monic pb.isIntegral_gen) (monic_X_pow_sub_C _ (by decide))
  · apply minpoly.dvd
    rw [map_sub,map_pow,aeval_X,hx,aeval_C,map_ofNat,sub_self]
  · rw [natDegree_X_pow_sub_C,pb.natDegree_minpoly,hd]

theorem pb_discr (pb : PowerBasis ℚ K) (hd : pb.dim = 31)
    (hx : pb.gen^31 = 2) : Algebra.discr ℚ pb.basis = -(31^31*2^30) := by
  have hm := pb_minpoly pb hd hx
  have hg : Algebra.norm ℚ pb.gen = 2 := by
    rw [Algebra.PowerBasis.norm_gen_eq_coeff_zero_minpoly, hm,hd,
      coeff_sub,coeff_X_pow,coeff_C_zero]
    norm_num
  rw [Algebra.discr_powerBasis_eq_norm,hm,derivative_sub,derivative_C,
    sub_zero,derivative_X_pow,map_mul,aeval_C,map_natCast,map_pow,aeval_X,
    map_mul,Algebra.norm_natCast,map_pow,hg,pb.finrank,hd]
  norm_num

theorem field_discr_bound (pb : PowerBasis ℚ K) (hd : pb.dim = 31)
    (b : 𝓞 K) (hgen : pb.gen = (b:K)) (hb : b^31=2) :
    |discr K| ≤ 31^31 * 2^30 := by
  have hx : pb.gen^31 = 2 := by
    rw [hgen,RingOfIntegers.coe_eq_algebraMap, ←map_pow,hb,map_ofNat]
  let w : Fin pb.dim → 𝓞 K := fun i => b^i.val
  have hw : (fun i => (w i:K)) = pb.basis := by
    funext i
    rw [pb.basis_eq_pow,hgen]
    simp only [w, RingOfIntegers.coe_eq_algebraMap,map_pow]
  let E := Module.finBasisOfFinrankEq ℤ (𝓞 K) ((RingOfIntegers.rank K).trans pb.finrank)
  have hk : Algebra.discr ℤ w = -(31^31*2^30) := by
    apply Int.cast_injective (α := ℚ)
    rw [Fermat511.NormCert.discr_of_int,hw,pb_discr pb hd hx]
    norm_num
  have h := Algebra.discr_of_matrix_vecMul E (E.toMatrix w)
  rw [E.toMatrix_map_vecMul,discr_eq_discr K E,hk] at h
  apply Int.le_of_dvd (by norm_num)
  rw [abs_dvd,← dvd_neg, h]
  exact dvd_mul_left _ _

end Fermat531.Cert

end

section
namespace Fermat531.Cert
open NumberField Polynomial

noncomputable def binomial : ℚ[X] := X^31 - C 2

theorem integral_generator {R : Type*} [CommRing R] {x : R} (hx : x^31=2) :
    IsIntegral ℤ x := by
  refine IsIntegral.of_pow (n:=31) (by decide) ?_
  rw [hx]
  exact isIntegral_natCast 2

theorem binomial_irred : Irreducible binomial := by
  apply irreducible_X_pow_sub_C_of_prime (show Nat.Prime 31 by decide)
  intro r hr
  obtain ⟨a,ha⟩ := IsIntegrallyClosed.isIntegral_iff.mp (integral_generator hr)
  rw [←ha,←map_pow] at hr
  have ht : a^31 = 2 := by
    apply (IsFractionRing.injective ℤ ℚ)
    rw [map_ofNat,hr]
  have hab : a.natAbs^31 = 2 := by
    rw [←Int.natAbs_pow,ht]; rfl
  rcases le_or_gt a.natAbs 1 with h|h
  · have hh := Nat.pow_le_pow_left h 31
    rw [hab] at hh
    exact (by decide : ¬ (2:ℕ) ≤ 1^31) hh
  · have hh := Nat.pow_le_pow_left (show 2 ≤ a.natAbs from h) 31
    omega

instance instBinomial : Fact (Irreducible binomial) := ⟨binomial_irred⟩

noncomputable def genBasis := AdjoinRoot.powerBasis binomial_irred.ne_zero

theorem genBasis_dim : genBasis.dim = 31 := by
  rw [genBasis, AdjoinRoot.powerBasis_dim, binomial, natDegree_X_pow_sub_C]

theorem root_pow : (AdjoinRoot.root binomial)^31 = 2 := by
  have he : aeval (AdjoinRoot.root binomial) (X^31 - C (2:ℚ)) = 0 :=
    (AdjoinRoot.aeval_eq binomial).trans AdjoinRoot.mk_self
  rw [map_sub,map_pow,aeval_X,aeval_C,map_ofNat] at he
  exact sub_eq_zero.mp he

noncomputable def theta : 𝓞 (AdjoinRoot binomial) :=
  ⟨AdjoinRoot.root binomial,integral_generator root_pow⟩

theorem theta_pow : theta^31 = 2 := by
  apply RingOfIntegers.ext
  rw [RingOfIntegers.coe_eq_algebraMap, RingOfIntegers.coe_eq_algebraMap, map_pow, map_ofNat]
  exact root_pow

theorem genBasis_gen : genBasis.gen = (theta:AdjoinRoot binomial) := by
  exact AdjoinRoot.powerBasis_gen binomial_irred.ne_zero

theorem root_discr_bound :
    |discr (AdjoinRoot binomial)| ≤ 31^31 * 2^30 :=
  field_discr_bound genBasis genBasis_dim theta genBasis_gen theta_pow

end Fermat531.Cert

end
namespace Fermat531.Cert
open NumberField Polynomial
variable {K : Type*} [Field K] [NumberField K]

theorem has_power_basis (hd : Module.finrank ℚ K = 31) {x : K} (hx : x^31=2) :
    ∃ pb : PowerBasis ℚ K, pb.dim = 31 ∧ pb.gen = x := by
  have hr : genBasis.gen ^ 31 = 2 := by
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

end Fermat531.Cert
namespace Fermat531.Cert
open NumberField NumberField.InfinitePlace Module Ideal
open scoped nonZeroDivisors Real
variable {K : Type*} [Field K] [NumberField K]
theorem bound_thirty_one (hd : finrank ℚ K = 31) (hD : |discr K| ≤ 31^31 * 2^30) :
    (4 / π) ^ nrComplexPlaces K *
      (((finrank ℚ K).factorial : ℝ) / (finrank ℚ K) ^ (finrank ℚ K) * Real.sqrt |(discr K : ℝ)|) < 77271123853644242 := by
  have hc : nrComplexPlaces K ≤ 15 := by
    have h := card_add_two_mul_card_eq_rank K
    omega
  have hp : (4 / π) ^ nrComplexPlaces K ≤ (4 / (3.14159265358979323846 : ℝ)) ^ 15 := by
    apply le_trans _ (pow_le_pow_right₀ (by norm_num : 1 ≤ 4 / (3.14159265358979323846 : ℝ)) hc)
    apply pow_le_pow_left₀ (by positivity)
    exact div_le_div_of_nonneg_left (by norm_num) (by norm_num) Real.pi_gt_d20.le
  have hs : Real.sqrt |(discr K : ℝ)| ≤ 4281108053447890004258714619 := by
    apply (Real.sqrt_le_iff).mpr
    refine ⟨by norm_num, ?_⟩
    have hl : |(discr K : ℝ)| ≤ 31^31*2^30 := by exact_mod_cast hD
    exact hl.trans (by norm_num)
  rw [hd]
  refine lt_of_le_of_lt (mul_le_mul hp (mul_le_mul_of_nonneg_left hs (by positivity))
    (by positivity) (by positivity)) ?_
  norm_num [Nat.factorial]

variable {E : Type*} [Field E] [NumberField E] {b : 𝓞 E}

theorem discr_bound (hd : finrank ℚ E = 31) (hb : b^31 = 2) :
    |discr E| ≤ 31^31 * 2^30 := by
  have hp : (b : E)^31 = 2 := by
    rw [RingOfIntegers.coe_eq_algebraMap, ←map_pow, hb, map_ofNat]
  obtain ⟨pb,hpd,hpg⟩ := has_power_basis hd hp
  exact field_discr_bound pb hpd b hpg hb


open Fermat531.Certificate

theorem generation_bound {E : Type} [Field E] [NumberField E] {b : 𝓞 E}
    (hd : Module.finrank ℚ E = 31) (hb : b^31 = 2)
    (P : (Ideal (𝓞 E))⁰) (h : Obstruction P) (_hc : Candidate 0 P)
    (_hn : absNorm (P : Ideal (𝓞 E)) ≤ 77271123853644241) :
    absNorm (P : Ideal (𝓞 E)) ≤ 500000 :=
  HalfPlane.least_bound ((discr_bound hd hb).trans (by norm_num)) h

set_option maxRecDepth 6000 in
set_option maxHeartbeats 1600000 in
theorem no_two_of_bounds (hd : Module.finrank ℚ E = 31) (hb : b^31 = 2)
    (hgen : ∀ P : (Ideal (𝓞 E))⁰, Obstruction P → Candidate 0 P →
      absNorm (P : Ideal (𝓞 E)) ≤ 77271123853644241 → absNorm (P : Ideal (𝓞 E)) ≤ 500000)
    (hsmall : ∀ P : (Ideal (𝓞 E))⁰, Candidate 0 P →
      absNorm (P : Ideal (𝓞 E)) ≤ 500000 → Relation P)
    (c : ClassGroup (𝓞 E)) (hs : c^2 = 1) : c = 1 := by
  by_contra hc
  have hbnd (g : ClassGroup (𝓞 E)) :
      ∃ I : (Ideal (𝓞 E))⁰, ClassGroup.mk0 I = g ∧
        absNorm (I : Ideal (𝓞 E)) ≤ 77271123853644241 := by
    obtain ⟨I,rfl,hI⟩ := NumberField.exists_ideal_in_class_of_norm_le g
    have hlt : ((I : Ideal (𝓞 E)).absNorm : ℝ) < 77271123853644242 :=
      hI.trans_lt (bound_thirty_one hd (discr_bound hd hb))
    have hn : (I : Ideal (𝓞 E)).absNorm < 77271123853644242 := by exact_mod_cast hlt
    exact ⟨I,rfl,Nat.le_of_lt_succ hn⟩
  obtain ⟨P,h,hn⟩ := obstruction_exists hbnd hs hc
  have hP := Ideal.isPrime_of_prime h.prime

  have ht : (31:𝓞 E) ∉ (P:Ideal (𝓞 E)) := fun hm =>
    h.not_total hd (by decide : Nat.Prime 31)
      (by rw [Nat.cast_ofNat];exact F531Good.prime_mem_power hP hb hm)
  have hr : (radicand 0:𝓞 E) ∉ (P:Ideal (𝓞 E)) := by
    simp only [radicand,pow_zero,mul_one,Int.cast_ofNat]
    intro hm
    apply h.not_total hd (by decide : Nat.Prime 2)
    rw [Nat.cast_ofNat,←hb]
    exact Ideal.pow_mem_pow (hP.mem_of_pow_mem 31 (by rw [hb];exact hm)) 31
  have hcand := h.candidate hd (b:=b) (by simpa [radicand] using hb) ht hr
  exact h.excludes (hsmall P hcand (hgen P h hcand hn))

end Fermat531.Cert

/- Adapt the fractional ideal argument and residue-degree test of
   bangbangcow's Anon16Fermat5p11 Parts 016 and 090. -/
namespace Fermat531.Cert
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
theorem norm_linear (hd : Module.finrank ℚ K = 31) (hb : b^31 = 2) :
    Algebra.norm ℤ (1+b^2) = 5 := by
  have ht : (b:K)^31 = 2 := by rw [RingOfIntegers.coe_eq_algebraMap,←map_pow,hb,map_ofNat]
  obtain ⟨pb,_,hpg⟩ := has_power_basis hd ht
  let x : K := 1+(b:K)^2
  have hx : (x-1)^31 = 4 := by
    rw [show x-1 = (b:K)^2 by unfold x; ring, ←pow_mul, Nat.mul_comm, pow_mul, ht]
    norm_num
  have ht' : Algebra.adjoin ℚ ({x} : Set K) = ⊤ := by
    apply PowerBasis.adjoin_eq_top_of_gen_mem_adjoin (B:=pb)
    have he : pb.gen = algebraMap ℚ K (1/2) * (x-1)^16 := by
      rw [hpg, show x-1 = (b:K)^2 by unfold x; ring, ←pow_mul, show 2*16 = 31+1 by decide,
        pow_succ,ht,map_div₀,map_one,map_ofNat]
      ring
    rw [he]
    exact Subalgebra.mul_mem _ (Subalgebra.algebraMap_mem _ _) (Subalgebra.pow_mem _
      (Subalgebra.sub_mem _ (Algebra.subset_adjoin (Set.mem_singleton x)) (Subalgebra.one_mem _)) _)
  let px := PowerBasis.ofAdjoinEqTop' (IsIntegral.of_finite ℚ x) ht'
  have pg : px.gen = x := PowerBasis.ofAdjoinEqTop'_gen _ _
  have pd := px.finrank.symm.trans hd
  have hh : minpoly ℚ px.gen = (X-C 1)^31-C 4 := by
    symm
    apply Polynomial.eq_of_monic_of_dvd_of_natDegree_le (minpoly.monic px.isIntegral_gen)
      (((monic_X_sub_C (1:ℚ)).pow 31).sub_of_left ?_)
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

theorem prime_linear (hd : Module.finrank ℚ K = 31) (hb : b^31=2) :
    Prime (1+b^2) := by
  apply Ideal.prime_of_irreducible_absNorm_span
  rw [Ideal.absNorm_span_singleton, norm_linear hd hb]
  exact (by decide : Nat.Prime 5).prime.irreducible

end Fermat531.Cert
