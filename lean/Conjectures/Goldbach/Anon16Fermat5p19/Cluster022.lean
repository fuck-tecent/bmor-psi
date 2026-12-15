import Conjectures.Goldbach.Anon16Fermat5p19.Cluster021
import Mathlib.Tactic
import Mathlib.NumberTheory.Padics.PadicVal.Basic
import Mathlib.RingTheory.Polynomial.Basic
import Mathlib.NumberTheory.NumberField.Units.DirichletTheorem
import Mathlib.NumberTheory.NumberField.Norm
import Mathlib.RingTheory.Ideal.Norm.AbsNorm
import Mathlib.RingTheory.AdjoinRoot

section
/-! Total ramification at 2 and 19 from a local Eisenstein equation.
No class-number hypothesis enters this argument. -/
noncomputable section
namespace F519CGood
open NumberField Module IsDedekindDomain Fermat519.RealNine
open scoped NumberField
variable {K : Type*} [Field K] [NumberField K]

private theorem ramified_eq {p : ℕ} (hp : p.Prime) (hd : finrank ℚ K = 19)
    (v : HeightOneSpectrum (𝓞 K)) (hm : (p : 𝓞 K) ∈ v.asIdeal)
    {t s : 𝓞 K} (he : t^19 = (p : 𝓞 K) * s) (hs : s ∉ v.asIdeal) :
    v.asIdeal^19 = Ideal.span {(p : 𝓞 K)} ∧ Ideal.absNorm v.asIdeal = p := by
  have ht : t ∈ v.asIdeal :=
    v.isPrime.mem_of_pow_mem 19 (he.symm ▸ v.asIdeal.mul_mem_right s hm)
  have hns : ¬ v.asIdeal ∣ Ideal.span {s} := by
    rw [Ideal.dvd_iff_le, Ideal.span_singleton_le_iff_mem]
    exact hs
  have hv : v.asIdeal^19 ∣ Ideal.span {(p : 𝓞 K)} := by
    apply v.prime.pow_dvd_of_dvd_mul_right 19 hns
    rw [Ideal.span_singleton_mul_span_singleton,←he,←Ideal.span_singleton_pow]
    exact pow_dvd_pow_of_dvd (Ideal.dvd_iff_le.mpr ((Ideal.span_singleton_le_iff_mem _).mpr ht)) _
  have hnorm : Ideal.absNorm (Ideal.span {(p:𝓞 K)}) = p ^ 19 := by
    rw [Ideal.absNorm_span_singleton,Algebra.norm_natCast,RingOfIntegers.rank,hd,
      Int.natAbs_pow,Int.natAbs_natCast]
  have hbound := Ideal.absNorm_dvd_absNorm_of_le ((Ideal.span_singleton_le_iff_mem _).mpr hm)
  rw [hnorm] at hbound
  obtain ⟨k,_,hk⟩ := (Nat.dvd_prime_pow hp).mp hbound
  have hk0 : k ≠ 0 := by
    intro hk0
    rw [hk0,pow_zero] at hk
    exact v.isPrime.ne_top (Ideal.absNorm_eq_one_iff.mp hk)
  have hsmall := Ideal.absNorm_dvd_absNorm_of_le (Ideal.dvd_iff_le.mp hv)
  rw [hnorm,map_pow] at hsmall
  have hn : Ideal.absNorm v.asIdeal = p := by
    apply Nat.pow_left_injective (by decide : 19 ≠ 0)
    refine le_antisymm (Nat.le_of_dvd (pow_pos hp.pos _) hsmall) ?_
    rw [hk]
    exact Nat.pow_le_pow_left (Nat.le_self_pow hk0 _) _
  refine ⟨?_, hn⟩
  obtain ⟨a,ha⟩ := hv
  have hag := congrArg Ideal.absNorm ha
  rw [hnorm,map_mul,map_pow,hn] at hag
  have he1 : a = ⊤ := Ideal.absNorm_eq_one_iff.mp <|
    mul_left_cancel₀ (pow_ne_zero 19 hp.ne_zero) (by rw [←hag,mul_one])
  rw [ha,he1,Ideal.mul_top]

private theorem ramified_even {p : ℕ} (hp : p.Prime) (hd : finrank ℚ K = 19)
    (v : HeightOneSpectrum (𝓞 K)) (hm : (p : 𝓞 K) ∈ v.asIdeal)
    {t s : 𝓞 K} (he : t^19 = (p : 𝓞 K) * s) (hs : s ∉ v.asIdeal)
    {x : K} (hx : IsSquare (Algebra.norm ℚ x)) :
    ∃ z : K, v.valuation K x = v.valuation K z ^ 2 := by
  obtain ⟨hv,hn⟩ := ramified_eq hp hd v hm he hs
  apply unique_odd_even (p:=p) (n:=1) hp v _ (by rwa [pow_one]) (by decide) hx
  intro P hP h
  symm
  apply (v.isPrime.isMaximal v.ne_bot).eq_of_le hP.ne_top
  intro a ha
  apply hP.isPrime.mem_of_pow_mem 19
  have hh := Ideal.pow_mem_pow ha 19
  rw [hv] at hh
  exact (Ideal.span_singleton_le_iff_mem _).mpr h hh


theorem two_even {b : 𝓞 K} (hb : b^19 = 2) (hd : finrank ℚ K = 19)
    (v : HeightOneSpectrum (𝓞 K)) (hm : (2 : 𝓞 K) ∈ v.asIdeal)
    {x : K} (hx : IsSquare (Algebra.norm ℚ x)) :
    ∃ z : K, v.valuation K x = v.valuation K z ^ 2 := by
  exact ramified_even (p:=2) (by decide) hd v (by simpa using hm) (t:=b) (s:=1)
    (by simpa using hb) (v.isPrime.ne_top ∘ (Ideal.eq_top_iff_one _).mpr) hx

private theorem binom_nineteen {R : Type*} [CommRing R] {a : R} (ha : (a+2)^19=2) :
    ∃ c : R, a^19 = 19*(-27594+a*c) := by
  refine ⟨(-262144)*a^0 + (-1179648)*a^1 + (-3342336)*a^2 + (-6684672)*a^3 + (-10027008)*a^4 + (-11698176)*a^5 + (-10862592)*a^6 + (-8146944)*a^7 + (-4978688)*a^8 + (-2489344)*a^9 + (-1018368)*a^10 + (-339456)*a^11 + (-91392)*a^12 + (-19584)*a^13 + (-3264)*a^14 + (-408)*a^15 + (-36)*a^16 + (-2)*a^17, ?_⟩
  linear_combination ha

theorem nineteen_even {b : 𝓞 K} (hb : b^19 = 2) (hd : finrank ℚ K = 19)
    (v : HeightOneSpectrum (𝓞 K)) (hm : (19 : 𝓞 K) ∈ v.asIdeal)
    {x : K} (hx : IsSquare (Algebra.norm ℚ x)) :
    ∃ z : K, v.valuation K x = v.valuation K z ^ 2 := by
  obtain ⟨c,hc⟩ := binom_nineteen (a:=b-2) (by rwa [sub_add_cancel])
  have hmem : b-2 ∈ v.asIdeal := by
    apply v.isPrime.mem_of_pow_mem 19
    rw [hc]
    exact Ideal.mul_mem_right _ _ hm
  have hs : -27594+(b-2)*c ∉ v.asIdeal := by
    intro h
    have h' : (-27594:𝓞 K) ∈ v.asIdeal := by
      simpa using v.asIdeal.sub_mem h (v.asIdeal.mul_mem_right c hmem)
    have h1 : (1:𝓞 K) ∈ v.asIdeal := by
      have hm' := v.asIdeal.add_mem (v.asIdeal.mul_mem_left 4357 hm) (v.asIdeal.mul_mem_left 3 h')
      convert hm' using 1
      ring
    exact v.isPrime.ne_top ((Ideal.eq_top_iff_one _).mpr h1)
  exact ramified_even (p:=19) (by decide) hd v (by simpa using hm) (t:=b-2)
    (s:=-27594+(b-2)*c) (by simpa using hc) hs hx

end F519CGood
end
end

section
namespace F519C19
open Polynomial

theorem irreducible_twisted :
    Irreducible (X^19 - C (-(5^19/4)) : ℚ[X]) := by
  apply irreducible_X_pow_sub_C_of_prime (by decide : Nat.Prime 19)
  intro b hb
  have hval := congrArg (padicValRat 2) hb
  have htwo : padicValRat 2 (2:ℚ) = 1 := by simpa using padicValRat.self (p := 2) (by decide)
  have hfour : padicValRat 2 (4:ℚ) = 2 := by
    rw [show (4 : ℚ) = 2 ^ 2 from by norm_num, padicValRat.pow, htwo]
    norm_num
  have hfive : padicValRat 2 (5:ℚ) = 0 := by
    rw [show (5 : ℚ) = ↑(5 : ℕ) from by norm_num, padicValRat.of_nat,
      multiplicity_eq_zero_of_not_dvd (by decide : ¬ (2 : ℕ) ∣ 5)]
    rfl
  rw [padicValRat.pow, padicValRat.neg,
    padicValRat.div (by norm_num : (5:ℚ)^19 ≠ 0) (by norm_num : (4:ℚ) ≠ 0),
    padicValRat.pow, hfive, hfour] at hval
  norm_num at hval
  omega

end F519C19

namespace F519CGood
open Polynomial
variable {K : Type*} [Field K] [CharZero K]
theorem twist_to_pure {x : K} (hx : x^19 = -(5^19/4)) :
    (-2 * x^9 / 5^9)^19 = 2 := by
  rw [div_pow,mul_pow,←pow_mul,mul_comm 9 19,pow_mul,hx]
  norm_num

theorem pure_to_twist {b : K} (hb : b^19 = 2) : (-5 / b^2)^19 = -(5^19/4) := by
  rw [div_pow,←pow_mul,mul_comm 2 19,pow_mul,hb]
  norm_num

theorem twist_roundtrip {x : K} (hx : x^19 = -(5^19/4)) :
    -5 / (-2 * x^9 / 5^9)^2 = x := by
  have hx0 : x ≠ 0 := by intro h; rw [h,zero_pow (by decide : 19 ≠ 0)] at hx; norm_num at hx
  field_simp
  linear_combination -4*hx


end F519CGood
end

section
namespace Fermat519.UBase
open NumberField Polynomial
variable {K : Type*} [Field K] [NumberField K]

theorem pb_minpoly (pb : PowerBasis ℚ K) (hd : pb.dim = 19)
    (hx : pb.gen^19 = 2) : minpoly ℚ pb.gen = X^19 - C 2 := by
  symm
  apply Polynomial.eq_of_monic_of_dvd_of_natDegree_le
    (minpoly.monic pb.isIntegral_gen) (monic_X_pow_sub_C _ (by decide))
  · apply minpoly.dvd
    rw [map_sub,map_pow,aeval_X,hx,aeval_C,map_ofNat,sub_self]
  · rw [natDegree_X_pow_sub_C,pb.natDegree_minpoly,hd]

noncomputable def binomial : ℚ[X] := X^19 - C 2

theorem integral_generator {R : Type*} [CommRing R] {x : R} (hx : x^19=2) :
    IsIntegral ℤ x := by
  refine IsIntegral.of_pow (n:=19) (by decide) ?_
  rw [hx]
  exact isIntegral_natCast 2

theorem binomial_irred : Irreducible binomial := by
  apply irreducible_X_pow_sub_C_of_prime (show Nat.Prime 19 by decide)
  intro r hr
  obtain ⟨a,ha⟩ := IsIntegrallyClosed.isIntegral_iff.mp (integral_generator hr)
  rw [←ha,←map_pow] at hr
  have ht : a^19 = 2 := by
    apply (IsFractionRing.injective ℤ ℚ)
    rw [map_ofNat,hr]
  have hab : a.natAbs^19 = 2 := by
    rw [←Int.natAbs_pow,ht]; rfl
  rcases le_or_gt a.natAbs 1 with h|h
  · have hh := Nat.pow_le_pow_left h 19
    rw [hab] at hh
    exact (by decide : ¬ (2:ℕ) ≤ 1^19) hh
  · have hh := Nat.pow_le_pow_left (show 2 ≤ a.natAbs from h) 19
    omega

instance instBinomial : Fact (Irreducible binomial) := ⟨binomial_irred⟩

noncomputable def genBasis := AdjoinRoot.powerBasis binomial_irred.ne_zero

theorem genBasis_dim : genBasis.dim = 19 := by
  rw [genBasis, AdjoinRoot.powerBasis_dim, binomial, natDegree_X_pow_sub_C]

theorem root_pow : (AdjoinRoot.root binomial)^19 = 2 := by
  have he : aeval (AdjoinRoot.root binomial) (X^19 - C (2:ℚ)) = 0 :=
    (AdjoinRoot.aeval_eq binomial).trans AdjoinRoot.mk_self
  rw [map_sub,map_pow,aeval_X,aeval_C,map_ofNat] at he
  exact sub_eq_zero.mp he

theorem has_power_basis (hd : Module.finrank ℚ K = 19) {x : K} (hx : x^19=2) :
    ∃ pb : PowerBasis ℚ K, pb.dim = 19 ∧ pb.gen = x := by
  have hr : genBasis.gen ^ 19 = 2 := by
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


end Fermat519.UBase

namespace Fermat519.UnitCert
open NumberField NumberField.InfinitePlace Fermat519.UBase
variable {K : Type*} [Field K] [NumberField K]

theorem unit_rank (hd : Module.finrank ℚ K = 19)
    {x : K} (hx : x^19=2) : NumberField.Units.rank K = 9 := by
  classical
  obtain ⟨pb,_,hgen⟩ := has_power_basis hd hx
  have hone : nrRealPlaces K ≤ 1 := by
    rw [←card_real_embeddings,Fintype.card_le_one_iff_subsingleton]
    constructor
    intro f g
    apply Subtype.ext
    have he : f.2.embedding x = g.2.embedding x := by
      apply (Odd.strictMono_pow (R := ℝ) (by decide : Odd (19:ℕ))).injective
      change f.2.embedding x ^ 19 = g.2.embedding x ^ 19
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

theorem bucket_card (hd : Module.finrank ℚ K = 19)
    {x : K} (hx : x^19=2) : Fintype.card (Bucket K) = 1024 := by
  classical
  have ht : Fintype.card (NumberField.Units.torsion K) = 2 := by
    rw [← Nat.card_eq_fintype_card]
    exact NumberField.Units.torsionOrder_eq_two_of_odd_finrank (by rw [hd];decide)
  rw [Fintype.card_prod,ht,Fintype.card_fun,Fintype.card_bool,Fintype.card_fin,unit_rank hd hx]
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

theorem cover (hd : Module.finrank ℚ K = 19) {x : K} (hx : x^19=2)
    {I : Type*} [Fintype I] (hc : Fintype.card I = 1024) (f : I → (𝓞 K)ˣ)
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
    ⟨hi,hc.trans (bucket_card hd hx).symm⟩).2
  obtain ⟨c,w,hw⟩ := bucket_exists u
  obtain ⟨i,hi'⟩ := hs c
  refine ⟨i,w/(v i),?_⟩
  rw [hw,hv i,hi',div_pow]
  simp [mul_assoc]

end Fermat519.UnitCert
end
