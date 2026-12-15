import Conjectures.Goldbach.Anon16Fermat5p17.AGenerator
import Mathlib.NumberTheory.NumberField.Units.DirichletTheorem
import Conjectures.Goldbach.Anon16Fermat5p17.AFinite
import Conjectures.Goldbach.Anon16Fermat5p17.A043
import Mathlib.NumberTheory.NumberField.ClassNumber
import Mathlib.RingTheory.DedekindDomain.AdicValuation.Valuation

section
/- Adapted from Conjectures.Goldbach.Anon16Fermat5p11.Part079.
   The degree-17 generators and identities are verified below formally. -/



namespace Fermat517.UnitCert
open NumberField NumberField.InfinitePlace Fermat517.NormCert
variable {K : Type*} [Field K] [NumberField K]

theorem unit_rank (hd : Module.finrank ℚ K = 17)
    {x : K} (hx : x^17=2) : NumberField.Units.rank K = 8 := by
  classical
  obtain ⟨pb,_,hgen⟩ := has_power_basis hd hx
  have hone : nrRealPlaces K ≤ 1 := by
    rw [←card_real_embeddings,Fintype.card_le_one_iff_subsingleton]
    constructor
    intro f g
    apply Subtype.ext
    have he : f.2.embedding x = g.2.embedding x := by
      apply (Odd.strictMono_pow (R := ℝ) (by decide : Odd (17:ℕ))).injective
      change f.2.embedding x ^ 17 = g.2.embedding x ^ 17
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

theorem bucket_card (hd : Module.finrank ℚ K = 17)
    {x : K} (hx : x^17=2) : Fintype.card (Bucket K) = 512 := by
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

theorem cover (hd : Module.finrank ℚ K = 17) {x : K} (hx : x^17=2)
    {I : Type*} [Fintype I] (hc : Fintype.card I = 512) (f : I → (𝓞 K)ˣ)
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

end Fermat517.UnitCert
end

section
/- Adapted from Conjectures.Goldbach.Anon16Fermat5p11.Part084.
   The degree-17 generators and identities are verified below formally. -/



namespace Fermat517.UnitCert
open Fermat517.C17 NumberField

variable {K : Type*} [Field K] [NumberField K] {b : 𝓞 K}

theorem prime_root (hd : Module.finrank ℚ K = 17) (he : b^17=2) : Prime b := by
  have hn : Algebra.norm ℤ b = 2 := by
    apply (Odd.strictMono_pow (R := ℤ) (by decide : Odd (17:ℕ))).injective
    change (Algebra.norm ℤ b)^17 = (2:ℤ)^17
    rw [←map_pow,he]
    simpa only [Nat.cast_ofNat,RingOfIntegers.rank,hd] using
      (Algebra.norm_natCast ℤ (S := 𝓞 K) 2)
  apply Ideal.prime_of_irreducible_absNorm_span
  rw [Ideal.absNorm_span_singleton,hn]
  exact Nat.prime_two.prime.irreducible

theorem unit_square_or_gap (hd : Module.finrank ℚ K = 17) (he : b^17=2) (u : (𝓞 K)ˣ) :
    (∃ v : (𝓞 K)ˣ, u = v^2) ∨ ∃ r, r ≤ 9 ∧ Gap b r (u : 𝓞 K) := by
  have hb := prime_root hd he
  have hx : (b:K)^17=2 := by
    rw [RingOfIntegers.coe_eq_algebraMap,←map_pow,he,map_ofNat]
  obtain ⟨hc,f,⟨i0,h0⟩,hs⟩ := family_full hb he
  have hi : ∀ i j, i ≠ j → ∀ v : (𝓞 K)ˣ, f i * f j ≠ v^2 := by
    intro i j hij v hv
    obtain ⟨n,_,hn,g⟩ := hs i j hij
    have := level_prop hn
    apply g.no_square hb he (by omega) (v:𝓞 K)
    exact congrArg (fun t : (𝓞 K)ˣ => t.val) hv
  obtain ⟨i,v,h⟩ := cover hd hx hc f hi u
  by_cases heq : i = i0
  · exact Or.inl ⟨v,by rw [h,heq,h0,one_mul]⟩
  obtain ⟨n,_,hn,g⟩ := hs i i0 heq
  rw [h0,Units.val_one,mul_one] at g
  have ha := level_prop hn
  refine Or.inr ⟨level n,ha,?_⟩
  rw [h,Units.val_mul,Units.val_pow_eq_pow_val]
  exact g.mul_square hb (unit_not_dvd hb v)

end Fermat517.UnitCert
end

section
/- Adapted from Conjectures.Goldbach.Anon16Fermat5p11.Part090.
   The degree-17 generators and identities are verified below formally. -/



section
namespace Fermat517.UnitCert
open NumberField Fermat517.NormCert Fermat517.C17

theorem not_small {F : Type*} [Field F] [Fintype F] (x : F) (hx : x^17=2)
    (hne : x ≠ 2) (hf : (5:F)=0) : 17 ∣ Fintype.card F - 1 := by
  have h3 : (2:F) ≠ 0 := by
    intro h
    have : (1:F) = 0 := by linear_combination 3*h-hf
    exact one_ne_zero this
  have ht : (2:F)^17=2 := by linear_combination 26214*hf
  have ho : orderOf (x/2)=17 := by
    let _ : Fact (Nat.Prime 17) := ⟨by decide⟩
    apply orderOf_eq_prime
    · rw [div_pow,hx,ht,div_self h3]
    · exact fun he => hne ((div_eq_one_iff_eq h3).mp he)
  have hx' : x ≠ 0 := by
    intro h
    rw [h,zero_pow (by decide : 17 ≠ 0)] at hx
    exact pow_ne_zero 17 h3 (ht.trans hx.symm)
  rw [←ho,orderOf_dvd_iff_pow_eq_one]
  exact FiniteField.pow_card_sub_one_eq_one _ (div_ne_zero hx' h3)

theorem five_power_small (d : ℕ) (hp : 0 < d) (hd : d ≤ 16)
    (h : 17 ∣ 5^d-1) : d = 16 := by
  have : ∀ i : Fin 17, 0 < i.val → 17 ∣ 5^i.val-1 → i.val=16 := by decide
  exact this ⟨d,by omega⟩ hp h

variable {K : Type*} [Field K] [NumberField K] {b : 𝓞 K}

theorem degree_sixteen_prime (he : b^17=2) (z : 𝓞 K)
    (hn : (Algebra.norm ℤ z).natAbs=5^16)
    (hw : ∃ u v w : 𝓞 K, 1=u*z+v*(b-2)+w*5) : Prime z := by
  classical
  let I := Ideal.span {z}
  have hi : I.absNorm=5^16 := (Ideal.absNorm_span_singleton z).trans hn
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
  let _ : Field (𝓞 K ⧸ P) := Ideal.Quotient.field P
  let _ : Finite (𝓞 K ⧸ P) := Ring.HasFiniteQuotients.finiteQuotient hnP
  let _ : Fintype (𝓞 K ⧸ P) := Fintype.ofFinite _
  have h5 : (5 : 𝓞 K ⧸ P)=0 := by
    rw [←map_ofNat (Ideal.Quotient.mk P) 5]
    exact Ideal.Quotient.eq_zero_iff_mem.mpr hp5
  let _ : CharP (𝓞 K ⧸ P) 5 :=
    (CharP.charP_iff_prime_eq_zero (by decide : Nat.Prime 5)).mpr (by simpa using h5)
  have hx : (Ideal.Quotient.mk P b)^17 = 2 := by rw [← map_pow,he,map_ofNat]
  have hne : Ideal.Quotient.mk P b ≠ 2 := by
    intro h
    have hh : b-2 ∈ P := Ideal.Quotient.eq_zero_iff_mem.mp
      (by rw [map_sub,h,map_ofNat,sub_self])
    obtain ⟨u,v,w,hw⟩ := hw
    apply hP.ne_top
    rw [Ideal.eq_top_iff_one,hw]
    exact P.add_mem (P.add_mem (P.mul_mem_left u hzP) (P.mul_mem_left v hh)) (P.mul_mem_left w hp5)
  have h17 := not_small (Ideal.Quotient.mk P b) hx hne h5
  have hq : P.absNorm = Fintype.card (𝓞 K ⧸ P) := by
    rw [Ideal.absNorm_apply, Submodule.cardQuot_apply, Nat.card_eq_fintype_card]
  obtain ⟨d,_,hd⟩ := FiniteField.card (𝓞 K ⧸ P) 5
  have hdvd := map_dvd Ideal.absNorm hPi
  rw [hq,hd,hi] at hdvd
  rw [hd] at h17
  have hd5 := five_power_small d d.pos ((Nat.pow_dvd_pow_iff_le_right (by decide : 1<5)).mp hdvd) h17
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

end Fermat517.UnitCert

end

section
namespace Fermat517.UnitCert
open NumberField Fermat517.NormCert Fermat517.C17

def piA {R : Type*} [CommRing R] (b : R) :=
  b^2+1

def piB {R : Type*} [CommRing R] (b : R) :=
  b^16 + 2*b^15 - b^14 - 2*b^13 + b^12 + 2*b^11 - b^10 - 2*b^9 + b^8 + 2*b^7 - b^6 - 2*b^5 + b^4 + 2*b^3 - b^2 - 2*b + 1

theorem five_split {R : Type*} [CommRing R] {b : R} (he : b^17=2) :
    piA b * piB b = 5 := by
  unfold piA piB
  linear_combination (b + 2)*he

variable {K : Type*} [Field K] [NumberField K] {b : 𝓞 K}

set_option maxHeartbeats 4000000 in
theorem norm_five (hd : Module.finrank ℚ K = 17) (he : b^17=2) :
    (Algebra.norm ℤ (piA b)).natAbs=5 ∧
    (Algebra.norm ℤ (piB b)).natAbs=5^16 := by
  have hx : (b:K)^17=2 := by
    rw [RingOfIntegers.coe_eq_algebraMap,←map_pow,he,map_ofNat]
  obtain ⟨pb,hpd,hpg⟩ := has_power_basis hd hx
  have ha : (Algebra.norm ℤ (piA b)).natAbs=5 := by
    have h := (witness_norm pb hpd b hpg he (5,[1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]) (by decide +kernel)).2
    rw [show piA b = valAt b [1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] by norm_num [piA,valAt];ring]
    exact h
  refine ⟨ha,?_⟩
  have h5 : Algebra.norm ℤ (5:𝓞 K) = (5:ℤ)^17 := by
    simpa only [Nat.cast_ofNat,RingOfIntegers.rank,hd] using
      (Algebra.norm_natCast ℤ (S := 𝓞 K) 5)
  rw [← five_split he,map_mul] at h5
  have h := congrArg Int.natAbs h5
  rw [Int.natAbs_mul,ha] at h
  norm_num at h ⊢
  omega

theorem prime_five (hd : Module.finrank ℚ K = 17) (he : b^17=2) :
    Prime (piA b) ∧ Prime (piB b) := by
  obtain ⟨ha,hb⟩ := norm_five hd he
  refine ⟨?_,degree_sixteen_prime he _ hb ?_⟩
  · apply Ideal.prime_of_irreducible_absNorm_span
    rw [Ideal.absNorm_span_singleton,ha]
    exact (by decide : Nat.Prime 5).prime.irreducible
  · refine ⟨3,-3*b^15 - 12*b^14 - 21*b^13 - 36*b^12 - 75*b^11 - 156*b^10 - 309*b^9 - 612*b^8 - 1227*b^7 - 2460*b^6 - 4917*b^5 - 9828*b^4 - 19659*b^3 - 39324*b^2 - 78645*b - 157284,-62914,?_⟩
    unfold piB
    ring

def SupportedClass {R : Type*} [CommRing R] (b c : R) : Prop :=
  c=1 ∨ c=piB b

end Fermat517.UnitCert

end
end

section
/- Adapted from Conjectures.Goldbach.Anon16Fermat5p11.Part099. -/




section
namespace Fermat517.UnitCert
open NumberField IsDedekindDomain HeightOneSpectrum WithZero Fermat517.C17

theorem small_square {x : ℤᵐ⁰} (hx : IsSquare x) (hl : x < 1) :
    x ≤ exp (-(2:ℤ)) := by
  obtain ⟨a,rfl⟩ := hx
  induction a using expRecOn with
  | zero => simp
  | exp a =>
    rw [←exp_add,←exp_zero,exp_lt_exp] at hl
    rw [←exp_add,exp_le_exp]
    omega

variable {K : Type*} [Field K] [NumberField K] {b : 𝓞 K}

def EvenOutside (z : K) : Prop :=
  ∀ v : HeightOneSpectrum (𝓞 K), (5:𝓞 K) ∉ v.asIdeal → IsSquare (v.valuation K z)

theorem EvenOutside.mul_square {z : K} (h : EvenOutside z) (x : K) :
    EvenOutside (z * x^2) := by
  intro v hv
  rw [map_mul,map_pow]
  exact (h v hv).mul (IsSquare.sq _)

theorem EvenOutside.div_square {z : K} (h : EvenOutside z) (x : K) :
    EvenOutside (z / x^2) := by
  intro v hv
  rw [map_div₀,map_pow]
  exact (h v hv).div (IsSquare.sq _)

theorem EvenOutside.sq_dvd {z p : 𝓞 K} (h : EvenOutside (z:K)) (hp : Prime p)
    (hd : p ∣ z) (h5 : ¬ p ∣ 5) : p^2 ∣ z := by
  let v : HeightOneSpectrum (𝓞 K) := ⟨Ideal.span {p},(Ideal.span_singleton_prime hp.ne_zero).mpr hp,
    by simpa using hp.ne_zero⟩
  have hv : IsSquare (v.intValuation z) := by
    have hh := h v (fun hm => h5 (Ideal.mem_span_singleton.mp hm))
    rw [RingOfIntegers.coe_eq_algebraMap,v.valuation_of_algebraMap] at hh
    exact hh
  have hh : v.intValuation z < 1 :=
    (v.intValuation_lt_one_iff_mem z).mpr (Ideal.mem_span_singleton.mpr hd)
  have h2 := (v.intValuation_le_pow_iff_mem z 2).mp (small_square hv hh)
  change z ∈ Ideal.span {p} ^ 2 at h2
  rw [Ideal.span_singleton_pow] at h2
  exact Ideal.mem_span_singleton.mp h2

theorem EvenOutside.remove_five {z p : 𝓞 K} (h : EvenOutside ((z*p:𝓞 K):K)) (h5 : p ∣ 5) :
    EvenOutside (z:K) := by
  intro v hv
  have he := h v hv
  have hi : p ∉ v.asIdeal := fun hm => hv (Ideal.mem_of_dvd v.asIdeal h5 hm)
  rw [RingOfIntegers.coe_eq_algebraMap,map_mul,map_mul,
    (v.valuation_eq_one_iff_notMem (K:=K)).mpr hi,mul_one] at he
  exact he

theorem EvenOutside.remove_sq {z p : 𝓞 K} (h : EvenOutside ((z*p^2:𝓞 K):K)) (hp : p ≠ 0) :
    EvenOutside (z:K) := by
  have hh := h.div_square (p:K)
  have hne : (p:K) ≠ 0 := by simpa using hp
  rw [RingOfIntegers.coe_eq_algebraMap,map_mul,map_pow,
    RingOfIntegers.coe_eq_algebraMap (x:=p),mul_div_cancel_right₀ _ (pow_ne_zero _ hne)] at hh
  exact hh

end Fermat517.UnitCert

end

section
namespace Fermat517.UnitCert
open NumberField IsDedekindDomain HeightOneSpectrum Fermat517.C17

variable {K : Type*} [Field K] [NumberField K] {b : 𝓞 K}

def Supported (b t : 𝓞 K) : Prop :=
  ∃ (u : (𝓞 K)ˣ) (i j : ℕ), t = (u:𝓞 K) * piA b ^ i * piB b ^ j

theorem Supported.mul_prime {t p : 𝓞 K} (h : Supported b t)
    (hd : Module.finrank ℚ K = 17) (he : b^17=2) (hp : Prime p) (h5 : p ∣ 5) :
    Supported b (t*p) := by
  obtain ⟨u,i,j,ht⟩ := h
  obtain ⟨ha,hb⟩ := prime_five hd he
  rw [←five_split he] at h5
  rcases hp.dvd_or_dvd h5 with hA|hB
  · obtain ⟨d,hp'⟩ := (hp.associated_of_dvd ha hA).symm
    refine ⟨u*d,i+1,j,?_⟩
    rw [ht,←hp',pow_succ,Units.val_mul];ring
  · obtain ⟨d,hp'⟩ := (hp.associated_of_dvd hb hB).symm
    refine ⟨u*d,i,j+1,?_⟩
    rw [ht,←hp',pow_succ,Units.val_mul];ring

theorem integral_support (hclass : NumberField.classNumber K = 1) (hd : Module.finrank ℚ K = 17) (he : b^17=2)
    (z : 𝓞 K) (hz : z ≠ 0) (hv : EvenOutside (z:K)) :
    ∃ t x : 𝓞 K, Supported b t ∧ z=t*x^2 := by
  let _ : IsPrincipalIdealRing (𝓞 K) := NumberField.classNumber_eq_one_iff.mp
    hclass
  induction z using (wellFounded_dvdNotUnit (α := 𝓞 K)).induction with
  | h z ih =>
    by_cases hu : IsUnit z
    · exact ⟨z,1,⟨hu.unit,0,0,by simp⟩,by simp⟩
    obtain ⟨p,hi,hp⟩ := WfDvdMonoid.exists_irreducible_factor hu hz
    have hprime := UniqueFactorizationMonoid.irreducible_iff_prime.mp hi
    by_cases h5 : p ∣ 5
    · obtain ⟨y,hy⟩ := hp
      rw [mul_comm] at hy
      have hy0 : y ≠ 0 := left_ne_zero_of_mul (hy ▸ hz : y*p ≠ 0)
      rw [hy] at hv
      obtain ⟨t,x,h1,h2⟩ := ih y ⟨hy0,p,hi.not_isUnit,hy⟩ hy0 (hv.remove_five h5)
      exact ⟨t*p,x,h1.mul_prime hd he hprime h5,by rw [hy,h2];ring⟩
    obtain ⟨y,hy⟩ := hv.sq_dvd hprime hp h5
    rw [mul_comm] at hy
    have hy0 : y ≠ 0 := left_ne_zero_of_mul (hy ▸ hz : y*p^2 ≠ 0)
    have hn : ¬ IsUnit (p^2) := fun e => hi.not_isUnit
      (isUnit_of_dvd_unit (dvd_pow_self _ (by decide : 2 ≠ 0)) e)
    rw [hy] at hv
    obtain ⟨t,x,h1,h2⟩ := ih y ⟨hy0,p^2,hn,hy⟩ hy0 (hv.remove_sq hprime.ne_zero)
    exact ⟨t,x*p,h1,by rw [hy,h2];ring⟩

theorem field_support (hclass : NumberField.classNumber K = 1) (hd : Module.finrank ℚ K = 17) (he : b^17=2)
    (z : K) (hz : z ≠ 0) (hv : EvenOutside z) :
    ∃ (t : 𝓞 K) (x : K), Supported b t ∧ z=(t:K)*x^2 := by
  obtain ⟨a,d,hn,had⟩ := IsFractionRing.div_surjective (𝓞 K) z
  have hd' : d ≠ 0 := mem_nonZeroDivisors_iff_ne_zero.mp hn
  have hdk : (d:K) ≠ 0 := by simpa using hd'
  have ha : ((a*d:𝓞 K):K) = z*(d:K)^2 := by
    rw [←had,RingOfIntegers.coe_eq_algebraMap,map_mul]
    change (a:K)*(d:K)=(a:K)/(d:K)*(d:K)^2
    field_simp
  have hne : a*d ≠ 0 := fun e => (mul_ne_zero hz (pow_ne_zero _ hdk)) (by rw [←ha,e];simp)
  obtain ⟨t,x,hs,hx⟩ := integral_support hclass hd he (a*d) hne (by rw [ha]; exact hv.mul_square _)
  refine ⟨t,(x:K)/(d:K),hs,?_⟩
  rw [div_pow,←mul_div_assoc,eq_div_iff (pow_ne_zero _ hdk),←ha,hx]
  simp only [RingOfIntegers.coe_eq_algebraMap,map_mul,map_pow]

end Fermat517.UnitCert

end

section
namespace Fermat517.UnitCert
open NumberField IsDedekindDomain HeightOneSpectrum Fermat517.C17

variable {K : Type*} [Field K] [NumberField K] {b : 𝓞 K}

theorem norm_parity (hd : Module.finrank ℚ K = 17) (he : b^17=2)
    (u : (𝓞 K)ˣ) (i j : ℕ)
    (hn : IsSquare (Algebra.norm ℤ ((u:𝓞 K) * piA b^i * piB b^j))) :
    Even i := by
  obtain ⟨ha,hb⟩ := norm_five hd he
  have hu := Int.isUnit_iff_natAbs_eq.mp (u.isUnit.map (Algebra.norm ℤ))
  have hs : IsSquare ((Algebra.norm ℤ ((u:𝓞 K) * piA b^i * piB b^j)).natAbs) := by
    obtain ⟨n,hm⟩ := hn
    exact ⟨n.natAbs,by rw [hm,Int.natAbs_mul]⟩
  simp only [map_mul,map_pow,Int.natAbs_mul,Int.natAbs_pow,ha,hb,hu,one_mul] at hs
  rw [←pow_mul,←pow_add] at hs
  have hf := Nat.isSquare_iff_even_factorization.mp hs 5 (by decide)
  rw [(show Nat.Prime 5 by decide).factorization_pow,Finsupp.single_eq_same] at hf
  rw [even_iff_two_dvd] at hf ⊢
  omega

theorem powers_parity {R : Type*} [CommRing R] (b : R) (j : ℕ) :
    ∃ c y : R, SupportedClass b c ∧ piB b^j = c*y^2 := by
  have h : ∃ m, j=m*2 ∨ j=m*2+1 := ⟨j/2,by omega⟩
  obtain ⟨d,rfl|rfl⟩ := h
  · exact ⟨1,piB b^d,Or.inl rfl,by rw [pow_mul,one_mul]⟩
  · exact ⟨piB b,piB b^d,Or.inr rfl,by rw [pow_succ',pow_mul]⟩

theorem integral_norm_square (t : 𝓞 K) (x : K) (hx : x ≠ 0)
    (hn : IsSquare (Algebra.norm ℚ ((t:K)*x^2))) :
    IsSquare (Algebra.norm ℤ t) := by
  rw [map_mul,map_pow] at hn
  apply Rat.isSquare_intCast_iff.mp
  rw [Algebra.coe_norm_int]
  have hh := hn.div (IsSquare.sq (Algebra.norm ℚ x))
  rwa [mul_div_cancel_right₀ _ (pow_ne_zero _ (Algebra.norm_ne_zero_iff.mpr hx))] at hh

theorem square_classes_aux (hclass : NumberField.classNumber K = 1) (hd : Module.finrank ℚ K = 17) (he : b^17=2)
    (z : K) (hz : z ≠ 0)
    (hv : ∀ v : HeightOneSpectrum (𝓞 K), (5:𝓞 K) ∉ v.asIdeal → IsSquare (v.valuation K z))
    (hn : IsSquare (Algebra.norm ℚ z)) :
    ∃ (u : (𝓞 K)ˣ) (x : K) (c : 𝓞 K),
      SupportedClass b c ∧ z=(u.val:K)*(c:K)*x^2 := by
  obtain ⟨t,x,⟨u,i,j,ht⟩,hx⟩ := field_support hclass hd he z hz hv
  have hnx : x ≠ 0 := by intro h;apply hz;rw [hx,h];ring
  rw [hx] at hn
  have hn' := integral_norm_square t x hnx hn
  rw [ht] at hn'
  obtain ⟨l,hl⟩ := norm_parity hd he u i j hn'
  obtain ⟨c,y,hc,hy⟩ := powers_parity b j
  have hw : t = (u:𝓞 K) * c * (y*piA b^l)^2 := by
    rw [ht,hl]
    linear_combination ((u:𝓞 K) * (piA b^l)^2) * hy
  refine ⟨u,((y*piA b^l:𝓞 K):K)*x,c,hc,?_⟩
  rw [hx,hw]
  simp only [RingOfIntegers.coe_eq_algebraMap,map_mul,map_pow]
  ring

end Fermat517.UnitCert

end
end

section
namespace Fermat517.UnitCert
open NumberField Fermat517.C17
variable {K : Type*} [Field K] [NumberField K] {b : 𝓞 K}

def eta {D : Type*} [CommRing D] (b : D) : D :=
  2*b^16 + 2*b^15 + 4*b^14 + 4*b^13 + 3*b^12 - 2*b^8 - 6*b^7 - 5*b^6 - 4*b^5 - 3*b^4 - 4*b^3 - 3*b^2 + 2*b + 5

omit [NumberField K] in
theorem eta_unit (hb : Prime b) (he : b^17=2) :
    IsUnit (eta b) ∧ Gap b 9 (eta b) := by
  unfold eta
  constructor
  · refine isUnit_iff_exists_inv.mpr ⟨-4*b^16 - 4*b^15 + 10*b^14 + 2*b^13 - 9*b^12 + 6*b^11 + 9*b^10 - 8*b^9 - b^8 + 14*b^7 - 2*b^6 - 10*b^5 + 12*b^4 + 8*b^3 - 13*b^2 + 4*b + 17,?_⟩
    linear_combination (-8*b^15 - 16*b^14 - 4*b^13 - 8*b^12 - 2*b^11 + 30*b^10 + 32*b^9 - 4*b^8 + 23*b^7 + 80*b^6 + 39*b^5 - 24*b^4 + 33*b^3 + 54*b^2 - 27*b - 42) * he
  · refine ⟨b^6 + b^3 + b^2 + b + 1,1+b*(-2*b^16 + b^14 + b^13 + b^12 + 2*b^11 + 2*b^10 + b^9 - b^6 - 2*b^5 - 4*b^4 - 4*b^3 - 3*b^2 - 3*b - 4),?_,tail_not_dvd hb _⟩
    linear_combination (2*b^19 - b^17 - b^16 - b^15 - 2*b^14 - 2*b^13 - b^12 + b^9 + 2*b^8 + 4*b^7 + 4*b^6 + 3*b^5 + 3*b^4 + 4*b^3 + 3*b^2 - 2) * he

private theorem residue_one (hd : Module.finrank ℚ K = 17) (he : b^17=2)
    {x : 𝓞 K} (hx : ¬ b ∣ x) :
    Ideal.Quotient.mk (Ideal.span {b}) x = 1 := by
  classical
  have hb := prime_root hd he
  have hn : Algebra.norm ℤ b = 2 := by
    apply (Odd.strictMono_pow (R := ℤ) (by decide : Odd (17:ℕ))).injective
    change (Algebra.norm ℤ b)^17 = (2:ℤ)^17
    rw [←map_pow,he]
    simpa only [Nat.cast_ofNat,RingOfIntegers.rank,hd] using
      (Algebra.norm_natCast ℤ (S := 𝓞 K) 2)
  let I := Ideal.span {b}
  have hnI : I ≠ ⊥ := by simpa [I] using hb.ne_zero
  let _ : I.IsPrime := (Ideal.span_singleton_prime hb.ne_zero).mpr hb
  let _ : Finite (𝓞 K ⧸ I) := Ring.HasFiniteQuotients.finiteQuotient hnI
  let _ : Fintype (𝓞 K ⧸ I) := Fintype.ofFinite _
  have hc : Fintype.card (𝓞 K ⧸ I) = 2 := by
    have hi : I.absNorm = 2 := by rw [show I=Ideal.span {b} from rfl,Ideal.absNorm_span_singleton,hn];rfl
    rw [Ideal.absNorm_apply,Submodule.cardQuot_apply,Nat.card_eq_fintype_card] at hi
    exact hi
  have hx' : Ideal.Quotient.mk I x ≠ 0 := fun h =>
    hx (Ideal.mem_span_singleton.mp (Ideal.Quotient.eq_zero_iff_mem.mp h))
  let f := Fintype.equivFinOfCardEq hc
  have hh : ∀ a v z : Fin 2, a ≠ v → z ≠ a → z = v := by decide
  exact f.injective (hh (f 0) (f 1) (f (Ideal.Quotient.mk I x))
    (f.injective.ne zero_ne_one) (f.injective.ne hx'))

private theorem gap_pair (hd : Module.finrank ℚ K = 17) (he : b^17=2)
    (u v : (𝓞 K)ˣ) (hu : Gap b 9 (u : 𝓞 K)) (hv : Gap b 9 (v : 𝓞 K)) :
    ∃ y : (𝓞 K)ˣ, u*v=y^2 := by
  have hb := prime_root hd he
  obtain ⟨x,a,hx,ha⟩ := hu
  obtain ⟨y,c,hy,hc⟩ := hv
  let π := Ideal.Quotient.mk (Ideal.span {b})
  have hz : π b = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (by simp))
  have h2 : (2: 𝓞 K ⧸ (Ideal.span {b} : Ideal (𝓞 K))) = 0 := by
    rw [←map_ofNat π 2,←he,map_pow,hz,zero_pow (by decide : 17 ≠ 0)]
  have hx' : π (x^2) = 1 := by
    have h : π (u : 𝓞 K) = 1 := residue_one hd he (unit_not_dvd hb u)
    rw [hx,map_add,map_mul,map_pow π b,hz,zero_pow (by decide : 2*9+1 ≠ 0),zero_mul,add_zero] at h
    exact h
  have hy' : π (y^2) = 1 := by
    have h : π (v : 𝓞 K) = 1 := residue_one hd he (unit_not_dvd hb v)
    rw [hy,map_add,map_mul,map_pow π b,hz,zero_pow (by decide : 2*9+1 ≠ 0),zero_mul,add_zero] at h
    exact h
  have ha' : π a = 1 := residue_one hd he ha
  have hc' : π c = 1 := residue_one hd he hc
  have hdv : b ∣ x^2*c+y^2*a+b^19*a*c := by
    apply Ideal.mem_span_singleton.mp
    apply Ideal.Quotient.eq_zero_iff_mem.mp
    change π _ = 0
    rw [map_add,map_add,map_mul,map_mul,map_mul,map_mul,hx',hy',ha',hc',map_pow,hz,
      zero_pow (by decide : 19 ≠ 0),zero_mul,zero_mul,add_zero,mul_one,one_add_one_eq_two,h2]
  have hf : b^20 ∣ (x*y)^2-((u*v:(𝓞 K)ˣ) : 𝓞 K) := by
    rw [Units.val_mul,hx,hy,show (x*y)^2 - (x^2+b^(2*9+1)*a)*(y^2+b^(2*9+1)*c) =
      -(b^19*(x^2*c+y^2*a+b^19*a*c)) by ring]
    rw [pow_succ,dvd_neg]
    exact mul_dvd_mul_left _ hdv
  rcases unit_square_or_gap hd he (u*v) with h|⟨r,hr,hg⟩
  · exact h
  exact ((hg.shift ((pow_dvd_pow b (show 2*r+2 ≤ 20 by omega)).trans hf)).no_square hb he
    (by omega) (x*y) rfl).elim

theorem split_unit (hd : Module.finrank ℚ K = 17) (he : b^17=2) (u : (𝓞 K)ˣ) :
    (∃ v : (𝓞 K)ˣ, u = v^2) ∨
    (∃ v : (𝓞 K)ˣ, (u:𝓞 K)=eta b*(v:𝓞 K)^2) ∨
    ∃ r, r ≤ 8 ∧ Gap b r (u:𝓞 K) := by
  rcases unit_square_or_gap hd he u with h|⟨r,hr,hg⟩
  · exact Or.inl h
  by_cases ha : r ≤ 8
  · exact Or.inr (Or.inr ⟨r,ha,hg⟩)
  have hr9 : r=9 := by omega
  subst r
  obtain ⟨hv,hv'⟩ := eta_unit (prime_root hd he) he
  obtain ⟨w,hw⟩ := gap_pair hd he u hv.unit hg (by rwa [IsUnit.unit_spec])
  have hex : u=hv.unit*(w/hv.unit)^2 := by
    rw [div_pow,←hw,div_eq_mul_inv,←mul_assoc,
      show hv.unit * (u*hv.unit)=u*hv.unit^2 by rw [sq];ac_rfl,
      mul_inv_cancel_right]
  right
  left
  refine ⟨w/hv.unit,?_⟩
  simpa only [Units.val_mul,Units.val_pow_eq_pow_val,IsUnit.unit_spec] using
    congrArg (fun t : (𝓞 K)ˣ => (t:𝓞 K)) hex

end Fermat517.UnitCert
end

section
namespace Fermat517.C17

open Fermat517.UnitCert
variable {R : Type*} [CommRing R] {b : R}

set_option maxHeartbeats 3000000 in
theorem gap_B (hb : Prime b) (he : b^17=2) : Gap b 13 (piB b) := by
  refine ⟨b^13 + b^12 + b^10 + b^8 + b^7 + b^6 + b^5 + b^4 + b^3 + b^2 + b + 1,1+b*(-3*b^16 - 3*b^15 - 3*b^14 - 2*b^13 - 3*b^12 - 3*b^11 - 2*b^10 - 3*b^9 - 3*b^8 - 4*b^7 - 3*b^6 - 3*b^5 - 3*b^4 - 5*b^3 - 6*b^2 - 4*b - 3),?_,tail_not_dvd hb _⟩
  unfold piB
  linear_combination (3*b^27 + 3*b^26 + 3*b^25 + 2*b^24 + 3*b^23 + 3*b^22 + 2*b^21 + 3*b^20 + 3*b^19 + 4*b^18 + 3*b^17 + 3*b^16 + 3*b^15 + 5*b^14 + 6*b^13 + 4*b^12 + 3*b^11 + 5*b^10 + 5*b^9 + 4*b^8 + 3*b^7 + 4*b^6 + 4*b^5 + 2*b^4 + b^3 + 2*b^2 + 2*b) * he

set_option maxHeartbeats 4000000 in
theorem word_eta (he : b^17=2) : Word b (eta b) := by
  refine ⟨b^2+b^6+b^10,b^13 + b^11 + b^6 + b^3 + b^2 + b + 1,Or.inl rfl,-5*b^16 - 8*b^15 - 8*b^14 - 10*b^13 - 10*b^12 - 9*b^11 - 9*b^10 - 7*b^9 - 13*b^8 - 7*b^7 - 10*b^6 - 7*b^5 - 12*b^4 - 8*b^3 - 12*b^2 - 10*b - 11,?_⟩
  unfold eta
  linear_combination (5*b^27 + 8*b^26 + 8*b^25 + 10*b^24 + 10*b^23 + 9*b^22 + 9*b^21 + 7*b^20 + 11*b^19 + 7*b^18 + 6*b^17 + 7*b^16 + 8*b^15 + 8*b^14 + 8*b^13 + 6*b^12 + 7*b^11 + 6*b^10 + 7*b^9 + 8*b^8 + 8*b^7 + 8*b^6 + 7*b^5 + 6*b^4 + 6*b^3 + 4*b^2 - 2) * he

set_option maxHeartbeats 4000000 in
theorem word_etaB (he : b^17=2) : Word b (eta b*piB b) := by
  refine ⟨b^2+b^6,b^8 + b^7 + b^6 + b^2 + 1,Or.inr rfl,-9*b^16 - 6*b^15 + 3*b^14 + 4*b^13 - 10*b^12 - 13*b^11 - b^10 + 4*b^9 - 9*b^8 - 14*b^7 + 9*b^5 - b^4 - 16*b^3 - 2*b^2 + 15*b + 7,?_⟩
  unfold eta piB
  linear_combination (9*b^27 + 6*b^26 - 3*b^25 - 4*b^24 + 10*b^23 + 13*b^22 + b^21 - 4*b^20 + 9*b^19 + 14*b^18 - 9*b^16 + 3*b^15 + 22*b^14 + 8*b^13 - 9*b^12 - 2*b^11 + 18*b^10 + 7*b^9 - 6*b^8 - 5*b^7 + 10*b^6 + 4*b^5 - 6*b^4 - 5*b^3 + 8*b^2 + 4*b - 2) * he


theorem piB_not_dvd (hp : Prime b) (he : b^17=2) : ¬ b ∣ piB b := by
  have h5 : ¬ b ∣ (5:R) := by
    intro hd
    have htwo : b ∣ (2:R) := he ▸ dvd_pow_self _ (by decide : 17 ≠ 0)
    apply hp.not_isUnit
    apply isUnit_of_dvd_one
    rw [show (1:R)=5-2*2 by ring]
    exact dvd_sub hd (dvd_mul_of_dvd_left htwo _)
  rw [← five_split he] at h5
  exact fun h => h5 (dvd_mul_of_dvd_right h _)

end Fermat517.C17
end

section
/- Adapted from Conjectures.Goldbach.Anon16Fermat5p11.Part089.
   At degree seventeen we keep one more block of the local expansion when r = 9. -/


namespace Fermat517.C17

open NumberField Fermat517.UnitCert
variable {K : Type*} [Field K] [NumberField K] {b : 𝓞 K}

theorem global_bad (hd : Module.finrank ℚ K = 17) (hb : b^17=2) {z : K}
    (hn : ¬ IsSquare z)
    (hc : ∃ (u : (𝓞 K)ˣ) (x : K) (c : 𝓞 K),
      SupportedClass b c ∧ z=(u.val:K)*(c:K)*x^2) :
    ∃ (c : 𝓞 K) (r : ℕ), Gap b r c ∧ ¬ b ∣ c ∧ (r ≤ 8 ∨ r=9 ∨ r=13) ∧
      (r=9 → Word b c) ∧ ∃ x : K, z=(c:K)*x^2 := by
  have hp := prime_root hd hb
  obtain ⟨u,x,c,hc,hz⟩ := hc
  have hB := piB_not_dvd hp hb
  have hG := gap_B hp hb
  rcases split_unit hd hb u with ⟨v,rfl⟩ | ⟨v,hv⟩ | ⟨r,hr,hg⟩
  · have hw : z = (c:K)*((v.val:K)*x)^2 := by
      rw [hz,Units.val_pow_eq_pow_val]; simp only [RingOfIntegers.coe_eq_algebraMap,map_pow];ring
    rcases hc with rfl|rfl
    · exfalso
      apply hn
      exact ⟨(v.val:K)*x,by rw [hw];simp only [RingOfIntegers.coe_eq_algebraMap,map_one,one_mul,sq]⟩
    exact ⟨piB b,13,hG,hB,by decide,by omega,_,hw⟩
  · obtain ⟨he,he'⟩ := eta_unit hp hb
    have he0 : ¬ b ∣ eta b := fun h => hp.not_isUnit (isUnit_of_dvd_unit h he)
    have hw : z = ((eta b*c : 𝓞 K):K)*((v.val:K)*x)^2 := by
      rw [hz,hv]
      simp only [RingOfIntegers.coe_eq_algebraMap,map_pow,map_mul]
      ring
    rcases hc with rfl|rfl
    · rw [mul_one] at hw
      exact ⟨eta b,9,he',he0,by decide,fun _ => word_eta hb,_,hw⟩
    have hn' : ¬ b ∣ eta b*piB b := fun h => (hp.dvd_or_dvd h).elim he0 hB
    exact ⟨eta b*piB b,9,he'.mul_of_lt hG hp hB (by decide),hn',by decide,
      fun _ => word_etaB hb,_,hw⟩
  · have hu := unit_not_dvd hp u
    rcases hc with rfl|rfl
    · exact ⟨u.val,r,hg,hu,Or.inl hr,by omega,x,
        by rw [hz];simp only [RingOfIntegers.coe_eq_algebraMap,map_one,mul_one]⟩
    have hn' : ¬ b ∣ u.val*piB b := fun h => (hp.dvd_or_dvd h).elim hu hB
    exact ⟨u.val*piB b,r,hg.mul_of_lt hG hp hB (by omega),hn',Or.inl hr,by omega,x,
      by rw [hz];simp only [RingOfIntegers.coe_eq_algebraMap,map_mul]⟩

end Fermat517.C17
end
