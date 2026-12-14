import Conjectures.Goldbach.Anon16Fermat5p11.Part084

section
namespace Fermat511.UnitCert
open NumberField Fermat511.NormCert Fermat511.C11

theorem not_small {F : Type*} [Field F] [Fintype F] (x : F) (hx : x^11=2)
    (hne : x ≠ 3) (hf : (5:F)=0) : 11 ∣ Fintype.card F - 1 := by
  have h3 : (3:F) ≠ 0 := by
    intro h
    have : (1:F) = 0 := by linear_combination 2*h-hf
    exact one_ne_zero this
  have ht : (3:F)^11=2 := by linear_combination 35429*hf
  have ho : orderOf (x/3)=11 := by
    letI : Fact (Nat.Prime 11) := ⟨by decide⟩
    apply orderOf_eq_prime
    · rw [div_pow,hx,←ht]
      exact div_self (pow_ne_zero _ h3)
    · exact fun he => hne ((div_eq_one_iff_eq h3).mp he)
  have hx' : x ≠ 0 := by
    intro h
    rw [h,zero_pow (by decide : 11 ≠ 0)] at hx
    exact pow_ne_zero 11 h3 (ht.trans hx.symm)
  rw [←ho,orderOf_dvd_iff_pow_eq_one]
  exact FiniteField.pow_card_sub_one_eq_one _ (div_ne_zero hx' h3)

theorem five_power_small (d : ℕ) (hp : 0 < d) (hd : d ≤ 5)
    (h : 11 ∣ 5^d-1) : d = 5 := by
  have : ∀ i : Fin 6, 0 < i.val → 11 ∣ 5^i.val-1 → i.val=5 := by decide
  exact this ⟨d,by omega⟩ hp h

variable {K : Type*} [Field K] [NumberField K] {b : 𝓞 K}

theorem quintic_prime (he : b^11=2) (z : 𝓞 K)
    (hn : (Algebra.norm ℤ z).natAbs=3125)
    (hw : ∃ u v w : 𝓞 K, 1=u*z+v*(b-3)+w*5) : Prime z := by
  classical
  let I := Ideal.span {z}
  have hi : I.absNorm=5^5 := (Ideal.absNorm_span_singleton z).trans hn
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
  letI : Field (𝓞 K ⧸ P) := Ideal.Quotient.field P
  letI : Finite (𝓞 K ⧸ P) := Ring.HasFiniteQuotients.finiteQuotient hnP
  letI : Fintype (𝓞 K ⧸ P) := Fintype.ofFinite _
  have h5 : (5 : 𝓞 K ⧸ P)=0 := by
    rw [←map_ofNat (Ideal.Quotient.mk P) 5]
    exact Ideal.Quotient.eq_zero_iff_mem.mpr hp5
  letI : CharP (𝓞 K ⧸ P) 5 :=
    (CharP.charP_iff_prime_eq_zero (by decide : Nat.Prime 5)).mpr (by simpa using h5)
  have hx : (Ideal.Quotient.mk P b)^11 = 2 := by rw [← map_pow,he,map_ofNat]
  have hne : Ideal.Quotient.mk P b ≠ 3 := by
    intro h
    have hh : b-3 ∈ P := Ideal.Quotient.eq_zero_iff_mem.mp
      (by rw [map_sub,h,map_ofNat,sub_self])
    obtain ⟨u,v,w,hw⟩ := hw
    apply hP.ne_top
    rw [Ideal.eq_top_iff_one,hw]
    exact P.add_mem (P.add_mem (P.mul_mem_left u hzP) (P.mul_mem_left v hh)) (P.mul_mem_left w hp5)
  have h11 := not_small (Ideal.Quotient.mk P b) hx hne h5
  have hq : P.absNorm = Fintype.card (𝓞 K ⧸ P) := by
    rw [Ideal.absNorm_apply, Submodule.cardQuot_apply, Nat.card_eq_fintype_card]
  obtain ⟨d,_,hd⟩ := FiniteField.card (𝓞 K ⧸ P) 5
  have hdvd := map_dvd Ideal.absNorm hPi
  rw [hq,hd,hi] at hdvd
  rw [hd] at h11
  have hd5 := five_power_small d d.pos ((Nat.pow_dvd_pow_iff_le_right (by decide : 1<5)).mp hdvd) h11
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

end Fermat511.UnitCert

end

section
namespace Fermat511.UnitCert
open NumberField Fermat511.NormCert Fermat511.C11

def piA {R : Type*} [CommRing R] (b : R) := 1+b^2

def piC {R : Type*} [CommRing R] (b : R) :=
  -7*b^10+6*b^9-5*b^8+4*b^7-3*b^6+4*b^4-6*b^3+8*b^2-10*b+13

theorem five_split {R : Type*} [CommRing R] {b : R} (he : b^11=2) :
    piA b * piFive b * piC b = 5 := by
  unfold piA piFive piC
  linear_combination (7*b^9-20*b^8+10*b^7-22*b^6-3*b^5+20*b^4-26*b^3+16*b^2-21*b-4)*he

variable {K : Type*} [Field K] [NumberField K] {b : 𝓞 K}

set_option maxHeartbeats 2000000 in
theorem norm_five (hd : Module.finrank ℚ K = 11) (he : b^11=2) :
    (Algebra.norm ℤ (piA b)).natAbs=5 ∧
    (Algebra.norm ℤ (piFive b)).natAbs=3125 ∧
    (Algebra.norm ℤ (piC b)).natAbs=3125 := by
  have hx : (b:K)^11=2 := by
    rw [RingOfIntegers.coe_eq_algebraMap,←map_pow,he,map_ofNat]
  obtain ⟨pb,hpd,hpg⟩ := has_power_basis hd hx
  have hn := witness_norm pb hpd b hpg he
  refine ⟨?_,?_,?_⟩
  · have h := (hn (5,[1,0,1,0,0,0,0,0,0,0,0]) (by decide +kernel)).2
    rw [show piA b = valAt b [1,0,1,0,0,0,0,0,0,0,0] by norm_num [piA,valAt];ring]
    exact h
  · have h := (hn (3125,[1,4,-1,-2,1,0,2,2,-1,0,0]) (by decide +kernel)).2
    rw [show piFive b = valAt b [1,4,-1,-2,1,0,2,2,-1,0,0] by norm_num [piFive,valAt];ring]
    exact h
  · have h := (hn (3125,[13,-10,8,-6,4,0,-3,4,-5,6,-7]) (by decide +kernel)).2
    rw [show piC b = valAt b [13,-10,8,-6,4,0,-3,4,-5,6,-7] by norm_num [piC,valAt];ring]
    exact h

theorem prime_five (hd : Module.finrank ℚ K = 11) (he : b^11=2) :
    Prime (piA b) ∧ Prime (piFive b) ∧ Prime (piC b) := by
  obtain ⟨ha,hb,hc⟩ := norm_five hd he
  refine ⟨?_,quintic_prime he _ hb ?_,quintic_prime he _ hc ?_⟩
  · apply Ideal.prime_of_irreducible_absNorm_span
    rw [Ideal.absNorm_span_singleton,ha]
    exact (by decide : Nat.Prime 5).prime.irreducible
  · refine ⟨-2,-2*b^7-2*b^6-2*b^5-6*b^4-16*b^3-52*b^2-158*b-466,-279,?_⟩
    unfold piFive
    ring
  · refine ⟨2,14*b^9+30*b^8+100*b^7+292*b^6+882*b^5+2646*b^4+7930*b^3+23802*b^2+71390*b+214190,128509,?_⟩
    unfold piC
    ring

end Fermat511.UnitCert

end
