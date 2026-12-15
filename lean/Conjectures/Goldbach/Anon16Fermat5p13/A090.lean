import Conjectures.Goldbach.Anon16Fermat5p13.A084
import Conjectures.Goldbach.Anon16Fermat5p13.A054

/- Adapted from Conjectures.Goldbach.Anon16Fermat5p11.Part090.
   The degree-13 generators and identities are verified below formally. -/

section
namespace Fermat513.UnitCert
open NumberField Fermat513.NormCert Fermat513.C13

theorem not_small {F : Type*} [Field F] [Fintype F] (x : F) (hx : x^13=2)
    (hne : x ≠ 2) (hf : (5:F)=0) : 13 ∣ Fintype.card F - 1 := by
  have h3 : (2:F) ≠ 0 := by
    intro h
    have : (1:F) = 0 := by linear_combination 3*h-hf
    exact one_ne_zero this
  have ht : (2:F)^13=2 := by linear_combination 1638*hf
  have ho : orderOf (x/2)=13 := by
    let _ : Fact (Nat.Prime 13) := ⟨by decide⟩
    apply orderOf_eq_prime
    · rw [div_pow,hx,ht,div_self h3]
    · exact fun he => hne ((div_eq_one_iff_eq h3).mp he)
  have hx' : x ≠ 0 := by
    intro h
    rw [h,zero_pow (by decide : 13 ≠ 0)] at hx
    exact pow_ne_zero 13 h3 (ht.trans hx.symm)
  rw [←ho,orderOf_dvd_iff_pow_eq_one]
  exact FiniteField.pow_card_sub_one_eq_one _ (div_ne_zero hx' h3)

theorem five_power_small (d : ℕ) (hp : 0 < d) (hd : d ≤ 4)
    (h : 13 ∣ 5^d-1) : d = 4 := by
  have : ∀ i : Fin 6, 0 < i.val → 13 ∣ 5^i.val-1 → i.val=4 := by decide
  exact this ⟨d,by omega⟩ hp h

variable {K : Type*} [Field K] [NumberField K] {b : 𝓞 K}

theorem quartic_prime (he : b^13=2) (z : 𝓞 K)
    (hn : (Algebra.norm ℤ z).natAbs=625)
    (hw : ∃ u v w : 𝓞 K, 1=u*z+v*(b-2)+w*5) : Prime z := by
  classical
  let I := Ideal.span {z}
  have hi : I.absNorm=5^4 := (Ideal.absNorm_span_singleton z).trans hn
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
  have hx : (Ideal.Quotient.mk P b)^13 = 2 := by rw [← map_pow,he,map_ofNat]
  have hne : Ideal.Quotient.mk P b ≠ 2 := by
    intro h
    have hh : b-2 ∈ P := Ideal.Quotient.eq_zero_iff_mem.mp
      (by rw [map_sub,h,map_ofNat,sub_self])
    obtain ⟨u,v,w,hw⟩ := hw
    apply hP.ne_top
    rw [Ideal.eq_top_iff_one,hw]
    exact P.add_mem (P.add_mem (P.mul_mem_left u hzP) (P.mul_mem_left v hh)) (P.mul_mem_left w hp5)
  have h13 := not_small (Ideal.Quotient.mk P b) hx hne h5
  have hq : P.absNorm = Fintype.card (𝓞 K ⧸ P) := by
    rw [Ideal.absNorm_apply, Submodule.cardQuot_apply, Nat.card_eq_fintype_card]
  obtain ⟨d,_,hd⟩ := FiniteField.card (𝓞 K ⧸ P) 5
  have hdvd := map_dvd Ideal.absNorm hPi
  rw [hq,hd,hi] at hdvd
  rw [hd] at h13
  have hd5 := five_power_small d d.pos ((Nat.pow_dvd_pow_iff_le_right (by decide : 1<5)).mp hdvd) h13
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

end Fermat513.UnitCert

end

section
namespace Fermat513.UnitCert
open NumberField Fermat513.NormCert Fermat513.C13

def piA {R : Type*} [CommRing R] (b : R) :=
  b^2 + 1

def piB {R : Type*} [CommRing R] (b : R) :=
  -3*b^12 + 4*b^11 + 3*b^10 - 6*b^9 - b^8 + 6*b^7 - b^6 - 4*b^5 + 2*b^4 - b^2 + 4*b - 3

def piC {R : Type*} [CommRing R] (b : R) :=
  2*b^12 + b^11 - b^10 + 3*b^9 - 2*b^8 + b^6 - 4*b^5 + 2*b^4 - 2*b^3 - b^2 + 4*b - 3

def piD {R : Type*} [CommRing R] (b : R) :=
  2*b^12 + b^11 + b^10 - b^9 + 2*b^6 + 2*b^5 + 2*b^4 - b^2 + 1

set_option maxHeartbeats 4000000 in
theorem five_split {R : Type*} [CommRing R] {b : R} (he : b^13=2) :
    piA b * piB b * piC b * piD b = 5 := by
  unfold piA piB piC piD
  linear_combination (-12*b^25 + 4*b^24 + 13*b^23 - 16*b^22 + 25*b^21 - 12*b^20 - 9*b^19 + 15*b^18 - 11*b^17 + 7*b^16 - b^15 - 10*b^14 + 12*b^13 + 14*b^12 - 2*b^11 - 17*b^10 + 20*b^9 - 40*b^8 + 25*b^7 + 13*b^6 - 18*b^5 + 5*b^4 + b^3 - 11*b^2 + 12*b - 2)*he

variable {K : Type*} [Field K] [NumberField K] {b : 𝓞 K}

set_option maxHeartbeats 4000000 in
theorem norm_five (hd : Module.finrank ℚ K = 13) (he : b^13=2) :
    (Algebra.norm ℤ (piA b)).natAbs=5 ∧
    (Algebra.norm ℤ (piB b)).natAbs=625 ∧
    (Algebra.norm ℤ (piC b)).natAbs=625 ∧
    (Algebra.norm ℤ (piD b)).natAbs=625 := by
  have hx : (b:K)^13=2 := by
    rw [RingOfIntegers.coe_eq_algebraMap,←map_pow,he,map_ofNat]
  obtain ⟨pb,hpd,hpg⟩ := has_power_basis hd hx
  have hn := witness_norm pb hpd b hpg he
  refine ⟨?_,?_,?_,?_⟩
  · have h := (hn (5,[1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]) (by decide +kernel)).2
    rw [show piA b = valAt b [1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] by norm_num [piA,valAt];ring]
    exact h
  · have h := (hn (625,[-3, 4, -1, 0, 2, -4, -1, 6, -1, -6, 3, 4, -3]) (by decide +kernel)).2
    rw [show piB b = valAt b [-3, 4, -1, 0, 2, -4, -1, 6, -1, -6, 3, 4, -3] by norm_num [piB,valAt];ring]
    exact h
  · have h := (hn (625,[-3, 4, -1, -2, 2, -4, 1, 0, -2, 3, -1, 1, 2]) (by decide +kernel)).2
    rw [show piC b = valAt b [-3, 4, -1, -2, 2, -4, 1, 0, -2, 3, -1, 1, 2] by norm_num [piC,valAt];ring]
    exact h
  · have h := (hn (625,[1, 0, -1, 0, 2, 2, 2, 0, 0, -1, 1, 1, 2]) (by decide +kernel)).2
    rw [show piD b = valAt b [1, 0, -1, 0, 2, 2, 2, 0, 0, -1, 1, 1, 2] by norm_num [piD,valAt];ring]
    exact h

theorem prime_five (hd : Module.finrank ℚ K = 13) (he : b^13=2) :
    Prime (piA b) ∧ Prime (piB b) ∧ Prime (piC b) ∧ Prime (piD b) := by
  obtain ⟨ha,hb,hc,hd'⟩ := norm_five hd he
  refine ⟨?_,quartic_prime he _ hb ?_,quartic_prime he _ hc ?_,quartic_prime he _ hd' ?_⟩
  · apply Ideal.prime_of_irreducible_absNorm_span
    rw [Ideal.absNorm_span_singleton,ha]
    exact (by decide : Nat.Prime 5).prime.irreducible
  · refine ⟨3,9*b^11 + 6*b^10 + 3*b^9 + 24*b^8 + 51*b^7 + 84*b^6 + 171*b^5 + 354*b^4 + 702*b^3 + 1404*b^2 + 2811*b + 5610,2246,?_⟩
    unfold piB
    ring
  · refine ⟨2,-4*b^11 - 10*b^10 - 18*b^9 - 42*b^8 - 80*b^7 - 160*b^6 - 322*b^5 - 636*b^4 - 1276*b^3 - 2548*b^2 - 5094*b - 10196,-4077,?_⟩
    unfold piC
    ring
  · refine ⟨2,-4*b^11 - 10*b^10 - 22*b^9 - 42*b^8 - 84*b^7 - 168*b^6 - 340*b^5 - 684*b^4 - 1372*b^3 - 2744*b^2 - 5486*b - 10972,-4389,?_⟩
    unfold piD
    ring

def SupportedClass {R : Type*} [CommRing R] (b c : R) : Prop :=
  c=1 ∨ c=piB b ∨ c=piC b ∨ c=piD b ∨ c=piB b*piC b ∨ c=piB b*piD b ∨
    c=piC b*piD b ∨ c=piB b*piC b*piD b

end Fermat513.UnitCert

end
