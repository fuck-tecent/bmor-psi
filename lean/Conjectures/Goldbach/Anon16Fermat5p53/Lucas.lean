import Conjectures.Goldbach.Anon16Fermat5p53.Twist
import Conjectures.Goldbach.Anon16Fermat5p53.RealField

/- Adapted from quietsmile, Anon16Fermat5p43 (77218fb19). -/
/- Adapted from Anon16Fermat5p17.BTwist and BConclusion. -/

section
namespace F553Real

def H {S : Type*} [CommSemiring S] (b d : S) : S :=
  53*b^26+6201*b^25*d+217035*b^24*d^2+3596580*b^23*d^3+34467225*b^22*d^4+213696795*b^21*d^5+920540040*b^20*d^6+2893125840*b^19*d^7+6871173870*b^18*d^8+12657425550*b^17*d^9+18443677230*b^16*d^10+21578373360*b^15*d^11+20499454692*b^14*d^12+15944020316*b^13*d^13+10210456360*b^12*d^14+5401660784*b^11*d^15+2363226593*b^10*d^16+853939021*b^9*d^17+253873763*b^8*d^18+61669740*b^7*d^19+12108327*b^6*d^20+1890669*b^5*d^21+229172*b^4*d^22+20776*b^3*d^23+1325*b^2*d^24+53*b*d^25+d^26

set_option maxHeartbeats 10000000 in
theorem H_diff {S : Type*} [CommRing S] (x y : S) :
    (x-y) * H (x*y) ((x-y)^2) = x^53-y^53 := by unfold H; ring

end F553Real

namespace F553Twist
open Fermat553 F553Real

variable {u b v w : ℤ} {β : Golden}

theorem sqrt5 : (2*phi-1)^2 = 5 := by
  have h : phi^2 = 1 + phi := by
    unfold phi
    rw [QuadraticAlgebra.omega_pow_two_eq_add, one_smul, one_smul]
  linear_combination 4*h

theorem conjugate (t : Golden) : t - star t = (t.im : Golden) * (2*phi-1) := by
  have h := twice t
  rw [QuadraticAlgebra.algebraMap_trace_eq_add_star, algebraMap_int_eq, Int.coe_castRingHom] at h
  linear_combination h

theorem norm_root (hd : DWitness u b v w) (he : alpha u v = β^53) :
    β * star β = (b:Golden) := by
  have h : β.norm = b := by
    apply Odd.pow_injective (by decide : Odd 53)
    dsimp only
    rw [← map_pow, ← he, alpha_norm hd]
  rw [← QuadraticAlgebra.algebraMap_norm_eq_mul_star, h, algebraMap_int_eq, Int.coe_castRingHom]

theorem to_lucas (hd : DWitness u b v w) :
    ∃ q : ℤ, q * H b (5*q^2) = 5^103*u^106 := by
  obtain ⟨t,he⟩ := untwist hd
  have e := H_diff t (star t)
  rw [norm_root hd he, ← star_pow, ← he, conjugate, conjugate,
    show (alpha u v).im = 5^103*u^106 from rfl, mul_pow, sqrt5] at e
  have h0 : 2*phi-1 ≠ 0 := by
    intro h
    have hf := sqrt5
    rw [h] at hf
    norm_num at hf
  refine ⟨t.im,Int.cast_injective (α:=Golden) (mul_right_cancel₀ h0 ?_)⟩
  rw [mul_comm ((t.im : Golden)^2),mul_assoc,mul_comm (2*phi-1),←mul_assoc] at e
  simpa only [H,Int.cast_add,Int.cast_mul,Int.cast_pow,Int.cast_ofNat] using e

set_option maxHeartbeats 1000000 in
theorem Umod {q : ℤ} (hd : DWitness u b v w) : (5:ℤ) ∣ H b (5*q^2) - 3 := by
  obtain ⟨d,hd'⟩ := hd.b5
  have hb : b=5*d+1 := by omega
  have h : (H b (5*q^2) - 3 : ZMod 5) = 0 := by
    rw [hb]
    unfold H
    push_cast
    rw [show (5:ZMod 5)=0 by decide]
    norm_num
    decide
  apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ 5).mp
  simpa only [H,Int.cast_sub,Int.cast_add,Int.cast_mul,Int.cast_pow,Int.cast_ofNat] using h

set_option maxHeartbeats 10000000 in
theorem q53 {q : ℤ} (hd : DWitness u b v w)
    (he : q * H b (5*q^2) = 5^103*u^106) :
    IsCoprime q b ∧ (5:ℤ) ∣ q ∧ (53:ℤ)^2 ∣ q := by
  let h := H b (5*q^2)
  have h5 := Umod (q:=q) hd
  have hh5 : IsCoprime 5 h :=
    F553Arithmetic.prime_five.coprime_iff_not_dvd.mpr (by unfold h; omega)
  have h5b : IsCoprime 5 b :=
    F553Arithmetic.prime_five.coprime_iff_not_dvd.mpr (by have := hd.b5; omega)
  have hqb : IsCoprime q b := (h5b.pow_left.mul_left hd.coprime.pow_left).of_isCoprime_of_dvd_left
    (show q ∣ 5^103*u^106 by rw [←he]; exact dvd_mul_right _ _)
  have hq5 : (5:ℤ) ∣ q := hh5.dvd_of_dvd_mul_right (by
    rw [show q*h=5^103*u^106 from he]
    exact dvd_mul_of_dvd_left (dvd_pow_self _ (by decide : 103 ≠ 0)) _)
  refine ⟨hqb,hq5,?_⟩
  have hq53 : (53:ℤ) ∣ q := by
    by_contra hn
    let t := 5*q^2
    let r := 6201*b^25+217035*b^24*t+3596580*b^23*t^2+34467225*b^22*t^3+213696795*b^21*t^4+920540040*b^20*t^5+2893125840*b^19*t^6+6871173870*b^18*t^7+12657425550*b^17*t^8+18443677230*b^16*t^9+21578373360*b^15*t^10+20499454692*b^14*t^11+15944020316*b^13*t^12+10210456360*b^12*t^13+5401660784*b^11*t^14+2363226593*b^10*t^15+853939021*b^9*t^16+253873763*b^8*t^17+61669740*b^7*t^18+12108327*b^6*t^19+1890669*b^5*t^20+229172*b^4*t^21+20776*b^3*t^22+1325*b^2*t^23+53*b*t^24+t^25
    have heq : h=53*b^26+q*(5*q*r) := by unfold h H r t; ring
    have hqh : IsCoprime q h := by
      rw [heq,mul_comm q]
      exact ((p53.coprime_iff_not_dvd.mpr hn).symm.mul_right hqb.pow_right).add_mul_right_right _
    have hco : IsCoprime (5^3*q) h := hh5.pow_left.mul_left hqh
    have hg : IsUnit (gcd (5^3*q : ℤ).natAbs h.natAbs) := by
      change IsUnit (Nat.gcd _ _)
      rw [(Int.isCoprime_iff_nat_coprime.mp hco).gcd_eq_one]
      exact isUnit_one
    have hp : (5^3*q : ℤ).natAbs*h.natAbs = (5*u).natAbs^106 := by
      rw [←Int.natAbs_mul,←Int.natAbs_pow]
      exact congrArg Int.natAbs (by unfold h; rw [mul_assoc,he]; ring)
    obtain ⟨a,ha⟩ := exists_eq_pow_of_mul_eq_pow (by rwa [gcd_comm]) ((mul_comm _ _).trans hp)
    have hpos : 0 < h := by have := hd.bpos; unfold h H; positivity
    have hae : h = (a:ℤ)^106 := by
      have he' := congrArg (fun x : ℕ => (x:ℤ)) ha
      simpa only [Int.natAbs_of_nonneg hpos.le,Nat.cast_pow] using he'
    change (5:ℤ) ∣ h - 3 at h5
    rw [hae] at h5
    have hh := (ZMod.intCast_zmod_eq_zero_iff_dvd _ 5).mpr h5
    rw [Int.cast_sub,Int.cast_pow,Int.cast_ofNat] at hh
    exact (show ∀ x : ZMod 5, x^106-3 ≠ 0 by decide +kernel) _ hh
  have hu53 : (53:ℤ) ∣ u := by
    apply p53.dvd_of_dvd_pow (n:=106)
    exact (p53.dvd_or_dvd (show (53:ℤ) ∣ 5^103*u^106 by
      rw [←he]; exact dvd_mul_of_dvd_left hq53 _)).resolve_left (by decide)
  obtain ⟨k,hk⟩ := hq53
  let t := 5*q^2
  let r := 117*b^25+4095*b^24*t+67860*b^23*t^2+650325*b^22*t^3+4032015*b^21*t^4+17368680*b^20*t^5+54587280*b^19*t^6+129644790*b^18*t^7+238819350*b^17*t^8+347993910*b^16*t^9+407139120*b^15*t^10+386782164*b^14*t^11+300830572*b^13*t^12+192650120*b^12*t^13+101918128*b^11*t^14+44589181*b^10*t^15+16112057*b^9*t^16+4790071*b^8*t^17+1163580*b^7*t^18+228459*b^6*t^19+35673*b^5*t^20+4324*b^4*t^21+392*b^3*t^22+25*b^2*t^23+b*t^24+5^25*q^49*k
  have hh : h=53*(b^26+t*r) := by unfold h H r t; rw [hk]; ring
  have hb53 : IsCoprime 53 b := hqb.of_isCoprime_of_dvd_left ⟨k,hk⟩
  have hco : IsCoprime 53 (b^26+t*r) := by
    rw [show t*r=(5*q*k*r)*53 by unfold t; rw [hk]; ring]
    exact hb53.pow_right.add_mul_right_right _
  apply hco.pow_left.dvd_of_dvd_mul_right
  obtain ⟨m,hm⟩ := hu53
  change q*h=5^103*u^106 at he
  rw [hh,hm] at he
  refine ⟨5^103*53^103*m^106,mul_left_cancel₀ p53.ne_zero ?_⟩
  linear_combination he

end F553Twist
end

section
noncomputable section
namespace F553Real
open NumberField

private theorem five_size {P : Ideal R} [hp : P.IsMaximal] (hf : (5:R) ∈ P) :
    ∃ k : ℕ, k ≤ 26 ∧ 0 < k ∧ Ideal.absNorm P = 5^k := by
  have hd := Ideal.absNorm_dvd_absNorm_of_le ((Ideal.span_singleton_le_iff_mem _).mpr hf)
  have hn : Ideal.absNorm (Ideal.span {(5:R)}) = 5^26 := by
    simpa only [Nat.cast_ofNat,RingOfIntegers.rank,degree] using
      Ideal.absNorm_span_natCast (S:=R) 5
  rw [hn] at hd
  obtain ⟨k,hk,h⟩ := (Nat.dvd_prime_pow (by decide : Nat.Prime 5)).mp hd
  refine ⟨k,hk,Nat.pos_of_ne_zero ?_,h⟩
  rintro rfl
  exact hp.ne_top (Ideal.absNorm_eq_one_iff.mp (by simpa using h))

private theorem five_field {F : Type*} [Field F] [Fintype F] {k : ℕ}
    (hk : k ≤ 26) (hk0 : 0 < k) (hc : Fintype.card F=5^k)
    (h5 : (5:F)=0) {x y : F} (h : IsCoprime x y) (he : H (x*y) ((x-y)^2)=0) : False := by
  have hh : x^53=y^53 := sub_eq_zero.mp (by rw [←H_diff,he,mul_zero])
  have hco : Nat.Coprime 53 (Fintype.card F-1) := by
    rw [hc]
    interval_cases k <;> decide
  have hxy : x=y := by
    by_cases hy : y = 0
    · rw [hy,zero_pow (by decide : 53 ≠ 0)] at hh
      exact (eq_zero_of_pow_eq_zero hh).trans hy.symm
    have h1 : (x / y)^53 = 1 := by rw [div_pow,hh,div_self (pow_ne_zero _ hy)]
    have hne : x / y ≠ 0 := by
      intro hx
      rw [hx,zero_pow (by decide : 53 ≠ 0)] at h1
      exact zero_ne_one h1
    have ho : orderOf (x/y) ∣ Nat.gcd 53 (Fintype.card F-1) :=
      Nat.dvd_gcd (orderOf_dvd_of_pow_eq_one h1)
        (orderOf_dvd_of_pow_eq_one (FiniteField.pow_card_sub_one_eq_one _ hne))
    rw [hco.gcd_eq_one] at ho
    exact (div_eq_one_iff_eq hy).mp (orderOf_eq_one_iff.mp (Nat.eq_one_of_dvd_one ho))
  subst y
  have hx : x ≠ 0 := by
    intro hz
    rw [hz,isCoprime_zero_left] at h
    exact h.ne_zero rfl
  have h53 : (53:F) ≠ 0 := by
    intro h53
    apply one_ne_zero (α:=F)
    linear_combination 2*h53-21*h5
  simp only [H,sub_self,mul_zero,add_zero,zero_pow (by decide : 2 ≠ 0),zero_pow (by decide : 3 ≠ 0),zero_pow (by decide : 4 ≠ 0),zero_pow (by decide : 5 ≠ 0),zero_pow (by decide : 6 ≠ 0),zero_pow (by decide : 7 ≠ 0),zero_pow (by decide : 8 ≠ 0),zero_pow (by decide : 9 ≠ 0),zero_pow (by decide : 10 ≠ 0),zero_pow (by decide : 11 ≠ 0),zero_pow (by decide : 12 ≠ 0),zero_pow (by decide : 13 ≠ 0),zero_pow (by decide : 14 ≠ 0),zero_pow (by decide : 15 ≠ 0),zero_pow (by decide : 16 ≠ 0),zero_pow (by decide : 17 ≠ 0),zero_pow (by decide : 18 ≠ 0),zero_pow (by decide : 19 ≠ 0),zero_pow (by decide : 20 ≠ 0),zero_pow (by decide : 21 ≠ 0),zero_pow (by decide : 22 ≠ 0),zero_pow (by decide : 23 ≠ 0),zero_pow (by decide : 24 ≠ 0),zero_pow (by decide : 25 ≠ 0),zero_pow (by decide : 26 ≠ 0)] at he
  exact mul_ne_zero h53 (pow_ne_zero _ (mul_ne_zero hx hx)) he

theorem five_coprime {x y : R} (hc : IsCoprime x y) : IsCoprime (5:R) (H (x*y) ((x-y)^2)) := by
  rw [← Ideal.isCoprime_span_singleton_iff, Ideal.isCoprime_iff_sup_eq]
  by_contra hn
  obtain ⟨P,hp,hs⟩ := Ideal.exists_le_maximal _ hn
  obtain ⟨h5,hH⟩ := sup_le_iff.mp hs
  have hf := (Ideal.span_singleton_le_iff_mem _).mp h5
  obtain ⟨k,hk,hk0,hkp⟩ := five_size hf
  have hcard := (Ideal.absNorm_eq_natCard P).symm.trans hkp
  let _ := Ideal.Quotient.field P
  let _ : Finite (R ⧸ P) := Nat.finite_of_card_ne_zero (by rw [hcard];positivity)
  let _ := Fintype.ofFinite (R ⧸ P)
  apply five_field hk hk0 (by rw [←Nat.card_eq_fintype_card,hcard]) _ (hc.map (Ideal.Quotient.mk P))
  · have he := Ideal.Quotient.eq_zero_iff_mem.mpr ((Ideal.span_singleton_le_iff_mem _).mp hH)
    simpa only [H,map_mul,map_add,map_pow,map_sub,map_ofNat] using he
  · exact (map_ofNat (Ideal.Quotient.mk P) 5).symm.trans (Ideal.Quotient.eq_zero_iff_mem.mpr hf)

end F553Real
end
end
