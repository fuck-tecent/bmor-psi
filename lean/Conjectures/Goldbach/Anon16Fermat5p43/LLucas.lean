import Conjectures.Goldbach.Anon16Fermat5p43.BTwist
import Conjectures.Goldbach.Anon16Fermat5p43.BRam
/- Adapted from Anon16Fermat5p17.BTwist and BConclusion. -/

section
namespace F543Real

def H {S : Type*} [CommSemiring S] (b d : S) : S :=
  43*b^21+3311*b^20*d+76153*b^19*d^2+826804*b^18*d^3+5167525*b^17*d^4+20764055*b^16*d^5+57500460*b^15*d^6+115000920*b^14*d^7+171655785*b^13*d^8+195747825*b^12*d^9+173376645*b^11*d^10+120609840*b^10*d^11+66335412*b^9*d^12+28915436*b^8*d^13+9970840*b^7*d^14+2701776*b^6*d^15+567987*b^5*d^16+90687*b^4*d^17+10621*b^3*d^18+860*b^2*d^19+43*b*d^20+d^21

set_option maxHeartbeats 4000000 in
theorem H_diff {S : Type*} [CommRing S] (x y : S) :
    (x-y) * H (x*y) ((x-y)^2) = x^43-y^43 := by unfold H; ring

end F543Real

namespace F543Twist
open Fermat543 F543Real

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

theorem norm_root (hd : DWitness u b v w) (he : alpha u v = β^43) :
    β * star β = (b:Golden) := by
  have h : β.norm = b := by
    apply Odd.pow_injective (by decide : Odd 43)
    dsimp only
    rw [← map_pow, ← he, alpha_norm hd]
  rw [← QuadraticAlgebra.algebraMap_norm_eq_mul_star, h, algebraMap_int_eq, Int.coe_castRingHom]

theorem to_lucas (hd : DWitness u b v w) :
    ∃ q : ℤ, q * H b (5*q^2) = 5^83*u^86 := by
  obtain ⟨t,he⟩ := untwist hd
  have e := H_diff t (star t)
  rw [norm_root hd he, ← star_pow, ← he, conjugate, conjugate,
    show (alpha u v).im = 5^83*u^86 from rfl, mul_pow, sqrt5] at e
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

set_option maxHeartbeats 4000000 in
theorem q43 {q : ℤ} (hd : DWitness u b v w)
    (he : q * H b (5*q^2) = 5^83*u^86) :
    IsCoprime q b ∧ (5:ℤ) ∣ q ∧ (43:ℤ)^2 ∣ q := by
  let h := H b (5*q^2)
  have h5 := Umod (q:=q) hd
  have hh5 : IsCoprime 5 h :=
    F543Arithmetic.prime_five.coprime_iff_not_dvd.mpr (by unfold h; omega)
  have h5b : IsCoprime 5 b :=
    F543Arithmetic.prime_five.coprime_iff_not_dvd.mpr (by have := hd.b5; omega)
  have hqb : IsCoprime q b := (h5b.pow_left.mul_left hd.coprime.pow_left).of_isCoprime_of_dvd_left
    (show q ∣ 5^83*u^86 by rw [←he]; exact dvd_mul_right _ _)
  have hq5 : (5:ℤ) ∣ q := hh5.dvd_of_dvd_mul_right (by
    rw [show q*h=5^83*u^86 from he]
    exact dvd_mul_of_dvd_left (dvd_pow_self _ (by decide : 83 ≠ 0)) _)
  refine ⟨hqb,hq5,?_⟩
  have hq43 : (43:ℤ) ∣ q := by
    by_contra hn
    let t := 5*q^2
    let r := 3311*b^20+76153*b^19*t+826804*b^18*t^2+5167525*b^17*t^3+20764055*b^16*t^4+57500460*b^15*t^5+115000920*b^14*t^6+171655785*b^13*t^7+195747825*b^12*t^8+173376645*b^11*t^9+120609840*b^10*t^10+66335412*b^9*t^11+28915436*b^8*t^12+9970840*b^7*t^13+2701776*b^6*t^14+567987*b^5*t^15+90687*b^4*t^16+10621*b^3*t^17+860*b^2*t^18+43*b*t^19+t^20
    have heq : h=43*b^21+q*(5*q*r) := by unfold h H r t; ring
    have hqh : IsCoprime q h := by
      rw [heq,mul_comm q]
      exact ((p43.coprime_iff_not_dvd.mpr hn).symm.mul_right hqb.pow_right).add_mul_right_right _
    have hco : IsCoprime (5^3*q) h := hh5.pow_left.mul_left hqh
    have hg : IsUnit (gcd (5^3*q : ℤ).natAbs h.natAbs) := by
      change IsUnit (Nat.gcd _ _)
      rw [(Int.isCoprime_iff_nat_coprime.mp hco).gcd_eq_one]
      exact isUnit_one
    have hp : (5^3*q : ℤ).natAbs*h.natAbs = (5*u).natAbs^86 := by
      rw [←Int.natAbs_mul,←Int.natAbs_pow]
      exact congrArg Int.natAbs (by unfold h; rw [mul_assoc,he]; ring)
    obtain ⟨a,ha⟩ := exists_eq_pow_of_mul_eq_pow (by rwa [gcd_comm]) ((mul_comm _ _).trans hp)
    have hpos : 0 < h := by have := hd.bpos; unfold h H; positivity
    have hae : h = (a:ℤ)^86 := by
      have he' := congrArg (fun x : ℕ => (x:ℤ)) ha
      simpa only [Int.natAbs_of_nonneg hpos.le,Nat.cast_pow] using he'
    change (5:ℤ) ∣ h - 3 at h5
    rw [hae] at h5
    have hh := (ZMod.intCast_zmod_eq_zero_iff_dvd _ 5).mpr h5
    rw [Int.cast_sub,Int.cast_pow,Int.cast_ofNat] at hh
    exact (show ∀ x : ZMod 5, x^86-3 ≠ 0 by decide +kernel) _ hh
  have hu43 : (43:ℤ) ∣ u := by
    apply p43.dvd_of_dvd_pow (n:=86)
    exact (p43.dvd_or_dvd (show (43:ℤ) ∣ 5^83*u^86 by
      rw [←he]; exact dvd_mul_of_dvd_left hq43 _)).resolve_left (by decide)
  obtain ⟨k,hk⟩ := hq43
  let t := 5*q^2
  let r := 77*b^20+1771*b^19*t+19228*b^18*t^2+120175*b^17*t^3+482885*b^16*t^4+1337220*b^15*t^5+2674440*b^14*t^6+3991995*b^13*t^7+4552275*b^12*t^8+4032015*b^11*t^9+2804880*b^10*t^10+1542684*b^9*t^11+672452*b^8*t^12+231880*b^7*t^13+62832*b^6*t^14+13209*b^5*t^15+2109*b^4*t^16+247*b^3*t^17+20*b^2*t^18+b*t^19+5^20*q^39*k
  have hh : h=43*(b^21+t*r) := by unfold h H r t; rw [hk]; ring
  have hb43 : IsCoprime 43 b := hqb.of_isCoprime_of_dvd_left ⟨k,hk⟩
  have hco : IsCoprime 43 (b^21+t*r) := by
    rw [show t*r=(5*q*k*r)*43 by unfold t; rw [hk]; ring]
    exact hb43.pow_right.add_mul_right_right _
  apply hco.pow_left.dvd_of_dvd_mul_right
  obtain ⟨m,hm⟩ := hu43
  change q*h=5^83*u^86 at he
  rw [hh,hm] at he
  refine ⟨5^83*43^83*m^86,mul_left_cancel₀ p43.ne_zero ?_⟩
  linear_combination he

end F543Twist
end

section
noncomputable section
namespace F543Real
open NumberField

private theorem five_size {P : Ideal R} [hp : P.IsMaximal] (hf : (5:R) ∈ P) :
    ∃ k : ℕ, k ≤ 21 ∧ 0 < k ∧ Ideal.absNorm P = 5^k := by
  have hd := Ideal.absNorm_dvd_absNorm_of_le ((Ideal.span_singleton_le_iff_mem _).mpr hf)
  have hn : Ideal.absNorm (Ideal.span {(5:R)}) = 5^21 := by
    simpa only [Nat.cast_ofNat,RingOfIntegers.rank,degree] using
      Ideal.absNorm_span_natCast (S:=R) 5
  rw [hn] at hd
  obtain ⟨k,hk,h⟩ := (Nat.dvd_prime_pow (by decide : Nat.Prime 5)).mp hd
  refine ⟨k,hk,Nat.pos_of_ne_zero ?_,h⟩
  rintro rfl
  exact hp.ne_top (Ideal.absNorm_eq_one_iff.mp (by simpa using h))

private theorem five_field {F : Type*} [Field F] [Fintype F] {k : ℕ}
    (hk : k ≤ 21) (hk0 : 0 < k) (hc : Fintype.card F=5^k)
    (h5 : (5:F)=0) {x y : F} (h : IsCoprime x y) (he : H (x*y) ((x-y)^2)=0) : False := by
  have hh : x^43=y^43 := sub_eq_zero.mp (by rw [←H_diff,he,mul_zero])
  have hco : Nat.Coprime 43 (Fintype.card F-1) := by
    rw [hc]
    interval_cases k <;> decide
  have hxy : x=y := by
    by_cases hy : y = 0
    · rw [hy,zero_pow (by decide : 43 ≠ 0)] at hh
      exact (eq_zero_of_pow_eq_zero hh).trans hy.symm
    have h1 : (x / y)^43 = 1 := by rw [div_pow,hh,div_self (pow_ne_zero _ hy)]
    have hne : x / y ≠ 0 := by
      intro hx
      rw [hx,zero_pow (by decide : 43 ≠ 0)] at h1
      exact zero_ne_one h1
    have ho : orderOf (x/y) ∣ Nat.gcd 43 (Fintype.card F-1) :=
      Nat.dvd_gcd (orderOf_dvd_of_pow_eq_one h1)
        (orderOf_dvd_of_pow_eq_one (FiniteField.pow_card_sub_one_eq_one _ hne))
    rw [hco.gcd_eq_one] at ho
    exact (div_eq_one_iff_eq hy).mp (orderOf_eq_one_iff.mp (Nat.eq_one_of_dvd_one ho))
  subst y
  have hx : x ≠ 0 := by
    intro hz
    rw [hz,isCoprime_zero_left] at h
    exact h.ne_zero rfl
  have h43 : (43:F) ≠ 0 := by
    intro h43
    apply one_ne_zero (α:=F)
    linear_combination 2*h43-17*h5
  simp only [H,sub_self,mul_zero,add_zero,zero_pow (by decide : 2 ≠ 0),zero_pow (by decide : 3 ≠ 0),zero_pow (by decide : 4 ≠ 0),zero_pow (by decide : 5 ≠ 0),zero_pow (by decide : 6 ≠ 0),zero_pow (by decide : 7 ≠ 0),zero_pow (by decide : 8 ≠ 0),zero_pow (by decide : 9 ≠ 0),zero_pow (by decide : 10 ≠ 0),zero_pow (by decide : 11 ≠ 0),zero_pow (by decide : 12 ≠ 0),zero_pow (by decide : 13 ≠ 0),zero_pow (by decide : 14 ≠ 0),zero_pow (by decide : 15 ≠ 0),zero_pow (by decide : 16 ≠ 0),zero_pow (by decide : 17 ≠ 0),zero_pow (by decide : 18 ≠ 0),zero_pow (by decide : 19 ≠ 0),zero_pow (by decide : 20 ≠ 0),zero_pow (by decide : 21 ≠ 0)] at he
  exact mul_ne_zero h43 (pow_ne_zero _ (mul_ne_zero hx hx)) he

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

end F543Real
end
end
