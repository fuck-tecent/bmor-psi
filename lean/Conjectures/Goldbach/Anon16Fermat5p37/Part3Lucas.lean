import Conjectures.Goldbach.Anon16Fermat5p37.Part2Golden

/- Adapted from kkkkkkyle, Anon16Fermat5p13.BLucas,
   commit 01d27d29b050b3fcee363eeaadba7c791710b2ff.
   The coefficient of b^(18-k) d^k is 37 binom(18+k,2k)/(2k+1).
   The residue 37 modulo 5 is a nonsquare. -/
namespace F537Real

def H {S : Type*} [CommSemiring S] (b d : S) : S :=
  37*b^18 + 2109*b^17*d + 35853*b^16*d^2 + 286824*b^15*d^3 +
  1314610*b^14*d^4 + 3848222*b^13*d^5 + 7696444*b^12*d^6 + 10994920*b^11*d^7 +
  11560835*b^10*d^8 + 9126975*b^9*d^9 + 5476185*b^8*d^10 + 2510820*b^7*d^11 +
  878787*b^6*d^12 + 232841*b^5*d^13 + 45880*b^4*d^14 + 6512*b^3*d^15 +
  629*b^2*d^16 + 37*b*d^17 + d^18

set_option maxHeartbeats 6000000 in
theorem H_diff {S : Type*} [CommRing S] (x y : S) :
    (x-y) * H (x*y) ((x-y)^2) = x^37-y^37 := by unfold H; ring

end F537Real

namespace F537Twist
open Fermat537 F537Real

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

theorem norm_root (hd : DWitness u b v w) (he : alpha u v = β^37) :
    β * star β = (b:Golden) := by
  have h : β.norm = b := by
    apply Odd.pow_injective (by decide : Odd 37)
    dsimp only
    rw [← map_pow, ← he, alpha_norm hd]
  rw [← QuadraticAlgebra.algebraMap_norm_eq_mul_star, h, algebraMap_int_eq, Int.coe_castRingHom]

set_option maxHeartbeats 800000 in
theorem to_lucas (hd : DWitness u b v w) :
    (149:ℤ) ∣ u ∧ ∃ q : ℤ, q * H b (5*q^2) = 5^71*u^74 := by
  obtain ⟨hu,t,he⟩ := untwist hd
  refine ⟨hu,?_⟩
  have e := H_diff t (star t)
  rw [norm_root hd he, ← star_pow, ← he, conjugate, conjugate,
    show (alpha u v).im = 5^71*u^74 from rfl, mul_pow, sqrt5] at e
  have h0 : 2*phi-1 ≠ 0 := by
    intro h
    have hf := sqrt5
    rw [h] at hf
    norm_num at hf
  refine ⟨t.im,Int.cast_injective (α:=Golden) (mul_right_cancel₀ h0 ?_)⟩
  rw [mul_comm ((t.im : Golden)^2),mul_assoc,mul_comm (2*phi-1),←mul_assoc] at e
  simpa only [H,Int.cast_add,Int.cast_mul,Int.cast_pow,Int.cast_ofNat] using e

set_option maxHeartbeats 800000 in
theorem Umod {q : ℤ} (hd : DWitness u b v w) : (5:ℤ) ∣ H b (5*q^2) - 2 := by
  obtain ⟨d,hd'⟩ := hd.b5
  have hb : b=5*d+1 := by omega
  have h : (H b (5*q^2) - 2 : ZMod 5) = 0 := by
    rw [hb]
    unfold H
    push_cast
    rw [show (5:ZMod 5)=0 by decide]
    norm_num
    decide
  apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ 5).mp
  simpa only [H,Int.cast_sub,Int.cast_add,Int.cast_mul,Int.cast_pow,Int.cast_ofNat] using h

theorem p37 : Prime (37:ℤ) := Nat.prime_iff_prime_int.mp (by decide : Nat.Prime 37)

set_option maxHeartbeats 3000000 in
theorem q37 {q : ℤ} (hd : DWitness u b v w)
    (he : q * H b (5*q^2) = 5^71*u^74) :
    IsCoprime q b ∧ (5:ℤ) ∣ q ∧ (37:ℤ)^2 ∣ q := by
  let h := H b (5*q^2)
  have h5 := Umod (q:=q) hd
  have hh5 : IsCoprime 5 h :=
    F513Arithmetic.prime_five.coprime_iff_not_dvd.mpr (by unfold h; omega)
  have h5b : IsCoprime 5 b :=
    F513Arithmetic.prime_five.coprime_iff_not_dvd.mpr (by have := hd.b5; omega)
  have hqb : IsCoprime q b := (h5b.pow_left.mul_left hd.coprime.pow_left).of_isCoprime_of_dvd_left
    (show q ∣ 5^71*u^74 by rw [←he]; exact dvd_mul_right _ _)
  have hq5 : (5:ℤ) ∣ q := hh5.dvd_of_dvd_mul_right (by
    rw [show q*h=5^71*u^74 from he]
    exact dvd_mul_of_dvd_left (dvd_pow_self _ (by decide : 71 ≠ 0)) _)
  refine ⟨hqb,hq5,?_⟩
  have hq37 : (37:ℤ) ∣ q := by
    by_contra hn
    let t := 5*q^2
    let r := 2109*b^17 + 35853*b^16*t + 286824*b^15*t^2 + 1314610*b^14*t^3 +
      3848222*b^13*t^4 + 7696444*b^12*t^5 + 10994920*b^11*t^6 + 11560835*b^10*t^7 +
      9126975*b^9*t^8 + 5476185*b^8*t^9 + 2510820*b^7*t^10 + 878787*b^6*t^11 +
      232841*b^5*t^12 + 45880*b^4*t^13 + 6512*b^3*t^14 + 629*b^2*t^15 +
      37*b*t^16 + t^17
    have heq : h=37*b^18+q*(5*q*r) := by unfold h H r t; ring
    have hqh : IsCoprime q h := by
      rw [heq,mul_comm q]
      exact ((p37.coprime_iff_not_dvd.mpr hn).symm.mul_right hqb.pow_right).add_mul_right_right _
    have hco : IsCoprime (5^3*q) h := hh5.pow_left.mul_left hqh
    have hg : IsUnit (gcd (5^3*q : ℤ).natAbs h.natAbs) := by
      change IsUnit (Nat.gcd _ _)
      rw [(Int.isCoprime_iff_nat_coprime.mp hco).gcd_eq_one]
      exact isUnit_one
    have hp : (5^3*q : ℤ).natAbs*h.natAbs = (5*u).natAbs^74 := by
      rw [←Int.natAbs_mul,←Int.natAbs_pow]
      exact congrArg Int.natAbs (by unfold h; rw [mul_assoc,he]; ring)
    obtain ⟨a,ha⟩ := exists_eq_pow_of_mul_eq_pow (by rwa [gcd_comm]) ((mul_comm _ _).trans hp)
    have hpos : 0 < h := by have := hd.bpos; unfold h H; positivity
    have hae : h = (a:ℤ)^74 := by
      have he' := congrArg (fun x : ℕ => (x:ℤ)) ha
      simpa only [Int.natAbs_of_nonneg hpos.le,Nat.cast_pow] using he'
    change (5:ℤ) ∣ h - 2 at h5
    rw [hae] at h5
    have hh := (ZMod.intCast_zmod_eq_zero_iff_dvd _ 5).mpr h5
    rw [Int.cast_sub,Int.cast_pow,Int.cast_ofNat] at hh
    exact (show ∀ x : ZMod 5, x^74-2 ≠ 0 by decide +kernel) _ hh
  have hu37 : (37:ℤ) ∣ u := by
    apply p37.dvd_of_dvd_pow (n:=74)
    exact (p37.dvd_or_dvd (show (37:ℤ) ∣ 5^71*u^74 by
      rw [←he]; exact dvd_mul_of_dvd_left hq37 _)).resolve_left (by decide)
  obtain ⟨k,hk⟩ := hq37
  let t := 5*q^2
  let r := 57*b^17 + 969*b^16*t + 7752*b^15*t^2 + 35530*b^14*t^3 +
    104006*b^13*t^4 + 208012*b^12*t^5 + 297160*b^11*t^6 + 312455*b^10*t^7 +
    246675*b^9*t^8 + 148005*b^8*t^9 + 67860*b^7*t^10 + 23751*b^6*t^11 +
    6293*b^5*t^12 + 1240*b^4*t^13 + 176*b^3*t^14 + 17*b^2*t^15 +
    b*t^16 + 5^17*q^33*k
  have hh : h=37*(b^18+t*r) := by unfold h H r t; rw [hk]; ring
  have hb37 : IsCoprime 37 b := hqb.of_isCoprime_of_dvd_left ⟨k,hk⟩
  have hco : IsCoprime 37 (b^18+t*r) := by
    rw [show t*r=(5*q*k*r)*37 by unfold t; rw [hk]; ring]
    exact hb37.pow_right.add_mul_right_right _
  apply hco.pow_left.dvd_of_dvd_mul_right
  obtain ⟨m,hm⟩ := hu37
  change q*h=5^71*u^74 at he
  rw [hh,hm] at he
  refine ⟨5^71*37^71*m^74,mul_left_cancel₀ p37.ne_zero ?_⟩
  linear_combination he

theorem lucas37 (hd : DWitness u b v w) :
    ∃ q : ℤ, q ≠ 0 ∧ IsCoprime q b ∧ (5:ℤ) ∣ q ∧ (37:ℤ)^2 ∣ q ∧
      (149:ℤ) ∣ u ∧ q * H b (5*q^2) = 5^71*u^74 := by
  obtain ⟨hu,q,he⟩ := to_lucas hd
  obtain ⟨hc,h5,h37⟩ := q37 hd he
  have hq : q ≠ 0 := by
    intro hz
    rw [hz,zero_mul] at he
    have := hd.nz
    exact (by positivity : (5:ℤ)^71*u^74 ≠ 0) he.symm
  exact ⟨q,hq,hc,h5,h37,hu,he⟩

end F537Twist
