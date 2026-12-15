import Conjectures.Goldbach.Anon16Fermat5p13.BTwist
import Conjectures.Goldbach.Anon16Fermat5p13.BRam

/- The difference-of-powers step follows Anon16Fermat5p11, Parts 017 and
067. For exponent 13 the residue at 5 forces the new ramification. -/
namespace F513Real

def H {S : Type*} [CommSemiring S] (b d : S) : S :=
  13*b^6+91*b^5*d+182*b^4*d^2+156*b^3*d^3+65*b^2*d^4+13*b*d^5+d^6

theorem H_diff {S : Type*} [CommRing S] (x y : S) :
    (x-y) * H (x*y) ((x-y)^2) = x^13-y^13 := by unfold H; ring

end F513Real

namespace F513Twist
open Fermat513 F513Real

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

theorem norm_root (hd : DWitness u b v w) (he : alpha u v = β^13) :
    β * star β = (b:Golden) := by
  have h : β.norm = b := by
    apply Odd.pow_injective (by decide : Odd 13)
    dsimp only
    rw [← map_pow, ← he, alpha_norm hd]
  rw [← QuadraticAlgebra.algebraMap_norm_eq_mul_star, h, algebraMap_int_eq, Int.coe_castRingHom]

theorem to_lucas (hd : DWitness u b v w) :
    ∃ q : ℤ, q * H b (5*q^2) = 5^23*u^26 := by
  obtain ⟨t,he⟩ := untwist hd
  have e := H_diff t (star t)
  rw [norm_root hd he, ← star_pow, ← he, conjugate, conjugate,
    show (alpha u v).im = 5^23*u^26 from rfl, mul_pow, sqrt5] at e
  have h0 : 2*phi-1 ≠ 0 := by
    intro h
    have hf := sqrt5
    rw [h] at hf
    norm_num at hf
  refine ⟨t.im,Int.cast_injective (α:=Golden) (mul_right_cancel₀ h0 ?_)⟩
  rw [mul_comm ((t.im : Golden)^2),mul_assoc,mul_comm (2*phi-1),←mul_assoc] at e
  simpa only [H,Int.cast_add,Int.cast_mul,Int.cast_pow,Int.cast_ofNat] using e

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

theorem q13 {q : ℤ} (hd : DWitness u b v w)
    (he : q * H b (5*q^2) = 5^23*u^26) :
    IsCoprime q b ∧ (5:ℤ) ∣ q ∧ (13:ℤ)^2 ∣ q := by
  let h := H b (5*q^2)
  have h5 := Umod (q:=q) hd
  have hh5 : IsCoprime 5 h :=
    F513Arithmetic.prime_five.coprime_iff_not_dvd.mpr (by unfold h; omega)
  have h5b : IsCoprime 5 b :=
    F513Arithmetic.prime_five.coprime_iff_not_dvd.mpr (by have := hd.b5; omega)
  have hqb : IsCoprime q b := (h5b.pow_left.mul_left hd.coprime.pow_left).of_isCoprime_of_dvd_left
    (show q ∣ 5^23*u^26 by rw [←he]; exact dvd_mul_right _ _)
  have hq5 : (5:ℤ) ∣ q := hh5.dvd_of_dvd_mul_right (by
    rw [show q*h=5^23*u^26 from he]
    exact dvd_mul_of_dvd_left (dvd_pow_self _ (by decide : 23 ≠ 0)) _)
  refine ⟨hqb,hq5,?_⟩
  have hq13 : (13:ℤ) ∣ q := by
    by_contra hn
    let t := 5*q^2
    let r := 91*b^5+182*b^4*t+156*b^3*t^2+65*b^2*t^3+13*b*t^4+t^5
    have heq : h=13*b^6+q*(5*q*r) := by unfold h H r t; ring
    have hqh : IsCoprime q h := by
      rw [heq,mul_comm q]
      exact ((p13.coprime_iff_not_dvd.mpr hn).symm.mul_right hqb.pow_right).add_mul_right_right _
    have hco : IsCoprime (5^3*q) h := hh5.pow_left.mul_left hqh
    have hg : IsUnit (gcd (5^3*q : ℤ).natAbs h.natAbs) := by
      change IsUnit (Nat.gcd _ _)
      rw [(Int.isCoprime_iff_nat_coprime.mp hco).gcd_eq_one]
      exact isUnit_one
    have hp : (5^3*q : ℤ).natAbs*h.natAbs = (5*u).natAbs^26 := by
      rw [←Int.natAbs_mul,←Int.natAbs_pow]
      exact congrArg Int.natAbs (by unfold h; rw [mul_assoc,he]; ring)
    obtain ⟨a,ha⟩ := exists_eq_pow_of_mul_eq_pow (by rwa [gcd_comm]) ((mul_comm _ _).trans hp)
    have hpos : 0 < h := by have := hd.bpos; unfold h H; positivity
    have hae : h = (a:ℤ)^26 := by
      have he' := congrArg (fun x : ℕ => (x:ℤ)) ha
      simpa only [Int.natAbs_of_nonneg hpos.le,Nat.cast_pow] using he'
    change (5:ℤ) ∣ h - 3 at h5
    rw [hae] at h5
    have hh := (ZMod.intCast_zmod_eq_zero_iff_dvd _ 5).mpr h5
    rw [Int.cast_sub,Int.cast_pow,Int.cast_ofNat] at hh
    exact (show ∀ x : ZMod 5, x^26-3 ≠ 0 by decide +kernel) _ hh
  have hu13 : (13:ℤ) ∣ u := by
    apply p13.dvd_of_dvd_pow (n:=26)
    exact (p13.dvd_or_dvd (show (13:ℤ) ∣ 5^23*u^26 by
      rw [←he]; exact dvd_mul_of_dvd_left hq13 _)).resolve_left (by decide)
  obtain ⟨k,hk⟩ := hq13
  let t := 5*q^2
  let r := 7*b^5+14*b^4*t+12*b^3*t^2+5*b^2*t^3+b*t^4+5^5*q^9*k
  have hh : h=13*(b^6+t*r) := by unfold h H r t; rw [hk]; ring
  have hb13 : IsCoprime 13 b := hqb.of_isCoprime_of_dvd_left ⟨k,hk⟩
  have hco : IsCoprime 13 (b^6+t*r) := by
    rw [show t*r=(5*q*k*r)*13 by unfold t; rw [hk]; ring]
    exact hb13.pow_right.add_mul_right_right _
  apply hco.pow_left.dvd_of_dvd_mul_right
  obtain ⟨m,hm⟩ := hu13
  change q*h=5^23*u^26 at he
  rw [hh,hm] at he
  refine ⟨5^23*13^23*m^26,mul_left_cancel₀ p13.ne_zero ?_⟩
  linear_combination he

end F513Twist
