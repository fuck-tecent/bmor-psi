import Conjectures.Goldbach.Anon16Fermat5p17.BArithmetic
import Conjectures.Goldbach.Anon16Fermat5p17.BTests
import Conjectures.Goldbach.Anon16Fermat5p17.BField

section
/- Adapted for exponent 17 from Anon16Fermat5p11, Parts 051 and 059. -/
namespace F517Twist

open Fermat517
variable {q : ℕ} {a : Fin 17} {u b v w : ℤ} {n : ℕ}

def LocalPower (p : ZMod q) (a : Fin 17) (u v : ℤ) : Prop :=
  ∃ t : ZMod q, 2*t^17 = ((v : ZMod q)+(2*p-1)*5^31*(u:ZMod q)^34) * p^a.val

structure AllLocal (a : Fin 17) (u v : ℤ) : Prop where
  at239L : LocalPower (16 : ZMod 239) a u v
  at239R : LocalPower (224 : ZMod 239) a u v
  at1429L : LocalPower (547 : ZMod 1429) a u v
  at1429R : LocalPower (883 : ZMod 1429) a u v
  at1531L : LocalPower (88 : ZMod 1531) a u v
  at1531R : LocalPower (1444 : ZMod 1531) a u v

private theorem inverse (h : IsCoprime (q : ℤ) u) :
    ∃ j : ZMod q, (u:ZMod q)*j = 1 := by
  obtain ⟨s,t,ht⟩ := h
  refine ⟨t, ?_⟩
  rw [mul_comm]
  simpa only [Int.cast_add, Int.cast_mul, Int.cast_natCast, ZMod.natCast_self,
    mul_zero, zero_add, Int.cast_one] using congrArg (fun i : ℤ => (i: ZMod q)) ht

private theorem axis_nonzero [Fact q.Prime] (h4 : (4:ZMod q) ≠ 0)
    (hd : DWitness u b v w) (hu : (u : ZMod q) = 0) : (v : ZMod q) ≠ 0 := by
  have hb : (b:ZMod q) ≠ 0 := by
    intro hb
    obtain ⟨s,t,ht⟩ := hd.coprime
    have h := congrArg (fun i : ℤ => (i : ZMod q)) ht
    simp [hu,hb] at h
  intro hv
  apply mul_ne_zero h4 (pow_ne_zero 17 hb)
  simpa [hu,hv] using congrArg (fun i : ℤ => (i : ZMod q)) hd.curve.symm

private theorem axis_test {p : ZMod q} (hu : (u : ZMod q) = 0)
    (hp : LocalPower p a u v) (pass : ∀ t : ZMod q, test n (4*t^17)) :
    test n (axis (v:ZMod q) p a) := by
  obtain ⟨t,ht⟩ := hp
  simp only [hu, zero_pow (by decide : 34 ≠ 0), mul_zero, add_zero] at ht
  have h : axis (v:ZMod q) p a = 4*t^17 := by
    unfold axis
    linear_combination -2*ht
  rw [h]
  exact pass t

private theorem coord_test {p j : ZMod q} (hd : DWitness u b v w)
    (hj : (u : ZMod q)*j = 1) (hp : LocalPower p a u v)
    (pass : ∀ t : ZMod q, test n (4*t^17)) :
    test n (coord ((w:ZMod q)*j^17) p a) := by
  obtain ⟨t,ht⟩ := hp
  have he : (w:ZMod q)^2 = 2*(v:ZMod q) - 5^32*(u:ZMod q)^34 := by
    simpa only [Int.cast_sub, Int.cast_mul, Int.cast_pow, Int.cast_ofNat]
      using congrArg (fun i : ℤ => (i:ZMod q)) hd.square
  have h : coord ((w:ZMod q)*j^17) p a = 4*(t*j^2)^17 := by
    calc
      _ = ((w:ZMod q)^2*j^34 + (5^32+2*(2*p-1)*5^31)*((u:ZMod q)*j)^34) * p^a.val := by
        unfold coord
        rw [hj]
        ring
      _ = 2*j^34 * (((v:ZMod q)+(2*p-1)*5^31*(u:ZMod q)^34) * p^a.val) := by
        rw [he]
        ring
      _ = _ := by rw [← ht]; ring
  rw [h]
  exact pass _

private theorem nz239 : (4 : ZMod 239) ≠ 0 := by decide
private theorem nz1429 : (4 : ZMod 1429) ≠ 0 := by decide
private theorem nz1531 : (4 : ZMod 1531) ≠ 0 := by decide
theorem sieve239 (hd : DWitness u b v w) (ht : AllLocal a u v) : a=0 ∨ a=6 ∨ a=9 ∨ a=15 := by
  have : Fact (Nat.Prime 239) := ⟨by norm_num⟩
  by_cases h : (239:ℤ) ∣ u
  · have hu : (u:ZMod 239) = 0 := (ZMod.intCast_zmod_eq_zero_iff_dvd u 239).mpr h
    exact Or.inl (check239zero a _ (axis_nonzero nz239 hd hu)
      (axis_test hu ht.at239L pass239) (axis_test hu ht.at239R pass239))
  · have cp : IsCoprime ((239:ℕ):ℤ) u :=
      (Nat.prime_iff_prime_int.mp (by norm_num : Nat.Prime 239)).coprime_iff_not_dvd.mpr h
    obtain ⟨j,hj⟩ := inverse cp
    exact check239 a _ (coord_test hd hj ht.at239L pass239) (coord_test hd hj ht.at239R pass239)

theorem sieve1429 (hd : DWitness u b v w) (ht : AllLocal a u v) (ha : a=6 ∨ a=9 ∨ a=15) : a=9 := by
  have : Fact (Nat.Prime 1429) := ⟨by norm_num⟩
  by_cases h : (1429:ℤ) ∣ u
  · have hu : (u:ZMod 1429) = 0 := (ZMod.intCast_zmod_eq_zero_iff_dvd u 1429).mpr h
    exfalso; exact (check1429zero a ha _ (axis_nonzero nz1429 hd hu)
      (axis_test hu ht.at1429L pass1429) (axis_test hu ht.at1429R pass1429))
  · have cp : IsCoprime ((1429:ℕ):ℤ) u :=
      (Nat.prime_iff_prime_int.mp (by norm_num : Nat.Prime 1429)).coprime_iff_not_dvd.mpr h
    obtain ⟨j,hj⟩ := inverse cp
    exact check1429 a ha _ (coord_test hd hj ht.at1429L pass1429) (coord_test hd hj ht.at1429R pass1429)

theorem sieve1531 (hd : DWitness u b v w) (ht : AllLocal a u v) (ha : a=9) : False := by
  have : Fact (Nat.Prime 1531) := ⟨by norm_num⟩
  by_cases h : (1531:ℤ) ∣ u
  · have hu : (u:ZMod 1531) = 0 := (ZMod.intCast_zmod_eq_zero_iff_dvd u 1531).mpr h
    exfalso; exact (check1531zero a ha _ (axis_nonzero nz1531 hd hu)
      (axis_test hu ht.at1531L pass1531) (axis_test hu ht.at1531R pass1531))
  · have cp : IsCoprime ((1531:ℕ):ℤ) u :=
      (Nat.prime_iff_prime_int.mp (by norm_num : Nat.Prime 1531)).coprime_iff_not_dvd.mpr h
    obtain ⟨j,hj⟩ := inverse cp
    exact check1531 a ha _ (coord_test hd hj ht.at1531L pass1531) (coord_test hd hj ht.at1531R pass1531)

theorem local_sieve (hd : DWitness u b v w) (ht : AllLocal a u v) : a = 0 :=
  (sieve239 hd ht).resolve_right (fun h => sieve1531 hd ht (sieve1429 hd ht h))

end F517Twist

namespace F517Twist

open Fermat517
abbrev Golden := QuadraticAlgebra ℤ 1 1
abbrev phi : Golden := QuadraticAlgebra.omega
def alpha (u v : ℤ) : Golden := ⟨(v - 5^31*u^34)/2, 5^31*u^34⟩

variable {q : ℕ} {a : Fin 17} {u b v w : ℤ} {β : Golden}

theorem parity (hd : DWitness u b v w) : (2:ℤ) ∣ v - 5^31*u^34 := by
  have hc : (v:ZMod 2)^2 = 4*(b:ZMod 2)^17 + 5^63*(u:ZMod 2)^68 := by
    simpa only [Int.cast_add, Int.cast_mul, Int.cast_pow, Int.cast_ofNat]
      using congrArg (fun i : ℤ => (i:ZMod 2)) hd.curve
  have hf : ∀ i j k : ZMod 2, i^2 = 4*j^17 + 5^63*k^68 → i - 5^31*k^34 = 0 := by decide +kernel
  apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ 2).mp
  simpa only [Int.cast_sub, Int.cast_mul, Int.cast_pow, Int.cast_ofNat] using hf _ _ _ hc

theorem alpha_trace (hd : DWitness u b v w) : (alpha u v).trace = v := by
  rw [QuadraticAlgebra.trace_def]
  change 2*((v-5^31*u^34)/2)+1*(5^31*u^34) = v
  rw [Int.mul_ediv_cancel' (parity hd)]
  ring

theorem alpha_norm (hd : DWitness u b v w) : (alpha u v).norm = b^17 := by
  have h : (alpha u v).trace^2 = 4*(alpha u v).norm + 5*(alpha u v).im^2 := by
    rw [QuadraticAlgebra.trace_def, QuadraticAlgebra.norm_def]
    ring
  rw [alpha_trace hd, show (alpha u v).im = 5^31*u^34 from rfl] at h
  apply mul_left_cancel₀ (by decide : (4:ℤ) ≠ 0)
  linear_combination hd.curve - h

theorem twice (t : Golden) :
    2*t = algebraMap ℤ Golden t.trace + (2*phi-1)*algebraMap ℤ Golden t.im := by
  have h := QuadraticAlgebra.re_smul_add_im_smul t
  rw [Algebra.smul_def,Algebra.smul_def,mul_one] at h
  rw [QuadraticAlgebra.trace_def,map_add,map_mul,map_mul,map_one,map_ofNat]
  unfold phi
  linear_combination -2*h

theorem alpha_twice (hd : DWitness u b v w) :
    2*alpha u v = (v:Golden) + (2*phi-1)*5^31*(u:Golden)^34 := by
  rw [twice, alpha_trace hd, show (alpha u v).im = 5^31*u^34 from rfl]
  simp only [map_pow, map_mul, map_ofNat, algebraMap_int_eq, Int.coe_castRingHom, mul_assoc]

theorem coprime_bv (hd : DWitness u b v w) : IsCoprime (b^17) v := by
  have h5 : ¬ (5:ℤ) ∣ b := by
    intro h
    have h' := dvd_sub h hd.b5
    rw [sub_sub_cancel] at h'
    exact F517Arithmetic.prime_five.not_isUnit (isUnit_of_dvd_one h')
  have hcp : IsCoprime (b^17) (5^63*u^68) := by
    exact ((F517Arithmetic.prime_five.coprime_iff_not_dvd.mpr h5).symm.pow_right.mul_right
      hd.coprime.symm.pow_right).pow_left
  have hc : IsCoprime (b^17) (v^2) := by
    rw [hd.curve, add_comm]
    exact hcp.add_mul_right_right _
  exact hc.of_isCoprime_of_dvd_right (dvd_pow_self v (by decide : 2 ≠ 0))

theorem alpha_coprime (hd : DWitness u b v w) : IsCoprime (alpha u v) (star (alpha u v)) := by
  have h := (coprime_bv hd).map (algebraMap ℤ Golden)
  rw [← alpha_trace hd, ← alpha_norm hd, QuadraticAlgebra.algebraMap_norm_eq_mul_star,
    QuadraticAlgebra.algebraMap_trace_eq_add_star] at h
  obtain ⟨s,t,ht⟩ := h
  refine ⟨s*star (alpha u v)+t,t,?_⟩
  linear_combination ht

theorem specialize (hd : DWitness u b v w) (he : alpha u v * phi^a.val = β^17)
    (p : ZMod q) (hp : p*p = 1+p) : LocalPower p a u v := by
  let f : Golden →ₐ[ℤ] ZMod q := QuadraticAlgebra.lift ⟨p, by simpa using hp⟩
  have hf : f phi = p := by simp [f, phi, QuadraticAlgebra.lift_apply_apply]
  have e : 2*β^17 = ((v:Golden)+(2*phi-1)*5^31*(u:Golden)^34)*phi^a.val := by
    rw [← alpha_twice hd, mul_assoc, he]
  refine ⟨f β, ?_⟩
  simpa only [map_mul, map_add, map_sub, map_ofNat, map_pow, map_intCast, map_one, hf] using
    congrArg f e

theorem global_sieve (hd : DWitness u b v w) (he : alpha u v * phi^a.val = β^17) :
    a = 0 := by
  apply local_sieve hd
  constructor <;> exact specialize hd he _ (by decide)

theorem untwist (hd : DWitness u b v w) : ∃ t : Golden, alpha u v = t^17 := by
  obtain ⟨i,t,ht⟩ := F517Golden.twist _ (alpha_coprime hd) b (alpha_norm hd)
  obtain rfl := global_sieve hd ht
  exact ⟨t,by simpa using ht⟩

end F517Twist
end

section
/- The difference-of-powers step follows Anon16Fermat5p11, Parts 017 and
067. For exponent 17 the residue at 5 forces the new ramification. -/
namespace F517Real

def H {S : Type*} [CommSemiring S] (b d : S) : S :=
  17*b^8+204*b^7*d+714*b^6*d^2+1122*b^5*d^3+935*b^4*d^4+442*b^3*d^5+119*b^2*d^6+17*b*d^7+d^8

theorem H_diff {S : Type*} [CommRing S] (x y : S) :
    (x-y) * H (x*y) ((x-y)^2) = x^17-y^17 := by unfold H; ring

end F517Real

namespace F517Twist
open Fermat517 F517Real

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

theorem norm_root (hd : DWitness u b v w) (he : alpha u v = β^17) :
    β * star β = (b:Golden) := by
  have h : β.norm = b := by
    apply Odd.pow_injective (by decide : Odd 17)
    dsimp only
    rw [← map_pow, ← he, alpha_norm hd]
  rw [← QuadraticAlgebra.algebraMap_norm_eq_mul_star, h, algebraMap_int_eq, Int.coe_castRingHom]

theorem to_lucas (hd : DWitness u b v w) :
    ∃ q : ℤ, q * H b (5*q^2) = 5^31*u^34 := by
  obtain ⟨t,he⟩ := untwist hd
  have e := H_diff t (star t)
  rw [norm_root hd he, ← star_pow, ← he, conjugate, conjugate,
    show (alpha u v).im = 5^31*u^34 from rfl, mul_pow, sqrt5] at e
  have h0 : 2*phi-1 ≠ 0 := by
    intro h
    have hf := sqrt5
    rw [h] at hf
    norm_num at hf
  refine ⟨t.im,Int.cast_injective (α:=Golden) (mul_right_cancel₀ h0 ?_)⟩
  rw [mul_comm ((t.im : Golden)^2),mul_assoc,mul_comm (2*phi-1),←mul_assoc] at e
  simpa only [H,Int.cast_add,Int.cast_mul,Int.cast_pow,Int.cast_ofNat] using e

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

theorem q17 {q : ℤ} (hd : DWitness u b v w)
    (he : q * H b (5*q^2) = 5^31*u^34) :
    IsCoprime q b ∧ (5:ℤ) ∣ q ∧ (17:ℤ)^2 ∣ q := by
  let h := H b (5*q^2)
  have h5 := Umod (q:=q) hd
  have hh5 : IsCoprime 5 h :=
    F517Arithmetic.prime_five.coprime_iff_not_dvd.mpr (by unfold h; omega)
  have h5b : IsCoprime 5 b :=
    F517Arithmetic.prime_five.coprime_iff_not_dvd.mpr (by have := hd.b5; omega)
  have hqb : IsCoprime q b := (h5b.pow_left.mul_left hd.coprime.pow_left).of_isCoprime_of_dvd_left
    (show q ∣ 5^31*u^34 by rw [←he]; exact dvd_mul_right _ _)
  have hq5 : (5:ℤ) ∣ q := hh5.dvd_of_dvd_mul_right (by
    rw [show q*h=5^31*u^34 from he]
    exact dvd_mul_of_dvd_left (dvd_pow_self _ (by decide : 31 ≠ 0)) _)
  refine ⟨hqb,hq5,?_⟩
  have hq17 : (17:ℤ) ∣ q := by
    by_contra hn
    let t := 5*q^2
    let r := 204*b^7+714*b^6*t+1122*b^5*t^2+935*b^4*t^3+442*b^3*t^4+119*b^2*t^5+17*b*t^6+t^7
    have heq : h=17*b^8+q*(5*q*r) := by unfold h H r t; ring
    have hqh : IsCoprime q h := by
      rw [heq,mul_comm q]
      exact ((p17.coprime_iff_not_dvd.mpr hn).symm.mul_right hqb.pow_right).add_mul_right_right _
    have hco : IsCoprime (5^3*q) h := hh5.pow_left.mul_left hqh
    have hg : IsUnit (gcd (5^3*q : ℤ).natAbs h.natAbs) := by
      change IsUnit (Nat.gcd _ _)
      rw [(Int.isCoprime_iff_nat_coprime.mp hco).gcd_eq_one]
      exact isUnit_one
    have hp : (5^3*q : ℤ).natAbs*h.natAbs = (5*u).natAbs^34 := by
      rw [←Int.natAbs_mul,←Int.natAbs_pow]
      exact congrArg Int.natAbs (by unfold h; rw [mul_assoc,he]; ring)
    obtain ⟨a,ha⟩ := exists_eq_pow_of_mul_eq_pow (by rwa [gcd_comm]) ((mul_comm _ _).trans hp)
    have hpos : 0 < h := by have := hd.bpos; unfold h H; positivity
    have hae : h = (a:ℤ)^34 := by
      have he' := congrArg (fun x : ℕ => (x:ℤ)) ha
      simpa only [Int.natAbs_of_nonneg hpos.le,Nat.cast_pow] using he'
    change (5:ℤ) ∣ h - 2 at h5
    rw [hae] at h5
    have hh := (ZMod.intCast_zmod_eq_zero_iff_dvd _ 5).mpr h5
    rw [Int.cast_sub,Int.cast_pow,Int.cast_ofNat] at hh
    exact (show ∀ x : ZMod 5, x^34-2 ≠ 0 by decide +kernel) _ hh
  have hu17 : (17:ℤ) ∣ u := by
    apply p17.dvd_of_dvd_pow (n:=34)
    exact (p17.dvd_or_dvd (show (17:ℤ) ∣ 5^31*u^34 by
      rw [←he]; exact dvd_mul_of_dvd_left hq17 _)).resolve_left (by decide)
  obtain ⟨k,hk⟩ := hq17
  let t := 5*q^2
  let r := 12*b^7+42*b^6*t+66*b^5*t^2+55*b^4*t^3+26*b^3*t^4+7*b^2*t^5+b*t^6+5^7*q^13*k
  have hh : h=17*(b^8+t*r) := by unfold h H r t; rw [hk]; ring
  have hb17 : IsCoprime 17 b := hqb.of_isCoprime_of_dvd_left ⟨k,hk⟩
  have hco : IsCoprime 17 (b^8+t*r) := by
    rw [show t*r=(5*q*k*r)*17 by unfold t; rw [hk]; ring]
    exact hb17.pow_right.add_mul_right_right _
  apply hco.pow_left.dvd_of_dvd_mul_right
  obtain ⟨m,hm⟩ := hu17
  change q*h=5^31*u^34 at he
  rw [hh,hm] at he
  refine ⟨5^31*17^31*m^34,mul_left_cancel₀ p17.ne_zero ?_⟩
  linear_combination he

end F517Twist
end

section
noncomputable section
namespace F517Real
open NumberField

private theorem five_size {P : Ideal R} [hp : P.IsMaximal] (hf : (5:R) ∈ P) :
    ∃ k : ℕ, k ≤ 8 ∧ 0 < k ∧ Ideal.absNorm P = 5^k := by
  have hd := Ideal.absNorm_dvd_absNorm_of_le ((Ideal.span_singleton_le_iff_mem _).mpr hf)
  have hn : Ideal.absNorm (Ideal.span {(5:R)}) = 5^8 := by
    simpa only [Nat.cast_ofNat,RingOfIntegers.rank,degree] using
      Ideal.absNorm_span_natCast (S:=R) 5
  rw [hn] at hd
  obtain ⟨k,hk,h⟩ := (Nat.dvd_prime_pow (by decide : Nat.Prime 5)).mp hd
  refine ⟨k,hk,Nat.pos_of_ne_zero ?_,h⟩
  rintro rfl
  exact hp.ne_top (Ideal.absNorm_eq_one_iff.mp (by simpa using h))

private theorem five_field {F : Type*} [Field F] [Fintype F] {k : ℕ}
    (hk : k ≤ 8) (hk0 : 0 < k) (hc : Fintype.card F=5^k)
    (h5 : (5:F)=0) {x y : F} (h : IsCoprime x y) (he : H (x*y) ((x-y)^2)=0) : False := by
  have hh : x^17=y^17 := sub_eq_zero.mp (by rw [←H_diff,he,mul_zero])
  have hco : Nat.Coprime 17 (Fintype.card F-1) := by
    rw [hc]
    interval_cases k <;> decide
  have hxy : x=y := by
    by_cases hy : y = 0
    · rw [hy,zero_pow (by decide : 17 ≠ 0)] at hh
      exact (eq_zero_of_pow_eq_zero hh).trans hy.symm
    have h1 : (x / y)^17 = 1 := by rw [div_pow,hh,div_self (pow_ne_zero _ hy)]
    have hne : x / y ≠ 0 := by
      intro hx
      rw [hx,zero_pow (by decide : 17 ≠ 0)] at h1
      exact zero_ne_one h1
    have ho : orderOf (x/y) ∣ Nat.gcd 17 (Fintype.card F-1) :=
      Nat.dvd_gcd (orderOf_dvd_of_pow_eq_one h1)
        (orderOf_dvd_of_pow_eq_one (FiniteField.pow_card_sub_one_eq_one _ hne))
    rw [hco.gcd_eq_one] at ho
    exact (div_eq_one_iff_eq hy).mp (orderOf_eq_one_iff.mp (Nat.eq_one_of_dvd_one ho))
  subst y
  have hx : x ≠ 0 := by
    intro hz
    rw [hz,isCoprime_zero_left] at h
    exact h.ne_zero rfl
  have h17 : (17:F) ≠ 0 := by
    intro h17
    apply one_ne_zero (α:=F)
    linear_combination 3*h17-10*h5
  simp only [H,sub_self,mul_zero,zero_pow (by decide : 2 ≠ 0),
    zero_pow (by decide : 3 ≠ 0),zero_pow (by decide : 4 ≠ 0),zero_pow (by decide : 5 ≠ 0),
    zero_pow (by decide : 6 ≠ 0),zero_pow (by decide : 7 ≠ 0),
    zero_pow (by decide : 8 ≠ 0),add_zero] at he
  exact mul_ne_zero h17 (pow_ne_zero _ (mul_ne_zero hx hx)) he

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

end F517Real
end
end
