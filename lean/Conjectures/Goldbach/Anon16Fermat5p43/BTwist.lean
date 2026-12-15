import Conjectures.Goldbach.Anon16Fermat5p43.BArithmetic
import Conjectures.Goldbach.Anon16Fermat5p43.BGolden
import Conjectures.Goldbach.Anon16Fermat5p43.BTests
/- Adapted from Anon16Fermat5p13.BTwist. -/

/- Adapted for exponent 43 from Anon16Fermat5p11, Parts 051 and 059. -/
namespace F543Twist

open Fermat543
variable {q : ℕ} {a : Fin 43} {u b v w : ℤ} {n : ℕ}

def LocalPower (p : ZMod q) (a : Fin 43) (u v : ℤ) : Prop :=
  ∃ t : ZMod q, 2*t^43 = ((v : ZMod q)+(2*p-1)*5^83*(u:ZMod q)^86) * p^a.val

structure AllLocal (a : Fin 43) (u v : ℤ) : Prop where
  at431L : LocalPower (91 : ZMod 431) a u v
  at431R : LocalPower (341 : ZMod 431) a u v
  at1291L : LocalPower (664 : ZMod 1291) a u v
  at1291R : LocalPower (628 : ZMod 1291) a u v
  at1549L : LocalPower (1020 : ZMod 1549) a u v
  at1549R : LocalPower (530 : ZMod 1549) a u v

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
  apply mul_ne_zero h4 (pow_ne_zero 43 hb)
  simpa [hu,hv] using congrArg (fun i : ℤ => (i : ZMod q)) hd.curve.symm

private theorem axis_test {p : ZMod q} (hu : (u : ZMod q) = 0)
    (hp : LocalPower p a u v) (pass : ∀ t : ZMod q, test n (4*t^43)) :
    test n (axis (v:ZMod q) p a) := by
  obtain ⟨t,ht⟩ := hp
  simp only [hu, zero_pow (by decide : 86 ≠ 0), mul_zero, add_zero] at ht
  have h : axis (v:ZMod q) p a = 4*t^43 := by
    unfold axis
    linear_combination -2*ht
  rw [h]
  exact pass t

private theorem coord_test {p j : ZMod q} (hd : DWitness u b v w)
    (hj : (u : ZMod q)*j = 1) (hp : LocalPower p a u v)
    (pass : ∀ t : ZMod q, test n (4*t^43)) :
    test n (coord ((w:ZMod q)*j^43) p a) := by
  obtain ⟨t,ht⟩ := hp
  have he : (w:ZMod q)^2 = 2*(v:ZMod q) - 5^84*(u:ZMod q)^86 := by
    simpa only [Int.cast_sub, Int.cast_mul, Int.cast_pow, Int.cast_ofNat]
      using congrArg (fun i : ℤ => (i:ZMod q)) hd.square
  have h : coord ((w:ZMod q)*j^43) p a = 4*(t*j^2)^43 := by
    calc
      _ = ((w:ZMod q)^2*j^86 + (5^84+2*(2*p-1)*5^83)*((u:ZMod q)*j)^86) * p^a.val := by
        unfold coord
        rw [hj]
        ring
      _ = 2*j^86 * (((v:ZMod q)+(2*p-1)*5^83*(u:ZMod q)^86) * p^a.val) := by
        rw [he]
        ring
      _ = _ := by rw [← ht]; ring
  rw [h]
  exact pass _

private theorem nz431 : (4 : ZMod 431) ≠ 0 := by decide
private theorem nz1291 : (4 : ZMod 1291) ≠ 0 := by decide
private theorem nz1549 : (4 : ZMod 1549) ≠ 0 := by decide
theorem sieve431 (hd : DWitness u b v w) (ht : AllLocal a u v) : a=0 ∨ a=3 ∨ a=6 ∨ a=12 ∨ a=16 ∨ a=17 ∨ a=31 ∨ a=40 := by
  have : Fact (Nat.Prime 431) := ⟨by norm_num⟩
  by_cases h : (431:ℤ) ∣ u
  · have hu : (u:ZMod 431) = 0 := (ZMod.intCast_zmod_eq_zero_iff_dvd u 431).mpr h
    exact Or.inl (check431zero a _ (axis_nonzero nz431 hd hu)
      (axis_test hu ht.at431L pass431) (axis_test hu ht.at431R pass431))
  · have cp : IsCoprime ((431:ℕ):ℤ) u :=
      (Nat.prime_iff_prime_int.mp (by norm_num : Nat.Prime 431)).coprime_iff_not_dvd.mpr h
    obtain ⟨j,hj⟩ := inverse cp
    exact check431 a _ (coord_test hd hj ht.at431L pass431) (coord_test hd hj ht.at431R pass431)

theorem sieve1291 (hd : DWitness u b v w) (ht : AllLocal a u v) (ha : a=3 ∨ a=6 ∨ a=12 ∨ a=16 ∨ a=17 ∨ a=31 ∨ a=40) : a=3 := by
  have : Fact (Nat.Prime 1291) := ⟨by norm_num⟩
  by_cases h : (1291:ℤ) ∣ u
  · have hu : (u:ZMod 1291) = 0 := (ZMod.intCast_zmod_eq_zero_iff_dvd u 1291).mpr h
    exfalso; exact (check1291zero a ha _ (axis_nonzero nz1291 hd hu)
      (axis_test hu ht.at1291L pass1291) (axis_test hu ht.at1291R pass1291))
  · have cp : IsCoprime ((1291:ℕ):ℤ) u :=
      (Nat.prime_iff_prime_int.mp (by norm_num : Nat.Prime 1291)).coprime_iff_not_dvd.mpr h
    obtain ⟨j,hj⟩ := inverse cp
    exact check1291 a ha _ (coord_test hd hj ht.at1291L pass1291) (coord_test hd hj ht.at1291R pass1291)

theorem sieve1549 (hd : DWitness u b v w) (ht : AllLocal a u v) (ha : a=3) : False := by
  have : Fact (Nat.Prime 1549) := ⟨by norm_num⟩
  by_cases h : (1549:ℤ) ∣ u
  · have hu : (u:ZMod 1549) = 0 := (ZMod.intCast_zmod_eq_zero_iff_dvd u 1549).mpr h
    exfalso; exact (check1549zero a ha _ (axis_nonzero nz1549 hd hu)
      (axis_test hu ht.at1549L pass1549) (axis_test hu ht.at1549R pass1549))
  · have cp : IsCoprime ((1549:ℕ):ℤ) u :=
      (Nat.prime_iff_prime_int.mp (by norm_num : Nat.Prime 1549)).coprime_iff_not_dvd.mpr h
    obtain ⟨j,hj⟩ := inverse cp
    exact check1549 a ha _ (coord_test hd hj ht.at1549L pass1549) (coord_test hd hj ht.at1549R pass1549)

theorem local_sieve (hd : DWitness u b v w) (ht : AllLocal a u v) : a = 0 :=
  (sieve431 hd ht).resolve_right (fun h => sieve1549 hd ht (sieve1291 hd ht h))

end F543Twist

namespace F543Twist

open Fermat543
abbrev Golden := QuadraticAlgebra ℤ 1 1
abbrev phi : Golden := QuadraticAlgebra.omega
def alpha (u v : ℤ) : Golden := ⟨(v - 5^83*u^86)/2, 5^83*u^86⟩

variable {q : ℕ} {a : Fin 43} {u b v w : ℤ} {β : Golden}

theorem parity (hd : DWitness u b v w) : (2:ℤ) ∣ v - 5^83*u^86 := by
  have hc : (v:ZMod 2)^2 = 4*(b:ZMod 2)^43 + 5^167*(u:ZMod 2)^172 := by
    simpa only [Int.cast_add, Int.cast_mul, Int.cast_pow, Int.cast_ofNat]
      using congrArg (fun i : ℤ => (i:ZMod 2)) hd.curve
  have hf : ∀ i j k : ZMod 2, i^2 = 4*j^43 + 5^167*k^172 → i - 5^83*k^86 = 0 := by decide +kernel
  apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ 2).mp
  simpa only [Int.cast_sub, Int.cast_mul, Int.cast_pow, Int.cast_ofNat] using hf _ _ _ hc

theorem alpha_trace (hd : DWitness u b v w) : (alpha u v).trace = v := by
  rw [QuadraticAlgebra.trace_def]
  change 2*((v-5^83*u^86)/2)+1*(5^83*u^86) = v
  rw [Int.mul_ediv_cancel' (parity hd)]
  ring

theorem alpha_norm (hd : DWitness u b v w) : (alpha u v).norm = b^43 := by
  have h : (alpha u v).trace^2 = 4*(alpha u v).norm + 5*(alpha u v).im^2 := by
    rw [QuadraticAlgebra.trace_def, QuadraticAlgebra.norm_def]
    ring
  rw [alpha_trace hd, show (alpha u v).im = 5^83*u^86 from rfl] at h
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
    2*alpha u v = (v:Golden) + (2*phi-1)*5^83*(u:Golden)^86 := by
  rw [twice, alpha_trace hd, show (alpha u v).im = 5^83*u^86 from rfl]
  simp only [map_pow, map_mul, map_ofNat, algebraMap_int_eq, Int.coe_castRingHom, mul_assoc]

theorem coprime_bv (hd : DWitness u b v w) : IsCoprime (b^43) v := by
  have h5 : ¬ (5:ℤ) ∣ b := by
    intro h
    have h' := dvd_sub h hd.b5
    rw [sub_sub_cancel] at h'
    exact F543Arithmetic.prime_five.not_isUnit (isUnit_of_dvd_one h')
  have hcp : IsCoprime (b^43) (5^167*u^172) := by
    exact ((F543Arithmetic.prime_five.coprime_iff_not_dvd.mpr h5).symm.pow_right.mul_right
      hd.coprime.symm.pow_right).pow_left
  have hc : IsCoprime (b^43) (v^2) := by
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

theorem specialize (hd : DWitness u b v w) (he : alpha u v * phi^a.val = β^43)
    (p : ZMod q) (hp : p*p = 1+p) : LocalPower p a u v := by
  let f : Golden →ₐ[ℤ] ZMod q := QuadraticAlgebra.lift ⟨p, by simpa using hp⟩
  have hf : f phi = p := by simp [f, phi, QuadraticAlgebra.lift_apply_apply]
  have e : 2*β^43 = ((v:Golden)+(2*phi-1)*5^83*(u:Golden)^86)*phi^a.val := by
    rw [← alpha_twice hd, mul_assoc, he]
  refine ⟨f β, ?_⟩
  simpa only [map_mul, map_add, map_sub, map_ofNat, map_pow, map_intCast, map_one, hf] using
    congrArg f e

theorem global_sieve (hd : DWitness u b v w) (he : alpha u v * phi^a.val = β^43) :
    a = 0 := by
  apply local_sieve hd
  constructor <;> exact specialize hd he _ (by decide)

theorem untwist (hd : DWitness u b v w) : ∃ t : Golden, alpha u v = t^43 := by
  obtain ⟨i,t,ht⟩ := F543Golden.twist _ (alpha_coprime hd) b (alpha_norm hd)
  obtain rfl := global_sieve hd ht
  exact ⟨t,by simpa using ht⟩

end F543Twist
