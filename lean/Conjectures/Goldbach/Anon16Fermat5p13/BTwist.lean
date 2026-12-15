import Conjectures.Goldbach.Anon16Fermat5p13.BArithmetic
import Conjectures.Goldbach.Anon16Fermat5p13.BGolden
import Conjectures.Goldbach.Anon16Fermat5p13.BTests

/- Adapted for exponent 13 from Anon16Fermat5p11, Parts 051 and 059. -/
namespace F513Twist

open Fermat513
variable {q : ℕ} {a : Fin 13} {u b v w : ℤ} {n : ℕ}

def LocalPower (p : ZMod q) (a : Fin 13) (u v : ℤ) : Prop :=
  ∃ t : ZMod q, 2*t^13 = ((v : ZMod q)+(2*p-1)*5^23*(u:ZMod q)^26) * p^a.val

structure AllLocal (a : Fin 13) (u v : ℤ) : Prop where
  at79L : LocalPower (30 : ZMod 79) a u v
  at79R : LocalPower (50 : ZMod 79) a u v
  at131L : LocalPower (12 : ZMod 131) a u v
  at131R : LocalPower (120 : ZMod 131) a u v
  at859L : LocalPower (277 : ZMod 859) a u v
  at859R : LocalPower (583 : ZMod 859) a u v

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
  apply mul_ne_zero h4 (pow_ne_zero 13 hb)
  simpa [hu,hv] using congrArg (fun i : ℤ => (i : ZMod q)) hd.curve.symm

private theorem axis_test {p : ZMod q} (hu : (u : ZMod q) = 0)
    (hp : LocalPower p a u v) (pass : ∀ t : ZMod q, test n (4*t^13)) :
    test n (axis (v:ZMod q) p a) := by
  obtain ⟨t,ht⟩ := hp
  simp only [hu, zero_pow (by decide : 26 ≠ 0), mul_zero, add_zero] at ht
  have h : axis (v:ZMod q) p a = 4*t^13 := by
    unfold axis
    linear_combination -2*ht
  rw [h]
  exact pass t

private theorem coord_test {p j : ZMod q} (hd : DWitness u b v w)
    (hj : (u : ZMod q)*j = 1) (hp : LocalPower p a u v)
    (pass : ∀ t : ZMod q, test n (4*t^13)) :
    test n (coord ((w:ZMod q)*j^13) p a) := by
  obtain ⟨t,ht⟩ := hp
  have he : (w:ZMod q)^2 = 2*(v:ZMod q) - 5^24*(u:ZMod q)^26 := by
    simpa only [Int.cast_sub, Int.cast_mul, Int.cast_pow, Int.cast_ofNat]
      using congrArg (fun i : ℤ => (i:ZMod q)) hd.square
  have h : coord ((w:ZMod q)*j^13) p a = 4*(t*j^2)^13 := by
    calc
      _ = ((w:ZMod q)^2*j^26 + (5^24+2*(2*p-1)*5^23)*((u:ZMod q)*j)^26) * p^a.val := by
        unfold coord
        rw [hj]
        ring
      _ = 2*j^26 * (((v:ZMod q)+(2*p-1)*5^23*(u:ZMod q)^26) * p^a.val) := by
        rw [he]
        ring
      _ = _ := by rw [← ht]; ring
  rw [h]
  exact pass _

private theorem nz79 : (4 : ZMod 79) ≠ 0 := by decide
private theorem nz131 : (4 : ZMod 131) ≠ 0 := by decide
private theorem nz859 : (4 : ZMod 859) ≠ 0 := by decide
theorem sieve79 (hd : DWitness u b v w) (ht : AllLocal a u v) : a=0 ∨ a=2 ∨ a=4 ∨ a=9 ∨ a=11 := by
  have : Fact (Nat.Prime 79) := ⟨by norm_num⟩
  by_cases h : (79:ℤ) ∣ u
  · have hu : (u:ZMod 79) = 0 := (ZMod.intCast_zmod_eq_zero_iff_dvd u 79).mpr h
    exact Or.inl (check79zero a _ (axis_nonzero nz79 hd hu)
      (axis_test hu ht.at79L pass79) (axis_test hu ht.at79R pass79))
  · have cp : IsCoprime ((79:ℕ):ℤ) u :=
      (Nat.prime_iff_prime_int.mp (by norm_num : Nat.Prime 79)).coprime_iff_not_dvd.mpr h
    obtain ⟨j,hj⟩ := inverse cp
    exact check79 a _ (coord_test hd hj ht.at79L pass79) (coord_test hd hj ht.at79R pass79)

theorem sieve131 (hd : DWitness u b v w) (ht : AllLocal a u v) (ha : a=2 ∨ a=4 ∨ a=9 ∨ a=11) : a=4 := by
  have : Fact (Nat.Prime 131) := ⟨by norm_num⟩
  by_cases h : (131:ℤ) ∣ u
  · have hu : (u:ZMod 131) = 0 := (ZMod.intCast_zmod_eq_zero_iff_dvd u 131).mpr h
    exfalso; exact (check131zero a ha _ (axis_nonzero nz131 hd hu)
      (axis_test hu ht.at131L pass131) (axis_test hu ht.at131R pass131))
  · have cp : IsCoprime ((131:ℕ):ℤ) u :=
      (Nat.prime_iff_prime_int.mp (by norm_num : Nat.Prime 131)).coprime_iff_not_dvd.mpr h
    obtain ⟨j,hj⟩ := inverse cp
    exact check131 a ha _ (coord_test hd hj ht.at131L pass131) (coord_test hd hj ht.at131R pass131)

theorem sieve859 (hd : DWitness u b v w) (ht : AllLocal a u v) (ha : a=4) : False := by
  have : Fact (Nat.Prime 859) := ⟨by norm_num⟩
  by_cases h : (859:ℤ) ∣ u
  · have hu : (u:ZMod 859) = 0 := (ZMod.intCast_zmod_eq_zero_iff_dvd u 859).mpr h
    exfalso; exact (check859zero a ha _ (axis_nonzero nz859 hd hu)
      (axis_test hu ht.at859L pass859) (axis_test hu ht.at859R pass859))
  · have cp : IsCoprime ((859:ℕ):ℤ) u :=
      (Nat.prime_iff_prime_int.mp (by norm_num : Nat.Prime 859)).coprime_iff_not_dvd.mpr h
    obtain ⟨j,hj⟩ := inverse cp
    exact check859 a ha _ (coord_test hd hj ht.at859L pass859) (coord_test hd hj ht.at859R pass859)

theorem local_sieve (hd : DWitness u b v w) (ht : AllLocal a u v) : a = 0 :=
  (sieve79 hd ht).resolve_right (fun h => sieve859 hd ht (sieve131 hd ht h))

end F513Twist

namespace F513Twist

open Fermat513
abbrev Golden := QuadraticAlgebra ℤ 1 1
abbrev phi : Golden := QuadraticAlgebra.omega
def alpha (u v : ℤ) : Golden := ⟨(v - 5^23*u^26)/2, 5^23*u^26⟩

variable {q : ℕ} {a : Fin 13} {u b v w : ℤ} {β : Golden}

theorem parity (hd : DWitness u b v w) : (2:ℤ) ∣ v - 5^23*u^26 := by
  have hc : (v:ZMod 2)^2 = 4*(b:ZMod 2)^13 + 5^47*(u:ZMod 2)^52 := by
    simpa only [Int.cast_add, Int.cast_mul, Int.cast_pow, Int.cast_ofNat]
      using congrArg (fun i : ℤ => (i:ZMod 2)) hd.curve
  have hf : ∀ i j k : ZMod 2, i^2 = 4*j^13 + 5^47*k^52 → i - 5^23*k^26 = 0 := by decide +kernel
  apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ 2).mp
  simpa only [Int.cast_sub, Int.cast_mul, Int.cast_pow, Int.cast_ofNat] using hf _ _ _ hc

theorem alpha_trace (hd : DWitness u b v w) : (alpha u v).trace = v := by
  rw [QuadraticAlgebra.trace_def]
  change 2*((v-5^23*u^26)/2)+1*(5^23*u^26) = v
  rw [Int.mul_ediv_cancel' (parity hd)]
  ring

theorem alpha_norm (hd : DWitness u b v w) : (alpha u v).norm = b^13 := by
  have h : (alpha u v).trace^2 = 4*(alpha u v).norm + 5*(alpha u v).im^2 := by
    rw [QuadraticAlgebra.trace_def, QuadraticAlgebra.norm_def]
    ring
  rw [alpha_trace hd, show (alpha u v).im = 5^23*u^26 from rfl] at h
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
    2*alpha u v = (v:Golden) + (2*phi-1)*5^23*(u:Golden)^26 := by
  rw [twice, alpha_trace hd, show (alpha u v).im = 5^23*u^26 from rfl]
  simp only [map_pow, map_mul, map_ofNat, algebraMap_int_eq, Int.coe_castRingHom, mul_assoc]

theorem coprime_bv (hd : DWitness u b v w) : IsCoprime (b^13) v := by
  have h5 : ¬ (5:ℤ) ∣ b := by
    intro h
    have h' := dvd_sub h hd.b5
    rw [sub_sub_cancel] at h'
    exact F513Arithmetic.prime_five.not_isUnit (isUnit_of_dvd_one h')
  have hcp : IsCoprime (b^13) (5^47*u^52) := by
    exact ((F513Arithmetic.prime_five.coprime_iff_not_dvd.mpr h5).symm.pow_right.mul_right
      hd.coprime.symm.pow_right).pow_left
  have hc : IsCoprime (b^13) (v^2) := by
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

theorem specialize (hd : DWitness u b v w) (he : alpha u v * phi^a.val = β^13)
    (p : ZMod q) (hp : p*p = 1+p) : LocalPower p a u v := by
  let f : Golden →ₐ[ℤ] ZMod q := QuadraticAlgebra.lift ⟨p, by simpa using hp⟩
  have hf : f phi = p := by simp [f, phi, QuadraticAlgebra.lift_apply_apply]
  have e : 2*β^13 = ((v:Golden)+(2*phi-1)*5^23*(u:Golden)^26)*phi^a.val := by
    rw [← alpha_twice hd, mul_assoc, he]
  refine ⟨f β, ?_⟩
  simpa only [map_mul, map_add, map_sub, map_ofNat, map_pow, map_intCast, map_one, hf] using
    congrArg f e

theorem global_sieve (hd : DWitness u b v w) (he : alpha u v * phi^a.val = β^13) :
    a = 0 := by
  apply local_sieve hd
  constructor <;> exact specialize hd he _ (by decide)

theorem untwist (hd : DWitness u b v w) : ∃ t : Golden, alpha u v = t^13 := by
  obtain ⟨i,t,ht⟩ := F513Golden.twist _ (alpha_coprime hd) b (alpha_norm hd)
  obtain rfl := global_sieve hd ht
  exact ⟨t,by simpa using ht⟩

end F513Twist
