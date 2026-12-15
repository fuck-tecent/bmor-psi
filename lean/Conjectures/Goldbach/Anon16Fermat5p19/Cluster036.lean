import Conjectures.Goldbach.Anon16Fermat5p19.Cluster035
import Mathlib.Algebra.QuadraticAlgebra.Basic
import Mathlib.RingTheory.IntegralDomain
import Mathlib.RingTheory.Int.Basic
import Mathlib.Data.Nat.Prime.Int
import Mathlib.RingTheory.Coprime.Lemmas
import Mathlib.Algebra.GCDMonoid.Nat
import Mathlib.Data.Rat.Lemmas
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum

section
namespace F519Twist

open Fermat519
abbrev Golden := QuadraticAlgebra ℤ 1 1
abbrev phi : Golden := QuadraticAlgebra.omega
def alpha (u v : ℤ) : Golden := ⟨(v - 5^35*u^38)/2, 5^35*u^38⟩

variable {q : ℕ} {a : Fin 19} {u b v w : ℤ} {β : Golden}

theorem parity (hd : DWitness u b v w) : (2:ℤ) ∣ v - 5^35*u^38 := by
  have hc : (v:ZMod 2)^2 = 4*(b:ZMod 2)^19 + 5^71*(u:ZMod 2)^76 := by
    simpa only [Int.cast_add, Int.cast_mul, Int.cast_pow, Int.cast_ofNat]
      using congrArg (fun i : ℤ => (i:ZMod 2)) hd.curve
  have hf : ∀ i j k : ZMod 2, i^2 = 4*j^19 + 5^71*k^76 → i - 5^35*k^38 = 0 := by decide +kernel
  apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ 2).mp
  simpa only [Int.cast_sub, Int.cast_mul, Int.cast_pow, Int.cast_ofNat] using hf _ _ _ hc

theorem alpha_trace (hd : DWitness u b v w) : (alpha u v).trace = v := by
  rw [QuadraticAlgebra.trace_def]
  change 2*((v-5^35*u^38)/2)+1*(5^35*u^38) = v
  rw [Int.mul_ediv_cancel' (parity hd)]
  ring

theorem alpha_norm (hd : DWitness u b v w) : (alpha u v).norm = b^19 := by
  have h : (alpha u v).trace^2 = 4*(alpha u v).norm + 5*(alpha u v).im^2 := by
    rw [QuadraticAlgebra.trace_def, QuadraticAlgebra.norm_def]
    ring
  rw [alpha_trace hd, show (alpha u v).im = 5^35*u^38 from rfl] at h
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
    2*alpha u v = (v:Golden) + (2*phi-1)*5^35*(u:Golden)^38 := by
  rw [twice, alpha_trace hd, show (alpha u v).im = 5^35*u^38 from rfl]
  simp only [map_pow, map_mul, map_ofNat, algebraMap_int_eq, Int.coe_castRingHom, mul_assoc]

theorem coprime_bv (hd : DWitness u b v w) : IsCoprime (b^19) v := by
  have h5 : ¬ (5:ℤ) ∣ b := by
    intro h
    have h' := dvd_sub h hd.b5
    rw [sub_sub_cancel] at h'
    exact F519Arithmetic.prime_five.not_isUnit (isUnit_of_dvd_one h')
  have hcp : IsCoprime (b^19) (5^71*u^76) := by
    exact ((F519Arithmetic.prime_five.coprime_iff_not_dvd.mpr h5).symm.pow_right.mul_right
      hd.coprime.symm.pow_right).pow_left
  have hc : IsCoprime (b^19) (v^2) := by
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

theorem specialize (hd : DWitness u b v w) (he : alpha u v * phi^a.val = β^19)
    (p : ZMod q) (hp : p*p = 1+p) : LocalPower p a u v := by
  let f : Golden →ₐ[ℤ] ZMod q := QuadraticAlgebra.lift ⟨p, by simpa using hp⟩
  have hf : f phi = p := by simp [f, phi, QuadraticAlgebra.lift_apply_apply]
  have e : 2*β^19 = ((v:Golden)+(2*phi-1)*5^35*(u:Golden)^38)*phi^a.val := by
    rw [← alpha_twice hd, mul_assoc, he]
  refine ⟨f β, ?_⟩
  simpa only [map_mul, map_add, map_sub, map_ofNat, map_pow, map_intCast, map_one, hf] using
    congrArg f e

theorem global_sieve (hd : DWitness u b v w) (he : alpha u v * phi^a.val = β^19) :
    a = 0 ∧ (19:ℤ) ∣ u ∧ (571:ℤ) ∣ u := by
  apply local_sieve hd
  constructor <;> exact specialize hd he _ (by decide)

abbrev Extract : Prop := ∀ x : Golden, IsCoprime x (star x) →
  ∀ m : ℤ, x.norm = m^19 → ∃ (i : Fin 19) (t : Golden), x * phi^i.val = t^19

theorem untwist (extract : Extract) (hd : DWitness u b v w) :
    (19:ℤ) ∣ u ∧ ∃ t : Golden, alpha u v = t^19 := by
  obtain ⟨i,t,ht⟩ := extract _ (alpha_coprime hd) b (alpha_norm hd)
  obtain ⟨rfl,hu,_⟩ := global_sieve hd ht
  exact ⟨hu,t,by simpa using ht⟩

theorem no_twist (hd : DWitness u b v w) :
    (19:ℤ) ∣ u ∧ ∃ t : Golden, alpha u v = t^19 :=
  untwist F519Golden.twist hd

theorem aux571 (hd : DWitness u b v w) : (571:ℤ) ∣ u := by
  obtain ⟨_,t,ht⟩ := no_twist hd
  exact (global_sieve (a := 0) (β := t) hd (by simpa using ht)).2.2

end F519Twist
end

section
/-! The ramified fifth-plus-fifth branch. After the quadratic descent and
local twist sieve, the Lucas quotient gives a genus-four point. -/
namespace F519Lucas

def U {R : Type*} [CommSemiring R] (b q : R) : R :=
  19*b^9 + 1425*b^8*q^2 + 31350*b^7*q^4 + 313500*b^6*q^6 + 1698125*b^5*q^8 + 5403125*b^4*q^10 + 10390625*b^3*q^12 + 11875000*b^2*q^14 + 7421875*b*q^16 + 1953125*q^18

def F (x : ℚ) : ℚ := x^9 + 75*x^8 + 1650*x^7 + 16500*x^6 + 89375*x^5 + 284375*x^4 + 546875*x^3 + 625000*x^2 + 390625*x + 1953125/19

theorem q_dvd_nineteen {b q u : ℕ} (h19 : 19 ∣ u)
    (he : q * U b q = 5^35 * u^38) : 19 ∣ q := by
  have hp : Nat.Prime 19 := by decide
  have hdiv : 19 ∣ q * U b q := by
    rw [he]
    exact dvd_mul_of_dvd_right (dvd_pow h19 (by decide : (38:ℕ) ≠ 0)) _
  have e : q * U b q = 19 * (1*b^9*q^1 + 75*b^8*q^3 + 1650*b^7*q^5 + 16500*b^6*q^7 + 89375*b^5*q^9 + 284375*b^4*q^11 + 546875*b^3*q^13 + 625000*b^2*q^15 + 390625*b^1*q^17) + 1953125*q^19 := by unfold U; ring
  rw [e] at hdiv
  have hq := (Nat.dvd_add_right (dvd_mul_right 19 _)).mp hdiv
  exact hp.dvd_of_dvd_pow ((show Nat.Coprime 19 1953125 by decide).dvd_of_dvd_mul_left hq)

set_option maxHeartbeats 800000 in
theorem extract {b q u : ℕ} (h5 : Nat.Coprime 5 b)
    (hcop : Nat.Coprime u b) (h19 : 19 ∣ u)
    (he : q * U b q = 5^35 * u^38) :
    ∃ r : ℕ, U b q = 19*r^38 := by
  have hq19 := q_dvd_nineteen h19 he
  have hq : Nat.Coprime q b := Nat.Coprime.of_dvd_left
    (show q ∣ 5^35 * u^38 by rw [← he]; exact dvd_mul_right _ _)
    ((h5.pow_left 35).mul_left (hcop.pow_left 38))
  obtain ⟨k, hk⟩ := hq19
  let c := 15*b^8*q^1 + 330*b^7*q^3 + 3300*b^6*q^5 + 17875*b^5*q^7 + 56875*b^4*q^9 + 109375*b^3*q^11 + 125000*b^2*q^13 + 78125*b^1*q^15 + 390625*q^16*k
  let W := b^9 + 5*q*c
  have hU : U b q = 19*W := by unfold U W c; rw [hk]; ring
  have hW : Nat.Coprime (5*q) W :=
    (Nat.coprime_add_mul_left_right _ _ _).mpr ((h5.mul_left hq).pow_right 9)
  have hWq : Nat.Coprime q W := Nat.Coprime.of_dvd_left (dvd_mul_left _ _) hW
  have hW5 : Nat.Coprime 5 W := Nat.Coprime.of_dvd_left (dvd_mul_right _ _) hW
  have hW19 : Nat.Coprime 19 W := Nat.Coprime.of_dvd_left ⟨k,hk⟩ hWq
  have hW' : Nat.Coprime W (19*5^3*q) :=
    ((hW19.mul_left (hW5.pow_left 3)).mul_left hWq).symm
  have hpow : W * (19*5^3*q) = (5*u)^38 := by
    calc
      _ = 5^3 * (q * U b q) := by rw [hU]; ring
      _ = _ := by rw [he]; ring
  have hg : IsUnit (gcd W (19*5^3*q)) := by
    change IsUnit (Nat.gcd W (19*5^3*q))
    rw [hW'.gcd_eq_one]
    exact isUnit_one
  obtain ⟨r,hr⟩ := exists_eq_pow_of_mul_eq_pow hg hpow
  exact ⟨r, by rw [hU,hr]⟩

theorem curve {b q r : ℚ} (hq : q ≠ 0) (he : U b q = 19*r^38) :
    (r^19 / q^9)^2 = F (b / q^2) := by
  unfold F
  rw [div_pow, ← pow_mul]
  have h : r^38 = U b q / 19 := by rw [he]; ring
  rw [show (19:ℕ)*2 = 38 by decide, h]
  unfold U
  field_simp
  ring

/- Difference of powers identity valid in every commutative ring. -/
set_option maxHeartbeats 1700000 in
theorem quadratic_identity {R : Type*} [CommRing R] {x y q : R}
    (hd : (x-y)^2 = 5*q^2) :
    x^19 - y^19 = (x-y) * U (x*y) q := by
  let V (d : R) := 19*(x*y)^9*d^0 + 285*(x*y)^8*d^1 + 1254*(x*y)^7*d^2 + 2508*(x*y)^6*d^3 + 2717*(x*y)^5*d^4 + 1729*(x*y)^4*d^5 + 665*(x*y)^3*d^6 + 152*(x*y)^2*d^7 + 19*(x*y)^1*d^8 + 1*(x*y)^0*d^9
  calc
    _ = (x-y)*V ((x-y)^2) := by unfold V; ring
    _ = _ := by rw [hd]; unfold V U; ring

/-- A convenient entry point for an algebraic integer and its conjugate. -/
theorem factor_identity {R : Type*} [CommRing R] [IsDomain R] [CharZero R]
    {x y d : R} {b q u : ℤ} (hd : d^2 = 5) (hN : x*y = (b:R))
    (hQ : x-y = (q:R)*d) (hdiff : x^19-y^19 = 5^35*d*(u:R)^38) :
    q * U b q = 5^35 * u^38 := by
  have h0 : d ≠ 0 := by
    intro e
    rw [e] at hd
    norm_num at hd
  have hsq : (x-y)^2 = 5*(q:R)^2 := by rw [hQ, mul_pow, hd, mul_comm]
  have he := quadratic_identity hsq
  rw [hN, hdiff, hQ] at he
  apply (Int.cast_injective (α := R))
  apply mul_right_cancel₀ h0
  simp only [U, Int.cast_add, Int.cast_mul, Int.cast_pow, Int.cast_ofNat]
  calc
    _ = (q:R)*d*U (b:R) (q:R) := by unfold U; ring
    _ = _ := he.symm
    _ = _ := by ring

theorem extract_int {b q u : ℤ} (hb : 0 < b) (hb5 : (5:ℤ) ∣ b-1)
    (hc : IsCoprime u b) (hu : u ≠ 0) (h19 : (19:ℤ) ∣ u)
    (he : q * U b q = 5^35 * u^38) :
    0 < q ∧ ∃ r : ℕ, U b q = 19*(r:ℤ)^38 := by
  have hU : 0 < U b q := by unfold U; positivity
  have hq : 0 < q := by
    have h0 : 0 < q * U b q := by rw [he]; positivity
    exact pos_of_mul_pos_left h0 hU.le
  refine ⟨hq, ?_⟩
  have h5 : IsCoprime 5 b := by
    obtain ⟨n,hn⟩ := hb5
    exact ⟨-n, 1, by rw [neg_mul, mul_comm n, ← hn]; ring⟩
  have hu19 : 19 ∣ u.natAbs := Int.natAbs_dvd_natAbs.mpr h19
  have he' : q.natAbs * U b.natAbs q.natAbs = 5^35*u.natAbs^38 := by
    apply (Nat.cast_injective (R := ℤ))
    simp only [U, Nat.cast_add, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat,
      Int.natAbs_of_nonneg hq.le, Int.natAbs_of_nonneg hb.le, Int.natCast_natAbs,
      Even.pow_abs (by decide : Even 38)]
    exact he
  obtain ⟨r,hr⟩ := extract (Int.isCoprime_iff_nat_coprime.mp h5)
    (Int.isCoprime_iff_nat_coprime.mp hc) hu19 he'
  refine ⟨r, ?_⟩
  simpa only [U, Nat.cast_add, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat,
    Int.natAbs_of_nonneg hq.le, Int.natAbs_of_nonneg hb.le] using congrArg (fun a : ℕ => (a:ℤ)) hr

theorem reduce {b q u : ℤ} (hb : 0 < b) (hb5 : (5:ℤ) ∣ b-1)
    (hc : IsCoprime u b) (hu : u ≠ 0) (h19 : (19:ℤ) ∣ u)
    (he : q * U b q = 5^35 * u^38) :
    ∃ X Y : ℚ, 0 < X ∧ Y^2 = F X := by
  obtain ⟨hq,r,hr⟩ := extract_int hb hb5 hc hu h19 he
  refine ⟨(b:ℚ)/q^2,(r:ℚ)^19/q^9,by positivity,curve (by positivity) ?_⟩
  simpa only [U, Int.cast_add, Int.cast_mul, Int.cast_pow, Int.cast_ofNat,
    Int.cast_natCast] using congrArg (fun a : ℤ => (a:ℚ)) hr

end F519Lucas
end

section
namespace F519Twist

open Fermat519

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

theorem norm_root (hd : DWitness u b v w) (he : alpha u v = β^19) :
    β * star β = (b:Golden) := by
  have h : β.norm = b := by
    apply Odd.pow_injective (by decide : Odd 19)
    dsimp only
    rw [← map_pow, ← he, alpha_norm hd]
  rw [← QuadraticAlgebra.algebraMap_norm_eq_mul_star, h, algebraMap_int_eq, Int.coe_castRingHom]

theorem diff_root (he : alpha u v = β^19) :
    β^19-(star β)^19 = 5^35*(2*phi-1)*(u:Golden)^38 := by
  rw [← star_pow, ← he, conjugate, show (alpha u v).im = 5^35*u^38 from rfl]
  rw [Int.cast_mul, Int.cast_pow, Int.cast_pow, Int.cast_ofNat]
  ring

theorem to_lucas (hd : DWitness u b v w) :
    (19:ℤ) ∣ u ∧ ∃ q : ℤ, q * F519Lucas.U b q = 5^35*u^38 := by
  obtain ⟨hu,t,ht⟩ := no_twist hd
  exact ⟨hu,t.im,F519Lucas.factor_identity sqrt5 (norm_root hd ht) (conjugate t) (diff_root ht)⟩

theorem to_genus_four (hd : DWitness u b v w) :
    ∃ X Y : ℚ, 0 < X ∧ Y^2 = F519Lucas.F X := by
  obtain ⟨hu,q,hq⟩ := to_lucas hd
  exact F519Lucas.reduce hd.bpos hd.b5 hd.coprime hd.nz hu hq

abbrev GenusFour : Prop := ∀ X Y : ℚ, 0 < X → Y^2 ≠ F519Lucas.F X

theorem exclude_ramified (hG : GenusFour) : NoRamified := by
  apply from_D_integral
  intro u b v w hd
  obtain ⟨X,Y,hX,hY⟩ := to_genus_four hd
  exact hG _ _ hX hY

end F519Twist
end
