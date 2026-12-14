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

/-! The ramified fifth-plus-fifth branch. After the quadratic descent and
local twist sieve, the Lucas quotient gives a genus-two point. -/
namespace F511Lucas

def U {R : Type*} [CommSemiring R] (b q : R) : R :=
  11*b^5 + 275*b^4*q^2 + 1925*b^3*q^4 + 5500*b^2*q^6 + 6875*b*q^8 + 3125*q^10

def F (x : ℚ) : ℚ := x^5 + 25*x^4 + 175*x^3 + 500*x^2 + 625*x + 3125/11

theorem q_dvd_eleven {b q u : ℕ} (h11 : 11 ∣ u)
    (he : q * U b q = 5^19 * u^22) : 11 ∣ q := by
  have hp : Nat.Prime 11 := by decide
  have hdiv : 11 ∣ q * U b q := by
    rw [he]
    exact dvd_mul_of_dvd_right (dvd_pow h11 (by decide : (22:ℕ) ≠ 0)) _
  have e : q * U b q = 11 * (q*b^5 + 25*b^4*q^3 + 175*b^3*q^5 +
      500*b^2*q^7 + 625*b*q^9) + 3125*q^11 := by unfold U; ring
  rw [e] at hdiv
  have hq := (Nat.dvd_add_right (dvd_mul_right 11 _)).mp hdiv
  exact hp.dvd_of_dvd_pow ((show Nat.Coprime 11 3125 by decide).dvd_of_dvd_mul_left hq)

theorem extract {b q u : ℕ} (h5 : Nat.Coprime 5 b)
    (hcop : Nat.Coprime u b) (h11 : 11 ∣ u)
    (he : q * U b q = 5^19 * u^22) :
    ∃ r : ℕ, U b q = 11*r^22 := by
  have hq11 := q_dvd_eleven h11 he
  have hq : Nat.Coprime q b := Nat.Coprime.of_dvd_left
    (show q ∣ 5^19 * u^22 by rw [← he]; exact dvd_mul_right _ _)
    ((h5.pow_left 19).mul_left (hcop.pow_left 22))
  obtain ⟨k, hk⟩ := hq11
  let c := 5*b^4*q + 35*b^3*q^3 + 100*b^2*q^5 + 125*b*q^7 + 625*q^8*k
  let W := b^5 + 5*q*c
  have hU : U b q = 11*W := by unfold U W c; rw [hk]; ring
  have hW : Nat.Coprime (5*q) W :=
    (Nat.coprime_add_mul_left_right _ _ _).mpr ((h5.mul_left hq).pow_right 5)
  have hWq : Nat.Coprime q W := Nat.Coprime.of_dvd_left (dvd_mul_left _ _) hW
  have hW5 : Nat.Coprime 5 W := Nat.Coprime.of_dvd_left (dvd_mul_right _ _) hW
  have hW11 : Nat.Coprime 11 W := Nat.Coprime.of_dvd_left ⟨k,hk⟩ hWq
  have hW' : Nat.Coprime W (11*5^3*q) :=
    ((hW11.mul_left (hW5.pow_left 3)).mul_left hWq).symm
  have hpow : W * (11*5^3*q) = (5*u)^22 := by
    calc
      _ = 5^3 * (q * U b q) := by rw [hU]; ring
      _ = _ := by rw [he]; ring
  have hg : IsUnit (gcd W (11*5^3*q)) := by
    change IsUnit (Nat.gcd W (11*5^3*q))
    rw [hW'.gcd_eq_one]
    exact isUnit_one
  obtain ⟨r,hr⟩ := exists_eq_pow_of_mul_eq_pow hg hpow
  exact ⟨r, by rw [hU,hr]⟩

theorem curve {b q r : ℚ} (hq : q ≠ 0) (he : U b q = 11*r^22) :
    (r^11 / q^5)^2 = F (b / q^2) := by
  unfold F
  rw [div_pow, ← pow_mul]
  have h : r^22 = U b q / 11 := by rw [he]; ring
  rw [show (11:ℕ)*2 = 22 by decide, h]
  unfold U
  field_simp
  ring

/-- Difference of powers identity valid in every commutative ring. -/
theorem quadratic_identity {R : Type*} [CommRing R] {x y q : R}
    (hd : (x-y)^2 = 5*q^2) :
    x^11 - y^11 = (x-y) * U (x*y) q := by
  let V (d : R) := 11*(x*y)^5 + 55*(x*y)^4*d + 77*(x*y)^3*d^2 +
                  44*(x*y)^2*d^3 + 11*(x*y)*d^4 + d^5
  calc
    _ = (x-y)*V ((x-y)^2) := by unfold V; ring
    _ = _ := by rw [hd]; unfold V U; ring

/-- A convenient entry point for an algebraic integer and its conjugate. -/
theorem factor_identity {R : Type*} [CommRing R] [IsDomain R] [CharZero R]
    {x y d : R} {b q u : ℤ} (hd : d^2 = 5) (hN : x*y = (b:R))
    (hQ : x-y = (q:R)*d) (hdiff : x^11-y^11 = 5^19*d*(u:R)^22) :
    q * U b q = 5^19 * u^22 := by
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
    (hc : IsCoprime u b) (hu : u ≠ 0) (h11 : (11:ℤ) ∣ u)
    (he : q * U b q = 5^19 * u^22) :
    0 < q ∧ ∃ r : ℕ, U b q = 11*(r:ℤ)^22 := by
  have hU : 0 < U b q := by unfold U; positivity
  have hq : 0 < q := by
    have h0 : 0 < q * U b q := by rw [he]; positivity
    exact pos_of_mul_pos_left h0 hU.le
  refine ⟨hq, ?_⟩
  have h5 : IsCoprime 5 b := by
    obtain ⟨n,hn⟩ := hb5
    exact ⟨-n, 1, by rw [neg_mul, mul_comm n, ← hn]; ring⟩
  have hu11 : 11 ∣ u.natAbs := Int.natAbs_dvd_natAbs.mpr h11
  have he' : q.natAbs * U b.natAbs q.natAbs = 5^19*u.natAbs^22 := by
    apply (Nat.cast_injective (R := ℤ))
    simp only [U, Nat.cast_add, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat,
      Int.natAbs_of_nonneg hq.le, Int.natAbs_of_nonneg hb.le, Int.natCast_natAbs,
      Even.pow_abs (by decide : Even 22)]
    exact he
  obtain ⟨r,hr⟩ := extract (Int.isCoprime_iff_nat_coprime.mp h5)
    (Int.isCoprime_iff_nat_coprime.mp hc) hu11 he'
  refine ⟨r, ?_⟩
  simpa only [U, Nat.cast_add, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat,
    Int.natAbs_of_nonneg hq.le, Int.natAbs_of_nonneg hb.le] using congrArg (fun a : ℕ => (a:ℤ)) hr

theorem reduce {b q u : ℤ} (hb : 0 < b) (hb5 : (5:ℤ) ∣ b-1)
    (hc : IsCoprime u b) (hu : u ≠ 0) (h11 : (11:ℤ) ∣ u)
    (he : q * U b q = 5^19 * u^22) :
    ∃ X Y : ℚ, 0 < X ∧ Y^2 = F X := by
  obtain ⟨hq,r,hr⟩ := extract_int hb hb5 hc hu h11 he
  refine ⟨(b:ℚ)/q^2,(r:ℚ)^11/q^5,by positivity,curve (by positivity) ?_⟩
  simpa only [U, Int.cast_add, Int.cast_mul, Int.cast_pow, Int.cast_ofNat,
    Int.cast_natCast] using congrArg (fun a : ℤ => (a:ℚ)) hr

end F511Lucas
