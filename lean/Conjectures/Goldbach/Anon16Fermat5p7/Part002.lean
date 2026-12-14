import Mathlib.Tactic
import Mathlib.Data.Nat.Prime.Int
import Mathlib.RingTheory.Coprime.Lemmas

namespace F57Arithmetic

def H (x y : ℤ) : ℤ := x^4 - x^3*y + x^2*y^2 - x*y^3 + y^4

theorem factor (x y : ℤ) : (x + y) * H x y = x^5 + y^5 := by
  unfold H
  ring

theorem curve (x y : ℤ) : 5*(x^2+y^2)^2 = 4*H x y + (x+y)^4 := by
  unfold H
  ring

variable {x y z : ℤ}

theorem coprime_xy (hprim : Nat.gcd (Nat.gcd x.natAbs y.natAbs) z.natAbs = 1)
    (he : x^5 + y^5 = z^7) : IsCoprime x y := by
  apply Int.isCoprime_iff_gcd_eq_one.mpr
  change Nat.Coprime x.natAbs y.natAbs
  apply Nat.coprime_of_dvd'
  intro p hp hpx hpy
  have hpz7 : (p : ℤ) ∣ z^7 := by
    rw [← he]
    exact dvd_add (dvd_pow (Int.natCast_dvd.mpr hpx) (by decide))
      (dvd_pow (Int.natCast_dvd.mpr hpy) (by decide))
  have hpz := (Nat.prime_iff_prime_int.mp hp).dvd_of_dvd_pow hpz7
  rw [← hprim]
  exact Nat.dvd_gcd (Nat.dvd_gcd hpx hpy) (Int.natCast_dvd.mp hpz)

theorem coprime_sum_y (hxy : IsCoprime x y) : IsCoprime (x+y) y := by
  simpa only [mul_one] using hxy.add_mul_left_left 1

theorem common_dvd_five (hxy : IsCoprime x y) {d : ℤ}
    (hs : d ∣ x+y) (hh : d ∣ H x y) : d ∣ 5 := by
  have hdy : IsCoprime d (y^4) :=
    ((coprime_sum_y hxy).of_isCoprime_of_dvd_left hs).pow_right
  apply hdy.dvd_of_dvd_mul_right
  have h : H x y - (x+y)*(x^3 - 2*x^2*y + 3*x*y^2 - 4*y^3) = 5*y^4 := by
    unfold H
    ring
  rw [← h]
  exact dvd_sub hh (dvd_mul_of_dvd_left hs _)

private theorem prime_five : Prime (5 : ℤ) :=
  Nat.prime_iff_prime_int.mp (by decide : Nat.Prime 5)

theorem five_dvd_sum (he : x^5+y^5 = z^7) (hz : (5 : ℤ) ∣ z) : (5 : ℤ) ∣ x+y := by
  have hp : (5 : ℤ) ∣ (x+y)*H x y := by
    rw [factor, he]
    exact dvd_pow hz (by decide)
  rcases prime_five.dvd_or_dvd hp with hs|hh
  · exact hs
  · apply prime_five.dvd_of_dvd_pow (n := 4)
    have h : (x+y)^4 = H x y + 5*(x^3*y + x^2*y^2 + x*y^3) := by
      unfold H
      ring
    rw [h]
    exact dvd_add hh (dvd_mul_right _ _)

private theorem coprime_of_common_five {u v : ℤ} (h : ¬ (5 : ℤ) ∣ u ∨ ¬ (5 : ℤ) ∣ v)
    (hd : ∀ d : ℤ, d ∣ u → d ∣ v → d ∣ 5) : IsCoprime u v := by
  apply Int.isCoprime_iff_gcd_eq_one.mpr
  have hu := Int.gcd_dvd_left u v
  have hv := Int.gcd_dvd_right u v
  have hd5 : u.gcd v ∣ 5 := Int.natCast_dvd_ofNat.mp (hd _ hu hv)
  rcases (Nat.dvd_prime (by decide : Nat.Prime 5)).mp hd5 with he|he
  · exact he
  · rw [he] at hu hv
    exact False.elim (h.elim (fun h' => h' hu) (fun h' => h' hv))

theorem coprime_factors (hxy : IsCoprime x y) (he : x^5+y^5 = z^7)
    (hz : ¬ (5 : ℤ) ∣ z) : IsCoprime (x+y) (H x y) := by
  apply coprime_of_common_five _ (fun _ => common_dvd_five hxy)
  left
  intro hs
  apply hz
  apply prime_five.dvd_of_dvd_pow (n := 7)
  rw [← he, ← factor]
  exact dvd_mul_of_dvd_left hs _

theorem rebalance (hxy : IsCoprime x y) (hs : (5 : ℤ) ∣ x+y) :
    ∃ k : ℤ, H x y = 5*k ∧ IsCoprime (5*(x+y)) k := by
  have hy : ¬ (5 : ℤ) ∣ y := fun h =>
    prime_five.not_isUnit ((coprime_sum_y hxy).isUnit_of_dvd' hs h)
  obtain ⟨t, ht⟩ := hs
  let w := t * (25*t^3 - 25*t^2*y + 10*t*y^2 - 2*y^3)
  let k := y^4 + 5*w
  have hk : H x y = 5*k := by
    have hx : x = 5*t-y := by omega
    dsimp only [H, k, w]
    rw [hx]
    ring
  have hk5 : ¬ (5 : ℤ) ∣ k := by
    intro h
    have hy4 : (5 : ℤ) ∣ y^4 := by
      have hi : k - 5*w = y^4 := by dsimp only [k]; ring
      rw [← hi]
      exact dvd_sub h (dvd_mul_right _ _)
    exact hy (prime_five.dvd_of_dvd_pow hy4)
  refine ⟨k, hk, (prime_five.coprime_iff_not_dvd.mpr hk5).mul_left ?_⟩
  apply coprime_of_common_five (Or.inr hk5)
  intro d hds hdk
  apply common_dvd_five hxy hds
  rw [hk]
  exact dvd_mul_of_dvd_right hdk _

theorem seventh_of_product {u v w : ℤ} (hc : IsCoprime u v)
    (he : u*v = w^7) : ∃ a : ℤ, u = a^7 := by
  have hc' : Nat.gcd u.natAbs v.natAbs = 1 := Int.isCoprime_iff_gcd_eq_one.mp hc
  have hg : IsUnit (gcd u.natAbs v.natAbs) := by
    change IsUnit (Nat.gcd u.natAbs v.natAbs)
    rw [hc']
    exact isUnit_one
  have he' : u.natAbs * v.natAbs = w.natAbs^7 := by
    rw [← Int.natAbs_mul, he, Int.natAbs_pow]
  obtain ⟨a, ha⟩ := exists_eq_pow_of_mul_eq_pow hg he'
  rcases Int.natAbs_eq_iff.mp ha with hu|hu
  · exact ⟨a, by simpa only [Nat.cast_pow] using hu⟩
  · refine ⟨-(a : ℤ), ?_⟩
    rw [hu, Nat.cast_pow]
    ring

theorem split (hprim : Nat.gcd (Nat.gcd x.natAbs y.natAbs) z.natAbs = 1)
    (he : x^5 + y^5 = z^7) :
    (¬ (5 : ℤ) ∣ z ∧ ∃ a b : ℤ, x+y = a^7 ∧ H x y = b^7) ∨
    ((5 : ℤ) ∣ z ∧ ∃ a b : ℤ, 5*(x+y) = a^7 ∧ H x y = 5*b^7) := by
  have hxy := coprime_xy hprim he
  have hf := (factor x y).trans he
  by_cases hz : (5 : ℤ) ∣ z
  · obtain ⟨k, hk, hc⟩ := rebalance hxy (five_dvd_sum he hz)
    have hp : 5*(x+y)*k = z^7 := by
      rw [← hf, hk]
      ring
    obtain ⟨a, ha⟩ := seventh_of_product hc hp
    obtain ⟨b, hb⟩ := seventh_of_product hc.symm ((mul_comm _ _).trans hp)
    exact Or.inr ⟨hz, a, b, ha, hk.trans (congrArg (5 * ·) hb)⟩
  · have hc := coprime_factors hxy he hz
    obtain ⟨a, ha⟩ := seventh_of_product hc hf
    obtain ⟨b, hb⟩ := seventh_of_product hc.symm ((mul_comm _ _).trans hf)
    exact Or.inl ⟨hz, a, b, ha, hb⟩

end F57Arithmetic
