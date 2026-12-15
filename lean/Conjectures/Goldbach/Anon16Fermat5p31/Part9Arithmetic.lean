import Mathlib
import Conjectures.Goldbach.Anon16Fermat5p11.Part022

/- Arithmetic reduction following the verified exponent-eleven module, Part022.
   The quartic factor, common-divisor bound and curve identity are shared. -/

namespace Fermat531

open F511Arithmetic

variable {x y z : ℤ}

theorem coprime_xy (hg : Nat.gcd (Nat.gcd x.natAbs y.natAbs) z.natAbs = 1)
    (he : x^5 + y^5 = z^31) : IsCoprime x y := by
  apply Int.isCoprime_iff_gcd_eq_one.mpr
  change Nat.Coprime x.natAbs y.natAbs
  apply Nat.coprime_of_dvd'
  intro p hp hpx hpy
  have hd : (p : ℤ) ∣ z^31 := by
    rw [← he]
    exact dvd_add (dvd_pow (Int.natCast_dvd.mpr hpx) (by decide))
      (dvd_pow (Int.natCast_dvd.mpr hpy) (by decide))
  have hpz := (Nat.prime_iff_prime_int.mp hp).dvd_of_dvd_pow hd
  rw [← hg]
  exact Nat.dvd_gcd (Nat.dvd_gcd hpx hpy) (Int.natCast_dvd.mp hpz)

theorem pow_of_product {u v w : ℤ} (hc : IsCoprime u v)
    (he : u*v = w^31) : ∃ a : ℤ, u = a^31 := by
  have hg : IsUnit (gcd u.natAbs v.natAbs) := by
    change IsUnit (Int.gcd u v)
    rw [Int.isCoprime_iff_gcd_eq_one.mp hc]
    exact isUnit_one
  have he' : u.natAbs * v.natAbs = w.natAbs^31 := by
    rw [← Int.natAbs_mul, he, Int.natAbs_pow]
  obtain ⟨a, ha⟩ := exists_eq_pow_of_mul_eq_pow hg he'
  rcases Int.natAbs_eq_iff.mp ha with hu|hu
  · exact ⟨a, by simpa only [Nat.cast_pow] using hu⟩
  · exact ⟨-(a : ℤ), by rw [hu, Nat.cast_pow]; ring⟩

theorem sum_ne_zero (hne : x*y*z ≠ 0) (he : x^5 + y^5 = z^31) : x+y ≠ 0 := by
  have h : (x+y) * H x y ≠ 0 := by
    rw [factor, he]
    exact pow_ne_zero 31 (right_ne_zero_of_mul hne)
  exact left_ne_zero_of_mul h

private theorem coprime_quartic (hc : IsCoprime x y) (h5 : ¬ (5:ℤ) ∣ x+y) :
    IsCoprime (x+y) (H x y) := by
  apply Int.isCoprime_iff_gcd_eq_one.mpr
  have hs := Int.gcd_dvd_left (x+y) (H x y)
  have hh := Int.gcd_dvd_right (x+y) (H x y)
  have hd := Int.natCast_dvd_ofNat.mp (common_dvd_five hc hs hh)
  rcases (Nat.dvd_prime (by decide : Nat.Prime 5)).mp hd with h|h
  · exact h
  · rw [h] at hs
    exact False.elim (h5 hs)

private theorem on_curve {a b x y : ℚ} (ha : a ≠ 0)
    (hs : x + y = a^31) (hh : Fermat511.H5 x y = b^31) :
    5 * ((x^2 + y^2) / a^62)^2 = 4 * (b / a^4)^31 + 1 := by
  have h := Fermat511.h5_id x y
  rw [hs, hh] at h
  field_simp [ha]
  linear_combination h

private theorem nontrivial {a b x y : ℚ} (ha : a ≠ 0) (hxy : x*y ≠ 0)
    (hs : x + y = a^31) (hh : Fermat511.H5 x y = b^31) : b / a^4 ≠ 1 := by
  intro hu
  have hb : b = a^4 := by simpa using (div_eq_iff (pow_ne_zero 4 ha)).1 hu
  have h := Fermat511.h5_id x y
  rw [hs, hh, hb] at h
  have he : (x^2 + y^2)^2 = ((x+y)^2)^2 := by
    rw [hs]
    linear_combination h / 5
  have heq : x^2 + y^2 = (x+y)^2 :=
    (sq_eq_sq_iff_eq_or_eq_neg.mp he).elim id (fun h => by nlinarith [sq_nonneg (x+y)])
  exact hxy (by nlinarith [heq])

theorem noUnramified (curve : ∀ u v : ℚ, 5*v^2 = 4*u^31 + 1 → u = 1)
    {x y z : ℤ} (hg : Nat.gcd (Nat.gcd x.natAbs y.natAbs) z.natAbs = 1)
    (hne : x*y*z ≠ 0) (he : x^5 + y^5 = z^31) (h5 : ¬ (5:ℤ) ∣ x+y) : False := by
  have hc := coprime_quartic (Fermat531.coprime_xy hg he) h5
  have hp := (factor x y).trans he
  obtain ⟨a, ha⟩ := pow_of_product hc hp
  obtain ⟨b, hb⟩ := pow_of_product hc.symm ((mul_comm _ _).trans hp)
  have ha0 : a ≠ 0 := by
    intro h
    apply sum_ne_zero hne he
    simpa [h] using ha
  have haQ : (a : ℚ) ≠ 0 := by exact_mod_cast ha0
  have hsQ : (x : ℚ) + (y : ℚ) = (a : ℚ)^31 := by exact_mod_cast ha
  have hhQ : Fermat511.H5 (x : ℚ) (y : ℚ) = (b : ℚ)^31 := by
    rw [Fermat511.H5_cast]
    exact_mod_cast hb
  have hxy : (x : ℚ)*(y : ℚ) ≠ 0 := by exact_mod_cast left_ne_zero_of_mul hne
  exact nontrivial haQ hxy hsQ hhQ (curve _ _ (on_curve haQ hsQ hhQ))

end Fermat531

/- The ramified map follows Dahmen–Siksek, Lemma 3.10, and
   bangbangcow's Anon16Fermat5p11.Part022. -/
namespace Fermat531

open F511Arithmetic Fermat511

theorem ramified_map {x y a b : ℚ} (ha : a ≠ 0)
    (hs : 5 * (x+y) = a^31) (hh : H5 x y = 5 * b^31) :
    ((5 : ℚ)^31 * (x^2 + y^2) / a^62)^2 =
      4 * (25 * b / a^4)^31 + 5^57 := by
  have hs' : x + y = a^31 / 5 := (eq_div_iff (by norm_num)).2 (by linear_combination hs)
  have h := h5_id x y
  rw [hs', hh] at h
  field_simp [ha]
  linear_combination (5 : ℚ)^61 * h

theorem noRamified (hD : ∀ u v : ℚ, v^2 = 4*u^31 + 5^57 → False)
    {x y z : ℤ} (hg : Nat.gcd (Nat.gcd x.natAbs y.natAbs) z.natAbs = 1)
    (hne : x*y*z ≠ 0) (he : x^5 + y^5 = z^31) (h5 : (5:ℤ) ∣ x+y) : False := by
  obtain ⟨k, hk, hc⟩ := rebalance (Fermat531.coprime_xy hg he) h5
  have hp : 5*(x+y)*k = z^31 := by
    rw [← he, ← factor, hk]
    ring
  obtain ⟨a, ha⟩ := pow_of_product hc hp
  obtain ⟨b, hb⟩ := pow_of_product hc.symm ((mul_comm _ _).trans hp)
  have ha0 : a ≠ 0 := by
    intro h
    apply sum_ne_zero hne he
    simpa [h] using ha
  have hQ : H5 (x : ℚ) (y : ℚ) = 5 * (b : ℚ)^31 := by
    rw [H5_cast]
    exact_mod_cast hk.trans (congrArg (5 * ·) hb)
  exact hD _ _ (Fermat531.ramified_map (a := (a : ℚ))
    (by exact_mod_cast ha0) (by exact_mod_cast ha) hQ)

end Fermat531

