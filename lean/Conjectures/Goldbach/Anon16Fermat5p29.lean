import Conjectures.Goldbach.Anon16Fermat5p29.Part8Halving
import Conjectures.Goldbach.Anon16Fermat5p11.Part022

/- Arithmetic reduction following the verified exponent-eleven module, Part022.
   The quartic factor, common-divisor bound and curve identity are shared. -/

namespace Fermat529

open F511Arithmetic

variable {x y z : ℤ}

theorem coprime_xy (hg : Nat.gcd (Nat.gcd x.natAbs y.natAbs) z.natAbs = 1)
    (he : x^5 + y^5 = z^29) : IsCoprime x y := by
  apply Int.isCoprime_iff_gcd_eq_one.mpr
  change Nat.Coprime x.natAbs y.natAbs
  apply Nat.coprime_of_dvd'
  intro p hp hpx hpy
  have hd : (p : ℤ) ∣ z^29 := by
    rw [← he]
    exact dvd_add (dvd_pow (Int.natCast_dvd.mpr hpx) (by decide))
      (dvd_pow (Int.natCast_dvd.mpr hpy) (by decide))
  have hpz := (Nat.prime_iff_prime_int.mp hp).dvd_of_dvd_pow hd
  rw [← hg]
  exact Nat.dvd_gcd (Nat.dvd_gcd hpx hpy) (Int.natCast_dvd.mp hpz)

theorem pow_of_product {u v w : ℤ} (hc : IsCoprime u v)
    (he : u*v = w^29) : ∃ a : ℤ, u = a^29 := by
  have hg : IsUnit (gcd u.natAbs v.natAbs) := by
    change IsUnit (Int.gcd u v)
    rw [Int.isCoprime_iff_gcd_eq_one.mp hc]
    exact isUnit_one
  have he' : u.natAbs * v.natAbs = w.natAbs^29 := by
    rw [← Int.natAbs_mul, he, Int.natAbs_pow]
  obtain ⟨a, ha⟩ := exists_eq_pow_of_mul_eq_pow hg he'
  rcases Int.natAbs_eq_iff.mp ha with hu|hu
  · exact ⟨a, by simpa only [Nat.cast_pow] using hu⟩
  · exact ⟨-(a : ℤ), by rw [hu, Nat.cast_pow]; ring⟩

theorem sum_ne_zero (hne : x*y*z ≠ 0) (he : x^5 + y^5 = z^29) : x+y ≠ 0 := by
  have h : (x+y) * H x y ≠ 0 := by
    rw [factor, he]
    exact pow_ne_zero 29 (right_ne_zero_of_mul hne)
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
    (hs : x + y = a^29) (hh : Fermat511.H5 x y = b^29) :
    5 * ((x^2 + y^2) / a^58)^2 = 4 * (b / a^4)^29 + 1 := by
  have h := Fermat511.h5_id x y
  rw [hs, hh] at h
  field_simp [ha]
  linear_combination h

private theorem nontrivial {a b x y : ℚ} (ha : a ≠ 0) (hxy : x*y ≠ 0)
    (hs : x + y = a^29) (hh : Fermat511.H5 x y = b^29) : b / a^4 ≠ 1 := by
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

theorem noUnramified (curve : ∀ u v : ℚ, 5*v^2 = 4*u^29 + 1 → u = 1)
    {x y z : ℤ} (hg : Nat.gcd (Nat.gcd x.natAbs y.natAbs) z.natAbs = 1)
    (hne : x*y*z ≠ 0) (he : x^5 + y^5 = z^29) (h5 : ¬ (5:ℤ) ∣ x+y) : False := by
  have hc := coprime_quartic (Fermat529.coprime_xy hg he) h5
  have hp := (factor x y).trans he
  obtain ⟨a, ha⟩ := pow_of_product hc hp
  obtain ⟨b, hb⟩ := pow_of_product hc.symm ((mul_comm _ _).trans hp)
  have ha0 : a ≠ 0 := by
    intro h
    apply sum_ne_zero hne he
    simpa [h] using ha
  have haQ : (a : ℚ) ≠ 0 := by exact_mod_cast ha0
  have hsQ : (x : ℚ) + (y : ℚ) = (a : ℚ)^29 := by exact_mod_cast ha
  have hhQ : Fermat511.H5 (x : ℚ) (y : ℚ) = (b : ℚ)^29 := by
    rw [Fermat511.H5_cast]
    exact_mod_cast hb
  have hxy : (x : ℚ)*(y : ℚ) ≠ 0 := by exact_mod_cast left_ne_zero_of_mul hne
  exact nontrivial haQ hxy hsQ hhQ (curve _ _ (on_curve haQ hsQ hhQ))

end Fermat529

/- The ramified map follows Dahmen–Siksek, Lemma 3.10, and
   bangbangcow's Anon16Fermat5p11.Part022. -/
namespace Fermat529

open F511Arithmetic Fermat511

theorem ramified_map {x y a b : ℚ} (ha : a ≠ 0)
    (hs : 5 * (x+y) = a^29) (hh : H5 x y = 5 * b^29) :
    ((5 : ℚ)^29 * (x^2 + y^2) / a^58)^2 =
      4 * (25 * b / a^4)^29 + 5^53 := by
  have hs' : x + y = a^29 / 5 := (eq_div_iff (by norm_num)).2 (by linear_combination hs)
  have h := h5_id x y
  rw [hs', hh] at h
  field_simp [ha]
  linear_combination (5 : ℚ)^57 * h

theorem noRamified (hD : ∀ u v : ℚ, v^2 = 4*u^29 + 5^53 → False)
    {x y z : ℤ} (hg : Nat.gcd (Nat.gcd x.natAbs y.natAbs) z.natAbs = 1)
    (hne : x*y*z ≠ 0) (he : x^5 + y^5 = z^29) (h5 : (5:ℤ) ∣ x+y) : False := by
  obtain ⟨k, hk, hc⟩ := rebalance (Fermat529.coprime_xy hg he) h5
  have hp : 5*(x+y)*k = z^29 := by
    rw [← he, ← factor, hk]
    ring
  obtain ⟨a, ha⟩ := pow_of_product hc hp
  obtain ⟨b, hb⟩ := pow_of_product hc.symm ((mul_comm _ _).trans hp)
  have ha0 : a ≠ 0 := by
    intro h
    apply sum_ne_zero hne he
    simpa [h] using ha
  have hQ : H5 (x : ℚ) (y : ℚ) = 5 * (b : ℚ)^29 := by
    rw [H5_cast]
    exact_mod_cast hk.trans (congrArg (5 * ·) hb)
  exact hD _ _ (Fermat529.ramified_map (a := (a : ℚ))
    (by exact_mod_cast ha0) (by exact_mod_cast ha) hQ)

end Fermat529

/-- Only the two degree-29 class groups occur in the hypotheses. -/
theorem Fermat529.of_no_two
    (hC : F529Half.COverlap.NoTwo) (hD : Fermat529.D29.NoTwo) :
    ∀ x y z : ℤ, Nat.gcd (Nat.gcd x.natAbs y.natAbs) z.natAbs = 1 → x*y*z ≠ 0 → x^5 + y^5 ≠ z^29 := by
  intro x y z hg hne he
  by_cases h5 : (5 : ℤ) ∣ x+y
  · exact Fermat529.noRamified (F529D.noD29 hD) hg hne he h5
  · exact Fermat529.noUnramified (fun _ _ h => F529Half.COverlap.c29 hC h) hg hne he h5

namespace F529Half.COverlap
open Fermat529.Cert
local instance : Fact (Irreducible c29f) := ⟨F529C29.irreducible_twisted⟩

theorem class_certificate : NoTwo := by
  obtain ⟨b,hb,_⟩ := pure_exists
  exact no_two_of_bounds cd hb (generation_bound cd hb) (small_relations cd hb)

end F529Half.COverlap

namespace Fermat529.D29

theorem class_certificate : NoTwo :=
  no_two_of_bounds generation_bound small_relations

end Fermat529.D29

theorem Conjectures.Goldbach.Anon16Fermat5p29 : (by
  classical
  exact
    ∀ x y z : ℤ, Nat.gcd (Nat.gcd x.natAbs y.natAbs) z.natAbs = 1 → x*y*z ≠ 0 → x^5 + y^5 ≠ z^29) := by
  exact Fermat529.of_no_two F529Half.COverlap.class_certificate Fermat529.D29.class_certificate
