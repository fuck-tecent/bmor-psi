import Mathlib.Tactic
import Mathlib.Data.Nat.Prime.Int
import Mathlib.RingTheory.Coprime.Lemmas

/-!
A conditional reduction with both rational-point endpoints explicit.
Adapted from our verified (5,5,7) arithmetic front end.
Mathematical source: Dahmen–Siksek, arXiv:1309.4030, lemmas 3.1 and 3.10.
-/

namespace F511Arithmetic

def H (x y : ℤ) : ℤ := x^4 - x^3*y + x^2*y^2 - x*y^3 + y^4

theorem factor (x y : ℤ) : (x + y) * H x y = x^5 + y^5 := by
  unfold H
  ring

theorem curve (x y : ℤ) : 5*(x^2+y^2)^2 = 4*H x y + (x+y)^4 := by
  unfold H
  ring

variable {x y z : ℤ}

theorem coprime_xy (hprim : Nat.gcd (Nat.gcd x.natAbs y.natAbs) z.natAbs = 1)
    (he : x^5 + y^5 = z^11) : IsCoprime x y := by
  apply Int.isCoprime_iff_gcd_eq_one.mpr
  change Nat.Coprime x.natAbs y.natAbs
  apply Nat.coprime_of_dvd'
  intro p hp hpx hpy
  have hpz11 : (p : ℤ) ∣ z^11 := by
    rw [← he]
    exact dvd_add (dvd_pow (Int.natCast_dvd.mpr hpx) (by decide))
      (dvd_pow (Int.natCast_dvd.mpr hpy) (by decide))
  have hpz := (Nat.prime_iff_prime_int.mp hp).dvd_of_dvd_pow hpz11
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

theorem prime_five : Prime (5 : ℤ) :=
  Nat.prime_iff_prime_int.mp (by decide : Nat.Prime 5)

theorem five_dvd_sum (he : x^5+y^5 = z^11) (hz : (5 : ℤ) ∣ z) : (5 : ℤ) ∣ x+y := by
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

theorem coprime_factors (hxy : IsCoprime x y) (he : x^5+y^5 = z^11)
    (hz : ¬ (5 : ℤ) ∣ z) : IsCoprime (x+y) (H x y) := by
  apply coprime_of_common_five _ (fun _ => common_dvd_five hxy)
  left
  intro hs
  apply hz
  apply prime_five.dvd_of_dvd_pow (n := 11)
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

theorem eleventh_of_product {u v w : ℤ} (hc : IsCoprime u v)
    (he : u*v = w^11) : ∃ a : ℤ, u = a^11 := by
  have hc' : Nat.gcd u.natAbs v.natAbs = 1 := Int.isCoprime_iff_gcd_eq_one.mp hc
  have hg : IsUnit (gcd u.natAbs v.natAbs) := by
    change IsUnit (Nat.gcd u.natAbs v.natAbs)
    rw [hc']
    exact isUnit_one
  have he' : u.natAbs * v.natAbs = w.natAbs^11 := by
    rw [← Int.natAbs_mul, he, Int.natAbs_pow]
  obtain ⟨a, ha⟩ := exists_eq_pow_of_mul_eq_pow hg he'
  rcases Int.natAbs_eq_iff.mp ha with hu|hu
  · exact ⟨a, by simpa only [Nat.cast_pow] using hu⟩
  · refine ⟨-(a : ℤ), ?_⟩
    rw [hu, Nat.cast_pow]
    ring

theorem coprime_roots {a b : ℤ} (h : IsCoprime (a^11) (b^11)) : IsCoprime a b :=
  (h.of_isCoprime_of_dvd_left (dvd_pow_self a (by decide : 11 ≠ 0))).of_isCoprime_of_dvd_right
      (dvd_pow_self b (by decide : 11 ≠ 0))

theorem split (hprim : Nat.gcd (Nat.gcd x.natAbs y.natAbs) z.natAbs = 1)
    (he : x^5 + y^5 = z^11) :
    (¬ (5 : ℤ) ∣ z ∧ ∃ a b : ℤ, IsCoprime a b ∧ x+y = a^11 ∧ H x y = b^11) ∨
    ((5 : ℤ) ∣ z ∧ ∃ a b : ℤ, IsCoprime a b ∧ 5*(x+y) = a^11 ∧ H x y = 5*b^11) := by
  have hxy := coprime_xy hprim he
  have hf := (factor x y).trans he
  by_cases hz : (5 : ℤ) ∣ z
  · obtain ⟨k, hk, hc⟩ := rebalance hxy (five_dvd_sum he hz)
    have hp : 5*(x+y)*k = z^11 := by
      rw [← hf, hk]
      ring
    obtain ⟨a, ha⟩ := eleventh_of_product hc hp
    obtain ⟨b, hb⟩ := eleventh_of_product hc.symm ((mul_comm _ _).trans hp)
    rw [ha, hb] at hc
    exact Or.inr ⟨hz, a, b, coprime_roots hc, ha, hk.trans (congrArg (5 * ·) hb)⟩
  · have hc := coprime_factors hxy he hz
    obtain ⟨a, ha⟩ := eleventh_of_product hc hf
    obtain ⟨b, hb⟩ := eleventh_of_product hc.symm ((mul_comm _ _).trans hf)
    rw [ha, hb] at hc
    exact Or.inl ⟨hz, a, b, coprime_roots hc, ha, hb⟩

end F511Arithmetic

namespace Fermat511

def H5 (x y : ℚ) : ℚ := x ^ 4 - x ^ 3 * y + x ^ 2 * y ^ 2 - x * y ^ 3 + y ^ 4

theorem h5_id (x y : ℚ) : 5 * (x ^ 2 + y ^ 2) ^ 2 = 4 * H5 x y + (x + y) ^ 4 := by
  unfold H5
  ring

theorem unramified_map {x y a b : ℚ} (ha : a ≠ 0)
    (hs : x + y = a ^ 11) (hh : H5 x y = b ^ 11) :
    (5 * (x ^ 2 + y ^ 2) / a ^ 22) ^ 2 = 20 * (b / a ^ 4) ^ 11 + 5 := by
  have h := h5_id x y
  rw [hs, hh] at h
  field_simp [ha]
  linear_combination 5 * h

theorem ramified_map {x y a b : ℚ} (ha : a ≠ 0)
    (hs : 5 * (x + y) = a ^ 11) (hh : H5 x y = 5 * b ^ 11) :
    ((5 : ℚ) ^ 11 * (x ^ 2 + y ^ 2) / a ^ 22) ^ 2 =
      4 * (25 * b / a ^ 4) ^ 11 + (5 : ℚ) ^ 17 := by
  have hs' : x + y = a ^ 11 / 5 := (eq_div_iff (by norm_num)).2 (by linear_combination hs)
  have h := h5_id x y
  rw [hs', hh] at h
  field_simp [ha]
  linear_combination (5 : ℚ) ^ 21 * h

theorem unramified_one_impossible {x y a b : ℚ} (ha : a ≠ 0) (hxy : x * y ≠ 0)
    (hs : x + y = a ^ 11) (hh : H5 x y = b ^ 11) :
    b / a ^ 4 ≠ 1 := by
  intro hb
  have hb' : b = a ^ 4 := by
    simpa using (div_eq_iff (pow_ne_zero 4 ha)).1 hb
  have hi := h5_id x y
  rw [hh, hb', hs] at hi
  have he : (x ^ 2 + y ^ 2) ^ 2 = ((x + y) ^ 2) ^ 2 := by
    rw [hs]
    linear_combination hi / 5
  have hnonneg : 0 ≤ x ^ 2 + y ^ 2 := by positivity
  have heq : x ^ 2 + y ^ 2 = (x + y) ^ 2 :=
    (sq_eq_sq_iff_eq_or_eq_neg.mp he).elim id (fun h => by nlinarith [sq_nonneg (x + y)])
  exact hxy (by nlinarith [heq])

abbrev C11Affine : Prop :=
  ∀ u v : ℚ, v ^ 2 = 20 * u ^ 11 + 5 → u = 1

abbrev D11AffineEmpty : Prop :=
  ∀ u v : ℚ, v ^ 2 ≠ 4 * u ^ 11 + 5 ^ 17

theorem H5_cast (x y : ℤ) :
    H5 (x : ℚ) (y : ℚ) = (F511Arithmetic.H x y : ℚ) := by
  simp [H5, F511Arithmetic.H]

variable {x y z : ℤ}

theorem sum_ne_zero (hn : x*y*z ≠ 0) (he : x^5+y^5 = z^11) : x+y ≠ 0 := by
  have h : (x+y) * F511Arithmetic.H x y ≠ 0 := by
    rw [F511Arithmetic.factor, he]
    exact pow_ne_zero 11 (right_ne_zero_of_mul hn)
  exact left_ne_zero_of_mul h

/-- This variant can be used if the ramified branch is handled directly. -/
abbrev NoRamified : Prop :=
  ∀ x y z : ℤ, Nat.gcd (Nat.gcd x.natAbs y.natAbs) z.natAbs = 1 →
    x*y*z ≠ 0 → (5:ℤ) ∣ z → x^5+y^5 ≠ z^11

theorem from_D11 (hD : D11AffineEmpty) : NoRamified := by
  intro x y z hg hn h5 he
  rcases F511Arithmetic.split hg he with hu | ⟨_, a, b, _, ha, hb⟩
  · exact hu.1 h5
  have ha0 : a ≠ 0 := by
    intro h
    rw [h] at ha
    norm_num at ha
    exact sum_ne_zero hn he ha
  have hbQ : H5 (x:ℚ) (y:ℚ) = 5 * (b:ℚ)^11 := by
    rw [H5_cast]
    exact_mod_cast hb
  exact hD _ _ (ramified_map (a := (a:ℚ)) (by exact_mod_cast ha0) (by exact_mod_cast ha) hbQ)

theorem from_C11_and_branch (hC : C11Affine) (hR : NoRamified) :
    (by
      classical
      exact
        ∀ x y z : ℤ, Nat.gcd (Nat.gcd x.natAbs y.natAbs) z.natAbs = 1 → x*y*z ≠ 0 → x^5 + y^5 ≠ z^11) := by
  intro x y z hg hn he
  rcases F511Arithmetic.split hg he with ⟨_, a, b, _, ha, hb⟩ | hr
  · have ha0 : a ≠ 0 := by
      intro h
      rw [h] at ha
      norm_num at ha
      exact sum_ne_zero hn he ha
    have hbQ : H5 (x:ℚ) (y:ℚ) = (b:ℚ)^11 := by
      rw [H5_cast]
      exact_mod_cast hb
    have hxy : (x:ℚ)*(y:ℚ) ≠ 0 := by exact_mod_cast left_ne_zero_of_mul hn
    have haQ : (a:ℚ) ≠ 0 := by exact_mod_cast ha0
    have hsQ : (x:ℚ)+(y:ℚ) = (a:ℚ)^11 := by exact_mod_cast ha
    exact unramified_one_impossible haQ hxy hsQ hbQ (hC _ _ (unramified_map haQ hsQ hbQ))
  · exact hR x y z hg hn hr.1 he

theorem from_curve_classification (hC : C11Affine) (hD : D11AffineEmpty) :
    (by
      classical
      exact
        ∀ x y z : ℤ, Nat.gcd (Nat.gcd x.natAbs y.natAbs) z.natAbs = 1 → x*y*z ≠ 0 → x^5 + y^5 ≠ z^11) :=
  from_C11_and_branch hC (from_D11 hD)

end Fermat511
